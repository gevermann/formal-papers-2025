module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import Papers.arxiv_2510_03645.YZCode

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary-Field Coordinate Operations

This module implements polynomial-time fixed-width coordinate arithmetic over finite binary fields
`Cslib.BinaryField w` represented by a multiplication table `tab : List (List (List Bool))`
(`Cslib.BinaryField.IsMulTable`), including zero/one constants, XOR addition, zero testing,
Frobenius inversion, unary exponentiation, and deterministic primitive-element search matching
`yzPrimitive`.

## Main definitions

* `Papers.arxiv_2510_03645.bfZero`, `bfOne`, `bfAdd`, `bfIsZero`, `bfInv`, `bfPow`:
  fixed-width binary-field arithmetic on bit lists.
* `Papers.arxiv_2510_03645.bfIsPrimitive`, `bfFindPrimitive`: deterministic primitive-element
  search recovering the coordinate bits of `yzPrimitive n`.

## Main results

* `Papers.arxiv_2510_03645.fieldOfBits_bfInv`, `fieldOfBits_bfPow`,
  `fieldOfBits_bfFindPrimitive_eq_yzPrimitive`: algebraic correctness of field operations.
* `Papers.arxiv_2510_03645.computableInPolyTime_bfInv`, `computableInPolyTime_bfPow`,
  `computableInPolyTime_bfFindPrimitive`: polynomial-time Turing-machine certificates.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BinaryField Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Fixed-width binary-field word arithmetic -/

/-- The `w`-bit all-zero word representing `0` in `BinaryField w`. -/
def bfZero (w : ℕ) : List Bool :=
  List.replicate w false

/-- The `w`-bit word representing `1` in the power basis (`[true, false, ..., false]`). -/
def bfOne (w : ℕ) : List Bool :=
  (List.range w).map fun i => decide (i = 0)

/-- Coordinatewise XOR addition of two `w`-bit words. -/
def bfAdd (w : ℕ) (a b : List Bool) : List Bool :=
  (List.range w).map fun i => a.getD i false ^^ b.getD i false

/-- Zero test on the first `w` bits of a word. -/
def bfIsZero (w : ℕ) (a : List Bool) : Bool :=
  !((List.range w).any fun i => a.getD i false)

/-- One squaring-and-multiply step for Frobenius inversion `a ↦ a ^ (2^w - 2)`. -/
def bfInvStep (tab : List (List (List Bool))) (st : List Bool × List Bool) :
    List Bool × List Bool :=
  (fieldMul tab st.1 (fieldMul tab st.2 st.2), fieldMul tab st.2 st.2)

/-- Multiplicative inverse in `BinaryField w` using `a⁻¹ = a ^ (2^w - 2) = ∏_{j=1}^{w-1} a^(2^j)`
(returning `0` on `0`). -/
def bfInv (tab : List (List (List Bool))) (a : List Bool) : List Bool :=
  if bfIsZero tab.length a then bfZero tab.length
  else ((bfInvStep tab)^[tab.length - 1] (bfOne tab.length, a)).1

/-- Unary exponentiation `a ^ k` in `BinaryField w`. -/
def bfPow (tab : List (List (List Bool))) (a : List Bool) (k : ℕ) : List Bool :=
  (fun acc => fieldMul tab acc a)^[k] (bfOne tab.length)

theorem length_bfZero (w : ℕ) : (bfZero w).length = w := by
  simp [bfZero]

theorem length_bfOne (w : ℕ) : (bfOne w).length = w := by
  simp [bfOne]

theorem length_bfAdd (w : ℕ) (a b : List Bool) : (bfAdd w a b).length = w := by
  simp [bfAdd]

theorem length_bfInv (tab : List (List (List Bool))) (a : List Bool) :
    (bfInv tab a).length = tab.length := by
  unfold bfInv
  split_ifs
  · exact length_bfZero _
  · rcases Nat.eq_zero_or_pos (tab.length - 1) with h0 | hpos
    · rw [h0]
      exact length_bfOne _
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, Function.iterate_succ_apply']
      exact length_fieldMul _ _ _

theorem length_bfPow (tab : List (List (List Bool))) (a : List Bool) (k : ℕ) :
    (bfPow tab a k).length = tab.length := by
  cases k with
  | zero => exact length_bfOne _
  | succ k =>
    simp only [bfPow, Function.iterate_succ_apply']
    exact length_fieldMul _ _ _

theorem fieldOfBits_bfZero {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) :
    fieldOfBits B (bfZero w) = 0 := by
  apply B.repr.injective
  ext u
  simp [repr_fieldOfBits, bfZero, List.getD_eq_getElem?_getD, bitEquiv_symm_false]

theorem fieldOfBits_bfOne {w : ℕ} (hw : w ≠ 0) :
    fieldOfBits (BinaryField.basis hw) (bfOne w) = 1 := by
  rw [← fieldOfBits_one hw]
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [repr_fieldOfBits, repr_fieldOfBits]
  congr 1
  simp only [bfOne, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt,
    Option.map_some, Option.getD_some]
  rcases Nat.eq_zero_or_pos (u : ℕ) with hu | hu
  · simp [hu]
  · simp [hu.ne']

theorem fieldOfBits_bfAdd {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) (a b : List Bool) :
    fieldOfBits B (bfAdd w a b) = fieldOfBits B a + fieldOfBits B b := by
  apply B.repr.injective
  ext u
  rw [map_add, Finsupp.add_apply, repr_fieldOfBits, repr_fieldOfBits, repr_fieldOfBits]
  have hget : (bfAdd w a b).getD u false = (a.getD u false ^^ b.getD u false) := by
    simp [bfAdd, List.getD_eq_getElem?_getD, u.isLt]
  rw [hget]
  cases a.getD u false <;> cases b.getD u false <;> decide

theorem bfIsZero_eq_true_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) (a : List Bool) :
    bfIsZero w a = true ↔ fieldOfBits B a = 0 := by
  constructor
  · intro h
    simp only [bfIsZero, Bool.not_eq_true', List.any_eq_false, List.mem_range] at h
    apply B.repr.injective
    ext u
    rw [repr_fieldOfBits, map_zero, Finsupp.zero_apply]
    have hu : a.getD u false = false := Bool.eq_false_iff.mpr (h u u.isLt)
    rw [hu, bitEquiv_symm_false]
  · intro h
    simp only [bfIsZero, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi htrue
    have hrep := congrArg (fun x => B.repr x ⟨i, hi⟩) h
    rw [repr_fieldOfBits, map_zero, Finsupp.zero_apply, htrue] at hrep
    exact absurd hrep (by decide)

theorem fieldOfBits_bfPow {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (a : List Bool) (k : ℕ) :
    fieldOfBits (BinaryField.basis hw) (bfPow tab a k) =
      (fieldOfBits (BinaryField.basis hw) a) ^ k := by
  induction k with
  | zero =>
    simp [bfPow, htab.1, fieldOfBits_bfOne hw]
  | succ k ih =>
    rw [bfPow, Function.iterate_succ_apply', fieldOfBits_fieldMul htab, ← bfPow, ih, pow_succ]

theorem fieldOfBits_bfInv {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (a : List Bool) :
    fieldOfBits (BinaryField.basis hw) (bfInv tab a) =
      (fieldOfBits (BinaryField.basis hw) a)⁻¹ := by
  unfold bfInv
  rw [htab.1]
  by_cases hz : bfIsZero w a = true
  · rw [ite_eq_left hz, fieldOfBits_bfZero, (bfIsZero_eq_true_iff (BinaryField.basis hw) a).mp hz,
      inv_zero]
  · rw [ite_eq_right hz]
    have hne : fieldOfBits (BinaryField.basis hw) a ≠ 0 := fun h0 =>
      hz ((bfIsZero_eq_true_iff (BinaryField.basis hw) a).mpr h0)
    set x := fieldOfBits (BinaryField.basis hw) a
    have hiter : ∀ k : ℕ,
        fieldOfBits (BinaryField.basis hw) ((bfInvStep tab)^[k] (bfOne w, a)).1 =
          x ^ (2 ^ (k + 1) - 2) ∧
        fieldOfBits (BinaryField.basis hw) ((bfInvStep tab)^[k] (bfOne w, a)).2 =
          x ^ (2 ^ k) := by
      intro k
      induction k with
      | zero => simp [x, fieldOfBits_bfOne hw]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [bfInvStep]
        rw [fieldOfBits_fieldMul htab, fieldOfBits_fieldMul htab, ih.1, ih.2]
        constructor
        · rw [← pow_add, ← pow_add]
          congr 1
          have h2 : 2 ≤ 2 ^ (k + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by
            rw [pow_succ, pow_succ]; ring
          omega
        · rw [← pow_add]
          congr 1
          rw [pow_succ]; ring
    have hfin := (hiter (w - 1)).1
    have hw1 : w - 1 + 1 = w := by omega
    rw [hw1] at hfin
    rw [hfin]
    have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
    have hpow1 : x ^ (2 ^ w - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hne
    have hmul : x * x ^ (2 ^ w - 2) = 1 := by
      have hge : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← pow_succ', show 2 ^ w - 2 + 1 = 2 ^ w - 1 by omega]
      exact hpow1
    exact eq_inv_of_mul_eq_one_right hmul

/-! ### 2. Polynomial-time certificates for binary-field operations -/

@[fun_prop]
theorem computableInPolyTime_bfZero :
    ComputableInPolyTime bfZero encUnary encBits := by
  unfold bfZero
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfOne :
    ComputableInPolyTime bfOne encUnary encBits := by
  unfold bfOne
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfAdd :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => bfAdd p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  unfold bfAdd
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfAdd' {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} {a b : α → List Bool}
    (hw : ComputableInPolyTime w enc encUnary)
    (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => bfAdd (w x) (a x) (b x)) enc encBits :=
  computableInPolyTime_bfAdd.comp (hw.prod (ha.prod hb))

@[fun_prop]
theorem computableInPolyTime_bfIsZero :
    ComputableInPolyTime (fun p : ℕ × List Bool => bfIsZero p.1 p.2)
      (encPair encUnary encBits) encBool := by
  unfold bfIsZero
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfIsZero' {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} {a : α → List Bool}
    (hw : ComputableInPolyTime w enc encUnary)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => bfIsZero (w x) (a x)) enc encBool :=
  computableInPolyTime_bfIsZero.comp (hw.prod ha)

@[fun_prop]
theorem computableInPolyTime_bfInv :
    ComputableInPolyTime (fun p : List (List (List Bool)) × List Bool => bfInv p.1 p.2)
      (encPair encTable encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : List (List (List Bool)) × (List Bool × List Bool) => bfInvStep q.1 q.2)
      (encPair encTable (encPair encBits encBits)) (encPair encBits encBits) := by
    unfold bfInvStep
    fun_prop
  have hiter := (iterateWith_spec
    (encIn := encPair encTable encBits)
    (encPar := encTable)
    (encState := encPair encBits encBits)
    (par := Prod.fst)
    (count := fun p => p.1.length - 1)
    (init := fun p => (bfOne p.1.length, p.2))
    (step := bfInvStep)
    (fst encTable encBits)
    (by fun_prop)
    (by fun_prop)
    hstep
    (fun p _ st => st.1.length ≤ p.1.length ∧ st.2.length ≤ max p.1.length p.2.length)
    (fun p => ⟨by simp [length_bfOne], le_max_right _ _⟩)
    (fun p _ _ _ _ => ⟨by simp [bfInvStep, length_fieldMul],
      by simp [bfInvStep, length_fieldMul]⟩)
    (size := fun p => 3 * p.1.length + p.2.length + 1)
    (by
      have hlen : ComputableInPolyTime
          (fun p : List (List (List Bool)) × List Bool => 3 * p.1.length + p.2.length + 1)
          (encPair encTable encBits) encUnary := by fun_prop
      exact hlen.polyBounded)
    (fun p _ st _ h => by
      simp only [length_encPair, encBits_apply]
      omega)).1
  have hfst := hiter.fst'
  have hcond : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool => bfIsZero p.1.length p.2)
      (encPair encTable encBits) encBool := by fun_prop
  have hz : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool => bfZero p.1.length)
      (encPair encTable encBits) encBits := by fun_prop
  simpa only [bfInv] using hcond.ite hz hfst

@[fun_prop]
theorem computableInPolyTime_bfInv' {α : Type} {enc : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {a : α → List Bool}
    (htab : ComputableInPolyTime tab enc encTable)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => bfInv (tab x) (a x)) enc encBits :=
  computableInPolyTime_bfInv.comp (htab.prod ha)

@[fun_prop]
theorem computableInPolyTime_bfPow :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool × ℕ => bfPow p.1 p.2.1 p.2.2)
      (encPair encTable (encPair encBits encUnary)) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List Bool) × List Bool =>
        fieldMul q.1.1 q.2 q.1.2)
      (encPair (encPair encTable encBits) encBits) encBits := by
    fun_prop
  have hiter := (iterateWith_spec
    (encIn := encPair encTable (encPair encBits encUnary))
    (encPar := encPair encTable encBits)
    (encState := encBits)
    (par := fun p => (p.1, p.2.1))
    (count := fun p => p.2.2)
    (init := fun p => bfOne p.1.length)
    (step := fun pa acc => fieldMul pa.1 acc pa.2)
    (by fun_prop)
    (by fun_prop)
    (by fun_prop)
    hstep
    (fun p _ st => st.length = p.1.length)
    (fun p => length_bfOne _)
    (fun _ _ _ _ _ => length_fieldMul _ _ _)
    (size := fun p => p.1.length)
    (by
      have hlen : ComputableInPolyTime
          (fun p : List (List (List Bool)) × List Bool × ℕ => p.1.length)
          (encPair encTable (encPair encBits encUnary)) encUnary := by fun_prop
      exact hlen.polyBounded)
    (fun p _ st _ h => by simp [h])).1
  simpa only [bfPow] using hiter

@[fun_prop]
theorem computableInPolyTime_bfPow' {α : Type} {enc : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {a : α → List Bool} {k : α → ℕ}
    (htab : ComputableInPolyTime tab enc encTable)
    (ha : ComputableInPolyTime a enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => bfPow (tab x) (a x) (k x)) enc encBits :=
  computableInPolyTime_bfPow.comp (htab.prod (ha.prod hk))

/-! ### 3. Computable primitive element matching `yzPrimitive n` -/

/-- Decidable test whether `a` is a primitive element of `BinaryField w` with `q = 2^w`. -/
def bfIsPrimitive (tab : List (List (List Bool))) (q : ℕ) (a : List Bool) : Bool :=
  !bfIsZero tab.length a &&
    (List.range (q - 1)).all fun d =>
      if d == 0 || (q - 1) % d != 0 then true
      else !bfIsZero tab.length (bfAdd tab.length (bfPow tab a d) (bfOne tab.length))

/-- Deterministic search for the bit vector of the least-index primitive element. -/
def bfFindPrimitive (tab : List (List (List Bool))) (q : ℕ) : List Bool :=
  if ((List.range q).find? fun k => bfIsPrimitive tab q (lowBits tab.length k)).isSome then
    lowBits tab.length
      (((List.range q).find? fun k => bfIsPrimitive tab q (lowBits tab.length k)).getD 0)
  else bfZero tab.length

theorem length_bfFindPrimitive (tab : List (List (List Bool))) (q : ℕ) :
    (bfFindPrimitive tab q).length = tab.length := by
  unfold bfFindPrimitive
  split_ifs
  · exact length_lowBits _ _
  · exact length_bfZero _

theorem fieldOfBits_lowBits {w k : ℕ} (hw : w ≠ 0) (hk : k < 2 ^ w) :
    fieldOfBits (BinaryField.basis hw) (lowBits w k) =
      (BinaryField.equivFin hw).symm ⟨k, hk⟩ := by
  apply (BinaryField.equivBits hw).injective
  funext j
  rw [equivBits_fieldOfBits hw]
  have hget : (lowBits w k).getD j false = k.testBit j.val := by
    simp [lowBits, List.getD_eq_getElem?_getD, j.isLt]
  rw [hget]
  have hrhs : BinaryField.equivBits hw ((BinaryField.equivFin hw).symm ⟨k, hk⟩) =
      (BitString.equivFin w).symm ⟨k, hk⟩ := by
    simp [BinaryField.equivFin]
  rw [hrhs, BitString.equivFin_symm_apply]

theorem bfIsPrimitive_eq_true_iff {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (a : List Bool) :
    bfIsPrimitive tab (2 ^ w) a = true ↔
      fieldOfBits (BinaryField.basis hw) a ≠ 0 ∧
      orderOf (fieldOfBits (BinaryField.basis hw) a) = 2 ^ w - 1 := by
  set x := fieldOfBits (BinaryField.basis hw) a
  have hq_pos : 1 ≤ 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
  constructor
  · intro h
    simp only [bfIsPrimitive, htab.1, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_range] at h
    have hx0 : x ≠ 0 := by
      intro h0
      have := (bfIsZero_eq_true_iff (BinaryField.basis hw) a).mpr h0
      rw [h.1] at this
      exact Bool.false_ne_true this
    refine ⟨hx0, ?_⟩
    have hpow1 : x ^ (2 ^ w - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hx0
    have hdvd : orderOf x ∣ 2 ^ w - 1 := orderOf_dvd_of_pow_eq_one hpow1
    have hle : orderOf x ≤ 2 ^ w - 1 := Nat.le_of_dvd hq_pos hdvd
    have hpos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2 ^ w - 1, hq_pos, hpow1⟩)
    by_contra hne
    have hlt : orderOf x < 2 ^ w - 1 := lt_of_le_of_ne hle hne
    have hall := h.2 (orderOf x) hlt
    have hmod : (2 ^ w - 1) % orderOf x = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hall' : bfIsZero w (bfAdd w (bfPow tab a (orderOf x)) (bfOne w)) = false := by
      simpa [hpos.ne', hmod] using hall
    have hadd0 : fieldOfBits (BinaryField.basis hw) (bfAdd w (bfPow tab a (orderOf x)) (bfOne w))
        = 0 := by
      rw [fieldOfBits_bfAdd, fieldOfBits_bfPow hw htab, fieldOfBits_bfOne hw,
        pow_orderOf_eq_one, CharTwo.add_self_eq_zero]
    have htrue := (bfIsZero_eq_true_iff (BinaryField.basis hw) _).mpr hadd0
    rw [hall'] at htrue
    exact Bool.false_ne_true htrue
  · rintro ⟨hx0, hord⟩
    simp only [bfIsPrimitive, htab.1, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_range]
    refine ⟨?_, fun d hd => ?_⟩
    · by_contra hne
      have htrue : bfIsZero w a = true := by cases h : bfIsZero w a <;> simp_all
      exact hx0 ((bfIsZero_eq_true_iff (BinaryField.basis hw) a).mp htrue)
    · split_ifs with hskip
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hskip
        by_contra hne
        have htrue : bfIsZero w (bfAdd w (bfPow tab a d) (bfOne w)) = true := by
          cases h : bfIsZero w (bfAdd w (bfPow tab a d) (bfOne w)) <;> simp_all
        have h0 := (bfIsZero_eq_true_iff (BinaryField.basis hw) _).mp htrue
        rw [fieldOfBits_bfAdd, fieldOfBits_bfPow hw htab, fieldOfBits_bfOne hw] at h0
        have hpow : x ^ d = 1 := CharTwo.add_eq_zero.mp h0
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hskip.1) hdvd
        omega

theorem fieldOfBits_bfFindPrimitive_eq_yzPrimitive (n : ℕ) :
    fieldOfBits (BinaryField.basis (yzFieldDeg_ne_zero n))
      (bfFindPrimitive (fieldTable (yzFieldDeg n)) (2 ^ yzFieldDeg n)) =
    yzPrimitive n := by
  set w := yzFieldDeg n
  have hw : w ≠ 0 := yzFieldDeg_ne_zero n
  have htab : IsMulTable (BinaryField.basis hw) (fieldTable w) := isMulTable_fieldTable hw
  set idx := BinaryField.equivFin hw (yzPrimitive n)
  have hgood_idx : bfIsPrimitive (fieldTable w) (2 ^ w) (lowBits w idx.val) = true := by
    rw [bfIsPrimitive_eq_true_iff hw htab, fieldOfBits_lowBits hw idx.isLt]
    have hsymm : (BinaryField.equivFin hw).symm ⟨idx.val, idx.isLt⟩ = yzPrimitive n := by
      simp [idx]
    rw [hsymm]
    exact ⟨yzPrimitive_ne_zero n, by rw [orderOf_yzPrimitive, card_yzField]⟩
  have hfind : (List.range (2 ^ w)).find?
      (fun k => bfIsPrimitive (fieldTable w) (2 ^ w) (lowBits w k)) = some idx.val := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hgood_idx, idx.val, by simp [idx.isLt], by simp, fun j hj => ?_⟩
    simp only [List.getElem_range]
    by_contra hne
    have htrue : bfIsPrimitive (fieldTable w) (2 ^ w) (lowBits w j) = true := by
      cases h : bfIsPrimitive (fieldTable w) (2 ^ w) (lowBits w j) <;> simp_all
    rw [bfIsPrimitive_eq_true_iff hw htab,
      fieldOfBits_lowBits hw (lt_trans hj idx.isLt)] at htrue
    exact yzPrimitive_min n hj htrue
  unfold bfFindPrimitive
  rw [htab.1, hfind, Option.isSome_some, ite_eq_left rfl, Option.getD_some,
    fieldOfBits_lowBits hw idx.isLt]
  simp [idx]

@[fun_prop]
theorem computableInPolyTime_bfIsPrimitive :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × List Bool => bfIsPrimitive p.1 p.2.1 p.2.2)
      (encPair encTable (encPair encUnary encBits)) encBool := by
  unfold bfIsPrimitive
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfFindPrimitive :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ => bfFindPrimitive p.1 p.2)
      (encPair encTable encUnary) encBits := by
  have hlow : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × ℕ => lowBits q.1.1.length q.2)
      (encPair (encPair encTable encUnary) encUnary) encBits :=
    bitsLow (by fun_prop) (unary_to_binary.comp (snd _ _))
  have hfind : ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ =>
        (List.range p.2).find? fun k => bfIsPrimitive p.1 p.2 (lowBits p.1.length k))
      (encPair encTable encUnary) (encOption encUnary) := by
    refine findWithInput (by fun_prop) ?_
    exact computableInPolyTime_bfIsPrimitive.comp
      ((by fun_prop : ComputableInPolyTime (fun q : (List (List (List Bool)) × ℕ) × ℕ => q.1.1)
          (encPair (encPair encTable encUnary) encUnary) encTable).prod
        ((by fun_prop : ComputableInPolyTime (fun q : (List (List (List Bool)) × ℕ) × ℕ => q.1.2)
          (encPair (encPair encTable encUnary) encUnary) encUnary).prod hlow))
  have hget : ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ =>
        ((List.range p.2).find? fun k =>
          bfIsPrimitive p.1 p.2 (lowBits p.1.length k)).getD 0)
      (encPair encTable encUnary) encUnary :=
    optionGetDWithInput hfind (const 0)
  have hsome : ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ =>
        ((List.range p.2).find? fun k =>
          bfIsPrimitive p.1 p.2 (lowBits p.1.length k)).isSome)
      (encPair encTable encUnary) encBool :=
    optionIsSome hfind
  exact (hsome.ite (bitsLow (by fun_prop) (unary_to_binary.comp hget)) (by fun_prop)).of_enc_eq
    fun _ => rfl

end Papers.arxiv_2510_03645
