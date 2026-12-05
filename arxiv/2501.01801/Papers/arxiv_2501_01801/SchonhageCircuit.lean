module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Batch
public import Papers.arxiv_2501_01801.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transposed Schönhage Straight-Line Circuit and Combinatorial Bounds

This module constructs an exact real-arithmetic straight-line circuit implementing the transposed
`L`-th tensor power of Schönhage's ten-term identity (`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`) on top of
`CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Batch`, together with the elementary
binomial and dimension bounds used in `FastMatMul.lean`.

## Main definitions

- `Papers.arxiv_2501_01801.emitSeq`: sequential circuit emitter over an index list.
- `Papers.arxiv_2501_01801.emitSchonhageTransposed`: recursive real-arithmetic circuit computing
  the transposed Schönhage bilinear form in `≤ 171 * (L + 1) * 10 ^ L` operations.
- `Papers.arxiv_2501_01801.schonDim`: block matrix dimension `⌊√(C(10k, k))⌋ * 3^(9k)`.

## Main results

- `Papers.arxiv_2501_01801.emitSchonhageTransposed_length_le` and
  `Papers.arxiv_2501_01801.emitSchonhageTransposed_spec`: operation count and exactness.
- `Papers.arxiv_2501_01801.transposedSchonhageReal_batch_eq_mul`: exact recovery of `C(L, m)`
  independent `3^(L-m) × 3^(L-m)` by `3^(L-m) × 4^m` real matrix products.
- `Papers.arxiv_2501_01801.ten_pow_le_schonDim_sq`, `Papers.arxiv_2501_01801.schonDim_succ_le`,
  and `Papers.arxiv_2501_01801.schonDim_le_ten_pow`: elementary dimension bounds for `L = 10 k`.
-/

public section

open scoped BigOperators
open Cslib.Algorithms.MatrixMultiplication.Schonhage

namespace Papers.arxiv_2501_01801

/-! ### Signed Linear Combinations and Sequential Wiring Helpers -/

/-- Structurally recursive helper accumulating signed wire values (`true = +1`, `false = -1`)
into wire `acc`. -/
def emitSignedCombAux (base acc : ℕ) : List (Bool × ℕ) → List ArithOp × ℕ
  | [] => ([], acc)
  | (true, j) :: rest =>
    let tail := emitSignedCombAux (base + 1) base rest
    (.add acc j :: tail.1, tail.2)
  | (false, j) :: rest =>
    let tail := emitSignedCombAux (base + 1) base rest
    (.sub acc j :: tail.1, tail.2)

/-- Length of `emitSignedCombAux` equals `L.length`. -/
theorem emitSignedCombAux_length (base acc : ℕ) (L : List (Bool × ℕ)) :
    (emitSignedCombAux base acc L).1.length = L.length := by
  induction L generalizing base acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    cases b <;> simp only [emitSignedCombAux, List.length_cons, ih]

/-- Output wire bound for `emitSignedCombAux`. -/
theorem emitSignedCombAux_wire_lt (base acc : ℕ) (L : List (Bool × ℕ)) (hacc : acc < base) :
    (emitSignedCombAux base acc L).2 < base + L.length := by
  induction L generalizing base acc with
  | nil => simpa [emitSignedCombAux] using hacc
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    cases b <;> (
      simp only [emitSignedCombAux, List.length_cons]
      have h := ih (base + 1) base (Nat.lt_succ_self base)
      omega)

/-- Correctness of `emitSignedCombAux`. -/
theorem emitSignedCombAux_correct (base acc : ℕ) (L : List (Bool × ℕ)) (w : ℕ → ℝ)
    (hacc : acc < base) (hL : ∀ p ∈ L, p.2 < base) :
    runArithOps base (emitSignedCombAux base acc L).1 w (emitSignedCombAux base acc L).2 =
      w acc + (L.map fun p ↦ if p.1 then w p.2 else -(w p.2)).sum := by
  induction L generalizing base acc w with
  | nil => simp [emitSignedCombAux]
  | cons p rest ih =>
    rcases p with ⟨b, j⟩
    have hrest : ∀ q ∈ rest, q.2 < base + 1 := fun q hq ↦
      Nat.lt_succ_of_lt (hL q (List.mem_cons_of_mem _ hq))
    cases b with
    | true =>
      simp only [emitSignedCombAux, runArithOps_cons, evalArithOp_add]
      rw [ih (base + 1) base (Function.update w base (w acc + w j)) (Nat.lt_succ_self base) hrest,
        Function.update_self]
      have hmap : rest.map (fun q ↦ if q.1 then Function.update w base (w acc + w j) q.2
          else -(Function.update w base (w acc + w j) q.2)) =
          rest.map (fun q ↦ if q.1 then w q.2 else -(w q.2)) := by
        refine List.map_congr_left fun q hq ↦ ?_
        rw [Function.update_of_ne (Nat.ne_of_lt (hL q (List.mem_cons_of_mem _ hq)))]
      rw [hmap, List.map_cons, List.sum_cons]
      simp only [↓reduceIte]
      ring
    | false =>
      simp only [emitSignedCombAux, runArithOps_cons, evalArithOp_sub]
      rw [ih (base + 1) base (Function.update w base (w acc - w j)) (Nat.lt_succ_self base) hrest,
        Function.update_self]
      have hmap : rest.map (fun q ↦ if q.1 then Function.update w base (w acc - w j) q.2
          else -(Function.update w base (w acc - w j) q.2)) =
          rest.map (fun q ↦ if q.1 then w q.2 else -(w q.2)) := by
        refine List.map_congr_left fun q hq ↦ ?_
        rw [Function.update_of_ne (Nat.ne_of_lt (hL q (List.mem_cons_of_mem _ hq)))]
      rw [hmap, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring

/-- Emit instructions computing `∑ (b, idx) ∈ L, (if b then 1 else -1) * w idx` starting at wire
`base`. -/
def emitSignedComb (base : ℕ) : List (Bool × ℕ) → List ArithOp × ℕ
  | [] => ([.const 0], base)
  | (true, i) :: rest => emitSignedCombAux base i rest
  | (false, i) :: rest =>
    let tail := emitSignedCombAux (base + 1) base rest
    (.neg i :: tail.1, tail.2)

/-- Length bound for `emitSignedComb`: at most `L.length + 1`. -/
theorem emitSignedComb_length_le (base : ℕ) (L : List (Bool × ℕ)) :
    (emitSignedComb base L).1.length ≤ L.length + 1 := by
  cases L with
  | nil => simp [emitSignedComb]
  | cons p rest =>
    rcases p with ⟨b, i⟩
    cases b <;> (simp only [emitSignedComb, emitSignedCombAux_length, List.length_cons]; omega)

/-- Output wire bound for `emitSignedComb`. -/
theorem emitSignedComb_wire_lt (base : ℕ) (L : List (Bool × ℕ)) (hL : ∀ p ∈ L, p.2 < base) :
    (emitSignedComb base L).2 < base + (emitSignedComb base L).1.length := by
  cases L with
  | nil => simp [emitSignedComb]
  | cons p rest =>
    rcases p with ⟨b, i⟩
    cases b with
    | true =>
      simp only [emitSignedComb, emitSignedCombAux_length]
      exact emitSignedCombAux_wire_lt base i rest (hL (true, i) (by simp))
    | false =>
      simp only [emitSignedComb, List.length_cons, emitSignedCombAux_length]
      have h := emitSignedCombAux_wire_lt (base + 1) base rest (Nat.lt_succ_self base)
      omega

/-- Correctness of `emitSignedComb`. -/
theorem emitSignedComb_correct (base : ℕ) (L : List (Bool × ℕ)) (w : ℕ → ℝ)
    (hL : ∀ p ∈ L, p.2 < base) :
    runArithOps base (emitSignedComb base L).1 w (emitSignedComb base L).2 =
      (L.map fun p ↦ if p.1 then w p.2 else -(w p.2)).sum := by
  cases L with
  | nil => simp [emitSignedComb]
  | cons p rest =>
    rcases p with ⟨b, i⟩
    cases b with
    | true =>
      simp only [emitSignedComb, List.map_cons, List.sum_cons, ↓reduceIte]
      exact emitSignedCombAux_correct base i rest w (hL (true, i) (by simp))
        fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    | false =>
      simp only [emitSignedComb, runArithOps_cons, evalArithOp_neg, List.map_cons, List.sum_cons,
        Bool.false_eq_true, ↓reduceIte]
      have hrest : ∀ q ∈ rest, q.2 < base + 1 := fun q hq ↦
        Nat.lt_succ_of_lt (hL q (List.mem_cons_of_mem _ hq))
      rw [emitSignedCombAux_correct (base + 1) base rest (Function.update w base (-(w i)))
        (Nat.lt_succ_self base) hrest, Function.update_self]
      have hmap : rest.map (fun q ↦ if q.1 then Function.update w base (-(w i)) q.2
          else -(Function.update w base (-(w i)) q.2)) =
          rest.map (fun q ↦ if q.1 then w q.2 else -(w q.2)) := by
        refine List.map_congr_left fun q hq ↦ ?_
        rw [Function.update_of_ne (Nat.ne_of_lt (hL q (List.mem_cons_of_mem _ hq)))]
      rw [hmap]

/-- Convert a `{-1, 0, 1}`-valued integer linear form over a list `elems : List α` into a signed
wire list for `emitSignedComb`. -/
def signedWireList {α : Type*} (elems : List α) (c : α → ℤ) (wire : α → ℕ) : List (Bool × ℕ) :=
  elems.filterMap fun a ↦
    if c a = 1 then some (true, wire a)
    else if c a = -1 then some (false, wire a)
    else none

/-- Length of `signedWireList` is at most `elems.length`. -/
theorem signedWireList_length_le {α : Type*} (elems : List α) (c : α → ℤ) (wire : α → ℕ) :
    (signedWireList elems c wire).length ≤ elems.length :=
  List.length_filterMap_le _ _

/-- Every wire index in `signedWireList` comes from `wire a` for some `a ∈ elems`. -/
theorem signedWireList_mem_lt {α : Type*} (elems : List α) (c : α → ℤ) (wire : α → ℕ)
    {base : ℕ} (hw : ∀ a ∈ elems, wire a < base) :
    ∀ p ∈ signedWireList elems c wire, p.2 < base := by
  intro p hp
  rcases List.mem_filterMap.mp hp with ⟨a, ha, hfa⟩
  split_ifs at hfa
  · simp only [Option.some.injEq] at hfa
    rw [← hfa]; exact hw a ha
  · simp only [Option.some.injEq] at hfa
    rw [← hfa]; exact hw a ha

/-- Sum formula for `signedWireList` when `c a ∈ {-1, 0, 1}`. -/
theorem signedWireList_sum {α : Type*} (elems : List α) (c : α → ℤ) (wire : α → ℕ) (w : ℕ → ℝ)
    (hc : ∀ a ∈ elems, c a = -1 ∨ c a = 0 ∨ c a = 1) :
    ((signedWireList elems c wire).map fun p ↦ if p.1 then w p.2 else -(w p.2)).sum =
      (elems.map fun a ↦ (c a : ℝ) * w (wire a)).sum := by
  induction elems with
  | nil => simp [signedWireList]
  | cons a rest ih =>
    have hrest : ∀ b ∈ rest, c b = -1 ∨ c b = 0 ∨ c b = 1 :=
      fun b hb ↦ hc b (List.mem_cons_of_mem a hb)
    have hih := ih hrest
    dsimp only [signedWireList] at hih ⊢
    rcases hc a (by simp) with h | h | h
    · simp only [List.filterMap_cons, h, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
        List.map_cons, List.sum_cons, Bool.false_eq_true, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [hih]
    · simp only [List.filterMap_cons, h, show (0 : ℤ) ≠ 1 by decide,
        show (0 : ℤ) ≠ -1 by decide, ↓reduceIte, List.map_cons, List.sum_cons, Int.cast_zero,
        zero_mul, zero_add]
      exact hih
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.map_cons, List.sum_cons,
        Int.cast_one, one_mul]
      rw [hih]

/-- Sequentially emit a list of independent sub-computations indexed by `L : List α`, collecting
their instructions and mapping each `a ∈ L` to its output wire. -/
def emitSeq {α : Type*} [DecidableEq α] (step : ℕ → α → List ArithOp × ℕ) (base : ℕ) :
    List α → List ArithOp × (α → ℕ)
  | [] => ([], fun _ ↦ 0)
  | a :: rest =>
    let r := step base a
    let t := emitSeq step (base + r.1.length) rest
    (r.1 ++ t.1, fun x ↦ if x = a then r.2 else t.2 x)

/-- Operation count bound for `emitSeq` when each `step` emits at most `B` instructions. -/
theorem emitSeq_length_le {α : Type*} [DecidableEq α] (step : ℕ → α → List ArithOp × ℕ)
    (B : ℕ) (hB : ∀ base a, (step base a).1.length ≤ B) (base : ℕ) (L : List α) :
    (emitSeq step base L).1.length ≤ L.length * B := by
  induction L generalizing base with
  | nil => simp [emitSeq]
  | cons a rest ih =>
    simp only [emitSeq, List.length_append, List.length_cons]
    have h1 := hB base a
    have h2 := ih (base + (step base a).1.length)
    calc _ ≤ B + rest.length * B := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * B := by ring

/-- Output wire bound for `emitSeq`. -/
theorem emitSeq_wire_lt {α : Type*} [DecidableEq α] (step : ℕ → α → List ArithOp × ℕ)
    (base : ℕ) (L : List α)
    (hstep : ∀ b a, a ∈ L → base ≤ b → (step b a).2 < b + (step b a).1.length) :
    ∀ a ∈ L, (emitSeq step base L).2 a < base + (emitSeq step base L).1.length := by
  induction L generalizing base with
  | nil => intro a ha; simp at ha
  | cons a₀ rest ih =>
    intro a ha
    simp only [emitSeq, List.length_append]
    by_cases h : a = a₀
    · subst h
      simp only [↓reduceIte]
      have h1 := hstep base a (by simp) le_rfl
      omega
    · simp only [h, ↓reduceIte]
      have harest : a ∈ rest := (List.mem_cons.mp ha).resolve_left h
      have h2 := ih (base + (step base a₀).1.length)
        (fun b x hx hb ↦ hstep b x (List.mem_cons_of_mem a₀ hx)
          (Nat.le_trans (Nat.le_add_right _ _) hb)) a harest
      omega

/-- Correctness of `emitSeq` when each step preserves earlier wires and computes `val a`. -/
theorem emitSeq_correct {α : Type*} [DecidableEq α] (step : ℕ → α → List ArithOp × ℕ)
    (val : α → ℝ) (base : ℕ) (L : List α) (w : ℕ → ℝ) (hnodup : L.Nodup)
    (hstep_wire : ∀ b a, a ∈ L → base ≤ b → (step b a).2 < b + (step b a).1.length)
    (hstep_val : ∀ b a w', a ∈ L → base ≤ b → (∀ r < base, w' r = w r) →
      runArithOps b (step b a).1 w' (step b a).2 = val a) :
    ∀ a ∈ L, runArithOps base (emitSeq step base L).1 w ((emitSeq step base L).2 a) = val a := by
  induction L generalizing base w with
  | nil => intro a ha; simp at ha
  | cons a₀ rest ih =>
    obtain ⟨_, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    intro a ha
    simp only [emitSeq]
    let r := step base a₀
    let w₁ := runArithOps base r.1 w
    rw [runArithOps_append]
    by_cases h : a = a₀
    · subst h
      simp only [↓reduceIte]
      have hlt : r.2 < base + r.1.length := hstep_wire base a (by simp) le_rfl
      rw [runArithOps_lt (base + r.1.length) _ w₁ hlt]
      exact hstep_val base a w (by simp) le_rfl fun _ _ ↦ rfl
    · simp only [h, ↓reduceIte]
      have harest : a ∈ rest := (List.mem_cons.mp ha).resolve_left h
      have hw₁ : ∀ idx < base, w₁ idx = w idx := fun idx hidx ↦
        runArithOps_lt base r.1 w hidx
      exact ih (base + r.1.length) w₁ hnodup_rest
        (fun b x hx hb ↦ hstep_wire b x (List.mem_cons_of_mem a₀ hx)
          (Nat.le_trans (Nat.le_add_right _ _) hb))
        (fun b x w' hx hb hw' ↦ hstep_val b x w' (List.mem_cons_of_mem a₀ hx)
          (Nat.le_trans (Nat.le_add_right _ _) hb) fun idx hidx ↦ by
            rw [hw' idx (Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)), hw₁ idx hidx])
        a harest

/-! ### Transposed Schönhage Recursive Arithmetic Circuit -/

/-- Canonical duplicate-free list enumerating `Term`. -/
noncomputable def termList : List Term := (Finset.univ : Finset Term).toList
/-- Canonical duplicate-free list enumerating `LeftVar`. -/
noncomputable def leftVarList : List LeftVar := (Finset.univ : Finset LeftVar).toList
/-- Canonical duplicate-free list enumerating `OutStr L`. -/
noncomputable def outStrList (L : ℕ) : List (OutStr L) :=
  (Finset.univ : Finset (OutStr L)).toList
/-- Canonical duplicate-free list enumerating `LeftStr L`. -/
noncomputable def leftStrList (L : ℕ) : List (LeftStr L) :=
  (Finset.univ : Finset (LeftStr L)).toList
/-- Canonical duplicate-free list enumerating `RightStr L`. -/
noncomputable def rightStrList (L : ℕ) : List (RightStr L) :=
  (Finset.univ : Finset (RightStr L)).toList

private theorem termList_length : termList.length = 10 := by
  simp [termList, card_term]

private theorem leftVarList_length : leftVarList.length = 7 := by
  simp [leftVarList, card_leftVar]

private theorem card_outVar : Fintype.card OutVar = 10 := by
  have e : OutVar ≃ Option (Fin 3 × Fin 3) :=
    { toFun := fun | .z i j => some (i, j) | .z0 => none
      invFun := fun | some (i, j) => .z i j | none => .z0
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun o ↦ by rcases o with _ | ⟨_, _⟩ <;> rfl }
  simp [Fintype.card_congr e]

private theorem outStrList_length (L : ℕ) : (outStrList L).length = 10 ^ L := by
  simp [outStrList, card_outVar]

private theorem leftStrList_length (L : ℕ) : (leftStrList L).length = 7 ^ L := by
  simp [leftStrList, card_leftVar]

private theorem rightStrList_length (L : ℕ) : (rightStrList L).length = 7 ^ L := by
  simp [rightStrList, card_rightVar]

private theorem phi_mem_ternary (lam : Term) (s : LeftVar) :
    phi lam s = -1 ∨ phi lam s = 0 ∨ phi lam s = 1 := by
  have ⟨h1, h2⟩ := abs_le.mp (abs_phi_le_one lam s)
  omega

private theorem psi_mem_ternary (lam : Term) (t : RightVar) :
    psi lam t = -1 ∨ psi lam t = 0 ∨ psi lam t = 1 := by
  have ⟨h1, h2⟩ := abs_le.mp (abs_psi_le_one lam t)
  omega

/-- Emit the encoding of `wO` along `lam` for one shorter string `w' : OutStr L`. -/
def emitEncodeOutStep {L : ℕ} (lam : Term) (wO : OutStr (L + 1) → ℕ) (base : ℕ) (w' : OutStr L) :
    List ArithOp × ℕ :=
  match lam with
  | .P i j => ([.add (wO (Fin.cons (.z i j) w')) (wO (Fin.cons .z0 w'))], base)
  | .P0 => ([], wO (Fin.cons .z0 w'))

private theorem emitEncodeOutStep_length_le {L : ℕ} (lam : Term) (wO : OutStr (L + 1) → ℕ)
    (base : ℕ) (w' : OutStr L) : (emitEncodeOutStep lam wO base w').1.length ≤ 1 := by
  cases lam <;> simp [emitEncodeOutStep]

private theorem emitEncodeOutStep_wire_lt {L : ℕ} (lam : Term) (wO : OutStr (L + 1) → ℕ)
    (base : ℕ) (w' : OutStr L) (hwO : ∀ w, wO w < base) :
    (emitEncodeOutStep lam wO base w').2 < base + (emitEncodeOutStep lam wO base w').1.length := by
  cases lam with
  | P i j => simp [emitEncodeOutStep]
  | P0 => simpa [emitEncodeOutStep] using hwO (Fin.cons .z0 w')

private theorem emitEncodeOutStep_correct {L : ℕ} (lam : Term) (wO : OutStr (L + 1) → ℕ)
    (base : ℕ) (w' : OutStr L) (w : ℕ → ℝ) (A : OutStr (L + 1) → ℝ)
    (hwO : ∀ u, w (wO u) = A u) :
    runArithOps base (emitEncodeOutStep lam wO base w').1 w
      (emitEncodeOutStep lam wO base w').2 =
        ∑ z : OutVar, (chi lam z : ℝ) * A (Fin.cons z w') := by
  have hsum : ∑ z : OutVar, (chi lam z : ℝ) * A (Fin.cons z w') =
      match lam with
      | .P i j => A (Fin.cons (.z i j) w') + A (Fin.cons .z0 w')
      | .P0 => A (Fin.cons .z0 w') := by
    have h1 : ∀ z : OutVar, (chi lam z : ℝ) = if lam.Contributes z then 1 else 0 := fun z ↦ by
      rw [chi_eq_ite]; split_ifs <;> simp
    simp_rw [h1, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    cases lam with
    | P i j =>
      have hfilt : (Finset.univ.filter fun z : OutVar ↦ (Term.P i j).Contributes z) =
          {.z i j, .z0} := by
        ext z
        cases z with
        | z i' j' => simp [Term.contributes_z_iff, eq_comm]
        | z0 => simp
      rw [hfilt, Finset.sum_pair (by intro h; cases h)]
    | P0 =>
      have hfilt : (Finset.univ.filter fun z : OutVar ↦ Term.P0.Contributes z) = {.z0} := by
        ext z
        cases z with
        | z i' j' => simp [Term.contributes_z_iff]
        | z0 => simp
      rw [hfilt, Finset.sum_singleton]
  rw [hsum]
  cases lam with
  | P i j => simp [emitEncodeOutStep, hwO]
  | P0 => simp [emitEncodeOutStep, hwO]

/-- Helper sequentially running a list of `Term` child steps. -/
private noncomputable def emitTermList {L : ℕ}
    (childStep : ℕ → Term → List ArithOp × (RightStr L → ℕ)) (b : ℕ) :
    List Term → List ArithOp × (Term → RightStr L → ℕ)
  | [] => ([], fun _ _ ↦ 0)
  | lam :: rest =>
    let r := childStep b lam
    let t := emitTermList childStep (b + r.1.length) rest
    (r.1 ++ t.1, fun lam' ↦ if lam' = lam then r.2 else t.2 lam')

private theorem emitTermList_length_le {L : ℕ}
    (childStep : ℕ → Term → List ArithOp × (RightStr L → ℕ))
    (B : ℕ) (hB : ∀ b lam, (childStep b lam).1.length ≤ B) (b : ℕ) (ts : List Term) :
    (emitTermList childStep b ts).1.length ≤ ts.length * B := by
  induction ts generalizing b with
  | nil => simp [emitTermList]
  | cons lam rest ih =>
    simp only [emitTermList, List.length_append, List.length_cons]
    have h1 := hB b lam
    have h2 := ih (b + (childStep b lam).1.length)
    calc _ ≤ B + rest.length * B := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * B := by ring

private theorem emitTermList_spec {L : ℕ}
    (childStep : ℕ → Term → List ArithOp × (RightStr L → ℕ))
    (val : Term → RightStr L → ℝ) (base : ℕ) (w0 : ℕ → ℝ) (b : ℕ) (ts : List Term) (w' : ℕ → ℝ)
    (hb : base ≤ b) (hnodup : ts.Nodup) (hw' : ∀ r < base, w' r = w0 r)
    (hstep : ∀ b' lam w'', base ≤ b' → (∀ r < base, w'' r = w0 r) →
      (∀ v', (childStep b' lam).2 v' < b' + (childStep b' lam).1.length) ∧
      (∀ v', runArithOps b' (childStep b' lam).1 w'' ((childStep b' lam).2 v') = val lam v')) :
    (∀ lam ∈ ts, ∀ v', (emitTermList childStep b ts).2 lam v' <
        b + (emitTermList childStep b ts).1.length) ∧
    (∀ lam ∈ ts, ∀ v',
      runArithOps b (emitTermList childStep b ts).1 w' ((emitTermList childStep b ts).2 lam v') =
        val lam v') := by
  induction ts generalizing b w' with
  | nil => exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | cons lam₀ rest ih =>
    obtain ⟨_, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    have hc0 := hstep b lam₀ w' hb hw'
    set r0 := childStep b lam₀
    set w1 := runArithOps b r0.1 w'
    have hrest := ih (b + r0.1.length) w1 (Nat.le_trans hb (Nat.le_add_right _ _)) hnodup_rest
      (fun idx hidx ↦ by
        dsimp only [w1]
        rw [runArithOps_lt b r0.1 w' (Nat.lt_of_lt_of_le hidx hb), hw' idx hidx])
    constructor
    · intro lam hlam v'
      simp only [emitTermList, List.length_append]
      by_cases h : lam = lam₀
      · subst h; simp only [↓reduceIte]; have h1 := hc0.1 v'; dsimp only [r0] at h1; omega
      · simp only [h, ↓reduceIte]
        have h2 := hrest.1 lam ((List.mem_cons.mp hlam).resolve_left h) v'
        dsimp only [r0] at h2
        omega
    · intro lam hlam v'
      simp only [emitTermList]
      rw [runArithOps_append]
      by_cases h : lam = lam₀
      · subst h; simp only [↓reduceIte]
        rw [runArithOps_lt (b + r0.1.length) _ w1 (hc0.1 v')]
        exact hc0.2 v'
      · simp only [h, ↓reduceIte]
        exact hrest.2 lam ((List.mem_cons.mp hlam).resolve_left h) v'

/-- Emit the recursive transposed Schönhage bilinear evaluation over `ℝ`: given wires for
`A : OutStr L → ℝ` and `B : LeftStr L → ℝ`, outputs wires for `C : RightStr L → ℝ`. -/
noncomputable def emitSchonhageTransposed :
    (L : ℕ) → ℕ → (OutStr L → ℕ) → (LeftStr L → ℕ) → List ArithOp × (RightStr L → ℕ)
  | 0, base, wO, wL =>
    ([.mul (wO Fin.elim0) (wL Fin.elim0)], fun _ ↦ base)
  | L + 1, base, wO, wL =>
    let childStep : ℕ → Term → List ArithOp × (RightStr L → ℕ) := fun b lam ↦
      let encO := emitSeq (emitEncodeOutStep lam wO) b (outStrList L)
      let b₁ := b + encO.1.length
      let encL := emitSeq (fun b' u' ↦
        emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
        b₁ (leftStrList L)
      let b₂ := b₁ + encL.1.length
      let recRes := emitSchonhageTransposed L b₂ encO.2 encL.2
      (encO.1 ++ encL.1 ++ recRes.1, recRes.2)
    let children := emitTermList childStep base termList
    let bComb := base + children.1.length
    let comb := emitSeq (fun b' v ↦
      emitSignedComb b' (signedWireList termList (fun lam ↦ psi lam (v 0))
        fun lam ↦ children.2 lam (Fin.tail v))) bComb (rightStrList (L + 1))
    (children.1 ++ comb.1, comb.2)

/-- Mathematical specification of the transposed Schönhage bilinear product over `ℝ`. -/
noncomputable def transposedSchonhageReal {L : ℕ} (A : OutStr L → ℝ) (B : LeftStr L → ℝ) :
    RightStr L → ℝ :=
  fun v ↦ ∑ w : OutStr L, ∑ u : LeftStr L,
    (∏ ℓ : Fin L, (coefficient (u ℓ) (v ℓ) (w ℓ) : ℝ)) * A w * B u

/-- Operation count bound for `emitSchonhageTransposed`: at most `171 * (L + 1) * 10 ^ L` ops. -/
theorem emitSchonhageTransposed_length_le (L : ℕ) :
    ∀ (base : ℕ) (wO : OutStr L → ℕ) (wL : LeftStr L → ℕ),
      (emitSchonhageTransposed L base wO wL).1.length ≤ 171 * (L + 1) * 10 ^ L := by
  induction L with
  | zero =>
    intro base wO wL
    simp [emitSchonhageTransposed]
  | succ L ih =>
    intro base wO wL
    let childStep : ℕ → Term → List ArithOp × (RightStr L → ℕ) := fun b lam ↦
      let encO := emitSeq (emitEncodeOutStep lam wO) b (outStrList L)
      let b₁ := b + encO.1.length
      let encL := emitSeq (fun b' u' ↦
        emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
        b₁ (leftStrList L)
      let b₂ := b₁ + encL.1.length
      let recRes := emitSchonhageTransposed L b₂ encO.2 encL.2
      (encO.1 ++ encL.1 ++ recRes.1, recRes.2)
    have hchild : ∀ b lam, (childStep b lam).1.length ≤ 9 * 10 ^ L + 171 * (L + 1) * 10 ^ L := by
      intro b lam
      dsimp only [childStep]
      simp only [List.length_append]
      have hO : (emitSeq (emitEncodeOutStep lam wO) b (outStrList L)).1.length ≤ 10 ^ L := by
        have h := emitSeq_length_le (emitEncodeOutStep lam wO) 1
          (fun b' w' ↦ emitEncodeOutStep_length_le lam wO b' w') b (outStrList L)
        simpa [outStrList_length] using h
      have hL : (emitSeq (fun b' u' ↦
          emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
          (b + (emitSeq (emitEncodeOutStep lam wO) b (outStrList L)).1.length)
          (leftStrList L)).1.length ≤ 8 * 7 ^ L := by
        have h := emitSeq_length_le (fun b' u' ↦
          emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
          8 (fun b' u' ↦ by
            have h1 := emitSignedComb_length_le b'
              (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u'))
            have h2 := signedWireList_length_le leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')
            rw [leftVarList_length] at h2
            omega)
          (b + (emitSeq (emitEncodeOutStep lam wO) b (outStrList L)).1.length) (leftStrList L)
        simpa [leftStrList_length, mul_comm] using h
      have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by norm_num) L
      set encO := emitSeq (emitEncodeOutStep lam wO) b (outStrList L)
      set encL := emitSeq (fun b' u' ↦
        emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
        (b + encO.1.length) (leftStrList L)
      have hR := ih (b + encO.1.length + encL.1.length) encO.2 encL.2
      omega
    have hchildren := emitTermList_length_le childStep (9 * 10 ^ L + 171 * (L + 1) * 10 ^ L)
      hchild base termList
    rw [termList_length] at hchildren
    have hcomb : (emitSeq (fun b' v ↦
        emitSignedComb b' (signedWireList termList (fun lam ↦ psi lam (v 0))
          fun lam ↦ (emitTermList childStep base termList).2 lam (Fin.tail v)))
        (base + (emitTermList childStep base termList).1.length)
        (rightStrList (L + 1))).1.length ≤ 77 * 7 ^ L := by
      have h := emitSeq_length_le (fun b' v ↦
        emitSignedComb b' (signedWireList termList (fun lam ↦ psi lam (v 0))
          fun lam ↦ (emitTermList childStep base termList).2 lam (Fin.tail v)))
        11 (fun b' v ↦ by
          have h1 := emitSignedComb_length_le b'
            (signedWireList termList (fun lam ↦ psi lam (v 0))
              fun lam ↦ (emitTermList childStep base termList).2 lam (Fin.tail v))
          have h2 := signedWireList_length_le termList (fun lam ↦ psi lam (v 0))
            (fun lam ↦ (emitTermList childStep base termList).2 lam (Fin.tail v))
          rw [termList_length] at h2
          omega)
        (base + (emitTermList childStep base termList).1.length) (rightStrList (L + 1))
      rw [rightStrList_length, pow_succ] at h
      linarith
    have h7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by norm_num) L
    simp only [emitSchonhageTransposed, List.length_append]
    calc (emitTermList childStep base termList).1.length +
          (emitSeq _ _ (rightStrList (L + 1))).1.length
        ≤ 10 * (9 * 10 ^ L + 171 * (L + 1) * 10 ^ L) + 77 * 7 ^ L := Nat.add_le_add hchildren hcomb
      _ ≤ 10 * (9 * 10 ^ L + 171 * (L + 1) * 10 ^ L) + 77 * 10 ^ L := by omega
      _ ≤ 171 * (L + 1 + 1) * 10 ^ (L + 1) := by
          rw [pow_succ]; nlinarith [Nat.one_le_pow L 10 (by norm_num)]

/-- Combined wire-bound and exactness theorem for `emitSchonhageTransposed`. -/
theorem emitSchonhageTransposed_spec (L : ℕ) :
    ∀ (base : ℕ) (wO : OutStr L → ℕ) (wL : LeftStr L → ℕ) (w : ℕ → ℝ)
      (A : OutStr L → ℝ) (B : LeftStr L → ℝ),
      (∀ u, wO u < base) →
      (∀ u, wL u < base) →
      (∀ u, w (wO u) = A u) →
      (∀ u, w (wL u) = B u) →
      (∀ v, (emitSchonhageTransposed L base wO wL).2 v <
          base + (emitSchonhageTransposed L base wO wL).1.length) ∧
      (∀ v, runArithOps base (emitSchonhageTransposed L base wO wL).1 w
          ((emitSchonhageTransposed L base wO wL).2 v) = transposedSchonhageReal A B v) := by
  induction L with
  | zero =>
    intro base wO wL w A B _ _ hA hB
    constructor
    · intro v; simp [emitSchonhageTransposed]
    · intro v
      simp only [emitSchonhageTransposed, runArithOps_cons, runArithOps_nil, evalArithOp_mul,
        Function.update_self, transposedSchonhageReal]
      have huO : ∀ u : OutStr 0, u = Fin.elim0 := fun u ↦ funext fun i ↦ Fin.elim0 i
      have huL : ∀ u : LeftStr 0, u = Fin.elim0 := fun u ↦ funext fun i ↦ Fin.elim0 i
      rw [Fintype.sum_eq_single Fin.elim0 fun u hu ↦ (hu (huO u)).elim,
        Fintype.sum_eq_single Fin.elim0 fun u hu ↦ (hu (huL u)).elim, hA, hB]
      simp
  | succ L ih =>
    intro base wO wL w A B hwO hwL hA hB
    let Alam : Term → OutStr L → ℝ := fun lam w' ↦
      ∑ z : OutVar, (chi lam z : ℝ) * A (Fin.cons z w')
    let Blam : Term → LeftStr L → ℝ := fun lam u' ↦
      ∑ s : LeftVar, (phi lam s : ℝ) * B (Fin.cons s u')
    let childStep : ℕ → Term → List ArithOp × (RightStr L → ℕ) := fun b lam ↦
      let encO := emitSeq (emitEncodeOutStep lam wO) b (outStrList L)
      let b₁ := b + encO.1.length
      let encL := emitSeq (fun b' u' ↦
        emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
        b₁ (leftStrList L)
      let b₂ := b₁ + encL.1.length
      let recRes := emitSchonhageTransposed L b₂ encO.2 encL.2
      (encO.1 ++ encL.1 ++ recRes.1, recRes.2)
    have hchild_spec : ∀ b lam w', base ≤ b → (∀ r < base, w' r = w r) →
        (∀ v', (childStep b lam).2 v' < b + (childStep b lam).1.length) ∧
        (∀ v', runArithOps b (childStep b lam).1 w' ((childStep b lam).2 v') =
          transposedSchonhageReal (Alam lam) (Blam lam) v') := by
      intro b lam w' hb hw'
      dsimp only [childStep]
      set encO := emitSeq (emitEncodeOutStep lam wO) b (outStrList L)
      set b₁ := b + encO.1.length
      set encL := emitSeq (fun b' u' ↦
        emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
        b₁ (leftStrList L)
      set b₂ := b₁ + encL.1.length
      set recRes := emitSchonhageTransposed L b₂ encO.2 encL.2
      have hO_lt : ∀ x, encO.2 x < b₁ := fun x ↦ by
        have hx : x ∈ outStrList L := by simp [outStrList]
        exact emitSeq_wire_lt (emitEncodeOutStep lam wO) b (outStrList L)
          (fun b' u' _ hb' ↦ emitEncodeOutStep_wire_lt lam wO b' u' fun z ↦
            Nat.lt_of_lt_of_le (hwO z) (Nat.le_trans hb hb')) x hx
      have hL_lt : ∀ x, encL.2 x < b₂ := fun x ↦ by
        have hx : x ∈ leftStrList L := by simp [leftStrList]
        exact emitSeq_wire_lt _ b₁ (leftStrList L)
          (fun b' u' _ hb' ↦ emitSignedComb_wire_lt b' _
            (signedWireList_mem_lt leftVarList (phi lam) _ fun s _ ↦
              Nat.lt_of_lt_of_le (hwL (Fin.cons s u'))
                (Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) hb')))) x hx
      set w₁ := runArithOps b encO.1 w'
      set w₂ := runArithOps b₁ encL.1 w₁
      have hO_val : ∀ x, w₂ (encO.2 x) = Alam lam x := fun x ↦ by
        dsimp only [w₂, w₁]
        rw [runArithOps_lt b₁ encL.1 _ (hO_lt x)]
        have hx : x ∈ outStrList L := by simp [outStrList]
        have hnodup : (outStrList L).Nodup := Finset.nodup_toList _
        exact emitSeq_correct (emitEncodeOutStep lam wO) (Alam lam) b (outStrList L) w' hnodup
          (fun b' u' _ hb' ↦ emitEncodeOutStep_wire_lt lam wO b' u' fun z ↦
            Nat.lt_of_lt_of_le (hwO z) (Nat.le_trans hb hb'))
          (fun b' u' w'' _ _ hw'' ↦ emitEncodeOutStep_correct lam wO b' u' w'' A fun z ↦ by
            rw [hw'' _ (Nat.lt_of_lt_of_le (hwO z) hb), hw' _ (hwO z), hA z]) x hx
      have hL_val : ∀ x, w₂ (encL.2 x) = Blam lam x := fun x ↦ by
        have hx : x ∈ leftStrList L := by simp [leftStrList]
        have hnodup : (leftStrList L).Nodup := Finset.nodup_toList _
        exact emitSeq_correct (fun b' u' ↦
          emitSignedComb b' (signedWireList leftVarList (phi lam) fun s ↦ wL (Fin.cons s u')))
          (Blam lam) b₁ (leftStrList L) w₁ hnodup
          (fun b' u' _ hb' ↦ emitSignedComb_wire_lt b' _
            (signedWireList_mem_lt leftVarList (phi lam) _ fun s _ ↦
              Nat.lt_of_lt_of_le (hwL (Fin.cons s u'))
                (Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) hb'))))
          (fun b' u' w'' _ hb' hw'' ↦ by
            rw [emitSignedComb_correct b' _ w''
              (signedWireList_mem_lt leftVarList (phi lam) _ fun s _ ↦
                Nat.lt_of_lt_of_le (hwL (Fin.cons s u'))
                  (Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) hb')))]
            rw [signedWireList_sum leftVarList (phi lam) _ w'' fun s _ ↦ phi_mem_ternary lam s]
            have hcongr : (leftVarList.map fun s ↦ (phi lam s : ℝ) * w'' (wL (Fin.cons s u'))) =
                (leftVarList.map fun s ↦ (phi lam s : ℝ) * B (Fin.cons s u')) := by
              refine List.map_congr_left fun s _ ↦ ?_
              have hlt_b : wL (Fin.cons s u') < b := Nat.lt_of_lt_of_le (hwL _) hb
              rw [hw'' _ (Nat.lt_of_lt_of_le hlt_b (Nat.le_add_right _ _))]
              dsimp only [w₁]
              rw [runArithOps_lt b encO.1 w' hlt_b, hw' _ (hwL _), hB]
            rw [hcongr, leftVarList]
            simp [Blam])
          x hx
      have hrec := ih b₂ encO.2 encL.2 w₂ (Alam lam) (Blam lam)
        (fun x ↦ Nat.lt_of_lt_of_le (hO_lt x) (Nat.le_add_right _ _)) hL_lt hO_val hL_val
      constructor
      · intro v'
        have hv' := hrec.1 v'
        simp only [List.length_append]
        dsimp only [recRes, b₂, b₁] at hv' ⊢
        omega
      · intro v'
        rw [runArithOps_append, runArithOps_append]
        have heq : b + (encO.1 ++ encL.1).length = b₂ := by
          simp only [List.length_append, b₂, b₁]; omega
        rw [heq]
        exact hrec.2 v'
    have hchildren := emitTermList_spec childStep
      (fun lam v' ↦ transposedSchonhageReal (Alam lam) (Blam lam) v') base w base termList w
      le_rfl (Finset.nodup_toList _) (fun _ _ ↦ rfl) hchild_spec
    set ch := emitTermList childStep base termList
    set bComb := base + ch.1.length
    set wCh := runArithOps base ch.1 w
    have hcomb_wire : ∀ v,
        (emitSeq (fun b' v ↦
          emitSignedComb b' (signedWireList termList (fun lam ↦ psi lam (v 0))
            fun lam ↦ ch.2 lam (Fin.tail v))) bComb (rightStrList (L + 1))).2 v <
        bComb + (emitSeq (fun b' v ↦
          emitSignedComb b' (signedWireList termList (fun lam ↦ psi lam (v 0))
            fun lam ↦ ch.2 lam (Fin.tail v))) bComb (rightStrList (L + 1))).1.length := by
      intro v
      exact emitSeq_wire_lt _ bComb (rightStrList (L + 1))
        (fun b' u _ hb' ↦ emitSignedComb_wire_lt b' _
          (signedWireList_mem_lt termList (fun lam ↦ psi lam (u 0)) _ fun lam hlam ↦
            Nat.lt_of_lt_of_le (hchildren.1 lam hlam (Fin.tail u)) hb')) v (by simp [rightStrList])
    constructor
    · intro v
      simp only [emitSchonhageTransposed, List.length_append]
      have h := hcomb_wire v
      dsimp only [bComb, ch, childStep] at h
      omega
    · intro v
      simp only [emitSchonhageTransposed]
      rw [runArithOps_append]
      have hseq := emitSeq_correct (fun b' u ↦
        emitSignedComb b' (signedWireList termList (fun lam ↦ psi lam (u 0))
          fun lam ↦ ch.2 lam (Fin.tail u)))
        (fun u ↦ ∑ lam : Term, (psi lam (u 0) : ℝ) *
          transposedSchonhageReal (Alam lam) (Blam lam) (Fin.tail u))
        bComb (rightStrList (L + 1)) wCh (Finset.nodup_toList _)
        (fun b' u _ hb' ↦ emitSignedComb_wire_lt b' _
          (signedWireList_mem_lt termList (fun lam ↦ psi lam (u 0)) _ fun lam hlam ↦
            Nat.lt_of_lt_of_le (hchildren.1 lam hlam (Fin.tail u)) hb'))
        (fun b' u w'' _ hb' hw'' ↦ by
          rw [emitSignedComb_correct b' _ w''
            (signedWireList_mem_lt termList (fun lam ↦ psi lam (u 0)) _ fun lam hlam ↦
              Nat.lt_of_lt_of_le (hchildren.1 lam hlam (Fin.tail u)) hb')]
          rw [signedWireList_sum termList (fun lam ↦ psi lam (u 0)) _ w''
            fun lam _ ↦ psi_mem_ternary lam (u 0)]
          have hcongr : (termList.map fun lam ↦ (psi lam (u 0) : ℝ) * w'' (ch.2 lam (Fin.tail u))) =
              (termList.map fun lam ↦ (psi lam (u 0) : ℝ) *
                transposedSchonhageReal (Alam lam) (Blam lam) (Fin.tail u)) := by
            refine List.map_congr_left fun lam hlam ↦ ?_
            rw [hw'' _ (hchildren.1 lam hlam (Fin.tail u)), hchildren.2 lam hlam (Fin.tail u)]
          rw [hcongr, termList]
          simp)
        v (by simp [rightStrList])
      rw [hseq]
      have hsumO : ∀ (f : OutStr (L + 1) → ℝ),
          ∑ w₀ : OutStr (L + 1), f w₀ = ∑ z : OutVar, ∑ w' : OutStr L, f (Fin.cons z w') := by
        intro f
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ OutVar) _ _ fun _ ↦ rfl).symm
      have hsumL : ∀ (f : LeftStr (L + 1) → ℝ),
          ∑ u₀ : LeftStr (L + 1), f u₀ = ∑ s : LeftVar, ∑ u' : LeftStr L, f (Fin.cons s u') := by
        intro f
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ LeftVar) _ _ fun _ ↦ rfl).symm
      have hcoeff : ∀ (s : LeftVar) (t : RightVar) (z : OutVar),
          ∑ lam : Term, (psi lam t : ℝ) * (chi lam z : ℝ) * (phi lam s : ℝ) =
            (coefficient s t z : ℝ) := by
        intro s t z
        simp only [coefficient, Int.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [chi_eq_ite]
        split_ifs <;> simp [mul_comm]
      unfold transposedSchonhageReal
      rw [hsumO]
      simp_rw [hsumL, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hLhs : ∑ lam : Term, (psi lam (v 0) : ℝ) *
          ∑ w' : OutStr L, ∑ u' : LeftStr L,
            (∏ i : Fin L, (coefficient (u' i) (Fin.tail v i) (w' i) : ℝ)) *
              Alam lam w' * Blam lam u' =
          ∑ w' : OutStr L, ∑ u' : LeftStr L, ∑ z : OutVar, ∑ s : LeftVar,
            (∑ lam : Term, (psi lam (v 0) : ℝ) * (chi lam z : ℝ) * (phi lam s : ℝ)) *
              (∏ i : Fin L, (coefficient (u' i) (Fin.tail v i) (w' i) : ℝ)) *
                A (Fin.cons z w') * B (Fin.cons s u') := by
        simp only [Alam, Blam, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext s
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        refine Finset.sum_congr rfl fun lam _ ↦ by ring
      rw [hLhs]
      simp_rw [hcoeff]
      rw [Finset.sum_comm]
      calc ∑ u' : LeftStr L, ∑ w' : OutStr L, ∑ z : OutVar, ∑ s : LeftVar,
              (coefficient s (v 0) z : ℝ) *
                (∏ i : Fin L, (coefficient (u' i) (Fin.tail v i) (w' i) : ℝ)) *
                  A (Fin.cons z w') * B (Fin.cons s u')
          = ∑ z : OutVar, ∑ w' : OutStr L, ∑ s : LeftVar, ∑ u' : LeftStr L,
              (coefficient s (v 0) z : ℝ) *
                (∏ i : Fin L, (coefficient (u' i) (Fin.tail v i) (w' i) : ℝ)) *
                  A (Fin.cons z w') * B (Fin.cons s u') := by
            conv_lhs =>
              arg 2; ext u'
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ ↦ ?_
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w' _ ↦
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u' _ ↦ by
                simp only [Fin.tail]

/-! ### Exact Batch Multiplication of `K(L, m)` Square × Thin Real Matrix Pairs -/

/-- Encode a family of square `N0 L m × N0 L m` real matrices into `OutStr L → ℝ` (transposing
the two outer indices so the transposed Schönhage contraction computes `X Q * Y Q`). -/
def arrayOReal {L : ℕ} (m : ℕ)
    (X : Finset (Fin L) → Matrix (OuterStr L m) (OuterStr L m) ℝ) : OutStr L → ℝ :=
  fun w ↦ if h : (innerSetO w).card = m then X (innerSetO w) (colO w h) (rowO w h) else 0

/-- Encode a family of thin `N0 L m × D m` real matrices into `LeftStr L → ℝ`. -/
def arrayLReal {L : ℕ} (m : ℕ)
    (Y : Finset (Fin L) → Matrix (OuterStr L m) (InnerStr m) ℝ) : LeftStr L → ℝ :=
  fun u ↦ if h : (innerSetL u).card = m then Y (innerSetL u) (outerPartL u h) (innerPartL u h)
    else 0

/-- Exact batch correctness: evaluating `transposedSchonhageReal` on `(arrayOReal m X,
arrayLReal m Y)` recovers `(X Q * Y Q) c π` simultaneously for all `Q` of size `m`, with zero
approximation error. -/
theorem transposedSchonhageReal_batch_eq_mul {L m : ℕ}
    (X : Finset (Fin L) → Matrix (OuterStr L m) (OuterStr L m) ℝ)
    (Y : Finset (Fin L) → Matrix (OuterStr L m) (InnerStr m) ℝ)
    (Q : Finset (Fin L)) (hQ : Q.card = m) (c : OuterStr L m) (π : InnerStr m) :
    transposedSchonhageReal (arrayOReal m X) (arrayLReal m Y) (rightStrOf Q hQ π c) =
      (X Q * Y Q) c π := by
  unfold transposedSchonhageReal
  rw [← Fintype.sum_prod_type', Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun r : OuterStr L m ↦ (outStrOf Q hQ r c, leftStrOf Q hQ r π))
    ?_ _ _ ?_ ?_
  · intro r₁ r₂ h
    have h1 : outStrOf Q hQ r₁ c = outStrOf Q hQ r₂ c := congrArg Prod.fst h
    have hfun : ∀ (w₁ w₂ : OutStr L), w₁ = w₂ →
        ∀ (h₁ : (innerSetO w₁).card = m) (h₂ : (innerSetO w₂).card = m),
          rowO w₁ h₁ = rowO w₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    have hr := hfun _ _ h1 (by rw [innerSetO_outStrOf]; exact hQ)
      (by rw [innerSetO_outStrOf]; exact hQ)
    simpa [rowO_outStrOf] using hr
  · rintro ⟨w, u⟩ hnot
    by_contra hne
    have h1 : (∏ ℓ : Fin L, (coefficient (u ℓ) (rightStrOf Q hQ π c ℓ) (w ℓ) : ℝ)) ≠ 0 ∧
        arrayOReal m X w ≠ 0 ∧ arrayLReal m Y u ≠ 0 := by
      have hmul := mul_ne_zero_iff.mp hne
      have hmul1 := mul_ne_zero_iff.mp hmul.1
      exact ⟨hmul1.1, hmul1.2, hmul.2⟩
    obtain ⟨hprod, hAw, hBu⟩ := h1
    have hγ : ∀ ℓ : Fin L, coefficient (u ℓ) (rightStrOf Q hQ π c ℓ) (w ℓ) ≠ 0 := fun ℓ h0 ↦
      hprod (Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [h0]))
    have hw_card : (innerSetO w).card = m := by
      by_contra h; exact hAw (dite_eq_right h)
    have hu_card : (innerSetL u).card = m := by
      by_contra h; exact hBu (dite_eq_right h)
    have hO_sub_Q : innerSetO w ⊆ Q := by
      intro ℓ hℓ
      have hzw : w ℓ = .z0 := by
        have hmem := (Finset.mem_filter.mp hℓ).2
        cases h : w ℓ with
        | z i j => rw [h] at hmem; exact hmem.elim
        | z0 => rfl
      have hne0 := hγ ℓ
      rw [hzw, coefficient_z0] at hne0
      have hex : ∃ i j, u ℓ = .p i j ∧ rightStrOf Q hQ π c ℓ = .q i j := by
        by_contra hno
        exact hne0 (ite_eq_right hno)
      rcases hex with ⟨i, j, _, hvq⟩
      have hmemR : ℓ ∈ innerSetR (rightStrOf Q hQ π c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hvq]; trivial⟩
      rwa [innerSetR_rightStrOf] at hmemR
    have hO_eq_Q : innerSetO w = Q := Finset.eq_of_subset_of_card_le hO_sub_Q (by omega)
    have hQ_sub_L : Q ⊆ innerSetL u := by
      intro ℓ hℓ
      have hℓO : ℓ ∈ innerSetO w := hO_eq_Q.symm ▸ hℓ
      have hzw : w ℓ = .z0 := by
        have hmem := (Finset.mem_filter.mp hℓO).2
        cases h : w ℓ with
        | z i j => rw [h] at hmem; exact hmem.elim
        | z0 => rfl
      have hne0 := hγ ℓ
      rw [hzw, coefficient_z0] at hne0
      have hex : ∃ i j, u ℓ = .p i j ∧ rightStrOf Q hQ π c ℓ = .q i j := by
        by_contra hno; exact hne0 (ite_eq_right hno)
      rcases hex with ⟨i, j, hup, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hup]; trivial⟩
    have hL_eq_Q : innerSetL u = Q :=
      (Finset.eq_of_subset_of_card_le hQ_sub_L (by omega)).symm
    set r : OuterStr L m := rowO w hw_card
    have hw_eq : w = outStrOf Q hQ r c := by
      rw [outStrOf, Finset.eq_glue_iff Q hQ]
      constructor
      · intro k
        have hmem : (Q.orderEmbOfFin hQ k) ∈ innerSetO w := by
          rw [hO_eq_Q]; exact Finset.orderEmbOfFin_mem Q hQ k
        have hi := (Finset.mem_filter.mp hmem).2
        cases h : w (Q.orderEmbOfFin hQ k) with
        | z a b => rw [h] at hi; exact hi.elim
        | z0 => rfl
      · intro k
        set ℓ := (Qᶜ.orderEmbOfFin (Finset.card_compl_of_card_eq Q hQ)) k
        have hnotO : ℓ ∉ innerSetO w := by
          rw [hO_eq_Q]
          exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Qᶜ _ k)
        have hnotL : ℓ ∉ innerSetL u := by
          rw [hL_eq_Q]
          exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Qᶜ _ k)
        have hvℓ : rightStrOf Q hQ π c ℓ = .y (c k) := by
          simp [ℓ, rightStrOf, Finset.glue_orderEmbOfFin_compl]
        cases hwℓ : w ℓ with
        | z0 =>
          exact (hnotO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwℓ]; trivial⟩)).elim
        | z a b =>
          cases huℓ : u ℓ with
          | p i j =>
            exact (hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [huℓ]; trivial⟩)).elim
          | x i' =>
            have hne0 := hγ ℓ
            rw [huℓ, hvℓ, hwℓ, coefficient_x_y_z] at hne0
            have hab : i' = a ∧ c k = b := by
              by_contra hno; exact hne0 (ite_eq_right hno)
            have hrk : r k = a := by
              have h1 : w ℓ = .z a b := hwℓ
              have hemb : ((innerSetO w)ᶜ.orderEmbOfFin
                  (Finset.card_compl_of_card_eq (innerSetO w) hw_card)) k = ℓ := by
                have hfun : ∀ (S₁ S₂ : Finset (Fin L)), S₁ = S₂ →
                    ∀ (h₁ : S₁.card = L - m) (h₂ : S₂.card = L - m),
                      S₁.orderEmbOfFin h₁ k = S₂.orderEmbOfFin h₂ k := by
                  rintro _ _ rfl _ _; rfl
                exact hfun _ _ (congrArg (fun S : Finset (Fin L) ↦ Sᶜ) hO_eq_Q) _ _
              have h2 : r k = (w ℓ).rowIndex := by
                simp only [r, rowO, hemb]
              rw [h2, h1]; rfl
            rw [hrk, hab.2]
    have hu_eq : u = leftStrOf Q hQ r π := by
      rw [leftStrOf, Finset.eq_glue_iff Q hQ]
      constructor
      · intro k
        set ℓ := Q.orderEmbOfFin hQ k
        have hmemO : ℓ ∈ innerSetO w := by
          rw [hO_eq_Q]; exact Finset.orderEmbOfFin_mem Q hQ k
        have hwℓ : w ℓ = .z0 := by
          have hi := (Finset.mem_filter.mp hmemO).2
          cases h : w ℓ with
          | z a b => rw [h] at hi; exact hi.elim
          | z0 => rfl
        have hvℓ : rightStrOf Q hQ π c ℓ = .q (π k).1 (π k).2 := by
          simp [ℓ, rightStrOf, Finset.glue_orderEmbOfFin]
        have hne0 := hγ ℓ
        rw [hwℓ, hvℓ, coefficient_z0] at hne0
        have hex : ∃ i j, u ℓ = .p i j ∧ RightVar.q (π k).1 (π k).2 = .q i j := by
          by_contra hno; exact hne0 (ite_eq_right hno)
        rcases hex with ⟨i, j, hup, hqeq⟩
        have hij : (π k).1 = i ∧ (π k).2 = j := by simpa using hqeq
        rw [hup, ← hij.1, ← hij.2]
      · intro k
        set ℓ := (Qᶜ.orderEmbOfFin (Finset.card_compl_of_card_eq Q hQ)) k
        have hnotL : ℓ ∉ innerSetL u := by
          rw [hL_eq_Q]; exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Qᶜ _ k)
        have hwℓ : w ℓ = .z (r k) (c k) := by
          rw [hw_eq]; simp [ℓ, outStrOf, Finset.glue_orderEmbOfFin_compl]
        have hvℓ : rightStrOf Q hQ π c ℓ = .y (c k) := by
          simp [ℓ, rightStrOf, Finset.glue_orderEmbOfFin_compl]
        cases huℓ : u ℓ with
        | p i j =>
          exact (hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [huℓ]; trivial⟩)).elim
        | x i' =>
          have hne0 := hγ ℓ
          rw [huℓ, hvℓ, hwℓ, coefficient_x_y_z] at hne0
          have hab : i' = r k ∧ c k = c k := by
            by_contra hno; exact hne0 (ite_eq_right hno)
          rw [hab.1]
    exact hnot ⟨r, Prod.ext hw_eq.symm hu_eq.symm⟩
  · intro r
    have hprod1 : ∏ ℓ : Fin L,
        (coefficient (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ) (outStrOf Q hQ r c ℓ) : ℝ) =
        1 := by
      refine Finset.prod_eq_one fun ℓ _ ↦ ?_
      have h1 : ∀ ℓ, coefficient (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ)
          (outStrOf Q hQ r c ℓ) = 1 := by
        simp only [Finset.forall_iff_orderEmbOfFin_and_compl Q hQ, leftStrOf, rightStrOf, outStrOf,
          Finset.glue_orderEmbOfFin, Finset.glue_orderEmbOfFin_compl]
        exact ⟨fun _ ↦ (coefficient_z0 _ _).trans (ite_eq_left ⟨_, _, rfl, rfl⟩),
          fun _ ↦ (coefficient_x_y_z _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)⟩
      rw [h1 ℓ, Int.cast_one]
    rw [hprod1, one_mul]
    have hO : arrayOReal m X (outStrOf Q hQ r c) = X Q c r := by
      unfold arrayOReal
      have hc : (innerSetO (outStrOf Q hQ r c)).card = m := by rw [innerSetO_outStrOf]; exact hQ
      rw [dite_eq_left hc, colO_outStrOf, rowO_outStrOf, innerSetO_outStrOf]
    have hL : arrayLReal m Y (leftStrOf Q hQ r π) = Y Q r π := by
      unfold arrayLReal
      have hc : (innerSetL (leftStrOf Q hQ r π)).card = m := by rw [innerSetL_leftStrOf]; exact hQ
      rw [dite_eq_left hc, outerPartL_leftStrOf, innerPartL_leftStrOf, innerSetL_leftStrOf]
    rw [hO, hL]

/-- Equation lemma evaluating `arrayOReal` on a string of inner-set size `m`. -/
theorem arrayOReal_apply_of_card {L m : ℕ}
    (X : Finset (Fin L) → Matrix (OuterStr L m) (OuterStr L m) ℝ)
    (w : OutStr L) (h : (innerSetO w).card = m) :
    arrayOReal m X w = X (innerSetO w) (colO w h) (rowO w h) := by
  unfold arrayOReal; exact dite_eq_left h

/-- Equation lemma evaluating `arrayOReal` on a string of wrong inner-set size. -/
theorem arrayOReal_apply_of_ne {L m : ℕ}
    (X : Finset (Fin L) → Matrix (OuterStr L m) (OuterStr L m) ℝ)
    (w : OutStr L) (h : (innerSetO w).card ≠ m) :
    arrayOReal m X w = 0 := by
  unfold arrayOReal; exact dite_eq_right h

/-- Equation lemma evaluating `arrayLReal` on a string of inner-set size `m`. -/
theorem arrayLReal_apply_of_card {L m : ℕ}
    (Y : Finset (Fin L) → Matrix (OuterStr L m) (InnerStr m) ℝ)
    (u : LeftStr L) (h : (innerSetL u).card = m) :
    arrayLReal m Y u = Y (innerSetL u) (outerPartL u h) (innerPartL u h) := by
  unfold arrayLReal; exact dite_eq_left h

/-- Equation lemma evaluating `arrayLReal` on a string of wrong inner-set size. -/
theorem arrayLReal_apply_of_ne {L m : ℕ}
    (Y : Finset (Fin L) → Matrix (OuterStr L m) (InnerStr m) ℝ)
    (u : LeftStr L) (h : (innerSetL u).card ≠ m) :
    arrayLReal m Y u = 0 := by
  unfold arrayLReal; exact dite_eq_right h

/-! ### Elementary Combinatorial Bounds for `L = 10 k`, `m = k` -/

/-- Maximum-binomial-term inequality: `10^(10k) ≤ (10k + 1) * C(10k, k) * 9^(9k)` for all `k`. -/
theorem ten_pow_le_choose_mul_nine_pow (k : ℕ) :
    10 ^ (10 * k) ≤ (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := by
  have hbinom : 10 ^ (10 * k) = ∑ j ∈ Finset.range (10 * k + 1),
      (10 * k).choose j * 9 ^ (10 * k - j) := by
    have h := add_pow (1 : ℕ) 9 (10 * k)
    simpa [Nat.mul_comm] using h
  rw [hbinom]
  have hmax : ∀ j ∈ Finset.range (10 * k + 1),
      (10 * k).choose j * 9 ^ (10 * k - j) ≤ (10 * k).choose k * 9 ^ (9 * k) := by
    have hinc : ∀ j < k,
        (10 * k).choose j * 9 ^ (10 * k - j) ≤
          (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) := by
      intro j hj
      have hsucc := Nat.choose_succ_right_eq (10 * k) j
      have hsub : 10 * k - j = (10 * k - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      have hmul : (10 * k).choose j * 9 * (j + 1) ≤ (10 * k).choose (j + 1) * (j + 1) := by
        have hstep : (10 * k).choose j * (10 * k - j) = (10 * k).choose (j + 1) * (j + 1) := by
          simpa [Nat.mul_comm] using hsucc.symm
        rw [← hstep]
        have hle : 9 * (j + 1) ≤ 10 * k - j := by omega
        calc (10 * k).choose j * 9 * (j + 1)
            = (10 * k).choose j * (9 * (j + 1)) := by ring
          _ ≤ (10 * k).choose j * (10 * k - j) := Nat.mul_le_mul_left _ hle
      have hle' : (10 * k).choose j * 9 ≤ (10 * k).choose (j + 1) :=
        Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
      calc (10 * k).choose j * (9 ^ (10 * k - (j + 1)) * 9)
          = ((10 * k).choose j * 9) * 9 ^ (10 * k - (j + 1)) := by ring
        _ ≤ (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) := Nat.mul_le_mul_right _ hle'
    have hdec : ∀ j, k ≤ j → j < 10 * k →
        (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)) ≤
          (10 * k).choose j * 9 ^ (10 * k - j) := by
      intro j hkj hjlt
      have hsucc := Nat.choose_succ_right_eq (10 * k) j
      have hsub : 10 * k - j = (10 * k - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      have hmul : (10 * k).choose (j + 1) * (j + 1) ≤ (10 * k).choose j * 9 * (j + 1) := by
        have hstep : (10 * k).choose j * (10 * k - j) = (10 * k).choose (j + 1) * (j + 1) := by
          simpa [Nat.mul_comm] using hsucc.symm
        rw [← hstep]
        have hle : 10 * k - j ≤ 9 * (j + 1) := by omega
        calc (10 * k).choose j * (10 * k - j)
            ≤ (10 * k).choose j * (9 * (j + 1)) := Nat.mul_le_mul_left _ hle
          _ = (10 * k).choose j * 9 * (j + 1) := by ring
      have hle' : (10 * k).choose (j + 1) ≤ (10 * k).choose j * 9 :=
        Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
      calc (10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1))
          ≤ ((10 * k).choose j * 9) * 9 ^ (10 * k - (j + 1)) := Nat.mul_le_mul_right _ hle'
        _ = (10 * k).choose j * (9 ^ (10 * k - (j + 1)) * 9) := by ring
    intro j hj
    have hjle : j ≤ 10 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h9k : 10 * k - k = 9 * k := by omega
    by_cases hjk : j ≤ k
    · suffices ∀ d, j + d ≤ k →
          (10 * k).choose j * 9 ^ (10 * k - j) ≤
            (10 * k).choose (j + d) * 9 ^ (10 * k - (j + d)) by
        have := this (k - j) (by omega)
        simpa [Nat.add_sub_of_le hjk, h9k] using this
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hd
        exact le_trans (ihd (by omega)) (by
          simpa [Nat.add_assoc] using hinc (j + d) (by omega))
    · have hkj : k ≤ j := by omega
      suffices ∀ d, k + d ≤ 10 * k →
          (10 * k).choose (k + d) * 9 ^ (10 * k - (k + d)) ≤
            (10 * k).choose k * 9 ^ (9 * k) by
        have := this (j - k) (by omega)
        simpa [Nat.add_sub_of_le hkj] using this
      intro d
      induction d with
      | zero => intro _; simp [h9k]
      | succ d ihd =>
        intro hd
        exact le_trans (by simpa [Nat.add_assoc] using hdec (k + d) (by omega) (by omega))
          (ihd (by omega))
  calc ∑ j ∈ Finset.range (10 * k + 1), (10 * k).choose j * 9 ^ (10 * k - j)
      ≤ ∑ _j ∈ Finset.range (10 * k + 1), (10 * k).choose k * 9 ^ (9 * k) :=
        Finset.sum_le_sum hmax
    _ = (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := by simp

/-- Block matrix dimension achieved at level `k` by the transposed Schönhage construction:
`schonDim k = ⌊√(C(10k, k))⌋ * 3^(9k)`. -/
def schonDim (k : ℕ) : ℕ :=
  Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k)

/-- Explicit formula for `schonDim k`. -/
theorem schonDim_eq (k : ℕ) : schonDim k = Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k) := by rfl

/-- `schonDim k ≥ 1` for all `k`. -/
theorem schonDim_pos (k : ℕ) : 1 ≤ schonDim k := by
  have h1 : 1 ≤ (10 * k).choose k := Nat.choose_pos (by omega)
  have h2 : 1 ≤ Nat.sqrt ((10 * k).choose k) := by
    rw [Nat.le_sqrt]; omega
  have h3 : 1 ≤ 3 ^ (9 * k) := Nat.one_le_pow _ _ (by norm_num)
  exact Nat.mul_pos h2 h3

/-- Upper bound `schonDim k ≤ 10^(5k)`. -/
theorem schonDim_le_ten_pow (k : ℕ) : schonDim k ≤ 10 ^ (5 * k) := by
  have hsq : schonDim k ^ 2 ≤ (10 ^ (5 * k)) ^ 2 := by
    have hsqrt : Nat.sqrt ((10 * k).choose k) ^ 2 ≤ (10 * k).choose k := by
      simpa [sq] using Nat.sqrt_le ((10 * k).choose k)
    have h3 : (3 ^ (9 * k)) ^ 2 = 9 ^ (9 * k) := by
      rw [← pow_mul, mul_comm (9 * k) 2, pow_mul]
      norm_num
    have hterm : (10 * k).choose k * 9 ^ (9 * k) ≤ 10 ^ (10 * k) := by
      have hbinom : 10 ^ (10 * k) = ∑ j ∈ Finset.range (10 * k + 1),
          (10 * k).choose j * 9 ^ (10 * k - j) := by
        simpa [Nat.mul_comm] using add_pow (1 : ℕ) 9 (10 * k)
      rw [hbinom]
      have hmem : k ∈ Finset.range (10 * k + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun j ↦ (10 * k).choose j * 9 ^ (10 * k - j))
        (fun _ _ ↦ Nat.zero_le _) hmem
      have hsub : 10 * k - k = 9 * k := by omega
      rwa [hsub] at hsingle
    have h10 : (10 ^ (5 * k)) ^ 2 = 10 ^ (10 * k) := by
      rw [← pow_mul]; congr 1; omega
    calc schonDim k ^ 2
        = Nat.sqrt ((10 * k).choose k) ^ 2 * (3 ^ (9 * k)) ^ 2 := by
          simp [schonDim, mul_pow]
      _ ≤ (10 * k).choose k * 9 ^ (9 * k) := by rw [h3]; exact Nat.mul_le_mul_right _ hsqrt
      _ ≤ 10 ^ (10 * k) := hterm
      _ = (10 ^ (5 * k)) ^ 2 := h10.symm
  by_contra h
  push Not at h
  have hmul : 10 ^ (5 * k) * 10 ^ (5 * k) < schonDim k * schonDim k := Nat.mul_lt_mul'' h h
  simp only [sq] at hsq
  omega

/-- Lower bound `10^(10k) ≤ 4 * (10k + 1) * (schonDim k)^2`. -/
theorem ten_pow_le_schonDim_sq (k : ℕ) :
    10 ^ (10 * k) ≤ 4 * (10 * k + 1) * (schonDim k) ^ 2 := by
  have h1 := ten_pow_le_choose_mul_nine_pow k
  have hsqrt : (10 * k).choose k ≤ 4 * Nat.sqrt ((10 * k).choose k) ^ 2 := by
    have hpos : 1 ≤ Nat.sqrt ((10 * k).choose k) := by
      rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
    have hlt := Nat.lt_succ_sqrt ((10 * k).choose k)
    have hle : (Nat.sqrt ((10 * k).choose k) + 1) ^ 2 ≤ 4 * Nat.sqrt ((10 * k).choose k) ^ 2 := by
      nlinarith
    nlinarith [hlt, hle]
  have h3 : (3 ^ (9 * k)) ^ 2 = 9 ^ (9 * k) := by
    rw [← pow_mul, mul_comm (9 * k) 2, pow_mul]; norm_num
  calc 10 ^ (10 * k)
      ≤ (10 * k + 1) * ((10 * k).choose k * 9 ^ (9 * k)) := h1
    _ ≤ (10 * k + 1) * ((4 * Nat.sqrt ((10 * k).choose k) ^ 2) * 9 ^ (9 * k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsqrt)
    _ = 4 * (10 * k + 1) * (schonDim k) ^ 2 := by
        simp only [schonDim, mul_pow, h3]; ring

/-- Constant-factor step bound `schonDim (k + 1) ≤ 5000000 * schonDim k`. -/
theorem schonDim_succ_le (k : ℕ) : schonDim (k + 1) ≤ 5000000 * schonDim k := by
  have hdf : ∀ (n r : ℕ), r ≤ n → n.choose r * r.factorial * (n - r).factorial = n.factorial := by
    intro n r hr
    simpa [Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial hr
  have hch : (10 * (k + 1)).choose (k + 1) ≤ 10240 * (10 * k).choose k := by
    have h1 : ∀ (a b : ℕ), b ≤ a → (a + 1).choose b * (a + 1 - b) = a.choose b * (a + 1) := by
      intro a b hba
      have hA := hdf (a + 1) b (by omega)
      have hB := hdf a b hba
      have hfac1 : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
      have hfac2 : (a + 1 - b).factorial = (a + 1 - b) * (a - b).factorial := by
        have : a + 1 - b = (a - b) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hpos : 0 < b.factorial * (a - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b))
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (a + 1).choose b * (a + 1 - b) * (b.factorial * (a - b).factorial)
          = (a + 1).choose b * b.factorial * ((a + 1 - b) * (a - b).factorial) := by ring
        _ = (a + 1).choose b * b.factorial * (a + 1 - b).factorial := by rw [← hfac2]
        _ = (a + 1).factorial := hA
        _ = (a + 1) * a.factorial := hfac1
        _ = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by rw [← hB]
        _ = a.choose b * (a + 1) * (b.factorial * (a - b).factorial) := by ring
    have hstep_le : ∀ (a b : ℕ), b ≤ a → a + 1 ≤ 2 * (a + 1 - b) →
        (a + 1).choose b ≤ 2 * a.choose b := by
      intro a b hba hle
      have heq := h1 a b hba
      have hpos : 0 < a + 1 - b := by omega
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc (a + 1).choose b * (a + 1 - b) = a.choose b * (a + 1) := heq
        _ ≤ a.choose b * (2 * (a + 1 - b)) := Nat.mul_le_mul_left _ hle
        _ = 2 * a.choose b * (a + 1 - b) := by ring
    have h10 : (10 * k + 1).choose (k + 1) ≤ 10 * (10 * k).choose k := by
      have heq : (10 * k + 1).choose (k + 1) * (k + 1) = (10 * k).choose k * (10 * k + 1) := by
        have hA := hdf (10 * k + 1) (k + 1) (by omega)
        have hB := hdf (10 * k) k (by omega)
        have hsub : 10 * k + 1 - (k + 1) = 10 * k - k := by omega
        rw [hsub, Nat.factorial_succ (10 * k), Nat.factorial_succ k] at hA
        have hpos : 0 < k.factorial * (10 * k - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (10 * k - k))
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc (10 * k + 1).choose (k + 1) * (k + 1) * (k.factorial * (10 * k - k).factorial)
            = (10 * k + 1).choose (k + 1) * ((k + 1) * k.factorial) * (10 * k - k).factorial := by
              ring
          _ = (10 * k + 1) * (10 * k).factorial := hA
          _ = (10 * k + 1) * ((10 * k).choose k * k.factorial * (10 * k - k).factorial) := by
              rw [← hB]
          _ = (10 * k).choose k * (10 * k + 1) * (k.factorial * (10 * k - k).factorial) := by ring
      have hpos : 0 < k + 1 := Nat.succ_pos k
      apply Nat.le_of_mul_le_mul_right _ hpos
      have h10k : 10 * k + 1 ≤ 10 * (k + 1) := by omega
      calc (10 * k + 1).choose (k + 1) * (k + 1)
          = (10 * k).choose k * (10 * k + 1) := heq
        _ ≤ (10 * k).choose k * (10 * (k + 1)) := Nat.mul_le_mul_left _ h10k
        _ = 10 * (10 * k).choose k * (k + 1) := by ring
    have h9 : ∀ j ≤ 9, (10 * k + 1 + j).choose (k + 1) ≤
        2 ^ j * (10 * k + 1).choose (k + 1) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        have hprev := ihj (by omega)
        have hst := hstep_le (10 * k + 1 + j) (k + 1) (by omega) (by omega)
        calc (10 * k + 1 + (j + 1)).choose (k + 1)
            = ((10 * k + 1 + j) + 1).choose (k + 1) := by congr 1
          _ ≤ 2 * (10 * k + 1 + j).choose (k + 1) := hst
          _ ≤ 2 * (2 ^ j * (10 * k + 1).choose (k + 1)) := Nat.mul_le_mul_left 2 hprev
          _ = 2 ^ (j + 1) * (10 * k + 1).choose (k + 1) := by rw [pow_succ]; ring
    have hfin := h9 9 le_rfl
    have heq10 : 10 * (k + 1) = 10 * k + 1 + 9 := by omega
    rw [heq10]
    calc (10 * k + 1 + 9).choose (k + 1)
        ≤ 2 ^ 9 * (10 * k + 1).choose (k + 1) := hfin
      _ ≤ 2 ^ 9 * (10 * (10 * k).choose k) := Nat.mul_le_mul_left _ h10
      _ ≤ 10240 * (10 * k).choose k := by norm_num; omega
  have hsqrt_le : Nat.sqrt ((10 * (k + 1)).choose (k + 1)) ≤
      210 * Nat.sqrt ((10 * k).choose k) := by
    have hpos : 1 ≤ Nat.sqrt ((10 * k).choose k) := by
      rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
    have hlt := Nat.lt_succ_sqrt ((10 * k).choose k)
    have hsq : (10 * (k + 1)).choose (k + 1) < (210 * Nat.sqrt ((10 * k).choose k) + 1) ^ 2 := by
      have : (10 * k).choose k ≤ 4 * Nat.sqrt ((10 * k).choose k) ^ 2 := by nlinarith
      nlinarith
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hsq)
  calc schonDim (k + 1)
      = Nat.sqrt ((10 * (k + 1)).choose (k + 1)) * (3 ^ 9 * 3 ^ (9 * k)) := by
        simp only [schonDim, mul_add, mul_one, pow_add, mul_comm (3 ^ (9 * k))]
    _ ≤ (210 * Nat.sqrt ((10 * k).choose k)) * (3 ^ 9 * 3 ^ (9 * k)) :=
        Nat.mul_le_mul_right _ hsqrt_le
    _ = (210 * 3 ^ 9) * schonDim k := by simp only [schonDim]; ring
    _ ≤ 5000000 * schonDim k := Nat.mul_le_mul_right _ (by norm_num)

/-- `schonDim k` grows at least exponentially, so every `N` is bounded by some `schonDim k` with
`k ≥ 1`. -/
theorem exists_le_schonDim (N : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ N ≤ schonDim k := by
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), ?_⟩
  have h1 : 1 ≤ Nat.sqrt ((10 * (N + 1)).choose (N + 1)) := by
    rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
  have h2 : N ≤ 3 ^ (9 * (N + 1)) := by
    have : N ≤ 2 ^ N := le_of_lt Nat.lt_two_pow_self
    have hpow : 2 ^ N ≤ 3 ^ (9 * (N + 1)) :=
      le_trans (Nat.pow_le_pow_left (by norm_num) N)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact le_trans this hpow
  calc N ≤ 1 * 3 ^ (9 * (N + 1)) := by simpa using h2
    _ ≤ Nat.sqrt ((10 * (N + 1)).choose (N + 1)) * 3 ^ (9 * (N + 1)) :=
        Nat.mul_le_mul_right _ h1

end Papers.arxiv_2501_01801
