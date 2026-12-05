module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.IntervalProg
public import Papers.toc_v021a009.LongRange
public import Papers.toc_v021a009.SmallZeros
public import Papers.toc_v021a009.TwoZeros
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Randomized Column Shuffling and `RegularDAGOpt` Combinators (Lemma 3.6, Part A)

This module supplies the `RegularDAGOpt` circuit combinators (`emptyCols`, `allZero`,
`permuteInputs`, `restrictCols`, `ofIntervalProg`, and `alonSchieberMatrixOpt`) and proves Part A
(the randomized column-shuffling expectation and Markov failure bound) of Lemma 3.6 of
Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing, Vol. 21,
Article 9, 2025, `doi:10.4086/toc.2025.v021a009`).
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## Additional `RegularDAGOpt` Combinators -/

namespace RegularDAGOpt

/-- Zero-wire regular circuit for any `m × 0` matrix. -/
def emptyCols (m : ℕ) : RegularDAGOpt 0 m where
  numInternal := 0
  gateInputs := fun g ↦ g.elim0
  gateInputs_ne_nil := fun g ↦ g.elim0
  outInputs := fun _ ↦ []

theorem wireSize_emptyCols (m : ℕ) : (emptyCols m).wireSize = 0 := by
  rw [wireSize_eq]
  simp [emptyCols]

theorem isRegularFor_emptyCols {m : ℕ} (A : Matrix (Fin m) (Fin 0) Bool) :
    (emptyCols m).IsRegularFor A := fun _ j ↦ j.elim0

/-- Zero-wire regular circuit for an all-zero `m × n` matrix. -/
def allZero (n m : ℕ) : RegularDAGOpt n m where
  numInternal := 0
  gateInputs := fun g ↦ g.elim0
  gateInputs_ne_nil := fun g ↦ g.elim0
  outInputs := fun _ ↦ []

theorem wireSize_allZero (n m : ℕ) : (allZero n m).wireSize = 0 := by
  rw [wireSize_eq]
  simp [allZero]

theorem isRegularFor_allZero {n m : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : ∀ i j, A i j = false) : (allZero n m).IsRegularFor A := by
  intro i j
  rw [outPathCount_eq]
  simp [allZero, hA i j]

/-- Relabel the input wires of a `RegularDAGOpt` by a column permutation `σ`. -/
def permuteInputs {n m : ℕ} (σ : Equiv.Perm (Fin n)) (C : RegularDAGOpt n m) :
    RegularDAGOpt n m where
  numInternal := C.numInternal
  gateInputs := fun g ↦
    (C.gateInputs g).map fun w ↦
      match w with
      | .inl j => .inl (σ j)
      | .inr p => .inr p
  gateInputs_ne_nil := fun g ↦ by simpa using C.gateInputs_ne_nil g
  outInputs := fun i ↦
    (C.outInputs i).map fun w ↦
      match w with
      | .inl j => .inl (σ j)
      | .inr g => .inr g

theorem wireSize_permuteInputs {n m : ℕ} (σ : Equiv.Perm (Fin n)) (C : RegularDAGOpt n m) :
    (C.permuteInputs σ).wireSize = C.wireSize := by
  rw [wireSize_eq, wireSize_eq]
  simp only [permuteInputs, List.length_map]
  rfl

theorem isRegularFor_permuteInputs {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) Bool) (C : RegularDAGOpt n m)
    (hreg : C.IsRegularFor (A.submatrix id σ)) :
    (C.permuteInputs σ).IsRegularFor A := by
  let D := C.permuteInputs σ
  have hint : ∀ (j : Fin n) (k : ℕ) (hk₁ : k < D.numInternal) (hk₂ : k < C.numInternal),
      D.internalPathCount j k hk₁ = C.internalPathCount (σ.symm j) k hk₂ := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk₁ hk₂
      rw [internalPathCount_eq D j k hk₁, internalPathCount_eq C (σ.symm j) k hk₂]
      change (((C.gateInputs ⟨k, hk₂⟩).map _).map _).sum = _
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl j' =>
        have hiff : σ j' = j ↔ j' = σ.symm j := (Equiv.eq_symm_apply σ).symm
        simp [hiff]
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk₁) (lt_trans p.isLt hk₂)
  intro i j
  rw [outPathCount_eq]
  let f : Fin n ⊕ Fin C.numInternal → ℕ := D.wirePathCount j
  change (((C.outInputs i).map fun w ↦
    match w with | .inl j' => .inl (σ j') | .inr g => .inr g).map f).sum = _
  rw [List.map_map]
  have h1 := hreg i (σ.symm j)
  simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] at h1
  rw [← h1, outPathCount_eq]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w with
  | inl j' =>
    have hiff : σ j' = j ↔ j' = σ.symm j := (Equiv.eq_symm_apply σ).symm
    change (if σ j' = j then 1 else 0) = if j' = σ.symm j then 1 else 0
    simp only [hiff]
  | inr g => exact hint j g.val g.isLt g.isLt

/-- Liveness of internal gate `k` of `C` with respect to the first `n` inputs (`j < n`). -/
def isLiveGate {t m : ℕ} (n : ℕ) (C : RegularDAGOpt t m) :
    (k : ℕ) → k < C.numInternal → Bool
  | k, hk =>
    (C.gateInputs ⟨k, hk⟩).any fun w ↦
      match w with
      | .inl j => decide (j.val < n)
      | .inr p => C.isLiveGate n p.val (lt_trans p.isLt hk)
termination_by k _ => k

theorem isLiveGate_eq {t m : ℕ} (n : ℕ) (C : RegularDAGOpt t m)
    (k : ℕ) (hk : k < C.numInternal) :
    C.isLiveGate n k hk =
      (C.gateInputs ⟨k, hk⟩).any fun w ↦
        match w with
        | .inl j => decide (j.val < n)
        | .inr p => C.isLiveGate n p.val (lt_trans p.isLt hk) := by
  conv_lhs => rw [isLiveGate]
  rfl

/-- Filter wires of internal gate `k` to those depending on inputs `< n`. -/
def filterGateWires {t n m : ℕ} (C : RegularDAGOpt t m) (k : ℕ) (hk : k < C.numInternal) :
    List (Fin n ⊕ Fin k) :=
  (C.gateInputs ⟨k, hk⟩).filterMap fun w ↦
    match w with
    | .inl j => if h : j.val < n then some (.inl ⟨j.val, h⟩) else none
    | .inr p => if C.isLiveGate n p.val (lt_trans p.isLt hk) then some (.inr p) else none

/-- Filter output wires of `C` to those depending on inputs `< n`. -/
def filterOutWires {t n m : ℕ} (C : RegularDAGOpt t m) (ws : List (Fin t ⊕ Fin C.numInternal)) :
    List (Fin n ⊕ Fin C.numInternal) :=
  ws.filterMap fun w ↦
    match w with
    | .inl j => if h : j.val < n then some (.inl ⟨j.val, h⟩) else none
    | .inr g => if C.isLiveGate n g.val g.isLt then some (.inr g) else none

private theorem filterGateWires_ne_nil_of_live {t n m : ℕ} (C : RegularDAGOpt t m)
    (k : ℕ) (hk : k < C.numInternal) (hlive : C.isLiveGate n k hk = true) :
    C.filterGateWires (n := n) k hk ≠ [] := by
  rw [isLiveGate_eq, List.any_eq_true] at hlive
  obtain ⟨w, hw, hpred⟩ := hlive
  intro hnil
  cases w with
  | inl j =>
    have hj : j.val < n := of_decide_eq_true hpred
    have hmem : (.inl ⟨j.val, hj⟩ : Fin n ⊕ Fin k) ∈ C.filterGateWires (n := n) k hk := by
      rw [filterGateWires, List.mem_filterMap]
      exact ⟨.inl j, hw, by simp [hj]⟩
    rw [hnil] at hmem; cases hmem
  | inr p =>
    have hmem : (.inr p : Fin n ⊕ Fin k) ∈ C.filterGateWires (n := n) k hk := by
      rw [filterGateWires, List.mem_filterMap]
      exact ⟨.inr p, hw, by simp [hpred]⟩
    rw [hnil] at hmem; cases hmem

/-- Restrict a `RegularDAGOpt t m` to its first `n` inputs (`0 < n ≤ t`), dropping all virtual
columns `≥ n` without increasing wire size. -/
def restrictCols {t n m : ℕ} (hn : 0 < n) (C : RegularDAGOpt t m) : RegularDAGOpt n m where
  numInternal := C.numInternal
  gateInputs := fun g ↦
    if C.isLiveGate n g.val g.isLt then
      C.filterGateWires (n := n) g.val g.isLt
    else
      [.inl ⟨0, hn⟩]
  gateInputs_ne_nil := fun g ↦ by
    split_ifs with h
    · exact filterGateWires_ne_nil_of_live C g.val g.isLt h
    · exact List.cons_ne_nil _ _
  outInputs := fun i ↦ C.filterOutWires (C.outInputs i)

theorem wireSize_restrictCols {t n m : ℕ} (hn : 0 < n) (C : RegularDAGOpt t m) :
    (C.restrictCols hn).wireSize ≤ C.wireSize := by
  rw [wireSize_eq, wireSize_eq]
  dsimp only [restrictCols]
  have h1 : (∑ g : Fin C.numInternal,
      (if C.isLiveGate n g.val g.isLt then C.filterGateWires (n := n) g.val g.isLt
        else [.inl ⟨0, hn⟩]).length) ≤
      ∑ g : Fin C.numInternal, (C.gateInputs g).length := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    split_ifs
    · exact List.length_filterMap_le _ _
    · have hne := C.gateInputs_ne_nil g
      have hpos : 0 < (C.gateInputs g).length := List.length_pos_of_ne_nil hne
      simp only [List.length_singleton]
      omega
  have h2 : (∑ i : Fin m, (C.filterOutWires (n := n) (C.outInputs i)).length) ≤
      ∑ i : Fin m, (C.outInputs i).length :=
    Finset.sum_le_sum fun i _ ↦ List.length_filterMap_le _ _
  exact Nat.add_le_add h1 h2

private theorem internalPathCount_eq_zero_of_not_live {t n m : ℕ} (hle : n ≤ t)
    (C : RegularDAGOpt t m) (j : Fin n) :
    ∀ (k : ℕ) (hk : k < C.numInternal),
      C.isLiveGate n k hk = false → C.internalPathCount ⟨j.val, by omega⟩ k hk = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hdead
    rw [isLiveGate_eq, List.any_eq_false] at hdead
    rw [internalPathCount_eq]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    have hnot := hdead w hw
    cases w with
    | inl j' =>
      have hge : ¬ (j'.val < n) := fun h ↦ hnot (decide_eq_true h)
      have hne : j' ≠ ⟨j.val, by omega⟩ := fun h ↦ hge (by rw [h]; exact j.isLt)
      simp [hne]
    | inr p =>
      exact ih p.val p.isLt (lt_trans p.isLt hk) (Bool.eq_false_iff.mpr hnot)

private theorem sum_map_filterMap_eq {α β : Type} (l : List α) (f : α → Option β)
    (g : β → ℕ) (h : α → ℕ)
    (hmatch : ∀ a ∈ l, (match f a with | none => 0 | some b => g b) = h a) :
    ((l.filterMap f).map g).sum = (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    have ha := hmatch a List.mem_cons_self
    have iht := ih fun x hx ↦ hmatch x (List.mem_cons_of_mem a hx)
    cases hfa : f a with
    | none =>
      rw [hfa] at ha
      simp only [← ha, zero_add]
      exact iht
    | some b =>
      rw [hfa] at ha
      simp only [List.map_cons, List.sum_cons, ha, iht]

theorem isRegularFor_restrictCols {t n m : ℕ} (hn : 0 < n) (hle : n ≤ t)
    (B : Matrix (Fin m) (Fin t) Bool) (C : RegularDAGOpt t m) (hreg : C.IsRegularFor B) :
    (C.restrictCols hn).IsRegularFor (fun i j ↦ B i ⟨j.val, by omega⟩) := by
  let D := C.restrictCols hn
  have hint : ∀ (j : Fin n) (k : ℕ) (hk₁ : k < D.numInternal) (hk₂ : k < C.numInternal),
      C.isLiveGate n k hk₂ = true →
      D.internalPathCount j k hk₁ = C.internalPathCount ⟨j.val, by omega⟩ k hk₂ := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk₁ hk₂ hlive
      rw [internalPathCount_eq D j k hk₁, internalPathCount_eq C ⟨j.val, by omega⟩ k hk₂]
      have hgi : D.gateInputs ⟨k, hk₁⟩ = C.filterGateWires (n := n) k hk₂ := by
        dsimp only [D, restrictCols]
        simp only [hlive, ↓reduceIte]
      rw [hgi, filterGateWires]
      refine sum_map_filterMap_eq (C.gateInputs ⟨k, hk₂⟩) _ _ _ fun w _ ↦ ?_
      cases w with
      | inl j' =>
        by_cases hj' : j'.val < n
        · simp only [hj', ↓reduceDIte]
          have hiff : (⟨j'.val, hj'⟩ : Fin n) = j ↔ j' = ⟨j.val, by omega⟩ := by
            constructor
            · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          simp [hiff]
        · simp only [hj', ↓reduceDIte]
          have hne : j' ≠ ⟨j.val, by omega⟩ := fun h ↦ hj' (by rw [h]; exact j.isLt)
          simp [hne]
      | inr p =>
        by_cases hp : C.isLiveGate n p.val (lt_trans p.isLt hk₂) = true
        · simp only [hp, ↓reduceIte]
          exact ih p.val p.isLt (lt_trans p.isLt hk₁) (lt_trans p.isLt hk₂) hp
        · have hp' : C.isLiveGate n p.val (lt_trans p.isLt hk₂) = false :=
            Bool.eq_false_iff.mpr hp
          simp only [hp', Bool.false_eq_true, ↓reduceIte]
          exact (internalPathCount_eq_zero_of_not_live hle C j p.val (lt_trans p.isLt hk₂) hp').symm
  intro i j
  rw [outPathCount_eq, ← hreg i ⟨j.val, by omega⟩, outPathCount_eq]
  change ((C.filterOutWires (C.outInputs i)).map (D.wirePathCount j)).sum = _
  rw [filterOutWires]
  refine sum_map_filterMap_eq (C.outInputs i) _ _ _ fun w _ ↦ ?_
  cases w with
  | inl j' =>
    by_cases hj' : j'.val < n
    · simp only [hj', ↓reduceDIte]
      change D.wirePathCount j (.inl ⟨j'.val, hj'⟩) = C.wirePathCount ⟨j.val, by omega⟩ (.inl j')
      rw [wirePathCount_inl, wirePathCount_inl]
      have hiff : (⟨j'.val, hj'⟩ : Fin n) = j ↔ j' = ⟨j.val, by omega⟩ := by
        constructor
        · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
      simp [hiff]
    · simp only [hj', ↓reduceDIte, wirePathCount_inl]
      have hne : j' ≠ ⟨j.val, by omega⟩ := fun h ↦ hj' (by rw [h]; exact j.isLt)
      simp [hne]
  | inr g =>
    by_cases hg : C.isLiveGate n g.val g.isLt = true
    · simp only [hg, ↓reduceIte]
      change D.wirePathCount j (.inr (⟨g.val, g.isLt⟩ : Fin D.numInternal)) =
        C.wirePathCount ⟨j.val, by omega⟩ (.inr g)
      rw [wirePathCount_inr, wirePathCount_inr]
      exact hint j g.val g.isLt g.isLt hg
    · have hg' : C.isLiveGate n g.val g.isLt = false := Bool.eq_false_iff.mpr hg
      simp only [hg', Bool.false_eq_true, ↓reduceIte, wirePathCount_inr]
      exact (internalPathCount_eq_zero_of_not_live hle C j g.val g.isLt hg').symm

/-- Build a `RegularDAGOpt n m` from an `IntervalProg n` and (possibly empty) output wire lists. -/
def ofIntervalProg {n m : ℕ} (ip : IntervalProg n)
    (outWires : Fin m → List (Wire n ip.size)) : RegularDAGOpt n m where
  numInternal := ip.size
  gateInputs := SemigroupDAGCircuit.progGateInputs ip.program
  gateInputs_ne_nil := fun g h ↦ by
    have hl := SemigroupDAGCircuit.progGateInputs_length ip.program g
    rw [h] at hl
    cases hl
  outInputs := fun i ↦ (outWires i).map SemigroupDAGCircuit.progWireToSum

theorem wireSize_ofIntervalProg {n m : ℕ} (ip : IntervalProg n)
    (outWires : Fin m → List (Wire n ip.size)) :
    (ofIntervalProg ip outWires).wireSize =
      2 * ip.size + ∑ i : Fin m, (outWires i).length := by
  rw [wireSize_eq]
  dsimp only [ofIntervalProg]
  have hg : (∑ g : Fin ip.size, (SemigroupDAGCircuit.progGateInputs ip.program g).length) =
      2 * ip.size := by
    have : ∀ g : Fin ip.size, (SemigroupDAGCircuit.progGateInputs ip.program g).length = 2 :=
      SemigroupDAGCircuit.progGateInputs_length ip.program
    simp [this, Nat.mul_comm]
  simp only [List.length_map]
  exact congrArg (· + ∑ i : Fin m, (outWires i).length) hg

theorem outPathCount_ofIntervalProg {n m : ℕ} (ip : IntervalProg n)
    (outWires : Fin m → List (Wire n ip.size)) (i : Fin m) (j : Fin n) :
    (ofIntervalProg ip outWires).outPathCount i j =
      ((outWires i).map fun w ↦
        if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum := by
  let D := ofIntervalProg ip outWires
  let C0 : SemigroupDAGCircuit n 0 := ip.toDAG Fin.elim0 (fun k ↦ k.elim0)
  have hint : ∀ (k : ℕ) (hk₁ : k < D.numInternal) (hk₂ : k < C0.numInternal),
      D.internalPathCount j k hk₁ = C0.internalPathCount j k hk₂ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk₁ hk₂
      rw [internalPathCount_eq D j k hk₁, SemigroupDAGCircuit.internalPathCount_eq C0 j k hk₂]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk₁) (lt_trans p.isLt hk₂)
  rw [outPathCount_eq]
  let f : Fin n ⊕ Fin ip.size → ℕ := D.wirePathCount j
  change (((outWires i).map SemigroupDAGCircuit.progWireToSum).map f).sum = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w with
  | input k =>
    change D.wirePathCount j (.inl k) = _
    rw [wirePathCount_inl, IntervalProg.wireRange_input]
    change (if k = j then 1 else 0) = if k ≤ j ∧ j ≤ k then 1 else 0
    by_cases h : k = j
    · subst h; simp
    · have hnot : ¬ (k ≤ j ∧ j ≤ k) := fun ⟨h1, h2⟩ ↦ h (le_antisymm h1 h2)
      simp [h, hnot]
  | gate g =>
    change D.internalPathCount j g.val g.isLt = _
    rw [hint g.val g.isLt g.isLt, IntervalProg.wireRange_gate]
    exact IntervalProg.internalPathCount_toDAG ip Fin.elim0 (fun k ↦ k.elim0) ⟨g.val, g.isLt⟩ j

end RegularDAGOpt

/-! ## Helper Lemmas on `rowRanges` and Alon–Schieber `RegularDAGOpt` -/

theorem sum_rowRanges_indicator {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum =
      if A i j then 1 else 0 := by
  have hcnt : ∀ q : Range n,
      (if q.left ≤ j ∧ j ≤ q.right then 1 else 0) = q.toList.count j := by
    intro q
    have hnd : q.toList.Nodup := by
      rw [Range.toList_eq]
      exact (List.nodup_finRange n).filter _
    rw [List.Nodup.count hnd]
    by_cases h : q.left ≤ j ∧ j ≤ q.right <;> simp [h, Range.mem_toList]
  have hcf : ∀ qs : List (Range n),
      (qs.flatMap Range.toList).count j = (qs.map fun q ↦ q.toList.count j).sum := by
    intro qs
    induction qs with
    | nil => simp
    | cons q t ih => simp [List.flatMap_cons, List.count_append, ih]
  have h2 : ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum =
      ((rowRanges A i).flatMap Range.toList).count j := by
    rw [hcf]
    congr 1
    exact List.map_congr_left fun q _ ↦ hcnt q
  rw [h2, rowRanges_flatMap_toList A i, List.Nodup.count (rowTrueList_nodup A i)]
  by_cases hij : A i j = true
  · simp [hij, mem_rowTrueList]
  · have hij' : A i j = false := Bool.eq_false_iff.mpr hij
    simp [hij', mem_rowTrueList]

theorem sum_flatMap_nat {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Alon–Schieber `RegularDAGOpt` construction allowing empty rows, of wire size
`≤ 2 * n * Nat.clog 2 n + 2 * (zeroCount A + m)`. -/
theorem alonSchieberMatrixOpt {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ C : RegularDAGOpt n m,
      C.IsRegularFor A ∧
      C.wireSize ≤ 2 * n * Nat.clog 2 n + 2 * (zeroCount A + m) := by
  classical
  let ip := (alonSchieberBuild n).ret
  have hrange : ∀ q : Range n,
      ∃ ws : List (Wire n ip.size),
        ws.length ≤ 2 ∧
        ∀ j : Fin n,
          (ws.map fun w ↦
            if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
          if q.left ≤ j ∧ j ≤ q.right then 1 else 0 := by
    intro q
    rcases alonSchieberBuild_answerable n q with ⟨w, hw⟩ | ⟨w₁, w₂, hl, hr, hadj⟩
    · have hw' : ip.wireRange w = q := hw
      exact ⟨[w], by simp, fun j ↦ by simp [hw']⟩
    · refine ⟨[w₁, w₂], by simp, fun j ↦ ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hl' : (ip.wireRange w₁).left = q.left := hl
      have hr' : (ip.wireRange w₂).right = q.right := hr
      have hadj' : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val := hadj
      have h1 : (ip.wireRange w₁).left.val ≤ (ip.wireRange w₁).right.val := (ip.wireRange w₁).le
      have h2 : (ip.wireRange w₂).left.val ≤ (ip.wireRange w₂).right.val := (ip.wireRange w₂).le
      change (if (ip.wireRange w₁).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₁).right.val
          then 1 else 0) +
        (if (ip.wireRange w₂).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₂).right.val
          then 1 else 0) =
        if q.left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0
      rw [← hl', ← hr']
      split_ifs <;> omega
  choose wOf hw_len hw_path using hrange
  let outWires : Fin m → List (Wire n ip.size) := fun i ↦ (rowRanges A i).flatMap wOf
  refine ⟨RegularDAGOpt.ofIntervalProg ip outWires, ?_, ?_⟩
  · intro i j
    rw [RegularDAGOpt.outPathCount_ofIntervalProg]
    dsimp only [outWires]
    rw [List.map_flatMap, sum_flatMap_nat]
    have h1 : ((rowRanges A i).map fun q ↦
        ((wOf q).map fun w ↦
          if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum).sum =
        ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      congr 1
      exact List.map_congr_left fun q _ ↦ hw_path q j
    rw [h1, sum_rowRanges_indicator]
  · rw [RegularDAGOpt.wireSize_ofIntervalProg]
    have hs : ip.size ≤ n * Nat.clog 2 n := alonSchieberBuild_size n
    have hmul : 2 * (n * Nat.clog 2 n) = 2 * n * Nat.clog 2 n := (Nat.mul_assoc 2 n _).symm
    have hrow : ∀ i : Fin m, (outWires i).length ≤ 2 * (rowZeroCount A i + 1) := by
      intro i
      have hf : ∀ qs : List (Range n), (qs.flatMap wOf).length ≤ 2 * qs.length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hw_len q
          omega
      have hle := hf (rowRanges A i)
      have hrr := length_rowRanges_le A i
      change ((rowRanges A i).flatMap wOf).length ≤ 2 * (rowZeroCount A i + 1)
      omega
    have hsum : ∑ i : Fin m, (outWires i).length ≤ 2 * (zeroCount A + m) := by
      calc
        ∑ i : Fin m, (outWires i).length
            ≤ ∑ i : Fin m, 2 * (rowZeroCount A i + 1) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = 2 * ∑ i : Fin m, (rowZeroCount A i + 1) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ((∑ i : Fin m, rowZeroCount A i) + m) := by
              rw [Finset.sum_add_distrib]; simp
        _ = 2 * (zeroCount A + m) := by rw [zeroCount_eq_sum_rowZeroCount]
    omega

/-! ## Part A of Lemma 3.6: Randomized Column Shuffling -/

/-- Total length of all short maximal ranges (`q.length < L`) across all rows of `A`. -/
def shortRangeTotalLen {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (L : ℕ) : ℕ :=
  ∑ i : Fin m, (((rowRanges A i).filter fun q ↦ decide (q.length < L)).map Range.length).sum

private theorem shortRangeTotalLen_eq_sum_indicator {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bool) (L : ℕ) :
    shortRangeTotalLen A L =
      ∑ i : Fin m, ∑ j : Fin n,
        if ∃ q ∈ rowRanges A i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right then 1 else 0 := by
  classical
  dsimp only [shortRangeTotalLen]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let qs := (rowRanges A i).filter fun q ↦ decide (q.length < L)
  have h1 : (qs.map Range.length).sum =
      ∑ j : Fin n, (qs.map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
    have hq_len : ∀ q : Range n,
        q.length = ∑ j : Fin n, if q.left ≤ j ∧ j ≤ q.right then 1 else 0 := by
      intro q
      rw [← Range.length_toList]
      have hnd : q.toList.Nodup := by
        rw [Range.toList_eq]; exact (List.nodup_finRange n).filter _
      calc
        q.toList.length = q.toList.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ = (Finset.univ.filter fun j : Fin n ↦ q.left ≤ j ∧ j ≤ q.right).card := by
              congr 1; ext j; simp [Range.mem_toList]
        _ = ∑ j : Fin n, if q.left ≤ j ∧ j ≤ q.right then 1 else 0 := by
              simp [Finset.sum_boole]
    have hswap : ∀ l : List (Range n),
        (l.map Range.length).sum =
          ∑ j : Fin n, (l.map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q t ih =>
        simp only [List.map_cons, List.sum_cons, ih, hq_len q, ← Finset.sum_add_distrib]
    exact hswap qs
  rw [h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle_all : (qs.map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum ≤
      ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
    have hsub : ∀ (l : List (Range n)) (p : Range n → Bool) (g : Range n → ℕ),
        ((l.filter p).map g).sum ≤ (l.map g).sum := by
      intro l p g
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · omega
    exact hsub (rowRanges A i) _ _
  have hle1 : (qs.map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum ≤ 1 := by
    have htot := sum_rowRanges_indicator A i j
    rw [htot] at hle_all
    split_ifs at hle_all <;> omega
  by_cases hex : ∃ q ∈ rowRanges A i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right
  · simp only [hex, ↓reduceIte]
    obtain ⟨q, hq, hlen, hl, hr⟩ := hex
    have hq' : q ∈ qs := List.mem_filter.mpr ⟨hq, decide_eq_true hlen⟩
    have hge1 : 1 ≤ (qs.map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      have hmem : 1 ∈ qs.map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0 := by
        refine List.mem_map.mpr ⟨q, hq', ?_⟩
        simp [hl, hr]
      exact List.le_sum_of_mem hmem
    omega
  · simp only [hex, ↓reduceIte]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq] at hq
    have hnot : ¬ (q.left ≤ j ∧ j ≤ q.right) := fun h ↦ hex ⟨q, hq.1, hq.2, h.1, h.2⟩
    simp only [hnot, ↓reduceIte]

private theorem card_perm_apply_eq {n : ℕ} (r z₀ : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ r = z₀).card = Nat.factorial (n - 1) := by
  classical
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact r.elim0)
  have heq_card : ∀ z₁ : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ r = z₁).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ r = z₀).card := by
    intro z₁
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap z₁ z₀ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨Equiv.swap z₁ z₀ * τ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hτ,
        Equiv.swap_apply_right]
  have hsum :
      ∑ z₁ : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ r = z₁).card =
        Nat.factorial n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) ↦ σ r)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    exact h.symm
  have hsum2 :
      ∑ z₁ : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ r = z₁).card =
        n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ r = z₀).card := by
    rw [Finset.sum_congr rfl fun z₁ _ ↦ heq_card z₁]
    simp
  have hfac : Nat.factorial n = n * Nat.factorial (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hsum2, hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left hpos hsum

private theorem card_perm_apply_pair_eq {n : ℕ} (l r z₁ z₂ : Fin n)
    (hlr : l ≠ r) (hz : z₁ ≠ z₂) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ l = z₁ ∧ σ r = z₂).card =
      Nat.factorial (n - 2) := by
  classical
  have hge2 : 2 ≤ n := by
    by_contra hlt
    have h1 : n ≤ 1 := by omega
    have : l = r := Fin.ext (by have := l.isLt; have := r.isLt; omega)
    exact hlr this
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hex_perm : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
      ∃ τ : Equiv.Perm (Fin n), τ p.1 = z₁ ∧ τ p.2 = z₂ := by
    rintro ⟨a, b⟩ hab
    let τ₁ := Equiv.swap a z₁
    have hne : τ₁ b ≠ z₁ := by
      intro h
      have : b = a := τ₁.injective (h.trans (Equiv.swap_apply_left a z₁).symm)
      exact hab this.symm
    let τ₂ := Equiv.swap (τ₁ b) z₂
    refine ⟨τ₂ * τ₁, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hz
    · simp [Equiv.Perm.mul_apply, τ₂]
  have heq_card : ∀ p ∈ pairs,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ l = p.1 ∧ σ r = p.2).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ l = z₁ ∧ σ r = z₂).card := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨τ, hτ1, hτ2⟩ := hex_perm p hp
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [Equiv.Perm.mul_apply, hσ.1, hτ1], by simp [Equiv.Perm.mul_apply, hσ.2, hτ2]⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      constructor
      · rw [hσ.1]; exact (Equiv.symm_apply_eq τ).mpr hτ1.symm
      · rw [hσ.2]; exact (Equiv.symm_apply_eq τ).mpr hτ2.symm
  have hsum :
      ∑ p ∈ pairs,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ l = p.1 ∧ σ r = p.2).card =
      Nat.factorial n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) ↦ (σ l, σ r))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := pairs) (fun σ _ ↦ by
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ hlr (σ.injective h))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    rw [h]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card (Finset.ext fun σ ↦ ?_)
    simp [Prod.ext_iff]
  have hpairs_card : pairs.card = n * (n - 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
      have : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
          Finset.univ.image fun x : Fin n ↦ (x, x) := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p : Fin n × Fin n ↦ p.1 = p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
    have hpc : pairs.card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 = p.2).card := rfl
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  have hsum2 :
      ∑ p ∈ pairs,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ l = p.1 ∧ σ r = p.2).card =
      n * (n - 1) *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ l = z₁ ∧ σ r = z₂).card := by
    rw [Finset.sum_congr rfl heq_card, Finset.sum_const, hpairs_card, smul_eq_mul]
  have hfac : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    rcases n with _ | _ | k
    · omega
    · omega
    · have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 + 1 - 2 = k := by omega
      rw [h1, h2, Nat.factorial_succ, Nat.factorial_succ]
      ring
  rw [hsum2, hfac] at hsum
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  exact Nat.eq_of_mul_eq_mul_left hpos hsum

/-- **Lemma 3.6 (Part A — permutation expectation bound)**: for `m ≤ n` and
`L = max 1 (Nat.log 2 n)` with `2 * L < n` and every row having at most `L` zeroes, the sum of
`shortRangeTotalLen` over all column permutations `σ : Equiv.Perm (Fin n)` is at most
`4 * L^4 * n!`. -/
theorem sum_shortRangeTotalLen_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hm : m ≤ n) (hrow : ∀ i, rowZeroCount A i ≤ max 1 (Nat.log 2 n))
    (hn : 2 * max 1 (Nat.log 2 n) < n) :
    ∑ σ : Equiv.Perm (Fin n), shortRangeTotalLen (A.submatrix id σ) (max 1 (Nat.log 2 n)) ≤
      4 * (max 1 (Nat.log 2 n)) ^ 4 * Nat.factorial n := by
  classical
  set L := max 1 (Nat.log 2 n)
  have hLpos : 1 ≤ L := le_max_left 1 _
  have hn3 : 3 ≤ n := by omega
  have hswap1 :
      ∑ σ : Equiv.Perm (Fin n), shortRangeTotalLen (A.submatrix id σ) L =
        ∑ i : Fin m, ∑ j : Fin n,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            ∃ q ∈ rowRanges (A.submatrix id σ) i,
              q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card := by
    simp_rw [shortRangeTotalLen_eq_sum_indicator]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hswap1]
  have hrow_bound : ∀ i : Fin m,
      ∑ j : Fin n,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card ≤
        4 * L ^ 4 * Nat.factorial (n - 1) := by
    intro i
    let Z : Finset (Fin n) := Finset.univ.filter fun c ↦ A i c = false
    have hZcard : Z.card ≤ L := by
      have hz := rowZeroCount_eq A i
      have hcz : Z.card = rowZeroCount A i := by rw [hz]
      rw [hcz]; exact hrow i
    have hcell_left : ∀ j : Fin n, j.val < L →
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card ≤
          L ^ 2 * Nat.factorial (n - 1) := by
      intro j hj
      let Rset : Finset (Fin n) := Finset.univ.filter fun r ↦ j.val < r.val ∧ r.val < j.val + L
      have hRcard : Rset.card ≤ L := by
        have hsub : Rset.card ≤ (Finset.Ico (j.val + 1) (j.val + L)).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro r hr
            simp only [Rset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_coe, Finset.mem_Ico]; omega
          · intro r₁ _ r₂ _ h; exact Fin.ext h
        rw [Nat.card_Ico] at hsub; omega
      have hsub :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right) ⊆
          (Rset ×ˢ Z).biUnion fun p ↦
            Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ p.1 = p.2 := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨q, hq, hlen, hql, hqr⟩ := hσ
        have hqlen : q.right.val - q.left.val + 1 < L := by rw [← Range.length_eq]; exact hlen
        have hql' : q.left.val ≤ j.val := hql
        have hqr' : j.val ≤ q.right.val := hqr
        have hrlt : q.right.val + 1 < n := by omega
        let r : Fin n := ⟨q.right.val + 1, hrlt⟩
        have hzero := (mem_rowRanges_spec (A.submatrix id σ) i hq).2.2 hrlt
        simp only [Matrix.submatrix_apply, id_eq] at hzero
        rw [Finset.mem_biUnion]
        refine ⟨(r, σ r), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, r]; omega
        · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzero
        · simp
      calc
        _ ≤ ((Rset ×ˢ Z).biUnion fun p ↦
              Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ p.1 = p.2).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ Rset ×ˢ Z,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ p.1 = p.2).card :=
            Finset.card_biUnion_le
        _ = ∑ _ ∈ Rset ×ˢ Z, Nat.factorial (n - 1) :=
            Finset.sum_congr rfl fun p _ ↦ card_perm_apply_eq p.1 p.2
        _ = Rset.card * Z.card * Nat.factorial (n - 1) := by simp [Finset.card_product]
        _ ≤ L ^ 2 * Nat.factorial (n - 1) := by
            have hmul : Rset.card * Z.card ≤ L * L := Nat.mul_le_mul hRcard hZcard
            have hsq : L * L = L ^ 2 := (sq L).symm
            rw [hsq] at hmul
            exact Nat.mul_le_mul_right _ hmul
    have hcell_right : ∀ j : Fin n, n - L ≤ j.val →
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card ≤
          L ^ 2 * Nat.factorial (n - 1) := by
      intro j hj
      let Lset : Finset (Fin n) := Finset.univ.filter fun l ↦ l.val < j.val ∧ j.val < l.val + L
      have hLcard : Lset.card ≤ L := by
        have hsub : Lset.card ≤ (Finset.Ico (j.val + 1 - L) j.val).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro l hl
            simp only [Lset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
            simp only [Finset.mem_coe, Finset.mem_Ico]; omega
          · intro l₁ _ l₂ _ h; exact Fin.ext h
        rw [Nat.card_Ico] at hsub; omega
      have hsub :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right) ⊆
          (Lset ×ˢ Z).biUnion fun p ↦
            Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ p.1 = p.2 := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨q, hq, hlen, hql, hqr⟩ := hσ
        have hqlen : q.right.val - q.left.val + 1 < L := by rw [← Range.length_eq]; exact hlen
        have hql' : q.left.val ≤ j.val := hql
        have hqr' : j.val ≤ q.right.val := hqr
        have hqgt : 0 < q.left.val := by omega
        let l : Fin n := ⟨q.left.val - 1, by omega⟩
        have hzero := (mem_rowRanges_spec (A.submatrix id σ) i hq).2.1 hqgt
        simp only [Matrix.submatrix_apply, id_eq] at hzero
        rw [Finset.mem_biUnion]
        refine ⟨(l, σ l), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, l]; omega
        · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzero
        · simp
      calc
        _ ≤ ((Lset ×ˢ Z).biUnion fun p ↦
              Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ p.1 = p.2).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ Lset ×ˢ Z,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ p.1 = p.2).card :=
            Finset.card_biUnion_le
        _ = ∑ _ ∈ Lset ×ˢ Z, Nat.factorial (n - 1) :=
            Finset.sum_congr rfl fun p _ ↦ card_perm_apply_eq p.1 p.2
        _ = Lset.card * Z.card * Nat.factorial (n - 1) := by simp [Finset.card_product]
        _ ≤ L ^ 2 * Nat.factorial (n - 1) := by
            have hmul : Lset.card * Z.card ≤ L * L := Nat.mul_le_mul hLcard hZcard
            have hsq : L * L = L ^ 2 := (sq L).symm
            rw [hsq] at hmul
            exact Nat.mul_le_mul_right _ hmul
    have hcell_mid : ∀ j : Fin n, L ≤ j.val → j.val < n - L →
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card ≤
          L ^ 4 * Nat.factorial (n - 2) := by
      intro j hj1 hj2
      let Lset : Finset (Fin n) := Finset.univ.filter fun l ↦ l.val < j.val ∧ j.val < l.val + L
      let Rset : Finset (Fin n) := Finset.univ.filter fun r ↦ j.val < r.val ∧ r.val < j.val + L
      have hLcard : Lset.card ≤ L := by
        have hsub : Lset.card ≤ (Finset.Ico (j.val + 1 - L) j.val).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro l hl
            simp only [Lset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
            simp only [Finset.mem_coe, Finset.mem_Ico]; omega
          · intro l₁ _ l₂ _ h; exact Fin.ext h
        rw [Nat.card_Ico] at hsub; omega
      have hRcard : Rset.card ≤ L := by
        have hsub : Rset.card ≤ (Finset.Ico (j.val + 1) (j.val + L)).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro r hr
            simp only [Rset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_coe, Finset.mem_Ico]; omega
          · intro r₁ _ r₂ _ h; exact Fin.ext h
        rw [Nat.card_Ico] at hsub; omega
      let Zpairs : Finset (Fin n × Fin n) := (Z ×ˢ Z).filter fun p ↦ p.1 ≠ p.2
      have hZp_card : Zpairs.card ≤ L ^ 2 := by
        calc
          Zpairs.card ≤ (Z ×ˢ Z).card := Finset.card_filter_le _ _
          _ = Z.card * Z.card := Finset.card_product _ _
          _ ≤ L * L := Nat.mul_le_mul hZcard hZcard
          _ = L ^ 2 := (sq L).symm
      have hsub :
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right) ⊆
          ((Lset ×ˢ Rset) ×ˢ Zpairs).biUnion fun p ↦
            Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              σ p.1.1 = p.2.1 ∧ σ p.1.2 = p.2.2 := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        obtain ⟨q, hq, hlen, hql, hqr⟩ := hσ
        have hqlen : q.right.val - q.left.val + 1 < L := by rw [← Range.length_eq]; exact hlen
        have hql' : q.left.val ≤ j.val := hql
        have hqr' : j.val ≤ q.right.val := hqr
        have hqgt : 0 < q.left.val := by omega
        have hrlt : q.right.val + 1 < n := by omega
        let l : Fin n := ⟨q.left.val - 1, by omega⟩
        let r : Fin n := ⟨q.right.val + 1, hrlt⟩
        have hzl := (mem_rowRanges_spec (A.submatrix id σ) i hq).2.1 hqgt
        have hzr := (mem_rowRanges_spec (A.submatrix id σ) i hq).2.2 hrlt
        simp only [Matrix.submatrix_apply, id_eq] at hzl hzr
        have hlr : l ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp only [l, r] at this; omega
        rw [Finset.mem_biUnion]
        refine ⟨((l, r), (σ l, σ r)), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, l]; omega
          · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, r]; omega
          · simp only [Zpairs, Finset.mem_filter, Finset.mem_product, Z, Finset.mem_univ, true_and]
            exact ⟨⟨hzl, hzr⟩, fun h ↦ hlr (σ.injective h)⟩
        · simp
      calc
        _ ≤ (((Lset ×ˢ Rset) ×ˢ Zpairs).biUnion fun p ↦
              Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
                σ p.1.1 = p.2.1 ∧ σ p.1.2 = p.2.2).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ (Lset ×ˢ Rset) ×ˢ Zpairs,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
                σ p.1.1 = p.2.1 ∧ σ p.1.2 = p.2.2).card := Finset.card_biUnion_le
        _ = ∑ _ ∈ (Lset ×ˢ Rset) ×ˢ Zpairs, Nat.factorial (n - 2) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp only [Finset.mem_product, Lset, Rset, Zpairs, Finset.mem_filter,
              Finset.mem_univ, true_and] at hp
            have hlr : p.1.1 ≠ p.1.2 := fun h ↦ by have := congrArg Fin.val h; omega
            exact card_perm_apply_pair_eq p.1.1 p.1.2 p.2.1 p.2.2 hlr hp.2.2
        _ = (Lset.card * Rset.card) * Zpairs.card * Nat.factorial (n - 2) := by
            simp [Finset.card_product]
        _ ≤ L ^ 4 * Nat.factorial (n - 2) := by
            have h1 : Lset.card * Rset.card ≤ L * L := Nat.mul_le_mul hLcard hRcard
            have h2 : Lset.card * Rset.card * Zpairs.card ≤ (L * L) * L ^ 2 :=
              Nat.mul_le_mul h1 hZp_card
            have h3 : L * L * L ^ 2 = L ^ 4 := by ring
            rw [h3] at h2
            exact Nat.mul_le_mul_right _ h2
    let f : Fin n → ℕ := fun j ↦
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card
    let Bleft : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val < L
    let Bright : Finset (Fin n) := Finset.univ.filter fun j ↦ n - L ≤ j.val
    let Bmid : Finset (Fin n) := Finset.univ.filter fun j ↦ L ≤ j.val ∧ j.val < n - L
    have hsum_le : ∑ j : Fin n, f j ≤
        (∑ j ∈ Bleft, f j) + (∑ j ∈ Bright, f j) + (∑ j ∈ Bmid, f j) := by
      have h1 : ∑ j : Fin n, f j ≤
          ∑ j : Fin n, ((if j ∈ Bleft then f j else 0) +
            (if j ∈ Bright then f j else 0) + (if j ∈ Bmid then f j else 0)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases h1 : j.val < L
        · have hb : j ∈ Bleft := by simp [Bleft, h1]
          simp only [hb, ↓reduceIte]; omega
        · by_cases h2 : n - L ≤ j.val
          · have hb : j ∈ Bright := by
              simp only [Bright, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
            simp only [hb, ↓reduceIte]; omega
          · have hb : j ∈ Bmid := by
              simp only [Bmid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            simp only [hb, ↓reduceIte]; omega
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter] using h1
    have hBl_card : Bleft.card ≤ L := by
      have hsub : Bleft.card ≤ (Finset.Ico 0 L).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro j hj
          simp only [Bleft, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · intro j₁ _ j₂ _ h; exact Fin.ext h
      simpa [Nat.card_Ico] using hsub
    have hBr_card : Bright.card ≤ L := by
      have hsub : Bright.card ≤ (Finset.Ico (n - L) n).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro j hj
          simp only [Bright, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_coe, Finset.mem_Ico]; exact ⟨hj, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
      rw [Nat.card_Ico] at hsub; omega
    have hBm_card : Bmid.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Bmid
    have hS1 : ∑ j ∈ Bleft, f j ≤ L ^ 3 * Nat.factorial (n - 1) := by
      calc
        ∑ j ∈ Bleft, f j ≤ ∑ _ ∈ Bleft, L ^ 2 * Nat.factorial (n - 1) :=
          Finset.sum_le_sum fun j hj ↦ hcell_left j (by simpa [Bleft] using hj)
        _ = Bleft.card * (L ^ 2 * Nat.factorial (n - 1)) := by simp
        _ ≤ L * (L ^ 2 * Nat.factorial (n - 1)) := Nat.mul_le_mul_right _ hBl_card
        _ = L ^ 3 * Nat.factorial (n - 1) := by ring
    have hS2 : ∑ j ∈ Bright, f j ≤ L ^ 3 * Nat.factorial (n - 1) := by
      calc
        ∑ j ∈ Bright, f j ≤ ∑ _ ∈ Bright, L ^ 2 * Nat.factorial (n - 1) :=
          Finset.sum_le_sum fun j hj ↦ hcell_right j (by simpa [Bright] using hj)
        _ = Bright.card * (L ^ 2 * Nat.factorial (n - 1)) := by simp
        _ ≤ L * (L ^ 2 * Nat.factorial (n - 1)) := Nat.mul_le_mul_right _ hBr_card
        _ = L ^ 3 * Nat.factorial (n - 1) := by ring
    have hS3 : ∑ j ∈ Bmid, f j ≤ 2 * L ^ 4 * Nat.factorial (n - 1) := by
      have hfac_rel : n * Nat.factorial (n - 2) ≤ 2 * Nat.factorial (n - 1) := by
        have h1 : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
          rcases n with _ | _ | k
          · omega
          · omega
          · simp [Nat.factorial_succ]
        rw [h1]
        have h2 : n ≤ 2 * (n - 1) := by omega
        calc
          n * Nat.factorial (n - 2) ≤ 2 * (n - 1) * Nat.factorial (n - 2) :=
            Nat.mul_le_mul_right _ h2
          _ = 2 * ((n - 1) * Nat.factorial (n - 2)) := by ring
      calc
        ∑ j ∈ Bmid, f j ≤ ∑ _ ∈ Bmid, L ^ 4 * Nat.factorial (n - 2) :=
          Finset.sum_le_sum fun j hj ↦ by
            simp only [Bmid, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hcell_mid j hj.1 hj.2
        _ = Bmid.card * (L ^ 4 * Nat.factorial (n - 2)) := by simp
        _ ≤ n * (L ^ 4 * Nat.factorial (n - 2)) := Nat.mul_le_mul_right _ hBm_card
        _ = L ^ 4 * (n * Nat.factorial (n - 2)) := by ring
        _ ≤ L ^ 4 * (2 * Nat.factorial (n - 1)) := Nat.mul_le_mul_left _ hfac_rel
        _ = 2 * L ^ 4 * Nat.factorial (n - 1) := by ring
    have hL34 : L ^ 3 ≤ L ^ 4 := by
      have : L ^ 3 * 1 ≤ L ^ 3 * L := Nat.mul_le_mul_left _ hLpos
      simpa [pow_succ] using this
    have hL34' : L ^ 3 * Nat.factorial (n - 1) ≤ L ^ 4 * Nat.factorial (n - 1) :=
      Nat.mul_le_mul_right _ hL34
    have h4 : 4 * L ^ 4 * Nat.factorial (n - 1) =
        L ^ 4 * Nat.factorial (n - 1) + L ^ 4 * Nat.factorial (n - 1) +
          2 * L ^ 4 * Nat.factorial (n - 1) := by ring
    change ∑ j : Fin n, f j ≤ 4 * L ^ 4 * Nat.factorial (n - 1)
    omega
  calc
    ∑ i : Fin m, ∑ j : Fin n,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ∃ q ∈ rowRanges (A.submatrix id σ) i, q.length < L ∧ q.left ≤ j ∧ j ≤ q.right).card
        ≤ ∑ _ : Fin m, 4 * L ^ 4 * Nat.factorial (n - 1) :=
          Finset.sum_le_sum fun i _ ↦ hrow_bound i
    _ = m * (4 * L ^ 4 * Nat.factorial (n - 1)) := by simp
    _ ≤ n * (4 * L ^ 4 * Nat.factorial (n - 1)) := Nat.mul_le_mul_right _ hm
    _ = 4 * L ^ 4 * (n * Nat.factorial (n - 1)) := by ring
    _ = 4 * L ^ 4 * Nat.factorial n := by
          cases n with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]

/-- **Lemma 3.6 (Part A — Markov failure bound)**: at most `4 * L^5 / n` of all column permutations
`σ : Equiv.Perm (Fin n)` have `shortRangeTotalLen (A.submatrix id σ) L ≥ n / L`. -/
theorem card_bad_perms_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hm : m ≤ n) (hrow : ∀ i, rowZeroCount A i ≤ max 1 (Nat.log 2 n)) :
    let L := max 1 (Nat.log 2 n)
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        n ≤ L * shortRangeTotalLen (A.submatrix id σ) L).card * n ≤
      4 * L ^ 5 * Nat.factorial n := by
  classical
  dsimp only
  set L := max 1 (Nat.log 2 n)
  have hLpos : 1 ≤ L := le_max_left 1 _
  let Bad := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    n ≤ L * shortRangeTotalLen (A.submatrix id σ) L
  by_cases hn : 2 * L < n
  · have hmarkov :
        Bad.card * n ≤
          ∑ σ ∈ Bad, L * shortRangeTotalLen (A.submatrix id σ) L := by
      calc
        Bad.card * n = ∑ _ ∈ Bad, n := by simp
        _ ≤ ∑ σ ∈ Bad, L * shortRangeTotalLen (A.submatrix id σ) L :=
            Finset.sum_le_sum fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
    have hle_all :
        ∑ σ ∈ Bad, L * shortRangeTotalLen (A.submatrix id σ) L ≤
          L * ∑ σ : Equiv.Perm (Fin n), shortRangeTotalLen (A.submatrix id σ) L := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hexp := sum_shortRangeTotalLen_le A hm hrow hn
    calc
      Bad.card * n ≤ L * ∑ σ : Equiv.Perm (Fin n), shortRangeTotalLen (A.submatrix id σ) L :=
        hmarkov.trans hle_all
      _ ≤ L * (4 * L ^ 4 * Nat.factorial n) := Nat.mul_le_mul_left L hexp
      _ = 4 * L ^ 5 * Nat.factorial n := by ring
  · have hcard : Bad.card ≤ Nat.factorial n := by
      calc
        Bad.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ Bad
        _ = Nat.factorial n := by simp [Fintype.card_perm]
    have hL5 : n ≤ 4 * L ^ 5 := by
      have h1 : L ≤ L ^ 5 := by
        have hsq : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
        calc
          L = L * 1 := (mul_one L).symm
          _ ≤ L * L ^ 4 := Nat.mul_le_mul_left L hsq
          _ = L ^ 5 := by ring
      omega
    calc
      Bad.card * n ≤ Nat.factorial n * (4 * L ^ 5) := Nat.mul_le_mul hcard hL5
      _ = 4 * L ^ 5 * Nat.factorial n := by ring

/-- Given any column permutation `σ` of `A`, build a regular circuit for `A` using `longRangeBuild`
for long ranges (`length ≥ L`) and direct input wires for short ranges (`length < L`). -/
theorem regularDAGOpt_of_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin n)) :
    let L := max 1 (Nat.log 2 n)
    ∃ C : RegularDAGOpt n m,
      C.IsRegularFor A ∧
      C.wireSize ≤
        12 * n + shortRangeTotalLen (A.submatrix id σ) L + 4 * (zeroCount A + m) := by
  classical
  dsimp only
  set L := max 1 (Nat.log 2 n)
  let A' := A.submatrix id σ
  let ip := (longRangeBuild n).ret
  have hrange : ∀ q : Range n,
      ∃ ws : List (Wire n ip.size),
        ws.length ≤ (if q.length < L then q.length else 4) ∧
        ∀ j : Fin n,
          (ws.map fun w ↦
            if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
          if q.left ≤ j ∧ j ≤ q.right then 1 else 0 := by
    intro q
    by_cases hlt : q.length < L
    · refine ⟨q.toList.map Wire.input, ?_, fun j ↦ ?_⟩
      · simp only [hlt, ↓reduceIte, List.length_map, Range.length_toList]
        exact le_refl _
      · rw [List.map_map]
        have hmap : (q.toList.map ((fun w ↦
            if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0) ∘
              Wire.input)) =
            q.toList.map fun k : Fin n ↦ if k = j then 1 else 0 := by
          refine List.map_congr_left fun k _ ↦ ?_
          change (if (ip.wireRange (.input k)).left ≤ j ∧ j ≤ (ip.wireRange (.input k)).right
              then 1 else 0) = if k = j then 1 else 0
          rw [IntervalProg.wireRange_input, Range.singleton_left, Range.singleton_right]
          by_cases hk : k = j
          · subst hk; simp
          · have hnot : ¬ (k ≤ j ∧ j ≤ k) := fun ⟨h1, h2⟩ ↦ hk (le_antisymm h1 h2)
            simp [hk, hnot]
        rw [hmap]
        have hcnt : ∀ l : List (Fin n),
            (l.map fun k ↦ if k = j then 1 else 0).sum = l.count j := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq]
            by_cases ha : a = j <;> simp [ha, Nat.add_comm]
        rw [hcnt]
        have hnd : q.toList.Nodup := by
          rw [Range.toList_eq]; exact (List.nodup_finRange n).filter _
        rw [List.Nodup.count hnd]
        by_cases h : q.left ≤ j ∧ j ≤ q.right <;> simp [h, Range.mem_toList]
    · have hge : L ≤ q.length := by omega
      obtain ⟨ws, _, hlen, hpath, _⟩ := longRangeBuild_answerable n q hge
      exact ⟨ws, by simp [hlt, hlen], hpath⟩
  choose wOf hw_len hw_path using hrange
  let outWires : Fin m → List (Wire n ip.size) := fun i ↦ (rowRanges A' i).flatMap wOf
  let C' := RegularDAGOpt.ofIntervalProg ip outWires
  refine ⟨C'.permuteInputs σ, ?_, ?_⟩
  · refine RegularDAGOpt.isRegularFor_permuteInputs σ A C' ?_
    intro i j
    rw [RegularDAGOpt.outPathCount_ofIntervalProg]
    dsimp only [outWires]
    rw [List.map_flatMap, sum_flatMap_nat]
    have h1 : ((rowRanges A' i).map fun q ↦
        ((wOf q).map fun w ↦
          if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum).sum =
        ((rowRanges A' i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      congr 1; exact List.map_congr_left fun q _ ↦ hw_path q j
    rw [h1, sum_rowRanges_indicator]
  · rw [RegularDAGOpt.wireSize_permuteInputs, RegularDAGOpt.wireSize_ofIntervalProg]
    have hs : ip.size ≤ 6 * n := longRangeBuild_size n
    have hrow : ∀ i : Fin m,
        (outWires i).length ≤
          (((rowRanges A' i).filter fun q ↦ decide (q.length < L)).map Range.length).sum +
            4 * (rowZeroCount A' i + 1) := by
      intro i
      have hf : ∀ qs : List (Range n),
          (qs.flatMap wOf).length ≤
            ((qs.filter fun q ↦ decide (q.length < L)).map Range.length).sum + 4 * qs.length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih =>
          simp only [List.flatMap_cons, List.length_append, List.filter_cons, List.length_cons]
          have hq := hw_len q
          by_cases hlt : q.length < L
          · simp only [hlt, ↓reduceIte, decide_true, List.map_cons, List.sum_cons] at hq ⊢
            omega
          · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true] at hq ⊢
            omega
      have h1 := hf (rowRanges A' i)
      have h2 := length_rowRanges_le A' i
      change ((rowRanges A' i).flatMap wOf).length ≤ _
      omega
    have hzero_eq : zeroCount A' = zeroCount A := by
      simp only [zeroCount_eq_sum_rowZeroCount]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rowZeroCount_eq, rowZeroCount_eq]
      refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2⟩
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [A'] using hj.2⟩
    have hsum :
        ∑ i : Fin m, (outWires i).length ≤
          shortRangeTotalLen (A.submatrix id σ) L + 4 * (zeroCount A + m) := by
      calc
        ∑ i : Fin m, (outWires i).length
            ≤ ∑ i : Fin m,
                ((((rowRanges A' i).filter fun q ↦ decide (q.length < L)).map Range.length).sum +
                  4 * (rowZeroCount A' i + 1)) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = shortRangeTotalLen A' L + 4 * ((∑ i : Fin m, rowZeroCount A' i) + m) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
              simp [shortRangeTotalLen]
        _ = shortRangeTotalLen (A.submatrix id σ) L + 4 * (zeroCount A + m) := by
              rw [← zeroCount_eq_sum_rowZeroCount, hzero_eq]
    omega

end Papers.toc_v021a009
