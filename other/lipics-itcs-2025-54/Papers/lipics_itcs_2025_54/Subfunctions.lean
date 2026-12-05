module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.BranchingPrograms
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Reachability, Splicing, and Subfunction Structure (Lemmas 13–14)

This module formalizes the reachability/splicing toolkit for once-appearance branching programs
(`IsOnceAppearance`), the partial restriction operator `restrictBP`, the simplified partial
function `gammaPrime n` (Clauses (1)–(4)), and the structural characterizations of oaBPs for the
four restricted subfunctions:

* **Lemma 13** (`lemma13_orAndStructure`): any oaBP over pairs `(y i, z i)` (`i ∈ S`) computing
  `⋁ i ∈ S, (y i ∧ z i)` decomposes into a linear chain of `|S|` two-node blocks `{y i, z i}`.
* **Lemma 14(2)** (sharp repair + counterexample): `lemma14_clause2_counterexample` exhibits a
  concrete `n = 2` oaBP computing `z_0 ∨ z_1` in which a reachable `y`-node computes constant
  `true` (refuting the literal statement for *all* reachable nodes). `lemma14_clause2_repaired`
  proves the sharp property needed downstream: every reachable node computes either constant `true`
  or `⋁_{i ∈ remZ v} z_i`, and every `z = 0^n`-reachable node (including every `z`-node) computes
  `⋁_{i ∈ remZ v} z_i`.
* **Lemma 14(3)** (`lemma14_clause3`): any oaBP on `{x_i, y_i}` computing `⋁ (x_i ∨ y_i)` is a
  Hamiltonian `0`-path whose `1`-edges go to `true`.
* **Lemma 14(4)** (`lemma14_clause4`): no `true`-sink is reachable under `z = 0^n`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

/-! ### Coordinates `(x, y, z)` on `Fin (3 * n)` and `gammaPrime` -/

section Coordinates

variable {n : ℕ}

/-- Coordinate `i : Fin n` of block `x` in `Fin (3 * n)`. -/
@[expose] def xIdx (i : Fin n) : Fin (3 * n) :=
  ⟨i.1, by omega⟩

/-- Coordinate `i : Fin n` of block `y` in `Fin (3 * n)`. -/
@[expose] def yIdx (i : Fin n) : Fin (3 * n) :=
  ⟨n + i.1, by omega⟩

/-- Coordinate `i : Fin n` of block `z` in `Fin (3 * n)`. -/
@[expose] def zIdx (i : Fin n) : Fin (3 * n) :=
  ⟨2 * n + i.1, by omega⟩

theorem xIdx_injective : Function.Injective (xIdx (n := n)) := fun _ _ h =>
  Fin.ext (by simpa [xIdx] using congrArg Fin.val h)

theorem yIdx_injective : Function.Injective (yIdx (n := n)) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [yIdx] at this; omega)

theorem zIdx_injective : Function.Injective (zIdx (n := n)) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [zIdx] at this; omega)

@[simp] theorem xIdx_inj {i j : Fin n} : xIdx i = xIdx j ↔ i = j := xIdx_injective.eq_iff
@[simp] theorem yIdx_inj {i j : Fin n} : yIdx i = yIdx j ↔ i = j := yIdx_injective.eq_iff
@[simp] theorem zIdx_inj {i j : Fin n} : zIdx i = zIdx j ↔ i = j := zIdx_injective.eq_iff

theorem xIdx_ne_yIdx (i j : Fin n) : xIdx i ≠ yIdx j := fun h => by
  have := congrArg Fin.val h; simp only [xIdx, yIdx] at this; omega

theorem xIdx_ne_zIdx (i j : Fin n) : xIdx i ≠ zIdx j := fun h => by
  have := congrArg Fin.val h; simp only [xIdx, zIdx] at this; omega

theorem yIdx_ne_zIdx (i j : Fin n) : yIdx i ≠ zIdx j := fun h => by
  have := congrArg Fin.val h; simp only [yIdx, zIdx] at this; omega

theorem eq_xIdx_or_yIdx_or_zIdx (v : Fin (3 * n)) :
    (∃ i, v = xIdx i) ∨ (∃ i, v = yIdx i) ∨ (∃ i, v = zIdx i) := by
  by_cases h1 : v.1 < n
  · exact .inl ⟨⟨v.1, h1⟩, rfl⟩
  · by_cases h2 : v.1 < 2 * n
    · exact .inr (.inl ⟨⟨v.1 - n, by omega⟩, Fin.ext (by dsimp [yIdx]; omega)⟩)
    · exact .inr (.inr ⟨⟨v.1 - 2 * n, by omega⟩, Fin.ext (by dsimp [zIdx]; omega)⟩)

/-- Extract block `x` from a `3 * n`-bit string. -/
@[expose] def unpackX' (w : BitString (3 * n)) : BitString n := fun i => w (xIdx i)

/-- Extract block `y` from a `3 * n`-bit string. -/
@[expose] def unpackY' (w : BitString (3 * n)) : BitString n := fun i => w (yIdx i)

/-- Extract block `z` from a `3 * n`-bit string. -/
@[expose] def unpackZ' (w : BitString (3 * n)) : BitString n := fun i => w (zIdx i)

/-- Pack `(x, y, z)` of length `n` each into a `3 * n`-bit string. -/
@[expose] def packXYZ' (x y z : BitString n) (v : Fin (3 * n)) : Bool :=
  if h1 : v.1 < n then x ⟨v.1, h1⟩
  else if h2 : v.1 < 2 * n then y ⟨v.1 - n, by omega⟩
  else z ⟨v.1 - 2 * n, by omega⟩

@[simp] theorem packXYZ'_xIdx (x y z : BitString n) (i : Fin n) :
    packXYZ' x y z (xIdx i) = x i := by
  simp [packXYZ', xIdx, i.2]

@[simp] theorem packXYZ'_yIdx (x y z : BitString n) (i : Fin n) :
    packXYZ' x y z (yIdx i) = y i := by
  simp [packXYZ', yIdx, show ¬ (n + i.1 < n) by omega, show n + i.1 < 2 * n by omega]

@[simp] theorem packXYZ'_zIdx (x y z : BitString n) (i : Fin n) :
    packXYZ' x y z (zIdx i) = z i := by
  simp [packXYZ', zIdx, show ¬ (2 * n + i.1 < n) by omega,
    show ¬ (2 * n + i.1 < 2 * n) by omega]

@[simp] theorem unpackX'_packXYZ' (x y z : BitString n) : unpackX' (packXYZ' x y z) = x := by
  funext i; simp [unpackX']

@[simp] theorem unpackY'_packXYZ' (x y z : BitString n) : unpackY' (packXYZ' x y z) = y := by
  funext i; simp [unpackY']

@[simp] theorem unpackZ'_packXYZ' (x y z : BitString n) : unpackZ' (packXYZ' x y z) = z := by
  funext i; simp [unpackZ']

@[simp] theorem packXYZ'_unpack (w : BitString (3 * n)) :
    packXYZ' (unpackX' w) (unpackY' w) (unpackZ' w) = w := by
  funext v
  rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [unpackX', unpackY', unpackZ']

@[simp] theorem unpackX'_apply (w : BitString (3 * n)) (i : Fin n) :
    unpackX' w i = w (xIdx i) := rfl

@[simp] theorem unpackY'_apply (w : BitString (3 * n)) (i : Fin n) :
    unpackY' w i = w (yIdx i) := rfl

@[simp] theorem unpackZ'_apply (w : BitString (3 * n)) (i : Fin n) :
    unpackZ' w i = w (zIdx i) := rfl

@[simp] theorem zIdx_val (i : Fin n) : (zIdx i).1 = 2 * n + i.1 := rfl

/-- All-zeros vector `0^n`. -/
@[expose] def zerosVec : BitString n := Function.const (Fin n) false

/-- All-ones vector `1^n`. -/
@[expose] def onesVec : BitString n := Function.const (Fin n) true

/-- Unit vector `e_i` with `true` at coordinate `i` and `false` elsewhere. -/
@[expose] def unitVec (i : Fin n) : BitString n := fun j => decide (j = i)

@[simp] theorem zerosVec_apply (i : Fin n) : (zerosVec : BitString n) i = false := rfl
@[simp] theorem onesVec_apply (i : Fin n) : (onesVec : BitString n) i = true := rfl
@[simp] theorem unitVec_apply (i j : Fin n) : unitVec i j = decide (j = i) := rfl
theorem unitVec_self (i : Fin n) : unitVec i i = true := by simp [unitVec]
theorem unitVec_ne {i j : Fin n} (h : j ≠ i) : unitVec i j = false := by
  simp [unitVec, h]

theorem update_packXYZ'_xIdx (x y z : BitString n) (i : Fin n) (b : Bool) :
    Function.update (packXYZ' x y z) (xIdx i) b = packXYZ' (Function.update x i b) y z := by
  funext v
  rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [Function.update_apply]
  · simp [Function.update_of_ne (xIdx_ne_yIdx i j).symm]
  · simp [Function.update_of_ne (xIdx_ne_zIdx i j).symm]

theorem update_packXYZ'_yIdx (x y z : BitString n) (i : Fin n) (b : Bool) :
    Function.update (packXYZ' x y z) (yIdx i) b = packXYZ' x (Function.update y i b) z := by
  funext v
  rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [Function.update_of_ne (xIdx_ne_yIdx j i)]
  · simp [Function.update_apply]
  · simp [Function.update_of_ne (yIdx_ne_zIdx i j).symm]

theorem update_packXYZ'_zIdx (x y z : BitString n) (i : Fin n) (b : Bool) :
    Function.update (packXYZ' x y z) (zIdx i) b = packXYZ' x y (Function.update z i b) := by
  funext v
  rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [Function.update_of_ne (xIdx_ne_zIdx j i)]
  · simp [Function.update_of_ne (yIdx_ne_zIdx j i)]
  · simp [Function.update_apply]

/-- Simplified partial function `γ'_n` capturing Clauses (1)–(4) (Section 4). -/
@[expose] def gammaPrime (n : ℕ) (w : BitString (3 * n)) : Option Bool :=
  let x := unpackX' w
  let y := unpackY' w
  let z := unpackZ' w
  if x = zerosVec then
    some (decide (∃ i : Fin n, y i = true ∧ z i = true))
  else if x = onesVec then
    some (decide (∃ i : Fin n, z i = true))
  else if z = onesVec then
    some (decide (∃ i : Fin n, x i = true ∨ y i = true))
  else if z = zerosVec then
    some false
  else
    none

theorem gammaPrime_def (n : ℕ) (w : BitString (3 * n)) :
    gammaPrime n w =
      if unpackX' w = zerosVec then
        some (decide (∃ i : Fin n, unpackY' w i = true ∧ unpackZ' w i = true))
      else if unpackX' w = onesVec then
        some (decide (∃ i : Fin n, unpackZ' w i = true))
      else if unpackZ' w = onesVec then
        some (decide (∃ i : Fin n, unpackX' w i = true ∨ unpackY' w i = true))
      else if unpackZ' w = zerosVec then
        some false
      else
        none :=
  rfl

/-- A total function `f` *computes* (extends) `gammaPrime n`. -/
@[expose] def ComputesGammaPrime (n : ℕ) (f : BitString (3 * n) → Bool) : Prop :=
  ∀ w b, gammaPrime n w = some b → f w = b

@[simp] theorem gammaPrime_clause1 (y z : BitString n) :
    gammaPrime n (packXYZ' zerosVec y z) =
      some (decide (∃ i : Fin n, y i = true ∧ z i = true)) := by
  simp [gammaPrime]

@[simp] theorem gammaPrime_clause2 (y z : BitString n) :
    gammaPrime n (packXYZ' onesVec y z) = some (decide (∃ i : Fin n, z i = true)) := by
  unfold gammaPrime
  simp only [unpackX'_packXYZ', unpackY'_packXYZ', unpackZ'_packXYZ', ite_true]
  split_ifs with hx0
  · congr 2
    exact propext ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩,
      fun ⟨i, hi⟩ => ⟨i, by simpa using congrFun hx0.symm i, hi⟩⟩
  · rfl

@[simp] theorem gammaPrime_clause3 (x y : BitString n) :
    gammaPrime n (packXYZ' x y onesVec) =
      some (decide (∃ i : Fin n, x i = true ∨ y i = true)) := by
  unfold gammaPrime
  simp only [unpackX'_packXYZ', unpackY'_packXYZ', unpackZ'_packXYZ']
  split_ifs with hx0 hx1
  · subst hx0; simp
  · subst hx1; congr 2
    exact propext ⟨fun ⟨i, _⟩ => ⟨i, Or.inl rfl⟩, fun ⟨i, _⟩ => ⟨i, rfl⟩⟩
  · rfl

@[simp] theorem gammaPrime_clause4 (x y : BitString n) :
    gammaPrime n (packXYZ' x y zerosVec) = some false := by
  unfold gammaPrime
  simp only [unpackX'_packXYZ', unpackY'_packXYZ', unpackZ'_packXYZ']
  split_ifs with hx0 hx1 hz1
  · simp
  · simp
  · exact congrArg some (decide_eq_false fun ⟨i, _⟩ => Bool.false_ne_true (congrFun hz1 i))
  · rfl

/-- All `3 * n` variables are essential for any total extension of `gammaPrime n` (`n ≥ 1`). -/
theorem gammaPrime_essentialAt (hn : 0 < n) {f : BitString (3 * n) → Bool}
    (hf : ComputesGammaPrime n f) (v : Fin (3 * n)) : EssentialAt f v := by
  have _ := hn
  rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · let w0 := packXYZ' (zerosVec : BitString n) (zerosVec : BitString n) onesVec
    let w1 := Function.update w0 (xIdx i) true
    have hw1 : w1 = packXYZ' (Function.update (zerosVec : BitString n) i true)
        (zerosVec : BitString n) onesVec := update_packXYZ'_xIdx _ _ _ _ _
    refine ⟨w0, w1, fun k hk => (Function.update_of_ne hk (v := true) w0).symm, ?_⟩
    have h0 := hf w0 false (by simp [w0])
    have h1 := hf w1 true (by
      rw [hw1, gammaPrime_clause3]
      congr 1
      exact decide_eq_true ⟨i, Or.inl (by simp)⟩)
    rw [h0, h1]; decide
  · let w0 := packXYZ' (zerosVec : BitString n) (zerosVec : BitString n) onesVec
    let w1 := Function.update w0 (yIdx i) true
    have hw1 : w1 = packXYZ' (zerosVec : BitString n)
        (Function.update (zerosVec : BitString n) i true) onesVec := update_packXYZ'_yIdx _ _ _ _ _
    refine ⟨w0, w1, fun k hk => (Function.update_of_ne hk (v := true) w0).symm, ?_⟩
    have h0 := hf w0 false (by simp [w0])
    have h1 := hf w1 true (by
      rw [hw1, gammaPrime_clause3]
      congr 1
      exact decide_eq_true ⟨i, Or.inr (by simp)⟩)
    rw [h0, h1]; decide
  · let w0 := packXYZ' (onesVec : BitString n) (zerosVec : BitString n) zerosVec
    let w1 := Function.update w0 (zIdx i) true
    have hw1 : w1 = packXYZ' (onesVec : BitString n) (zerosVec : BitString n)
        (Function.update (zerosVec : BitString n) i true) := update_packXYZ'_zIdx _ _ _ _ _
    refine ⟨w0, w1, fun k hk => (Function.update_of_ne hk (v := true) w0).symm, ?_⟩
    have h0 := hf w0 false (by simp [w0])
    have h1 := hf w1 true (by
      rw [hw1, gammaPrime_clause2]
      congr 1
      exact decide_eq_true ⟨i, by simp⟩)
    rw [h0, h1]; decide

end Coordinates

/-! ### Reachability, Splicing, and Subdiagram Restrictions -/

section Reachability

/-- Reachability from node `s` to `v` along arbitrary branching-program edges. -/
inductive Reachable {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n) (s : Fin n) :
    Fin n → Prop where
  | refl : Reachable P s s
  | step {u : Fin n} {i : ι} {next : α → Fin u.1} (a : α) :
      Reachable P s u →
      nodesStepLt P u = .branch i next →
      Reachable P s ((next a).castLE (Nat.le_of_lt u.isLt))

theorem reachable_le {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n} {s v : Fin n}
    (h : Reachable P s v) : v.1 ≤ s.1 := by
  induction h with
  | refl => exact le_rfl
  | @step u i next a _ _ ih => exact ((next a).isLt.le).trans ih

theorem reachable_trans {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {a b c : Fin n} (hab : Reachable P a b) (hbc : Reachable P b c) : Reachable P a c := by
  induction hbc with
  | refl => exact hab
  | step x _ hstep ih => exact Reachable.step x ih hstep

/-- Concrete execution path on input `x` from node `s` to node `v`. -/
inductive ReachesOn {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n) (x : ι → α) :
    Fin n → Fin n → Prop where
  | refl (v : Fin n) : ReachesOn P x v v
  | step {u w : Fin n} {i : ι} {next : α → Fin u.1} :
      nodesStepLt P u = .branch i next →
      ReachesOn P x ((next (x i)).castLE (Nat.le_of_lt u.isLt)) w →
      ReachesOn P x u w

theorem reachesOn_trans {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n} {x : ι → α}
    {a b c : Fin n} (hab : ReachesOn P x a b) (hbc : ReachesOn P x b c) :
    ReachesOn P x a c := by
  induction hab with
  | refl _ => exact hbc
  | step hu _ ih => exact ReachesOn.step hu (ih hbc)

theorem reachesOn_reachable {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {x : ι → α} {s v : Fin n} (h : ReachesOn P x s v) : Reachable P s v := by
  induction h with
  | refl _ => exact Reachable.refl
  | step hu _ ih =>
    exact reachable_trans (Reachable.step (x _) Reachable.refl hu) ih

theorem reachesOn_le {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n} {x : ι → α}
    {s v : Fin n} (h : ReachesOn P x s v) : v.1 ≤ s.1 :=
  reachable_le (reachesOn_reachable h)

theorem reachesOn_eval {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n} {x : ι → α}
    {s v : Fin n} (h : ReachesOn P x s v) : P.eval x s = P.eval x v := by
  induction h with
  | refl _ => rfl
  | @step u w i next hu _ ih =>
    rw [eval_eq_nodesStepLt P x u, hu]
    exact ih

theorem reachesOn_of_eq_on_sub {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {x y : ι → α} {s v : Fin n} (h : ReachesOn P x s v)
    (heq : ∀ u i, QueriesAt P u i → u.1 ≤ s.1 → v.1 < u.1 → x i = y i) :
    ReachesOn P y s v := by
  induction h with
  | refl _ => exact ReachesOn.refl _
  | @step u w i next hu hnext ih =>
    have hv_lt : w.1 < u.1 := (reachesOn_le hnext).trans_lt (next (x i)).isLt
    have hxy : x i = y i := heq u i ⟨next, hu⟩ le_rfl hv_lt
    have hnext' : ReachesOn P y ((next (x i)).castLE (Nat.le_of_lt u.isLt)) w :=
      ih fun u' j hq hu' hv' => heq u' j hq (hu'.trans (next (x i)).isLt.le) hv'
    rw [hxy] at hnext'
    exact ReachesOn.step hu hnext'

/-- All variables queried at nodes reachable from `v` in `P`. -/
@[expose] noncomputable def SubVars {ι α : Type*} [Fintype ι] {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) (v : Fin n) : Finset ι :=
  @Finset.filter ι (fun i => ∃ u : Fin n, Reachable P v u ∧ QueriesAt P u i)
    (Classical.decPred _) Finset.univ

theorem mem_subVars {ι α : Type*} [Fintype ι] {n : ℕ}
    {P : BranchingProgram.Nodes ι α n} {v : Fin n} {i : ι} :
    i ∈ SubVars P v ↔ ∃ u : Fin n, Reachable P v u ∧ QueriesAt P u i := by
  classical
  simp [SubVars]

theorem subVars_mono {ι α : Type*} [Fintype ι] {n : ℕ}
    {P : BranchingProgram.Nodes ι α n} {u v : Fin n} (huv : Reachable P u v) :
    SubVars P v ⊆ SubVars P u := by
  intro i hi
  obtain ⟨w, hvw, hq⟩ := mem_subVars.mp hi
  exact mem_subVars.mpr ⟨w, reachable_trans huv hvw, hq⟩

theorem eval_eq_of_eq_on_subVars {ι α : Type*} [Fintype ι] {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) {x y : ι → α} (v : Fin n)
    (h : ∀ i ∈ SubVars P v, x i = y i) : P.eval x v = P.eval y v := by
  have hstrong : ∀ k : ℕ, ∀ u : Fin n, u.1 ≤ k → Reachable P v u → P.eval x u = P.eval y u := by
    intro k
    induction k with
    | zero =>
      intro u hu huv
      rw [eval_eq_nodesStepLt P x u, eval_eq_nodesStepLt P y u]
      cases hstep : nodesStepLt P u with
      | sink b => rfl
      | branch i next =>
        exfalso
        have hlt := (next (x i)).isLt
        omega
    | succ k ih =>
      intro u hu huv
      rw [eval_eq_nodesStepLt P x u, eval_eq_nodesStepLt P y u]
      cases hstep : nodesStepLt P u with
      | sink b => rfl
      | branch i next =>
        have hi : i ∈ SubVars P v := mem_subVars.mpr ⟨u, huv, next, hstep⟩
        have hxy : x i = y i := h i hi
        simp only
        rw [hxy]
        apply ih _ _ (reachable_trans huv (Reachable.step (y i) Reachable.refl hstep))
        simp only [Fin.val_castLE]
        have := (next (y i)).isLt
        omega
  exact hstrong v.1 v le_rfl Reachable.refl

/-- **Splicing Lemma for oaBPs**: if `ReachesOn P.nodes w s v`, then replacing `w` by `x` on
`SubVars P.nodes v` preserves the prefix path to `v` and makes `s` evaluate to `eval x v`. -/
theorem reachesOn_splice {ι α : Type*} [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (hoa : IsOnceAppearance P) {w x : ι → α} {s v : Fin P.size}
    (hreach : ReachesOn P.nodes w s v) :
    let x' : ι → α := fun i => if i ∈ SubVars P.nodes v then x i else w i
    ReachesOn P.nodes x' s v ∧ P.nodes.eval x' s = P.nodes.eval x v := by
  intro x'
  have hprefix : ReachesOn P.nodes x' s v := by
    refine reachesOn_of_eq_on_sub hreach fun u i ⟨nu, hqu⟩ _ hv_lt => ?_
    have hnot : i ∉ SubVars P.nodes v := by
      intro hi
      obtain ⟨u', hu'r, hqu'⟩ := mem_subVars.mp hi
      have heq : u = u' := hoa u u' i ⟨nu, hqu⟩ hqu'
      have hle : u'.1 ≤ v.1 := reachable_le hu'r
      omega
    simp [x', hnot]
  refine ⟨hprefix, ?_⟩
  rw [reachesOn_eval hprefix]
  exact eval_eq_of_eq_on_subVars P.nodes v fun i hi => by simp [x', hi]

/-- Any reachable node `v` from `s` in an oaBP has at least one concrete input reaching `v`. -/
theorem exists_reachesOn_of_reachable {ι α : Type*} [Nonempty α] (P : BranchingProgram ι α)
    (hoa : IsOnceAppearance P) {s v : Fin P.size} (hreach : Reachable P.nodes s v) :
    ∃ w : ι → α, ReachesOn P.nodes w s v := by
  classical
  induction hreach with
  | refl => exact ⟨fun _ => Classical.arbitrary α, ReachesOn.refl s⟩
  | @step u i next a hsu hu ih =>
    obtain ⟨w, hw⟩ := ih
    let w' := Function.update w i a
    have hsub : ReachesOn P.nodes w' s u := by
      refine reachesOn_of_eq_on_sub hw fun u' j hq _ hu'_gt => ?_
      have hne : j ≠ i := by
        rintro rfl
        have : u' = u := hoa u' u j hq ⟨next, hu⟩
        omega
      simp [w', Function.update_of_ne hne]
    refine ⟨w', reachesOn_trans hsub (ReachesOn.step hu ?_)⟩
    simp only [w', Function.update_self]
    exact ReachesOn.refl _

/-- Combine `exists_reachesOn_of_reachable` with `reachesOn_splice` along a `Reachable` edge. -/
theorem reachable_splice {ι α : Type*} [Fintype ι] [Nonempty α]
    (P : BranchingProgram ι α) (hoa : IsOnceAppearance P)
    {s v : Fin P.size} (hreach : Reachable P.nodes s v) (x : ι → α) :
    ∃ x' : ι → α, (∀ i ∈ SubVars P.nodes v, x' i = x i) ∧
      ReachesOn P.nodes x' s v ∧ P.nodes.eval x' s = P.nodes.eval x v := by
  classical
  obtain ⟨w, hw⟩ := exists_reachesOn_of_reachable P hoa hreach
  obtain ⟨hsp, hev⟩ := reachesOn_splice P hoa (x := x) hw
  exact ⟨fun i => if i ∈ SubVars P.nodes v then x i else w i,
    fun i hi => by simp [hi], hsp, hev⟩

/-! ### Branching-program partial restriction (`restrictBP`) -/

/-- Simultaneously restrict a `BranchingProgram.Nodes` sequence under `fix : ι → Option Bool`,
redirecting fixed-variable nodes to their targets without duplicating unfixed query nodes. -/
@[expose] def restrictNodes {ι : Type*} (fix : ι → Option Bool) :
    {n : ℕ} → BranchingProgram.Nodes ι Bool n →
      BranchingProgram.Nodes ι Bool n × (Fin n → Fin n)
  | _, .empty => (.empty, Fin.elim0)
  | _, .node Q step =>
    let r := restrictNodes fix Q
    let Q' := r.1
    let tgt := r.2
    match step with
    | .sink b =>
      (.node Q' (.sink b), Fin.lastCases (Fin.last _) fun u => (tgt u).castSucc)
    | .branch i next =>
      match fix i with
      | some a =>
        (.node Q' (.sink false),
          Fin.lastCases ((tgt (next a)).castSucc) fun u => (tgt u).castSucc)
      | none =>
        (.node Q' (.branch i fun b => tgt (next b)),
          Fin.lastCases (Fin.last _) fun u => (tgt u).castSucc)

theorem restrictNodes_node_sink {ι : Type*} (fix : ι → Option Bool) {n : ℕ}
    (Q : BranchingProgram.Nodes ι Bool n) (b : Bool) :
    restrictNodes fix (.node Q (.sink b)) =
      (.node (restrictNodes fix Q).1 (.sink b),
        Fin.lastCases (Fin.last n) fun u => ((restrictNodes fix Q).2 u).castSucc) :=
  rfl

theorem restrictNodes_node_branch_some {ι : Type*} (fix : ι → Option Bool) {n : ℕ}
    (Q : BranchingProgram.Nodes ι Bool n) (i : ι) (next : Bool → Fin n) {a : Bool}
    (ha : fix i = some a) :
    restrictNodes fix (.node Q (.branch i next)) =
      (.node (restrictNodes fix Q).1 (.sink false),
        Fin.lastCases (((restrictNodes fix Q).2 (next a)).castSucc) fun u =>
          ((restrictNodes fix Q).2 u).castSucc) := by
  dsimp only [restrictNodes]; rw [ha]

theorem restrictNodes_node_branch_none {ι : Type*} (fix : ι → Option Bool) {n : ℕ}
    (Q : BranchingProgram.Nodes ι Bool n) (i : ι) (next : Bool → Fin n)
    (hnone : fix i = none) :
    restrictNodes fix (.node Q (.branch i next)) =
      (.node (restrictNodes fix Q).1 (.branch i fun b => (restrictNodes fix Q).2 (next b)),
        Fin.lastCases (Fin.last n) fun u => ((restrictNodes fix Q).2 u).castSucc) := by
  dsimp only [restrictNodes]; rw [hnone]

theorem restrictNodes_eval {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (v : Fin n) {x : ι → Bool},
      (∀ i b, fix i = some b → x i = b) →
      (restrictNodes fix Q).1.eval x ((restrictNodes fix Q).2 v) = Q.eval x v
  | _, .empty, v, _, _ => v.elim0
  | m + 1, .node Q step, v, x, hx => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b =>
        simp [restrictNodes, BranchingProgram.Nodes.eval_node_last_sink]
      | branch i next =>
        dsimp only [restrictNodes]
        cases hfix : fix i with
        | none =>
          simp only [Fin.lastCases_last, BranchingProgram.Nodes.eval_node_last_branch]
          exact restrictNodes_eval fix Q (next (x i)) hx
        | some a =>
          simp only [Fin.lastCases_last, BranchingProgram.Nodes.eval_node_castSucc,
            BranchingProgram.Nodes.eval_node_last_branch]
          rw [hx i a hfix]
          exact restrictNodes_eval fix Q (next a) hx
    | cast u =>
      cases step with
      | sink b =>
        simp only [restrictNodes, Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
        exact restrictNodes_eval fix Q u hx
      | branch i next =>
        dsimp only [restrictNodes]
        cases fix i with
        | none =>
          simp only [Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
          exact restrictNodes_eval fix Q u hx
        | some a =>
          simp only [Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
          exact restrictNodes_eval fix Q u hx

theorem queriesAt_restrictNodes {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (u : Fin n) (i : ι),
      QueriesAt (restrictNodes fix Q).1 u i → QueriesAt Q u i ∧ fix i = none
  | _, .empty, u, _, _ => u.elim0
  | _, .node Q step, u, i, hq => by
    obtain ⟨nu, hqu⟩ := hq
    induction u using Fin.lastCases with
    | last =>
      cases step with
      | sink b =>
        dsimp only [restrictNodes] at hqu
        rw [nodesStepLt_node_last] at hqu
        cases hqu
      | branch j next =>
        dsimp only [restrictNodes] at hqu
        cases hfix : fix j with
        | some a =>
          simp only [hfix] at hqu
          rw [nodesStepLt_node_last] at hqu
          cases hqu
        | none =>
          simp only [hfix] at hqu
          rw [nodesStepLt_node_last] at hqu
          cases hqu
          exact ⟨⟨next, nodesStepLt_node_last _ _⟩, hfix⟩
    | cast u' =>
      have ih : QueriesAt Q u' i ∧ fix i = none := by
        cases step with
        | sink b =>
          dsimp only [restrictNodes] at hqu
          rw [nodesStepLt_node_castSucc] at hqu
          exact queriesAt_restrictNodes fix Q u' i ⟨nu, hqu⟩
        | branch j next =>
          dsimp only [restrictNodes] at hqu
          cases hfix : fix j <;> simp only [hfix] at hqu <;>
            rw [nodesStepLt_node_castSucc] at hqu <;>
            exact queriesAt_restrictNodes fix Q u' i ⟨nu, hqu⟩
      exact ⟨⟨ih.1.choose, by rw [nodesStepLt_node_castSucc]; exact ih.1.choose_spec⟩, ih.2⟩

/-- Restrict a `BranchingProgram ι Bool` by fixing all variables with `fix i = some b` to `b`. -/
@[expose] def restrictBP {ι : Type*} (P : BranchingProgram ι Bool) (fix : ι → Option Bool) :
    BranchingProgram ι Bool where
  size := P.size
  nodes := (restrictNodes fix P.nodes).1
  start := (restrictNodes fix P.nodes).2 P.start

theorem eval_restrictBP {ι : Type*} (P : BranchingProgram ι Bool) (fix : ι → Option Bool)
    {x : ι → Bool} (hx : ∀ i b, fix i = some b → x i = b) :
    (restrictBP P fix).eval x = P.eval x :=
  restrictNodes_eval fix P.nodes P.start hx

theorem isOnceAppearance_restrictBP {ι : Type*} (P : BranchingProgram ι Bool)
    (fix : ι → Option Bool) (hoa : IsOnceAppearance P) :
    IsOnceAppearance (restrictBP P fix) := by
  intro u v i hu hv
  exact hoa u v i
    (queriesAt_restrictNodes fix P.nodes u i hu).1
    (queriesAt_restrictNodes fix P.nodes v i hv).1

/-- Fix all `x`-variables to `a`. -/
@[expose] def fixX (n : ℕ) (a : Bool) (v : Fin (3 * n)) : Option Bool :=
  if v.1 < n then some a else none

/-- Fix all `z`-variables to `a`. -/
@[expose] def fixZ (n : ℕ) (a : Bool) (v : Fin (3 * n)) : Option Bool :=
  if 2 * n ≤ v.1 then some a else none

@[simp] theorem fixX_xIdx (n : ℕ) (a : Bool) (i : Fin n) : fixX n a (xIdx i) = some a := by
  simp [fixX, xIdx, i.2]

@[simp] theorem fixX_yIdx (n : ℕ) (a : Bool) (i : Fin n) : fixX n a (yIdx i) = none := by
  dsimp [fixX, yIdx]
  split_ifs <;> [omega; rfl]

@[simp] theorem fixX_zIdx (n : ℕ) (a : Bool) (i : Fin n) : fixX n a (zIdx i) = none := by
  dsimp [fixX, zIdx]
  split_ifs <;> [omega; rfl]

@[simp] theorem fixZ_xIdx (n : ℕ) (a : Bool) (i : Fin n) : fixZ n a (xIdx i) = none := by
  dsimp [fixZ, xIdx]
  have hi := i.2
  split_ifs <;> [omega; rfl]

@[simp] theorem fixZ_yIdx (n : ℕ) (a : Bool) (i : Fin n) : fixZ n a (yIdx i) = none := by
  dsimp [fixZ, yIdx]
  have hi := i.2
  split_ifs <;> [omega; rfl]

@[simp] theorem fixZ_zIdx (n : ℕ) (a : Bool) (i : Fin n) : fixZ n a (zIdx i) = some a := by
  simp [fixZ, zIdx]

/-- Evaluate `restrictBP P (fixX n a)` on any input `(y, z)` by matching `P.eval` on `a^n`. -/
theorem eval_restrictX {n : ℕ} (P : BranchingProgram (Fin (3 * n)) Bool)
    (a : Bool) (w : BitString (3 * n)) :
    (restrictBP P (fixX n a)).eval w =
      P.eval (packXYZ' (fun _ => a) (unpackY' w) (unpackZ' w)) := by
  have hx : ∀ i b, fixX n a i = some b →
      packXYZ' (fun _ => a) (unpackY' w) (unpackZ' w) i = b := by
    intro i b hi
    rcases eq_xIdx_or_yIdx_or_zIdx i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp_all [fixX_xIdx, fixX_yIdx, fixX_zIdx]
  have hagree : ∀ v ∈ SubVars (restrictBP P (fixX n a)).nodes (restrictBP P (fixX n a)).start,
      w v = packXYZ' (fun _ => a) (unpackY' w) (unpackZ' w) v := by
    intro v hv
    obtain ⟨u, _, hqu⟩ := mem_subVars.mp hv
    have hfix := (queriesAt_restrictNodes (fixX n a) P.nodes u v hqu).2
    rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp at hfix
    · simp [unpackY']
    · simp [unpackZ']
  have heq := eval_eq_of_eq_on_subVars (restrictBP P (fixX n a)).nodes
    (restrictBP P (fixX n a)).start hagree
  exact heq.trans (eval_restrictBP P (fixX n a) hx)

/-- Evaluate `restrictBP P (fixZ n a)` on any input `(x, y)` by matching `P.eval` on `a^n`. -/
theorem eval_restrictZ {n : ℕ} (P : BranchingProgram (Fin (3 * n)) Bool)
    (a : Bool) (w : BitString (3 * n)) :
    (restrictBP P (fixZ n a)).eval w =
      P.eval (packXYZ' (unpackX' w) (unpackY' w) (fun _ => a)) := by
  have hz : ∀ i b, fixZ n a i = some b →
      packXYZ' (unpackX' w) (unpackY' w) (fun _ => a) i = b := by
    intro i b hi
    rcases eq_xIdx_or_yIdx_or_zIdx i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp_all [fixZ_xIdx, fixZ_yIdx, fixZ_zIdx]
  have hagree : ∀ v ∈ SubVars (restrictBP P (fixZ n a)).nodes (restrictBP P (fixZ n a)).start,
      w v = packXYZ' (unpackX' w) (unpackY' w) (fun _ => a) v := by
    intro v hv
    obtain ⟨u, _, hqu⟩ := mem_subVars.mp hv
    have hfix := (queriesAt_restrictNodes (fixZ n a) P.nodes u v hqu).2
    rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [unpackX']
    · simp [unpackY']
    · simp at hfix
  have heq := eval_eq_of_eq_on_subVars (restrictBP P (fixZ n a)).nodes
    (restrictBP P (fixZ n a)).start hagree
  exact heq.trans (eval_restrictBP P (fixZ n a) hz)

/-- Subdiagram of `P` rooted at node `v : Fin P.size`. -/
@[expose] def rerootBP {ι : Type*} (P : BranchingProgram ι Bool) (v : Fin P.size) :
    BranchingProgram ι Bool where
  size := P.size
  nodes := P.nodes
  start := v

theorem isOnceAppearance_rerootBP {ι : Type*} (P : BranchingProgram ι Bool) (v : Fin P.size)
    (hoa : IsOnceAppearance P) : IsOnceAppearance (rerootBP P v) :=
  hoa

/-- Also track that `restrictNodes` preserves node index (`= u` when unfixed) and `stepLt`. -/
theorem restrictNodes_tgt_le {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (v : Fin n),
      ((restrictNodes fix Q).2 v).1 ≤ v.1
  | _, .empty, v => v.elim0
  | m + 1, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [restrictNodes]
      | branch i next =>
        dsimp only [restrictNodes]
        cases fix i <;> simp only [Fin.lastCases_last]
        · exact le_rfl
        · refine (restrictNodes_tgt_le fix Q (next _)).trans ?_
          exact Nat.le_of_lt (next _).isLt
    | cast u =>
      cases step with
      | sink b =>
        simp only [restrictNodes, Fin.lastCases_castSucc, Fin.val_castSucc]
        exact restrictNodes_tgt_le fix Q u
      | branch i next =>
        dsimp only [restrictNodes]
        cases fix i <;>
          simp only [Fin.lastCases_castSucc, Fin.val_castSucc] <;>
          exact restrictNodes_tgt_le fix Q u

theorem queriesAt_restrictNodes_iff {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (u : Fin n) (i : ι),
      QueriesAt (restrictNodes fix Q).1 u i ↔ QueriesAt Q u i ∧ fix i = none
  | _, .empty, u, _ => u.elim0
  | _, .node Q step, u, i => by
    constructor
    · exact queriesAt_restrictNodes fix (.node Q step) u i
    · rintro ⟨⟨nu, hqu⟩, hfix⟩
      induction u using Fin.lastCases with
      | last =>
        rw [nodesStepLt_node_last] at hqu
        subst hqu
        dsimp only [restrictNodes]
        simp only [hfix]
        exact ⟨_, nodesStepLt_node_last _ _⟩
      | cast u' =>
        rw [nodesStepLt_node_castSucc] at hqu
        have ih := (queriesAt_restrictNodes_iff fix Q u' i).mpr ⟨⟨nu, hqu⟩, hfix⟩
        obtain ⟨nu', hqu'⟩ := ih
        refine ⟨nu', ?_⟩
        cases step with
        | sink _ => dsimp only [restrictNodes]; rw [nodesStepLt_node_castSucc]; exact hqu'
        | branch j _ =>
          dsimp only [restrictNodes]
          cases fix j <;> simp only [nodesStepLt_node_castSucc] <;> exact hqu'

theorem restrictNodes_tgt_eq_self_of_queriesAt {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {v : Fin n} {i : ι},
      QueriesAt Q v i → fix i = none → (restrictNodes fix Q).2 v = v
  | _, .empty, v, _, _, _ => v.elim0
  | _, .node Q step, v, i, ⟨nu, hqu⟩, hfix => by
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStepLt_node_last] at hqu
      subst hqu
      dsimp only [restrictNodes]
      simp [hfix]
    | cast u =>
      rw [nodesStepLt_node_castSucc] at hqu
      have ih := restrictNodes_tgt_eq_self_of_queriesAt fix Q ⟨nu, hqu⟩ hfix
      cases step with
      | sink _ => dsimp only [restrictNodes]; simp [ih]
      | branch j _ =>
        dsimp only [restrictNodes]
        cases fix j <;> simp [ih]

theorem restrictNodes_tgt_ne_imp {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {v : Fin n},
      (restrictNodes fix Q).2 v ≠ v →
      ∃ i a next, nodesStepLt Q v = .branch i next ∧ fix i = some a
  | _, .empty, v, _ => v.elim0
  | _, .node Q step, v, hne => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [restrictNodes] at hne
      | branch i next =>
        dsimp only [restrictNodes] at hne
        cases hfix : fix i with
        | none => simp [hfix] at hne
        | some a => exact ⟨i, a, next, nodesStepLt_node_last _ _, hfix⟩
    | cast u =>
      have hu : (restrictNodes fix Q).2 u ≠ u := by
        intro heq
        apply hne
        cases step with
        | sink _ => dsimp only [restrictNodes]; simp [heq]
        | branch j _ =>
          dsimp only [restrictNodes]
          cases fix j <;> simp [heq]
      obtain ⟨i, a, next, hstep, hfix⟩ := restrictNodes_tgt_ne_imp fix Q hu
      exact ⟨i, a, next, by rw [nodesStepLt_node_castSucc]; exact hstep, hfix⟩

theorem restrictNodes_branch_next {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {u : Fin n} {i i' : ι}
      {next : Bool → Fin u.1} {next' : Bool → Fin u.1},
      nodesStepLt Q u = .branch i next →
      nodesStepLt (restrictNodes fix Q).1 u = .branch i' next' →
      i' = i ∧ ∀ a : Bool,
        (next' a).castLE (Nat.le_of_lt u.isLt) =
          (restrictNodes fix Q).2 ((next a).castLE (Nat.le_of_lt u.isLt))
  | _, .empty, u, _, _, _, _, _, _ => u.elim0
  | _, .node Q step, u, i, i', next, next', hq, hqr => by
    induction u using Fin.lastCases with
    | last =>
      rw [nodesStepLt_node_last] at hq
      subst hq
      dsimp only [restrictNodes] at hqr
      cases hfix : fix i with
      | some a =>
        simp only [hfix] at hqr
        rw [nodesStepLt_node_last] at hqr
        cases hqr
      | none =>
        simp only [hfix] at hqr
        rw [nodesStepLt_node_last] at hqr
        cases hqr
        refine ⟨rfl, fun a => ?_⟩
        have hc : (next a).castLE (Nat.le_of_lt (Fin.last _).isLt) = (next a).castSucc :=
          Fin.ext rfl
        rw [hc]
        dsimp only [restrictNodes]
        simp only [hfix, Fin.lastCases_castSucc]
        exact Fin.ext rfl
    | cast u' =>
      rw [nodesStepLt_node_castSucc] at hq
      have hqr' : nodesStepLt (restrictNodes fix Q).1 u' = .branch i' next' := by
        cases step with
        | sink _ => dsimp only [restrictNodes] at hqr; rwa [nodesStepLt_node_castSucc] at hqr
        | branch j _ =>
          dsimp only [restrictNodes] at hqr
          cases hfix : fix j <;> simp only [hfix] at hqr <;> rwa [nodesStepLt_node_castSucc] at hqr
      obtain ⟨rfl, hsucc⟩ := restrictNodes_branch_next fix Q hq hqr'
      refine ⟨rfl, fun a => ?_⟩
      have ha := hsucc a
      have hc : (next a).castLE (Nat.le_of_lt u'.castSucc.isLt) =
          ((next a).castLE (Nat.le_of_lt u'.isLt)).castSucc := Fin.ext rfl
      rw [hc]
      cases step with
      | sink _ =>
        dsimp only [restrictNodes]
        simp only [Fin.lastCases_castSucc]
        exact Fin.ext (by simpa using congrArg Fin.val ha)
      | branch j _ =>
        dsimp only [restrictNodes]
        cases fix j <;> simp only [Fin.lastCases_castSucc] <;>
          exact Fin.ext (by simpa using congrArg Fin.val ha)

theorem reachesOn_restrictNodes {ι : Type*} (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {x : ι → Bool}
      (_hx : ∀ i b, fix i = some b → x i = b) {u v : Fin n},
      ReachesOn Q x u v →
      ReachesOn (restrictNodes fix Q).1 x
        ((restrictNodes fix Q).2 u) ((restrictNodes fix Q).2 v)
  | _, _, _, _, _, _, .refl v => ReachesOn.refl _
  | _, Q, x, hx, u, w, .step (i := i) (next := next) hqu hnext => by
    have ih := reachesOn_restrictNodes fix Q hx hnext
    cases hfix : fix i with
    | some b =>
      have hxb : x i = b := hx i b hfix
      have htgt_eq : ∀ {m : ℕ} (Q' : BranchingProgram.Nodes ι Bool m) (u' : Fin m)
          (next' : Bool → Fin u'.1),
          nodesStepLt Q' u' = .branch i next' →
          (restrictNodes fix Q').2 u' =
            (restrictNodes fix Q').2 ((next' (x i)).castLE (Nat.le_of_lt u'.isLt)) := by
        intro m Q' u' next' hq'
        induction Q' with
        | empty => exact u'.elim0
        | @node k Q'' step ihQ =>
          induction u' using Fin.lastCases with
          | last =>
            rw [nodesStepLt_node_last] at hq'
            subst hq'
            have hc : (next' (x i)).castLE (Nat.le_of_lt (Fin.last k).isLt) =
                (next' (x i)).castSucc := Fin.ext rfl
            rw [hc]
            dsimp only [restrictNodes]
            simp only [hfix, Fin.lastCases_last, Fin.lastCases_castSucc, hxb]
          | cast u'' =>
            rw [nodesStepLt_node_castSucc] at hq'
            have hsub := ihQ u'' next' hq'
            have hc : (next' (x i)).castLE (Nat.le_of_lt u''.castSucc.isLt) =
                ((next' (x i)).castLE (Nat.le_of_lt u''.isLt)).castSucc := Fin.ext rfl
            rw [hc]
            cases step with
            | sink _ =>
              dsimp only [restrictNodes]
              simp only [Fin.lastCases_castSucc]
              exact congrArg Fin.castSucc hsub
            | branch j _ =>
              dsimp only [restrictNodes]
              cases fix j <;> simp only [Fin.lastCases_castSucc] <;>
                exact congrArg Fin.castSucc hsub
      rw [htgt_eq Q u next hqu]
      exact ih
    | none =>
      have hqr : ∃ next',
          nodesStepLt (restrictNodes fix Q).1 ((restrictNodes fix Q).2 u) = .branch i next' ∧
          ((next' (x i)).castLE (Nat.le_of_lt ((restrictNodes fix Q).2 u).isLt) =
            (restrictNodes fix Q).2 ((next (x i)).castLE (Nat.le_of_lt u.isLt))) := by
        have hself := restrictNodes_tgt_eq_self_of_queriesAt fix Q ⟨next, hqu⟩ hfix
        rw [hself]
        obtain ⟨next', hnext'⟩ :=
          (queriesAt_restrictNodes_iff fix Q u i).mpr ⟨⟨next, hqu⟩, hfix⟩
        obtain ⟨_, hbr⟩ := restrictNodes_branch_next fix Q hqu hnext'
        exact ⟨next', hnext', hbr (x i)⟩
      obtain ⟨next', hnext', hstep⟩ := hqr
      refine ReachesOn.step hnext' ?_
      rw [hstep]
      exact ih

theorem queryVars_restrictNodes_subset {ι : Type*} [DecidableEq ι] (fix : ι → Option Bool) :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) {i : ι},
      i ∈ queryVars (restrictNodes fix Q).1 → i ∈ queryVars Q ∧ fix i = none := by
  intro n Q i hi
  obtain ⟨u, hu⟩ := (mem_queryVars_iff _).mp hi
  obtain ⟨hqu, hfix⟩ := queriesAt_restrictNodes fix Q u i hu
  exact ⟨(mem_queryVars_iff _).mpr ⟨u, hqu⟩, hfix⟩

end Reachability

end

end Papers.lipics_itcs_2025_54
