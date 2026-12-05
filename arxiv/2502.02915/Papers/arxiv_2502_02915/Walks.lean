module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.ZModTwoChains

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

/-!
# Closed Walks, Circuits, Eulerian Cycles, and Homological Counting Functions

Walks and circuits on finite Serre graphs: closed walks (`ClosedWalk`), non-backtracking tail-free
circuits (`Circuit`), walk abelianization (`walkAb`), undirected and directed Eulerian circuits
and cycles (`EulerianCircuit`, `EulerianCycle`, `ec`, `DirectedEulerianCircuit`,
`DirectedEulerianCycle`, `ecDir`), and homological counting functions `circuitCount`,
`closedWalkCount`, `circuitCountFull`, and `closedWalkCountFull` (`D:count-function`).

## Main declarations

* `ClosedWalk`, `ClosedWalk.ext`, `ClosedWalk.ext_of_pos`, `ClosedWalk.rotate`,
  `ClosedWalk.reverse`, `card_closedWalk_zero`: closed walks of length `l` with rotation and
  reversal.
* `Circuit`, `Circuit.ext`, `Circuit.rotate`, `Circuit.reverse`, `isEmpty_circuit_zero`:
  non-backtracking tail-free circuits of positive length.
* `walkAb`, `walkAb_def`, `walkAb_toList`, `walkAb_rotate`, `walkAb_reverse`,
  `walkAb_closedWalk_mem_homology₁`: abelianization of walks into `Homology₁ Γ ℤ`.
* `EulerianCircuit`, `DirectedEulerianCircuit`, `EulerianCycle`, `ec`, `ec_def`,
  `DirectedEulerianCycle`, `ecDir`, `ecDir_def`, `card_eulerianCircuit_eq_card_mul_ec`,
  `card_directedEulerianCircuit_eq_card_mul_ecDir`: Eulerian circuits and cyclic-equivalence
  counts.
* `circuitCount`, `closedWalkCount`, `circuitCountFull`, `closedWalkCountFull`,
  `circuitCount_coTree_eq`, `closedWalkCount_coTree_eq`,
  `circuitCountFull_eq_zero_of_notMem_homology₁`,
  `closedWalkCountFull_eq_zero_of_notMem_homology₁`: homological circuit/walk counting functions
  and vanishing outside `H₁(Γ, ℤ/tℤ)`.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 1 & Section 2.1: `ClosedWalk`, `Circuit`, `walkAb`, `walkAb_closedWalk_mem_homology₁`.
* Section 3 (`\label{D:count-function}` and unlabelled lemma at line 267): `circuitCount`,
  `closedWalkCount`, `circuitCountFull`, `closedWalkCountFull`, `circuitCount_coTree_eq`,
  `closedWalkCount_coTree_eq`, `circuitCountFull_eq_zero_of_notMem_homology₁`,
  `closedWalkCountFull_eq_zero_of_notMem_homology₁`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02915

open Finset TauCeti TauCeti.SerreGraph

private def finShift {l : ℕ} (hl : 0 < l) (k : ℕ) (i : Fin l) : Fin l :=
  ⟨(i.1 + k) % l, Nat.mod_lt _ hl⟩

private theorem finShift_zero {l : ℕ} (hl : 0 < l) (i : Fin l) : finShift hl 0 i = i :=
  Fin.ext (by simp [finShift, Nat.mod_eq_of_lt i.2])

private theorem finShift_add {l : ℕ} (hl : 0 < l) (j k : ℕ) (i : Fin l) :
    finShift hl k (finShift hl j i) = finShift hl (j + k) i :=
  Fin.ext (by simp only [finShift]; rw [Nat.mod_add_mod, add_assoc])

private theorem finShift_mod {l : ℕ} (hl : 0 < l) (k : ℕ) (i : Fin l) :
    finShift hl (k % l) i = finShift hl k i :=
  Fin.ext (by simp [finShift, Nat.add_mod])

private theorem finShift_last_add_one {l : ℕ} (hl : 0 < l) (k : ℕ) :
    finShift hl 1 (finShift hl k ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩) =
      finShift hl k ⟨0, hl⟩ :=
  Fin.ext (by
    simp only [finShift, zero_add]
    rw [Nat.mod_add_mod, show l - 1 + k + 1 = l + k by omega, Nat.add_mod, Nat.mod_self,
      zero_add, Nat.mod_mod])

private theorem finShift_lt_add_one {l : ℕ} (hl : 0 < l) {i : ℕ} (hi : i + 1 < l) (k : ℕ) :
    finShift hl 1 (finShift hl k ⟨i, Nat.lt_of_succ_lt hi⟩) = finShift hl k ⟨i + 1, hi⟩ :=
  Fin.ext (by
    simp only [finShift]
    rw [Nat.mod_add_mod, show i + k + 1 = i + 1 + k by omega])

private theorem finShift_cast {l : ℕ} [NeZero l] (k : ℕ) (i : Fin l) :
    finShift (Nat.pos_of_ne_zero (NeZero.ne l)) k i = i + Fin.ofNat l k :=
  Fin.ext (by simp [finShift, Fin.val_add, Fin.ofNat, Nat.add_mod])

private def finShiftEquiv {l : ℕ} (hl : 0 < l) (k : ℕ) : Fin l ≃ Fin l :=
  let _ : NeZero l := ⟨Nat.ne_of_gt hl⟩
  Equiv.addRight (Fin.ofNat l k)

private theorem finShiftEquiv_apply {l : ℕ} (hl : 0 < l) (k : ℕ) (i : Fin l) :
    finShiftEquiv hl k i = finShift hl k i := by
  let _ : NeZero l := ⟨Nat.ne_of_gt hl⟩
  exact Fin.ext (by simp [finShiftEquiv, finShift, Fin.val_add, Fin.ofNat, Nat.add_mod])

/-- A closed walk of length `l` on `Γ`, with base vertex `base` and dart sequence `darts`. -/
structure ClosedWalk (Γ : SerreGraph) (l : ℕ) where
  /-- The base vertex where the closed walk starts and ends. -/
  base : Γ.V
  /-- The ordered tuple of `l` traversed darts. -/
  darts : Fin l → Γ.E
  /-- When `0 < l`, the first dart leaves `base`. -/
  src_zero : ∀ h : 0 < l, Γ.src (darts ⟨0, h⟩) = base
  /-- When `0 < l`, the last dart returns to `base`. -/
  tgt_last : ∀ h : 0 < l, Γ.tgt (darts ⟨l - 1, Nat.sub_lt h Nat.zero_lt_one⟩) = base
  /-- Consecutive darts meet head-to-tail. -/
  step : ∀ (i : ℕ) (hi : i + 1 < l),
    Γ.tgt (darts ⟨i, Nat.lt_of_succ_lt hi⟩) = Γ.src (darts ⟨i + 1, hi⟩)

/-- Extensionality for `ClosedWalk Γ l`. -/
@[ext]
theorem ClosedWalk.ext {Γ : SerreGraph} {l : ℕ} {w₁ w₂ : ClosedWalk Γ l}
    (hbase : w₁.base = w₂.base) (hdarts : w₁.darts = w₂.darts) : w₁ = w₂ := by
  cases w₁; cases w₂; cases hbase; cases hdarts; rfl

/-- For positive length `0 < l`, a closed walk is uniquely determined by its dart tuple. -/
theorem ClosedWalk.ext_of_pos {Γ : SerreGraph} {l : ℕ} (hl : 0 < l)
    {w₁ w₂ : ClosedWalk Γ l} (hdarts : w₁.darts = w₂.darts) : w₁ = w₂ :=
  ClosedWalk.ext (by rw [← w₁.src_zero hl, ← w₂.src_zero hl, hdarts]) hdarts

/-- Transport a closed walk across a length equality. -/
def ClosedWalk.castLength {Γ : SerreGraph} {l l' : ℕ} (h : l = l') (w : ClosedWalk Γ l) :
    ClosedWalk Γ l' :=
  h ▸ w

private theorem ClosedWalk.tgt_finShift {Γ : SerreGraph} {l : ℕ} (hl : 0 < l)
    (w : ClosedWalk Γ l) (i : Fin l) :
    Γ.tgt (w.darts i) = Γ.src (w.darts (finShift hl 1 i)) := by
  by_cases hi : i.1 + 1 < l
  · have h1 : finShift hl 1 i = ⟨i.1 + 1, hi⟩ :=
      Fin.ext (by simp [finShift, Nat.mod_eq_of_lt hi])
    rw [h1]; exact w.step i.1 hi
  · have hi_lt : i.1 < l := i.2
    have hi_eq : i = ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
    have h1 : finShift hl 1 ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ = ⟨0, hl⟩ := by
      simpa [finShift_zero] using finShift_last_add_one hl 0
    rw [hi_eq, h1, w.tgt_last hl, w.src_zero hl]

/-- In a closed walk of positive length, every dart's target equals the next cyclic dart's
source. -/
theorem ClosedWalk.tgt_step_fin {Γ : SerreGraph} {l : ℕ} [NeZero l]
    (w : ClosedWalk Γ l) (i : Fin l) : Γ.tgt (w.darts i) = Γ.src (w.darts (i + 1)) := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [show i + 1 = finShift hl 1 i from by simp [finShift_cast]; rfl]
  exact w.tgt_finShift hl i

/-- For positive length `0 < l`, the base vertex equals `Γ.src (w.darts 0)`. -/
theorem ClosedWalk.src_zero_fin {Γ : SerreGraph} {l : ℕ} [NeZero l] (w : ClosedWalk Γ l) :
    Γ.src (w.darts 0) = w.base :=
  w.src_zero (Nat.pos_of_ne_zero (NeZero.ne l))

/-- The underlying dart list of a closed walk. -/
@[expose] def ClosedWalk.toList {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) : List Γ.E :=
  List.ofFn w.darts

/-- Unfolding characterization of `ClosedWalk.toList`. -/
theorem ClosedWalk.toList_def {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) :
    w.toList = List.ofFn w.darts := (rfl)

@[simp]
theorem ClosedWalk.toList_length {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) :
    w.toList.length = l :=
  List.length_ofFn

@[simp]
theorem ClosedWalk.toList_castLength {Γ : SerreGraph} {l l' : ℕ} (h : l = l')
    (w : ClosedWalk Γ l) : (w.castLength h).toList = w.toList := by
  subst h; rfl

/-- Cyclic rotation of a closed walk by `k` steps. -/
def ClosedWalk.rotate {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) (k : ℕ) :
    ClosedWalk Γ l :=
  if hl : 0 < l then
    let d : Fin l → Γ.E := fun i => w.darts (finShift hl k i)
    { base := Γ.src (d ⟨0, hl⟩)
      darts := d
      src_zero := fun _ => rfl
      tgt_last := fun _ => by
        simpa [d, finShift_last_add_one hl k] using
          w.tgt_finShift hl (finShift hl k ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩)
      step := fun i hi => by
        simpa [d, finShift_lt_add_one hl hi k] using
          w.tgt_finShift hl (finShift hl k ⟨i, Nat.lt_of_succ_lt hi⟩) }
  else w

private theorem ClosedWalk.rotate_darts_finShift {Γ : SerreGraph} {l : ℕ} (hl : 0 < l)
    (w : ClosedWalk Γ l) (k : ℕ) (i : Fin l) :
    (w.rotate k).darts i = w.darts (finShift hl k i) := by
  simp [ClosedWalk.rotate, hl]

@[simp]
theorem ClosedWalk.rotate_darts {Γ : SerreGraph} {l : ℕ} [NeZero l] (w : ClosedWalk Γ l)
    (k : ℕ) (i : Fin l) : (w.rotate k).darts i = w.darts (i + Fin.ofNat l k) := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [w.rotate_darts_finShift hl, finShift_cast]

@[simp]
theorem ClosedWalk.rotate_zero {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) :
    w.rotate 0 = w := by
  by_cases hl : 0 < l
  · refine ClosedWalk.ext_of_pos hl (funext fun i => ?_)
    rw [w.rotate_darts_finShift hl, finShift_zero]
  · simp [ClosedWalk.rotate, hl]

theorem ClosedWalk.rotate_add {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) (j k : ℕ) :
    (w.rotate j).rotate k = w.rotate (j + k) := by
  by_cases hl : 0 < l
  · refine ClosedWalk.ext_of_pos hl (funext fun i => ?_)
    rw [(w.rotate j).rotate_darts_finShift hl, w.rotate_darts_finShift hl,
      w.rotate_darts_finShift hl, finShift_add, Nat.add_comm k j]
  · simp [ClosedWalk.rotate, hl]

private theorem ClosedWalk.rotate_mod {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) (k : ℕ) :
    w.rotate (k % l) = w.rotate k := by
  by_cases hl : 0 < l
  · refine ClosedWalk.ext_of_pos hl (funext fun i => ?_)
    rw [w.rotate_darts_finShift hl, w.rotate_darts_finShift hl, finShift_mod]
  · have hl0 : l = 0 := by omega
    subst hl0; simp

/-- Reversal of a closed walk, traversing each dart in reverse order and orientation. -/
def ClosedWalk.reverse {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) :
    ClosedWalk Γ l :=
  if hl : 0 < l then
    { base := w.base
      darts := fun i => Γ.rev (w.darts ⟨l - 1 - i.1, by omega⟩)
      src_zero := fun _ => by simp only [Nat.sub_zero, Γ.src_rev]; exact w.tgt_last hl
      tgt_last := fun _ => by simp only [Nat.sub_self, Γ.tgt_rev]; exact w.src_zero hl
      step := fun i hi => by
        simp only [Γ.tgt_rev, Γ.src_rev]
        have hs := (w.step (l - 1 - (i + 1)) (by omega)).symm
        convert hs using 3; ext; simp only; omega }
  else w

private theorem ClosedWalk.reverse_darts_of_pos {Γ : SerreGraph} {l : ℕ} (hl : 0 < l)
    (w : ClosedWalk Γ l) (i : Fin l) :
    w.reverse.darts i = Γ.rev (w.darts ⟨l - 1 - i.1, by omega⟩) := by
  simp [ClosedWalk.reverse, hl]

@[simp]
theorem ClosedWalk.reverse_reverse {Γ : SerreGraph} {l : ℕ} (w : ClosedWalk Γ l) :
    w.reverse.reverse = w := by
  by_cases hl : 0 < l
  · refine ClosedWalk.ext (by simp [ClosedWalk.reverse, hl]) (funext fun i => ?_)
    rw [w.reverse.reverse_darts_of_pos hl, w.reverse_darts_of_pos hl, Γ.rev_rev]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · simp [ClosedWalk.reverse, hl]

instance ClosedWalk.instDecidableEq (Γ : SerreGraph) (l : ℕ) [DecidableEq Γ.V]
    [DecidableEq Γ.E] : DecidableEq (ClosedWalk Γ l) :=
  fun w₁ w₂ => decidable_of_iff (w₁.base = w₂.base ∧ w₁.darts = w₂.darts)
    ⟨fun ⟨hb, hd⟩ => ClosedWalk.ext hb hd, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance ClosedWalk.instFintype (Γ : SerreGraph) (l : ℕ) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] : Fintype (ClosedWalk Γ l) :=
  let P (p : Γ.V × (Fin l → Γ.E)) : Prop :=
    (∀ h : 0 < l, Γ.src (p.2 ⟨0, h⟩) = p.1) ∧
      (∀ h : 0 < l, Γ.tgt (p.2 ⟨l - 1, Nat.sub_lt h Nat.zero_lt_one⟩) = p.1) ∧
      (∀ i : Fin l, ∀ hi : i.1 + 1 < l,
        Γ.tgt (p.2 ⟨i.1, Nat.lt_of_succ_lt hi⟩) = Γ.src (p.2 ⟨i.1 + 1, hi⟩))
  let e : ClosedWalk Γ l ≃ {p : Γ.V × (Fin l → Γ.E) // P p} :=
    ⟨fun w => ⟨(w.base, w.darts), w.src_zero, w.tgt_last, fun i hi => w.step i.1 hi⟩,
      fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, fun i hi => p.2.2.2 ⟨i, by omega⟩ hi⟩,
      fun _ => rfl, fun _ => rfl⟩
  Fintype.ofEquiv _ e.symm

/-- Length-zero closed walks correspond bijectively to vertices of `Γ`. -/
theorem card_closedWalk_zero (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] :
    Fintype.card (ClosedWalk Γ 0) = Fintype.card Γ.V :=
  Fintype.card_congr
    { toFun := fun w => w.base
      invFun := fun v =>
        { base := v, darts := Fin.elim0, src_zero := fun h => absurd h (Nat.not_lt_zero 0),
          tgt_last := fun h => absurd h (Nat.not_lt_zero 0),
          step := fun _ h => absurd h (Nat.not_lt_zero _) }
      left_inv := fun _ => ClosedWalk.ext rfl (funext fun i => Fin.elim0 i)
      right_inv := fun _ => rfl }

/-- A circuit of length `l` on `Γ`: a positive-length closed walk with no backtracks or tail. -/
structure Circuit (Γ : SerreGraph) (l : ℕ) extends ClosedWalk Γ l where
  /-- Every circuit has positive length `1 ≤ l`. -/
  pos_length : 0 < l
  /-- No consecutive darts are mutually reverse. -/
  no_backtrack : ∀ (i : ℕ) (hi : i + 1 < l),
    darts ⟨i + 1, hi⟩ ≠ Γ.rev (darts ⟨i, Nat.lt_of_succ_lt hi⟩)
  /-- The last and first darts are not mutually reverse. -/
  no_tail : darts ⟨0, pos_length⟩ ≠ Γ.rev (darts ⟨l - 1, Nat.sub_lt pos_length Nat.zero_lt_one⟩)

/-- Extensionality for `Circuit Γ l`. -/
@[ext]
theorem Circuit.ext {Γ : SerreGraph} {l : ℕ} {c₁ c₂ : Circuit Γ l}
    (hdarts : c₁.darts = c₂.darts) : c₁ = c₂ := by
  have hcw := ClosedWalk.ext_of_pos c₁.pos_length hdarts
  cases c₁; cases c₂; simp only at hcw; cases hcw; rfl

private theorem Circuit.no_backtrack_finShift {Γ : SerreGraph} {l : ℕ} (c : Circuit Γ l)
    (i : Fin l) : c.darts (finShift c.pos_length 1 i) ≠ Γ.rev (c.darts i) := by
  by_cases hi : i.1 + 1 < l
  · have h1 : finShift c.pos_length 1 i = ⟨i.1 + 1, hi⟩ :=
      Fin.ext (by simp [finShift, Nat.mod_eq_of_lt hi])
    rw [h1]; exact c.no_backtrack i.1 hi
  · have hi_lt : i.1 < l := i.2
    have hi_eq : i = ⟨l - 1, Nat.sub_lt c.pos_length Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp only; omega)
    have h1 : finShift c.pos_length 1 ⟨l - 1, Nat.sub_lt c.pos_length Nat.zero_lt_one⟩ =
        ⟨0, c.pos_length⟩ := by
      simpa [finShift_zero] using finShift_last_add_one c.pos_length 0
    rw [hi_eq, h1]; exact c.no_tail

/-- In a circuit, no dart is followed cyclically by its reverse. -/
theorem Circuit.no_backtrack_fin {Γ : SerreGraph} {l : ℕ} [NeZero l] (c : Circuit Γ l)
    (i : Fin l) : c.darts (i + 1) ≠ Γ.rev (c.darts i) := by
  rw [show i + 1 = finShift c.pos_length 1 i from by simp [finShift_cast]; rfl]
  exact c.no_backtrack_finShift i

/-- Cyclic rotation of a circuit by `k` steps. -/
def Circuit.rotate {Γ : SerreGraph} {l : ℕ} (c : Circuit Γ l) (k : ℕ) : Circuit Γ l where
  toClosedWalk := c.toClosedWalk.rotate k
  pos_length := c.pos_length
  no_backtrack i hi := by
    rw [c.toClosedWalk.rotate_darts_finShift c.pos_length,
      c.toClosedWalk.rotate_darts_finShift c.pos_length, ← finShift_lt_add_one c.pos_length hi k]
    exact c.no_backtrack_finShift _
  no_tail := by
    rw [c.toClosedWalk.rotate_darts_finShift c.pos_length,
      c.toClosedWalk.rotate_darts_finShift c.pos_length, ← finShift_last_add_one c.pos_length k]
    exact c.no_backtrack_finShift _

/-- Reversal of a circuit. -/
def Circuit.reverse {Γ : SerreGraph} {l : ℕ} (c : Circuit Γ l) : Circuit Γ l where
  toClosedWalk := c.toClosedWalk.reverse
  pos_length := c.pos_length
  no_backtrack i hi := by
    have hl := c.pos_length
    rw [c.toClosedWalk.reverse_darts_of_pos hl, c.toClosedWalk.reverse_darts_of_pos hl, Γ.rev_rev]
    intro h; apply c.no_backtrack (l - 1 - (i + 1)) (by omega)
    have h1 : (⟨l - 1 - (i + 1) + 1, by omega⟩ : Fin l) = ⟨l - 1 - i, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1]; exact h.symm
  no_tail := by
    have hl := c.pos_length
    rw [c.toClosedWalk.reverse_darts_of_pos hl, c.toClosedWalk.reverse_darts_of_pos hl, Γ.rev_rev]
    intro h; apply c.no_tail
    have h1 : (⟨l - 1 - 0, by omega⟩ : Fin l) = ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨l - 1 - (l - 1), by omega⟩ : Fin l) = ⟨0, hl⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1, h2] at h; exact h.symm

@[simp]
theorem Circuit.reverse_reverse {Γ : SerreGraph} {l : ℕ} (c : Circuit Γ l) :
    c.reverse.reverse = c :=
  Circuit.ext (by
    have h := c.toClosedWalk.reverse_reverse
    exact congrArg ClosedWalk.darts h)

@[simp]
theorem Circuit.reverse_toClosedWalk {Γ : SerreGraph} {l : ℕ} (c : Circuit Γ l) :
    c.reverse.toClosedWalk = c.toClosedWalk.reverse := (rfl)

instance Circuit.instDecidableEq (Γ : SerreGraph) (l : ℕ) [DecidableEq Γ.E] :
    DecidableEq (Circuit Γ l) :=
  fun c₁ c₂ => decidable_of_iff (c₁.darts = c₂.darts) ⟨Circuit.ext, fun h => by subst h; rfl⟩

instance Circuit.instFintype (Γ : SerreGraph) (l : ℕ) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] : Fintype (Circuit Γ l) :=
  let P (w : ClosedWalk Γ l) : Prop :=
    0 < l ∧
      (∀ i : Fin l, ∀ hi : i.1 + 1 < l,
        w.darts ⟨i.1 + 1, hi⟩ ≠ Γ.rev (w.darts ⟨i.1, Nat.lt_of_succ_lt hi⟩)) ∧
      (∀ h : 0 < l,
        w.darts ⟨0, h⟩ ≠ Γ.rev (w.darts ⟨l - 1, Nat.sub_lt h Nat.zero_lt_one⟩))
  let e : Circuit Γ l ≃ {w : ClosedWalk Γ l // P w} :=
    ⟨fun c => ⟨c.toClosedWalk, c.pos_length, fun i hi => c.no_backtrack i.1 hi,
        fun _ => c.no_tail⟩,
      fun p => ⟨p.1, p.2.1, fun i hi => p.2.2.1 ⟨i, by omega⟩ hi, p.2.2.2 p.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  Fintype.ofEquiv _ e.symm

/-- There are no circuits of length zero. -/
theorem isEmpty_circuit_zero (Γ : SerreGraph) : IsEmpty (Circuit Γ 0) :=
  ⟨fun c => Nat.not_lt_zero 0 c.pos_length⟩

/-- The abelianization `cs^{\ab}` of a dart list in `Chain₁ Γ ℤ`. -/
def walkAb (Γ : SerreGraph) [DecidableEq Γ.E] (cs : List Γ.E) : Chain₁ Γ ℤ :=
  (cs.map (dartChain Γ ℤ)).sum

/-- Unfolding characterization of `walkAb`. -/
theorem walkAb_def (Γ : SerreGraph) [DecidableEq Γ.E] (cs : List Γ.E) :
    walkAb Γ cs = (cs.map (dartChain Γ ℤ)).sum := (rfl)

@[simp]
theorem walkAb_toList (Γ : SerreGraph) [DecidableEq Γ.E] {l : ℕ} (w : ClosedWalk Γ l) :
    walkAb Γ w.toList = ∑ i : Fin l, dartChain Γ ℤ (w.darts i) := by
  rw [walkAb_def, ClosedWalk.toList, List.map_ofFn, List.sum_ofFn]; rfl

theorem walkAb_rotate (Γ : SerreGraph) [DecidableEq Γ.E] {l : ℕ} (w : ClosedWalk Γ l)
    (k : ℕ) : walkAb Γ (w.rotate k).toList = walkAb Γ w.toList := by
  by_cases hl : 0 < l
  · rw [walkAb_toList, walkAb_toList]
    refine Fintype.sum_equiv (finShiftEquiv hl k) _ _ fun i => ?_
    rw [w.rotate_darts_finShift hl, finShiftEquiv_apply]
  · simp [ClosedWalk.rotate, hl]

theorem walkAb_reverse (Γ : SerreGraph) [DecidableEq Γ.E] {l : ℕ} (w : ClosedWalk Γ l) :
    walkAb Γ w.reverse.toList = -walkAb Γ w.toList := by
  by_cases hl : 0 < l
  · rw [walkAb_toList, walkAb_toList, ← Finset.sum_neg_distrib]
    let φ : Fin l ≃ Fin l :=
      ⟨fun i => ⟨l - 1 - i.1, by omega⟩, fun i => ⟨l - 1 - i.1, by omega⟩,
        fun _ => Fin.ext (by dsimp; omega), fun _ => Fin.ext (by dsimp; omega)⟩
    refine Fintype.sum_equiv φ _ _ fun i => ?_
    rw [w.reverse_darts_of_pos hl, dartChain_rev]; rfl
  · have hl0 : l = 0 := by omega
    subst hl0; simp

/-- The abelianization of every closed walk belongs to `Homology₁ Γ ℤ`. -/
theorem walkAb_closedWalk_mem_homology₁ (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [DecidableEq Γ.V] {l : ℕ} (w : ClosedWalk Γ l) :
    walkAb Γ w.toList ∈ Homology₁ Γ ℤ := by
  rw [mem_homology₁_iff_boundary₁, walkAb_toList, map_sum]
  by_cases hl : 0 < l
  · let _ : NeZero l := ⟨Nat.ne_of_gt hl⟩
    simp only [boundary₁_dartChain, Finset.sum_sub_distrib, sub_eq_zero]
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin l)) _ _ fun i => ?_
    rw [w.tgt_step_fin i]; rfl
  · have hl0 : l = 0 := by omega
    subst hl0; simp

/-- An Eulerian circuit on `Γ`: a closed walk of length `m` traversing each undirected edge
once. -/
structure EulerianCircuit (Γ : SerreGraph) [Fintype Γ.Edge]
    extends ClosedWalk Γ (Fintype.card Γ.Edge) where
  /-- Every undirected edge is traversed by a unique step of the circuit. -/
  bijective_edge : Function.Bijective fun i => Γ.edge (darts i)

/-- Extensionality for `EulerianCircuit Γ`. -/
@[ext]
theorem EulerianCircuit.ext (Γ : SerreGraph) [Fintype Γ.Edge] {c₁ c₂ : EulerianCircuit Γ}
    (hbase : c₁.base = c₂.base) (hdarts : c₁.darts = c₂.darts) : c₁ = c₂ := by
  have hcw := ClosedWalk.ext hbase hdarts
  cases c₁; cases c₂; simp only at hcw; cases hcw; rfl

instance EulerianCircuit.instDecidableEq (Γ : SerreGraph) [Fintype Γ.Edge] [DecidableEq Γ.V]
    [DecidableEq Γ.E] : DecidableEq (EulerianCircuit Γ) :=
  fun c₁ c₂ => decidable_of_iff (c₁.base = c₂.base ∧ c₁.darts = c₂.darts)
    ⟨fun ⟨hb, hd⟩ => EulerianCircuit.ext Γ hb hd, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

noncomputable instance EulerianCircuit.instFintype (Γ : SerreGraph) [Fintype Γ.V]
    [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V] :
    Fintype (EulerianCircuit Γ) := by
  classical
  let e : EulerianCircuit Γ ≃ {w : ClosedWalk Γ (Fintype.card Γ.Edge) //
      Function.Bijective fun i => Γ.edge (w.darts i)} :=
    ⟨fun c => ⟨c.toClosedWalk, c.bijective_edge⟩, fun p => ⟨p.1, p.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Fintype.ofEquiv _ e.symm

/-- Every undirected edge occurs with count `1` in the edge list of an Eulerian circuit. -/
theorem eulerianCircuit_count_edge (Γ : SerreGraph) [Fintype Γ.Edge] [DecidableEq Γ.Edge]
    (c : EulerianCircuit Γ) (q : Γ.Edge) :
    (c.toList.map Γ.edge).count q = 1 := by
  have hlist : c.toList.map Γ.edge = List.ofFn fun i => Γ.edge (c.darts i) := by
    rw [ClosedWalk.toList, List.map_ofFn]; rfl
  have hnodup : (List.ofFn fun i => Γ.edge (c.darts i)).Nodup :=
    List.nodup_ofFn.mpr c.bijective_edge.injective
  have hmem : q ∈ List.ofFn fun i => Γ.edge (c.darts i) :=
    List.mem_ofFn.mpr (c.bijective_edge.surjective q)
  rw [hlist, hnodup.count (a := q), ite_eq_left hmem]

/-- A closed walk of length `m` is an Eulerian circuit iff every undirected edge has count `1`. -/
theorem eulerianCircuit_iff_count_eq_one (Γ : SerreGraph) [Fintype Γ.Edge] [DecidableEq Γ.Edge]
    (w : ClosedWalk Γ (Fintype.card Γ.Edge)) :
    Function.Bijective (fun i => Γ.edge (w.darts i)) ↔
      ∀ q : Γ.Edge, (w.toList.map Γ.edge).count q = 1 := by
  refine ⟨fun h q => eulerianCircuit_count_edge Γ ⟨w, h⟩ q, fun hcnt => ?_⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun q => ?_, Fintype.card_fin _⟩
  have hmem : q ∈ w.toList.map Γ.edge := List.count_pos_iff.mp (by rw [hcnt q]; omega)
  rwa [ClosedWalk.toList, List.map_ofFn, List.mem_ofFn] at hmem

/-- Every Eulerian circuit on a graph with `1 ≤ Fintype.card Γ.Edge` is a circuit. -/
@[expose] def EulerianCircuit.toCircuit (Γ : SerreGraph) [Fintype Γ.Edge]
    (hm : 0 < Fintype.card Γ.Edge) (c : EulerianCircuit Γ) :
    Circuit Γ (Fintype.card Γ.Edge) where
  toClosedWalk := c.toClosedWalk
  pos_length := hm
  no_backtrack i hi hrev := by
    have heq : (⟨i + 1, hi⟩ : Fin (Fintype.card Γ.Edge)) = ⟨i, Nat.lt_of_succ_lt hi⟩ :=
      c.bijective_edge.injective (by rw [hrev, Γ.edge_rev])
    have hval : i + 1 = i := congrArg Fin.val heq
    omega
  no_tail hrev := by
    have heq : (⟨0, hm⟩ : Fin (Fintype.card Γ.Edge)) =
        ⟨Fintype.card Γ.Edge - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
      c.bijective_edge.injective (by rw [hrev, Γ.edge_rev])
    have hval : 0 = Fintype.card Γ.Edge - 1 := congrArg Fin.val heq
    by_cases hm1 : Fintype.card Γ.Edge = 1
    · have h0 : (⟨0, hm⟩ : Fin (Fintype.card Γ.Edge)) =
          ⟨Fintype.card Γ.Edge - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [← h0] at hrev; exact Γ.rev_ne _ hrev.symm
    · omega

/-- Cyclic rotation of an Eulerian circuit. -/
def EulerianCircuit.rotate (Γ : SerreGraph) [Fintype Γ.Edge] (c : EulerianCircuit Γ)
    (k : ℕ) : EulerianCircuit Γ where
  toClosedWalk := c.toClosedWalk.rotate k
  bijective_edge := by
    by_cases hm : 0 < Fintype.card Γ.Edge
    · have heq : (fun i => Γ.edge ((c.toClosedWalk.rotate k).darts i)) =
          (fun i => Γ.edge (c.darts i)) ∘ finShiftEquiv hm k := by
        ext i
        rw [Function.comp_apply, c.toClosedWalk.rotate_darts_finShift hm, finShiftEquiv_apply]
      rw [heq]; exact c.bijective_edge.comp (finShiftEquiv hm k).bijective
    · simpa [ClosedWalk.rotate, hm] using c.bijective_edge

@[simp]
theorem EulerianCircuit.rotate_toClosedWalk (Γ : SerreGraph) [Fintype Γ.Edge]
    (c : EulerianCircuit Γ) (k : ℕ) :
    (EulerianCircuit.rotate Γ c k).toClosedWalk = c.toClosedWalk.rotate k :=
  (rfl)

/-- A directed Eulerian circuit compatible with `O`: an Eulerian circuit with all darts in `O`. -/
structure DirectedEulerianCircuit (Γ : SerreGraph) (O : Set Γ.E) [Fintype Γ.Edge]
    extends EulerianCircuit Γ where
  /-- Every traversed dart belongs to `O`. -/
  mem_orientation : ∀ i : Fin (Fintype.card Γ.Edge), darts i ∈ O

/-- Extensionality for `DirectedEulerianCircuit Γ O`. -/
@[ext]
theorem DirectedEulerianCircuit.ext (Γ : SerreGraph) {O : Set Γ.E} [Fintype Γ.Edge]
    {c₁ c₂ : DirectedEulerianCircuit Γ O}
    (hbase : c₁.base = c₂.base) (hdarts : c₁.darts = c₂.darts) : c₁ = c₂ := by
  have hec := EulerianCircuit.ext Γ hbase hdarts
  cases c₁; cases c₂; simp only at hec; cases hec; rfl

instance DirectedEulerianCircuit.instDecidableEq (Γ : SerreGraph) (O : Set Γ.E)
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] :
    DecidableEq (DirectedEulerianCircuit Γ O) :=
  fun c₁ c₂ => decidable_of_iff (c₁.base = c₂.base ∧ c₁.darts = c₂.darts)
    ⟨fun ⟨hb, hd⟩ => DirectedEulerianCircuit.ext Γ hb hd, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

noncomputable instance DirectedEulerianCircuit.instFintype (Γ : SerreGraph) (O : Set Γ.E)
    [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V] :
    Fintype (DirectedEulerianCircuit Γ O) := by
  classical
  let e : DirectedEulerianCircuit Γ O ≃
      {c : EulerianCircuit Γ // ∀ i : Fin (Fintype.card Γ.Edge), c.darts i ∈ O} :=
    ⟨fun c => ⟨c.toEulerianCircuit, c.mem_orientation⟩, fun p => ⟨p.1, p.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Fintype.ofEquiv _ e.symm

/-- Cyclic rotation of a directed Eulerian circuit. -/
def DirectedEulerianCircuit.rotate (Γ : SerreGraph) {O : Set Γ.E} [Fintype Γ.Edge]
    (c : DirectedEulerianCircuit Γ O) (k : ℕ) : DirectedEulerianCircuit Γ O where
  toEulerianCircuit := EulerianCircuit.rotate Γ c.toEulerianCircuit k
  mem_orientation i := by
    by_cases hm : 0 < Fintype.card Γ.Edge
    · change (c.toClosedWalk.rotate k).darts i ∈ O
      rw [c.toClosedWalk.rotate_darts_finShift hm]; exact c.mem_orientation _
    · exact absurd i.2 (by omega)

@[simp]
theorem DirectedEulerianCircuit.rotate_toClosedWalk (Γ : SerreGraph) {O : Set Γ.E}
    [Fintype Γ.Edge] (c : DirectedEulerianCircuit Γ O) (k : ℕ) :
    (DirectedEulerianCircuit.rotate Γ c k).toClosedWalk = c.toClosedWalk.rotate k :=
  (rfl)

private theorem rotate_equivalence {α : Type*} (m : ℕ) (rot : α → ℕ → α)
    (h0 : ∀ x, rot x 0 = x) (hadd : ∀ x j k, rot (rot x j) k = rot x (j + k))
    (hmod : ∀ x k, rot x (k % m) = rot x k) (hm0 : m = 0 → ∀ x k, rot x k = x) :
    Equivalence (fun x y => ∃ k : ℕ, y = rot x k) where
  refl x := ⟨0, (h0 x).symm⟩
  symm := by
    rintro x y ⟨k, rfl⟩
    by_cases hm : 0 < m
    · by_cases hk : k % m = 0
      · exact ⟨0, by rw [hadd, ← hmod x (k + 0), show (k + 0) % m = 0 by simpa using hk, h0]⟩
      · refine ⟨m - k % m, ?_⟩
        rw [hadd, ← hmod]
        have hzero : (k + (m - k % m)) % m = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero hk)),
            Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt k hm)), Nat.mod_self]
        rw [hzero, h0]
    · have hm0' : m = 0 := by omega
      exact ⟨0, by rw [hm0 hm0', hm0 hm0']⟩
  trans := by rintro x y z ⟨j, rfl⟩ ⟨k, rfl⟩; exact ⟨j + k, hadd x j k⟩

private theorem card_rotate_quotient_eq {α : Type*} [Fintype α] (m : ℕ) (hm : 1 ≤ m)
    (rot : α → ℕ → α) (s : Setoid α) (hs : ∀ x y, s.r x y ↔ ∃ k : ℕ, y = rot x k)
    (hmod : ∀ x k, rot x (k % m) = rot x k)
    (hinj : ∀ x (j k : Fin m), rot x j.1 = rot x k.1 → j = k)
    [Fintype (Quotient s)] :
    Fintype.card α = m * Fintype.card (Quotient s) := by
  classical
  let φ : Quotient s × Fin m → α := fun p => rot p.1.out p.2.1
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
      have hq : q₁ = q₂ := by
        have hr₁ : s.r q₁.out (rot q₁.out k₁.1) := (hs _ _).mpr ⟨k₁.1, rfl⟩
        have hr₂ : s.r q₂.out (rot q₂.out k₂.1) := (hs _ _).mpr ⟨k₂.1, rfl⟩
        have hm₁ : Quotient.mk s (rot q₁.out k₁.1) = q₁ :=
          (Quotient.sound hr₁).symm.trans (Quotient.out_eq q₁)
        have hm₂ : Quotient.mk s (rot q₂.out k₂.1) = q₂ :=
          (Quotient.sound hr₂).symm.trans (Quotient.out_eq q₂)
        exact hm₁.symm.trans ((congrArg (Quotient.mk s) h).trans hm₂)
      subst hq; exact congrArg (Prod.mk q₁) (hinj q₁.out k₁ k₂ h)
    · intro x
      obtain ⟨k, hk⟩ := (hs _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s x)))
      refine ⟨(Quotient.mk s x, ⟨k % m, Nat.mod_lt k hm⟩), ?_⟩
      simp only [φ, hmod]; exact hk.symm
  rw [← Fintype.card_congr (Equiv.ofBijective φ hφ), Fintype.card_prod, Fintype.card_fin,
    mul_comm]

private theorem eulerianCircuit_rotate_zero {Γ : SerreGraph} [Fintype Γ.Edge]
    (c : EulerianCircuit Γ) : EulerianCircuit.rotate Γ c 0 = c :=
  let h := ClosedWalk.rotate_zero c.toClosedWalk
  EulerianCircuit.ext Γ (congrArg ClosedWalk.base h) (congrArg ClosedWalk.darts h)

private theorem eulerianCircuit_rotate_add {Γ : SerreGraph} [Fintype Γ.Edge]
    (c : EulerianCircuit Γ) (j k : ℕ) :
    EulerianCircuit.rotate Γ (EulerianCircuit.rotate Γ c j) k =
      EulerianCircuit.rotate Γ c (j + k) :=
  let h := ClosedWalk.rotate_add c.toClosedWalk j k
  EulerianCircuit.ext Γ (congrArg ClosedWalk.base h) (congrArg ClosedWalk.darts h)

private theorem eulerianCircuit_rotate_mod {Γ : SerreGraph} [Fintype Γ.Edge]
    (c : EulerianCircuit Γ) (k : ℕ) :
    EulerianCircuit.rotate Γ c (k % Fintype.card Γ.Edge) = EulerianCircuit.rotate Γ c k :=
  let h := ClosedWalk.rotate_mod c.toClosedWalk k
  EulerianCircuit.ext Γ (congrArg ClosedWalk.base h) (congrArg ClosedWalk.darts h)

private theorem eulerianCircuit_rotate_eq_of_zero {Γ : SerreGraph} [Fintype Γ.Edge]
    (hm : Fintype.card Γ.Edge = 0) (c : EulerianCircuit Γ) (k : ℕ) :
    EulerianCircuit.rotate Γ c k = c := by
  have h : c.toClosedWalk.rotate k = c.toClosedWalk := by simp [ClosedWalk.rotate, hm]
  exact EulerianCircuit.ext Γ (congrArg ClosedWalk.base h) (congrArg ClosedWalk.darts h)

/-- Cyclic equivalence on Eulerian circuits under rotation. -/
def eulerianCyclicSetoid (Γ : SerreGraph) [Fintype Γ.Edge] :
    Setoid (EulerianCircuit Γ) where
  r x y := ∃ k : ℕ, y = EulerianCircuit.rotate Γ x k
  iseqv := rotate_equivalence (Fintype.card Γ.Edge) (EulerianCircuit.rotate Γ)
    eulerianCircuit_rotate_zero eulerianCircuit_rotate_add
    eulerianCircuit_rotate_mod eulerianCircuit_rotate_eq_of_zero

theorem eulerianCyclicSetoid_r_iff (Γ : SerreGraph) [Fintype Γ.Edge]
    (x y : EulerianCircuit Γ) :
    (eulerianCyclicSetoid Γ).r x y ↔ ∃ k : ℕ, y = EulerianCircuit.rotate Γ x k :=
  Iff.rfl

/-- Eulerian cycles on `Γ`: cyclic equivalence classes of Eulerian circuits. -/
@[expose] def EulerianCycle (Γ : SerreGraph) [Fintype Γ.Edge] : Type _ :=
  Quotient (eulerianCyclicSetoid Γ)

noncomputable instance EulerianCycle.instFintype (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] : Fintype (EulerianCycle Γ) := by
  classical exact Quotient.fintype (eulerianCyclicSetoid Γ)

/-- The number `ec(Γ)` of Eulerian cycles on `Γ`. -/
noncomputable def ec (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] : ℕ :=
  Fintype.card (EulerianCycle Γ)

/-- Unfolding characterization of `ec`. -/
theorem ec_def (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] : ec Γ = Fintype.card (EulerianCycle Γ) := (rfl)

private theorem directedEulerianCircuit_rotate_zero {Γ : SerreGraph} {O : Set Γ.E}
    [Fintype Γ.Edge] (c : DirectedEulerianCircuit Γ O) :
    DirectedEulerianCircuit.rotate Γ c 0 = c :=
  let h := eulerianCircuit_rotate_zero c.toEulerianCircuit
  DirectedEulerianCircuit.ext Γ (congrArg (fun x : EulerianCircuit Γ => x.base) h)
    (congrArg (fun x : EulerianCircuit Γ => x.darts) h)

private theorem directedEulerianCircuit_rotate_add {Γ : SerreGraph} {O : Set Γ.E}
    [Fintype Γ.Edge] (c : DirectedEulerianCircuit Γ O) (j k : ℕ) :
    DirectedEulerianCircuit.rotate Γ (DirectedEulerianCircuit.rotate Γ c j) k =
      DirectedEulerianCircuit.rotate Γ c (j + k) :=
  let h := eulerianCircuit_rotate_add c.toEulerianCircuit j k
  DirectedEulerianCircuit.ext Γ (congrArg (fun x : EulerianCircuit Γ => x.base) h)
    (congrArg (fun x : EulerianCircuit Γ => x.darts) h)

private theorem directedEulerianCircuit_rotate_mod {Γ : SerreGraph} {O : Set Γ.E}
    [Fintype Γ.Edge] (c : DirectedEulerianCircuit Γ O) (k : ℕ) :
    DirectedEulerianCircuit.rotate Γ c (k % Fintype.card Γ.Edge) =
      DirectedEulerianCircuit.rotate Γ c k :=
  let h := eulerianCircuit_rotate_mod c.toEulerianCircuit k
  DirectedEulerianCircuit.ext Γ (congrArg (fun x : EulerianCircuit Γ => x.base) h)
    (congrArg (fun x : EulerianCircuit Γ => x.darts) h)

private theorem directedEulerianCircuit_rotate_eq_of_zero {Γ : SerreGraph} {O : Set Γ.E}
    [Fintype Γ.Edge] (hm : Fintype.card Γ.Edge = 0) (c : DirectedEulerianCircuit Γ O)
    (k : ℕ) : DirectedEulerianCircuit.rotate Γ c k = c :=
  let h := eulerianCircuit_rotate_eq_of_zero hm c.toEulerianCircuit k
  DirectedEulerianCircuit.ext Γ (congrArg (fun x : EulerianCircuit Γ => x.base) h)
    (congrArg (fun x : EulerianCircuit Γ => x.darts) h)

/-- Cyclic equivalence on directed Eulerian circuits under rotation. -/
def directedEulerianCyclicSetoid (Γ : SerreGraph) (O : Set Γ.E) [Fintype Γ.Edge] :
    Setoid (DirectedEulerianCircuit Γ O) where
  r x y := ∃ k : ℕ, y = DirectedEulerianCircuit.rotate Γ x k
  iseqv := rotate_equivalence (Fintype.card Γ.Edge) (DirectedEulerianCircuit.rotate Γ)
    directedEulerianCircuit_rotate_zero directedEulerianCircuit_rotate_add
    directedEulerianCircuit_rotate_mod directedEulerianCircuit_rotate_eq_of_zero

theorem directedEulerianCyclicSetoid_r_iff (Γ : SerreGraph) {O : Set Γ.E} [Fintype Γ.Edge]
    (x y : DirectedEulerianCircuit Γ O) :
    (directedEulerianCyclicSetoid Γ O).r x y ↔
      ∃ k : ℕ, y = DirectedEulerianCircuit.rotate Γ x k :=
  Iff.rfl

/-- Directed Eulerian cycles on `(Γ, O)`. -/
@[expose] def DirectedEulerianCycle (Γ : SerreGraph) (O : Set Γ.E) [Fintype Γ.Edge] : Type _ :=
  Quotient (directedEulerianCyclicSetoid Γ O)

noncomputable instance DirectedEulerianCycle.instFintype (Γ : SerreGraph) (O : Set Γ.E)
    [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V] :
    Fintype (DirectedEulerianCycle Γ O) := by
  classical exact Quotient.fintype (directedEulerianCyclicSetoid Γ O)

/-- The number `ec(Γ, O)` of directed Eulerian cycles on `(Γ, O)`. -/
noncomputable def ecDir (Γ : SerreGraph) (O : Set Γ.E) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] : ℕ :=
  Fintype.card (DirectedEulerianCycle Γ O)

/-- Unfolding characterization of `ecDir`. -/
theorem ecDir_def (Γ : SerreGraph) (O : Set Γ.E) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] :
    ecDir Γ O = Fintype.card (DirectedEulerianCycle Γ O) := (rfl)

/-- For `1 ≤ m = Fintype.card Γ.Edge`, `Fintype.card (EulerianCircuit Γ) = m * ec Γ`. -/
theorem card_eulerianCircuit_eq_card_mul_ec (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] (hm : 1 ≤ Fintype.card Γ.Edge) :
    Fintype.card (EulerianCircuit Γ) = Fintype.card Γ.Edge * ec Γ := by
  let _ : NeZero (Fintype.card Γ.Edge) := ⟨Nat.ne_of_gt hm⟩
  rw [ec_def]
  refine @card_rotate_quotient_eq (EulerianCircuit Γ) _ (Fintype.card Γ.Edge) hm
    (EulerianCircuit.rotate Γ) (eulerianCyclicSetoid Γ) (fun _ _ => Iff.rfl)
    eulerianCircuit_rotate_mod (fun c j k h => ?_) (EulerianCycle.instFintype Γ)
  have hdart := congrArg (fun x : EulerianCircuit Γ => x.darts ⟨0, hm⟩) h
  change (c.toClosedWalk.rotate j.1).darts ⟨0, hm⟩ =
    (c.toClosedWalk.rotate k.1).darts ⟨0, hm⟩ at hdart
  simp only [ClosedWalk.rotate_darts] at hdart
  have hk := add_left_cancel (c.bijective_edge.injective (congrArg Γ.edge hdart))
  exact Fin.ext (by
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt k.2] using congrArg Fin.val hk)

/-- For `1 ≤ m = Fintype.card Γ.Edge`,
`Fintype.card (DirectedEulerianCircuit Γ O) = m * ecDir Γ O`. -/
theorem card_directedEulerianCircuit_eq_card_mul_ecDir (Γ : SerreGraph) (O : Set Γ.E)
    [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V]
    (hm : 1 ≤ Fintype.card Γ.Edge) :
    Fintype.card (DirectedEulerianCircuit Γ O) = Fintype.card Γ.Edge * ecDir Γ O := by
  let _ : NeZero (Fintype.card Γ.Edge) := ⟨Nat.ne_of_gt hm⟩
  rw [ecDir_def]
  refine @card_rotate_quotient_eq (DirectedEulerianCircuit Γ O) _ (Fintype.card Γ.Edge) hm
    (DirectedEulerianCircuit.rotate Γ) (directedEulerianCyclicSetoid Γ O) (fun _ _ => Iff.rfl)
    directedEulerianCircuit_rotate_mod (fun c j k h => ?_) (DirectedEulerianCycle.instFintype Γ O)
  have hdart := congrArg (fun x : DirectedEulerianCircuit Γ O => x.darts ⟨0, hm⟩) h
  change (c.toClosedWalk.rotate j.1).darts ⟨0, hm⟩ =
    (c.toClosedWalk.rotate k.1).darts ⟨0, hm⟩ at hdart
  simp only [ClosedWalk.rotate_darts] at hdart
  have hk := add_left_cancel (c.bijective_edge.injective (congrArg Γ.edge hdart))
  exact Fin.ext (by
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt k.2] using congrArg Fin.val hk)

/-- The homology-class circuit counting function `N_{t,F}(α, l)`. -/
noncomputable def circuitCount (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (F : Set Γ.E) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ) : ℕ := by
  classical exact #{c : Circuit Γ l |
    chainRestrict Γ hO (ZMod t) F (modCast Γ t (walkAb Γ c.toList)) = α}

/-- Unfolding characterization of `circuitCount`. -/
theorem circuitCount_def (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (F : Set Γ.E) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ) [DecidableEq (Chain₁ Γ (ZMod t))] :
    circuitCount Γ t hO F α l = #{c : Circuit Γ l |
      chainRestrict Γ hO (ZMod t) F (modCast Γ t (walkAb Γ c.toList)) = α} := by
  classical simp only [circuitCount]; congr!

/-- The homology-class closed-walk counting function `N~_{t,F}(α, l)`. -/
noncomputable def closedWalkCount (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (F : Set Γ.E) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ) : ℕ := by
  classical exact #{w : ClosedWalk Γ l |
    chainRestrict Γ hO (ZMod t) F (modCast Γ t (walkAb Γ w.toList)) = α}

/-- Unfolding characterization of `closedWalkCount`. -/
theorem closedWalkCount_def (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (F : Set Γ.E) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ) [DecidableEq (Chain₁ Γ (ZMod t))] :
    closedWalkCount Γ t hO F α l = #{w : ClosedWalk Γ l |
      chainRestrict Γ hO (ZMod t) F (modCast Γ t (walkAb Γ w.toList)) = α} := by
  classical simp only [closedWalkCount]; congr!

/-- The full homology-class circuit counting function `N_t(α, l)`. -/
noncomputable def circuitCountFull (Γ : SerreGraph) (t : ℕ) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ) : ℕ := by
  classical exact #{c : Circuit Γ l | modCast Γ t (walkAb Γ c.toList) = α}

/-- Unfolding characterization of `circuitCountFull`. -/
theorem circuitCountFull_def (Γ : SerreGraph) (t : ℕ) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ)
    [DecidableEq (Chain₁ Γ (ZMod t))] :
    circuitCountFull Γ t α l = #{c : Circuit Γ l | modCast Γ t (walkAb Γ c.toList) = α} := by
  classical simp only [circuitCountFull]; congr!

/-- The full homology-class closed-walk counting function `N~_t(α, l)`. -/
noncomputable def closedWalkCountFull (Γ : SerreGraph) (t : ℕ) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ) : ℕ := by
  classical exact #{w : ClosedWalk Γ l | modCast Γ t (walkAb Γ w.toList) = α}

/-- Unfolding characterization of `closedWalkCountFull`. -/
theorem closedWalkCountFull_def (Γ : SerreGraph) (t : ℕ) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (α : Chain₁ Γ (ZMod t)) (l : ℕ)
    [DecidableEq (Chain₁ Γ (ZMod t))] :
    closedWalkCountFull Γ t α l = #{w : ClosedWalk Γ l | modCast Γ t (walkAb Γ w.toList) = α} := by
  classical simp only [closedWalkCountFull]; congr!

@[simp]
theorem circuitCount_full_eq (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (α : Chain₁ Γ (ZMod t)) (l : ℕ) :
    circuitCount Γ t hO O α l = circuitCountFull Γ t α l := by
  classical simp [circuitCount_def, circuitCountFull_def]

@[simp]
theorem closedWalkCount_full_eq (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (α : Chain₁ Γ (ZMod t)) (l : ℕ) :
    closedWalkCount Γ t hO O α l = closedWalkCountFull Γ t α l := by
  classical simp [closedWalkCount_def, closedWalkCountFull_def]

/-- Restriction to co-tree darts determines `N_t(α, l)` whenever `α ∈ Homology₁ Γ (ZMod t)`. -/
theorem circuitCount_coTree_eq (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ Homology₁ Γ (ZMod t)) (l : ℕ) :
    circuitCount Γ t hO (O \ T.darts) (chainRestrict Γ hO (ZMod t) (O \ T.darts) α) l =
      circuitCountFull Γ t α l := by
  classical
  rw [circuitCount_def, circuitCountFull_def]; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hc := modCast_mem_homology₁ Γ t (walkAb_closedWalk_mem_homology₁ Γ c.toClosedWalk)
  refine ⟨fun hres => congrArg Subtype.val (homology₁_ext_coTree Γ hO T (ZMod t)
    (α := ⟨modCast Γ t (walkAb Γ c.toList), hc⟩) (β := ⟨α, hα⟩) fun e => by
      have hz := congrArg (fun z => chainEquivFun Γ hO (ZMod t) z ⟨e.1, e.2.1⟩) hres
      rwa [chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) _ e.2,
        chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) _ e.2] at hz),
    fun h => by rw [h]⟩

/-- Restriction to co-tree darts determines `N~_t(α, l)` whenever `α ∈ Homology₁ Γ (ZMod t)`. -/
theorem closedWalkCount_coTree_eq (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (T : Γ.SpanningTree) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {α : Chain₁ Γ (ZMod t)}
    (hα : α ∈ Homology₁ Γ (ZMod t)) (l : ℕ) :
    closedWalkCount Γ t hO (O \ T.darts) (chainRestrict Γ hO (ZMod t) (O \ T.darts) α) l =
      closedWalkCountFull Γ t α l := by
  classical
  rw [closedWalkCount_def, closedWalkCountFull_def]; congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hw := modCast_mem_homology₁ Γ t (walkAb_closedWalk_mem_homology₁ Γ w)
  refine ⟨fun hres => congrArg Subtype.val (homology₁_ext_coTree Γ hO T (ZMod t)
    (α := ⟨modCast Γ t (walkAb Γ w.toList), hw⟩) (β := ⟨α, hα⟩) fun e => by
      have hz := congrArg (fun z => chainEquivFun Γ hO (ZMod t) z ⟨e.1, e.2.1⟩) hres
      rwa [chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) _ e.2,
        chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) _ e.2] at hz),
    fun h => by rw [h]⟩

/-- If `α` does not lie in `Homology₁ Γ (ZMod t)`, then `N_t(α, l) = 0`. -/
theorem circuitCountFull_eq_zero_of_notMem_homology₁ (Γ : SerreGraph) (t : ℕ)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∉ Homology₁ Γ (ZMod t)) (l : ℕ) :
    circuitCountFull Γ t α l = 0 := by
  classical
  rw [circuitCountFull_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hceq
  exact hα (hceq ▸ modCast_mem_homology₁ Γ t (walkAb_closedWalk_mem_homology₁ Γ c.toClosedWalk))

/-- If `α` does not lie in `Homology₁ Γ (ZMod t)`, then `N~_t(α, l) = 0`. -/
theorem closedWalkCountFull_eq_zero_of_notMem_homology₁ (Γ : SerreGraph) (t : ℕ)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∉ Homology₁ Γ (ZMod t)) (l : ℕ) :
    closedWalkCountFull Γ t α l = 0 := by
  classical
  rw [closedWalkCountFull_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hweq
  exact hα (hweq ▸ modCast_mem_homology₁ Γ t (walkAb_closedWalk_mem_homology₁ Γ w))

end Papers.arxiv_2502_02915
