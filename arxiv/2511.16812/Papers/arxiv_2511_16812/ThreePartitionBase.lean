module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2511_16812.ThreeDMHard

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict 3-Partition Definitions, Mixed-Radix Packing, and Polytime Reduction

Defines **Strict 3-Partition** (`ThreePartitionStrict`) — the unary-encoded 3-Partition problem
with every input integer strictly in `(T / 4, T / 2)` — together with the carry-free 5-coordinate
mixed-radix reduction `threeDMToThreePartition` from unary 3-Dimensional Matching (`ThreeDM`),
its polynomial-time computability into `encList encUnary`, digit-unpacking lemmas, and exact
length/sum/bound properties.

Used by `ThreePartitionHard.lean` to prove `threePartitionStrict_npHard`.
-/

public section

namespace Papers.arxiv_2511_16812

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Strict 3-Partition Definition -/

/-- `S` admits a 3-partition with triple sum `T`: a list of 3-element lists summing to `T` whose
concatenation is a permutation of `S`. -/
@[expose] def IsThreePartition (S : List ℕ) (T : ℕ) : Prop :=
  ∃ groups : List (List ℕ),
    groups.flatten.Perm S ∧ ∀ g ∈ groups, g.length = 3 ∧ g.sum = T

/-- **Strict 3-Partition** (`arXiv:2511.16812`, §6): lists `S` of `3 * k` (`k ≥ 1`) positive
integers with `S.sum = k * T`, every element strictly between `T / 4` and `T / 2`
(`T < 4 * s ∧ 2 * s < T`), admitting a partition into `k` triples each summing to `T`. -/
@[expose] def ThreePartitionStrict : Set (List ℕ) :=
  {S | ∃ k T : ℕ, 1 ≤ k ∧ S.length = 3 * k ∧ S.sum = k * T ∧
    (∀ s ∈ S, T < 4 * s ∧ 2 * s < T) ∧ IsThreePartition S T}

/-! ### 2. Mixed-Radix Packing and Reduction from Unary `ThreeDM` -/

/-- Carry-free 5-coordinate mixed-radix packing for `ThreeDM` dimension `q`:
base `7` for `d0` and base `3 * q + 1` for `d1, d2, d3`. -/
def pack3P (q d4 d3 d2 d1 d0 : ℕ) : ℕ :=
  let R := 3 * q + 1
  d0 + 7 * (d1 + R * (d2 + R * (d3 + R * d4)))

/-- Digit 0 (`mod 7`) of a packed 3-Partition element. -/
def unpack0 (x : ℕ) : ℕ := x % 7

/-- Digit 1 (`z`-coordinate) of a packed 3-Partition element. -/
def unpack1 (q x : ℕ) : ℕ := (x / 7) % (3 * q + 1)

/-- Digit 2 (`y`-coordinate) of a packed 3-Partition element. -/
def unpack2 (q x : ℕ) : ℕ := (x / 7 / (3 * q + 1)) % (3 * q + 1)

/-- Digit 3 (`x`-coordinate) of a packed 3-Partition element. -/
def unpack3 (q x : ℕ) : ℕ := (x / 7 / (3 * q + 1) / (3 * q + 1)) % (3 * q + 1)

/-- Digit 4 (type tag) of a packed 3-Partition element. -/
def unpack4 (q x : ℕ) : ℕ := x / 7 / (3 * q + 1) / (3 * q + 1) / (3 * q + 1)

/-- Actual `W`-element for `(y, z)`. -/
@[expose] def elemWA (q y z : ℕ) : ℕ := pack3P q 29 0 (q - y) (q - z) 0

/-- Dummy `W`-element for `(y, z)`. -/
@[expose] def elemWD (q y z : ℕ) : ℕ := pack3P q 29 0 (q - y) (q - z) 2

/-- Triple anchor `H`-element for `(x, y, z)`. -/
@[expose] def elemH (q x y z : ℕ) : ℕ := pack3P q 30 (q - x) y z 0

/-- Dummy-absorber `P_D`-element for `i < q` (`1` copy). -/
@[expose] def elemPD (q i : ℕ) : ℕ := pack3P q 41 i 0 0 0

/-- Actual-absorber `P_A`-element for `i < q` (`N_X i - 1` copies). -/
@[expose] def elemPA (q i : ℕ) : ℕ := pack3P q 41 i 0 0 2

/-- Actual `Y`-element for `j < q` (`1` copy). -/
@[expose] def elemYA (q j : ℕ) : ℕ := pack3P q 33 q j 0 1

/-- Dummy `Y`-element for `j < q` (`N_Y j - 1` copies). -/
@[expose] def elemYD (q j : ℕ) : ℕ := pack3P q 33 q j 0 0

/-- Actual `Z`-element for `k < q` (`1` copy). -/
@[expose] def elemZA (q k : ℕ) : ℕ := pack3P q 38 0 0 k 1

/-- Dummy `Z`-element for `k < q` (`N_Z k - 1` copies). -/
@[expose] def elemZD (q k : ℕ) : ℕ := pack3P q 38 0 0 k 0

/-- Target triple sum `T = pack3P q 100 q q q 2`. -/
@[expose] def tgt3P (q : ℕ) : ℕ := pack3P q 100 q q q 2

/-- Decidable check that all triples in `inst` are in-bounds (`< inst.size`) and every coordinate
`0, ..., inst.size - 1` appears at least once in each of the three positions. -/
def threeDMValidCheck (inst : ThreeDMInstance) : Bool :=
  inst.triples.all (fun t =>
    decide (t.1 < inst.size) && decide (t.2.1 < inst.size) && decide (t.2.2 < inst.size)) &&
  (List.range inst.size).all (fun i =>
    decide (1 ≤ inst.triples.countP fun t => t.1 == i)) &&
  (List.range inst.size).all (fun j =>
    decide (1 ≤ inst.triples.countP fun t => t.2.1 == j)) &&
  (List.range inst.size).all (fun k =>
    decide (1 ≤ inst.triples.countP fun t => t.2.2 == k))

/-- Polynomial-time reduction from unary `ThreeDM` to unary `ThreePartitionStrict`. -/
def threeDMToThreePartition (inst : ThreeDMInstance) : List ℕ :=
  if threeDMValidCheck inst then
    if inst.size == 0 then
      [10, 10, 10]
    else
      let q := inst.size
      let M := inst.triples
      let listWA := M.map fun t => pack3P q 29 0 (q - t.2.1) (q - t.2.2) 0
      let listWD := M.map fun t => pack3P q 29 0 (q - t.2.1) (q - t.2.2) 2
      let listH := M.map fun t => pack3P q 30 (q - t.1) t.2.1 t.2.2 0
      let listPD := (List.range q).map fun i => pack3P q 41 i 0 0 0
      let listPA := (List.range q).flatMap fun i =>
        List.replicate (M.countP (fun t => t.1 == i) - 1) (pack3P q 41 i 0 0 2)
      let listYA := (List.range q).map fun j => pack3P q 33 q j 0 1
      let listYD := (List.range q).flatMap fun j =>
        List.replicate (M.countP (fun t => t.2.1 == j) - 1) (pack3P q 33 q j 0 0)
      let listZA := (List.range q).map fun k => pack3P q 38 0 0 k 1
      let listZD := (List.range q).flatMap fun k =>
        List.replicate (M.countP (fun t => t.2.2 == k) - 1) (pack3P q 38 0 0 k 0)
      listWA ++ listWD ++ listH ++ listPD ++ listPA ++ listYA ++ listYD ++ listZA ++ listZD
  else
    [1]

/-! ### 3. Polynomial-Time Computability into `encList encUnary` -/

private theorem computableInPolyTime_pack3P {α : Type} {encIn : α ↪ List Bool}
    {q d4 d3 d2 d1 d0 : α → ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (h4 : ComputableInPolyTime d4 encIn encUnary)
    (h3 : ComputableInPolyTime d3 encIn encUnary)
    (h2 : ComputableInPolyTime d2 encIn encUnary)
    (h1 : ComputableInPolyTime d1 encIn encUnary)
    (h0 : ComputableInPolyTime d0 encIn encUnary) :
    ComputableInPolyTime (fun a => pack3P (q a) (d4 a) (d3 a) (d2 a) (d1 a) (d0 a))
      encIn encUnary := by
  unfold pack3P
  fun_prop

private theorem computableInPolyTime_countX :
    ComputableInPolyTime
      (fun p : ThreeDMInstance × ℕ => p.1.triples.countP fun t => t.1 == p.2)
      (encPair encThreeDMUnary encUnary) encUnary :=
  countPWithInput (encA := encTripleUnary)
    (computableInPolyTime_threeDM_triples.comp (fst encThreeDMUnary encUnary))
    (unary_beq ((fst encUnary (encPair encUnary encUnary)).comp (snd _ _))
      ((snd encThreeDMUnary encUnary).comp (fst _ _)))

private theorem computableInPolyTime_countY :
    ComputableInPolyTime
      (fun p : ThreeDMInstance × ℕ => p.1.triples.countP fun t => t.2.1 == p.2)
      (encPair encThreeDMUnary encUnary) encUnary :=
  countPWithInput (encA := encTripleUnary)
    (computableInPolyTime_threeDM_triples.comp (fst encThreeDMUnary encUnary))
    (unary_beq
      ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp (snd _ _)))
      ((snd encThreeDMUnary encUnary).comp (fst _ _)))

private theorem computableInPolyTime_countZ :
    ComputableInPolyTime
      (fun p : ThreeDMInstance × ℕ => p.1.triples.countP fun t => t.2.2 == p.2)
      (encPair encThreeDMUnary encUnary) encUnary :=
  countPWithInput (encA := encTripleUnary)
    (computableInPolyTime_threeDM_triples.comp (fst encThreeDMUnary encUnary))
    (unary_beq
      ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp (snd _ _)))
      ((snd encThreeDMUnary encUnary).comp (fst _ _)))

private theorem computableInPolyTime_threeDMValidCheck :
    ComputableInPolyTime threeDMValidCheck encThreeDMUnary encBool := by
  unfold threeDMValidCheck
  have hsz := computableInPolyTime_threeDM_size
  have htr := computableInPolyTime_threeDM_triples
  have hrange := range.comp hsz
  have h1 : ComputableInPolyTime
      (fun inst : ThreeDMInstance => inst.triples.all fun t =>
        decide (t.1 < inst.size) && decide (t.2.1 < inst.size) && decide (t.2.2 < inst.size))
      encThreeDMUnary encBool := by
    refine allWithInput (encA := encTripleUnary) htr ?_
    have hq : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.1.size)
        (encPair encThreeDMUnary encTripleUnary) encUnary := hsz.comp (fst _ _)
    have hx : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.2.1)
        (encPair encThreeDMUnary encTripleUnary) encUnary := (fst _ _).comp (snd _ _)
    have hy : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.2.2.1)
        (encPair encThreeDMUnary encTripleUnary) encUnary :=
      (fst _ _).comp ((snd _ _).comp (snd _ _))
    have hz : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.2.2.2)
        (encPair encThreeDMUnary encTripleUnary) encUnary :=
      (snd _ _).comp ((snd _ _).comp (snd _ _))
    fun_prop
  have h2 : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).all fun i =>
        decide (1 ≤ inst.triples.countP fun t => t.1 == i))
      encThreeDMUnary encBool :=
    allWithInput (encA := encUnary) hrange
      (unary_le' (const 1) computableInPolyTime_countX)
  have h3 : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).all fun j =>
        decide (1 ≤ inst.triples.countP fun t => t.2.1 == j))
      encThreeDMUnary encBool :=
    allWithInput (encA := encUnary) hrange
      (unary_le' (const 1) computableInPolyTime_countY)
  have h4 : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).all fun k =>
        decide (1 ≤ inst.triples.countP fun t => t.2.2 == k))
      encThreeDMUnary encBool :=
    allWithInput (encA := encUnary) hrange
      (unary_le' (const 1) computableInPolyTime_countZ)
  fun_prop

/-- `threeDMToThreePartition` is polynomial-time computable into unary lists `encList encUnary`. -/
@[fun_prop]
theorem computableInPolyTime_threeDMToThreePartition :
    ComputableInPolyTime threeDMToThreePartition encThreeDMUnary (encList encUnary) := by
  have hsz := computableInPolyTime_threeDM_size
  have htr := computableInPolyTime_threeDM_triples
  have hrange := range.comp hsz
  have hqT : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.1.size)
      (encPair encThreeDMUnary encTripleUnary) encUnary := hsz.comp (fst _ _)
  have hxT : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair encThreeDMUnary encTripleUnary) encUnary := (fst _ _).comp (snd _ _)
  have hyT : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair encThreeDMUnary encTripleUnary) encUnary :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hzT : ComputableInPolyTime (fun p : ThreeDMInstance × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair encThreeDMUnary encTripleUnary) encUnary :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hqI : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.1.size)
      (encPair encThreeDMUnary encUnary) encUnary := hsz.comp (fst _ _)
  have hiI : ComputableInPolyTime (fun p : ThreeDMInstance × ℕ => p.2)
      (encPair encThreeDMUnary encUnary) encUnary := snd _ _
  have hWA : ComputableInPolyTime
      (fun inst : ThreeDMInstance => inst.triples.map fun t =>
        pack3P inst.size 29 0 (inst.size - t.2.1) (inst.size - t.2.2) 0)
      encThreeDMUnary (encList encUnary) :=
    mapWithInput (encA := encTripleUnary) (encB := encUnary) htr
      (computableInPolyTime_pack3P hqT (const 29) (const 0)
        (unary_sub' hqT hyT) (unary_sub' hqT hzT) (const 0))
  have hWD : ComputableInPolyTime
      (fun inst : ThreeDMInstance => inst.triples.map fun t =>
        pack3P inst.size 29 0 (inst.size - t.2.1) (inst.size - t.2.2) 2)
      encThreeDMUnary (encList encUnary) :=
    mapWithInput (encA := encTripleUnary) (encB := encUnary) htr
      (computableInPolyTime_pack3P hqT (const 29) (const 0)
        (unary_sub' hqT hyT) (unary_sub' hqT hzT) (const 2))
  have hH : ComputableInPolyTime
      (fun inst : ThreeDMInstance => inst.triples.map fun t =>
        pack3P inst.size 30 (inst.size - t.1) t.2.1 t.2.2 0)
      encThreeDMUnary (encList encUnary) :=
    mapWithInput (encA := encTripleUnary) (encB := encUnary) htr
      (computableInPolyTime_pack3P hqT (const 30) (unary_sub' hqT hxT) hyT hzT (const 0))
  have hPD : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).map fun i =>
        pack3P inst.size 41 i 0 0 0)
      encThreeDMUnary (encList encUnary) :=
    mapWithInput (encA := encUnary) (encB := encUnary) hrange
      (computableInPolyTime_pack3P hqI (const 41) hiI (const 0) (const 0) (const 0))
  have hPA : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).flatMap fun i =>
        List.replicate ((inst.triples.countP fun t => t.1 == i) - 1)
          (pack3P inst.size 41 i 0 0 2))
      encThreeDMUnary (encList encUnary) :=
    flatMapWithInput (encA := encUnary) (encB := encUnary) hrange
      (replicate (unary_sub' computableInPolyTime_countX (const 1))
        (computableInPolyTime_pack3P hqI (const 41) hiI (const 0) (const 0) (const 2)))
  have hYA : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).map fun j =>
        pack3P inst.size 33 inst.size j 0 1)
      encThreeDMUnary (encList encUnary) :=
    mapWithInput (encA := encUnary) (encB := encUnary) hrange
      (computableInPolyTime_pack3P hqI (const 33) hqI hiI (const 0) (const 1))
  have hYD : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).flatMap fun j =>
        List.replicate ((inst.triples.countP fun t => t.2.1 == j) - 1)
          (pack3P inst.size 33 inst.size j 0 0))
      encThreeDMUnary (encList encUnary) :=
    flatMapWithInput (encA := encUnary) (encB := encUnary) hrange
      (replicate (unary_sub' computableInPolyTime_countY (const 1))
        (computableInPolyTime_pack3P hqI (const 33) hqI hiI (const 0) (const 0)))
  have hZA : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).map fun k =>
        pack3P inst.size 38 0 0 k 1)
      encThreeDMUnary (encList encUnary) :=
    mapWithInput (encA := encUnary) (encB := encUnary) hrange
      (computableInPolyTime_pack3P hqI (const 38) (const 0) (const 0) hiI (const 1))
  have hZD : ComputableInPolyTime
      (fun inst : ThreeDMInstance => (List.range inst.size).flatMap fun k =>
        List.replicate ((inst.triples.countP fun t => t.2.2 == k) - 1)
          (pack3P inst.size 38 0 0 k 0))
      encThreeDMUnary (encList encUnary) :=
    flatMapWithInput (encA := encUnary) (encB := encUnary) hrange
      (replicate (unary_sub' computableInPolyTime_countZ (const 1))
        (computableInPolyTime_pack3P hqI (const 38) (const 0) (const 0) hiI (const 0)))
  have hcat := fun {f g : ThreeDMInstance → List ℕ}
      (hf : ComputableInPolyTime f encThreeDMUnary (encList encUnary))
      (hg : ComputableInPolyTime g encThreeDMUnary (encList encUnary)) =>
    (listAppend encUnary).comp (hf.prod hg)
  have hbody := hcat (hcat (hcat (hcat (hcat (hcat (hcat (hcat hWA hWD) hH) hPD) hPA) hYA) hYD)
    hZA) hZD
  have hzero : ComputableInPolyTime (fun inst : ThreeDMInstance => inst.size == 0)
      encThreeDMUnary encBool := unary_beq hsz (const 0)
  have hinner := hzero.ite' (const ([10, 10, 10] : List ℕ)) hbody
  exact computableInPolyTime_threeDMValidCheck.ite' hinner (const ([1] : List ℕ))

/-! ### 4. Carry-Free Digit Arithmetic and Per-Type Unpacking Lemmas -/

private lemma div_mod_add_mul {m a b : ℕ} (ha : a < m) :
    (a + m * b) % m = a ∧ (a + m * b) / m = b := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Unpacking a valid 5-digit `pack3P` recovers all five digits exactly. -/
lemma unpack_pack3P {q d4 d3 d2 d1 d0 : ℕ}
    (h0 : d0 < 7) (h1 : d1 < 3 * q + 1) (h2 : d2 < 3 * q + 1) (h3 : d3 < 3 * q + 1) :
    unpack0 (pack3P q d4 d3 d2 d1 d0) = d0 ∧
    unpack1 q (pack3P q d4 d3 d2 d1 d0) = d1 ∧
    unpack2 q (pack3P q d4 d3 d2 d1 d0) = d2 ∧
    unpack3 q (pack3P q d4 d3 d2 d1 d0) = d3 ∧
    unpack4 q (pack3P q d4 d3 d2 d1 d0) = d4 := by
  set R := 3 * q + 1
  have c0 := div_mod_add_mul (b := d1 + R * (d2 + R * (d3 + R * d4))) h0
  have c1 := div_mod_add_mul (b := d2 + R * (d3 + R * d4)) h1
  have c2 := div_mod_add_mul (b := d3 + R * d4) h2
  have c3 := div_mod_add_mul (b := d4) h3
  unfold pack3P unpack0 unpack1 unpack2 unpack3 unpack4
  dsimp only
  rw [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Addition of three packed values adds digits coordinatewise. -/
lemma pack3P_add_three (q a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 c4 c3 c2 c1 c0 : ℕ) :
    pack3P q a4 a3 a2 a1 a0 + pack3P q b4 b3 b2 b1 b0 + pack3P q c4 c3 c2 c1 c0 =
      pack3P q (a4 + b4 + c4) (a3 + b3 + c3) (a2 + b2 + c2) (a1 + b1 + c1) (a0 + b0 + c0) := by
  unfold pack3P; ring

/-- Type-1D triple sum identity: `elemWD + elemH + elemPD = tgt3P`. -/
lemma elemWD_add_elemH_add_elemPD {q x y z : ℕ} (hx : x < q) (hy : y < q) (hz : z < q) :
    elemWD q y z + (elemH q x y z + elemPD q x) = tgt3P q := by
  simp only [elemWD, elemH, elemPD, tgt3P, ← add_assoc]
  rw [pack3P_add_three]; congr 1 <;> omega

/-- Type-2A triple sum identity: `elemWA + elemYA + elemZA = tgt3P`. -/
lemma elemWA_add_elemYA_add_elemZA {q y z : ℕ} (hy : y < q) (hz : z < q) :
    elemWA q y z + (elemYA q y + elemZA q z) = tgt3P q := by
  simp only [elemWA, elemYA, elemZA, tgt3P, ← add_assoc]
  rw [pack3P_add_three]; congr 1 <;> omega

/-- Type-1A triple sum identity: `elemWA + elemH + elemPA = tgt3P`. -/
lemma elemWA_add_elemH_add_elemPA {q x y z : ℕ} (hx : x < q) (hy : y < q) (hz : z < q) :
    elemWA q y z + (elemH q x y z + elemPA q x) = tgt3P q := by
  simp only [elemWA, elemH, elemPA, tgt3P, ← add_assoc]
  rw [pack3P_add_three]; congr 1 <;> omega

/-- Type-2D triple sum identity: `elemWD + elemYD + elemZD = tgt3P`. -/
lemma elemWD_add_elemYD_add_elemZD {q y z : ℕ} (hy : y < q) (hz : z < q) :
    elemWD q y z + (elemYD q y + elemZD q z) = tgt3P q := by
  simp only [elemWD, elemYD, elemZD, tgt3P, ← add_assoc]
  rw [pack3P_add_three]; congr 1 <;> omega

private lemma pack3P_add (q a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : ℕ) :
    pack3P q a4 a3 a2 a1 a0 + pack3P q b4 b3 b2 b1 b0 =
      pack3P q (a4 + b4) (a3 + b3) (a2 + b2) (a1 + b1) (a0 + b0) := by
  unfold pack3P; ring

private lemma mul_pack3P (k q a4 a3 a2 a1 a0 : ℕ) :
    k * pack3P q a4 a3 a2 a1 a0 =
      pack3P q (k * a4) (k * a3) (k * a2) (k * a1) (k * a0) := by
  unfold pack3P; ring

/-- Re-packing the five unpacked digits of any `x : ℕ` yields `x`. -/
lemma pack3P_eq_unpack (q x : ℕ) :
    pack3P q (unpack4 q x) (unpack3 q x) (unpack2 q x) (unpack1 q x) (unpack0 x) = x := by
  unfold pack3P unpack0 unpack1 unpack2 unpack3 unpack4
  dsimp only
  set R := 3 * q + 1
  rw [Nat.mod_add_div (x / 7 / R / R) R, Nat.mod_add_div (x / 7 / R) R,
    Nat.mod_add_div (x / 7) R, Nat.mod_add_div x 7]

/-- Carry-free characterization of `a + b + c = tgt3P q`. -/
lemma pack3P_sum_eq_iff {q a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 c4 c3 c2 c1 c0 : ℕ}
    (h0 : a0 + b0 + c0 < 7) (h1 : a1 + b1 + c1 < 3 * q + 1)
    (h2 : a2 + b2 + c2 < 3 * q + 1) (h3 : a3 + b3 + c3 < 3 * q + 1) :
    pack3P q a4 a3 a2 a1 a0 + pack3P q b4 b3 b2 b1 b0 + pack3P q c4 c3 c2 c1 c0 = tgt3P q ↔
      a4 + b4 + c4 = 100 ∧ a3 + b3 + c3 = q ∧ a2 + b2 + c2 = q ∧
      a1 + b1 + c1 = q ∧ a0 + b0 + c0 = 2 := by
  rw [pack3P_add_three, tgt3P]
  constructor
  · intro heq
    have uL := unpack_pack3P (q := q) (d4 := a4 + b4 + c4) h0 h1 h2 h3
    have uR := unpack_pack3P (q := q) (d4 := 100) (d3 := q) (d2 := q) (d1 := q) (d0 := 2)
      (by omega) (by omega) (by omega) (by omega)
    rw [heq] at uL
    exact ⟨uL.2.2.2.2.symm.trans uR.2.2.2.2, uL.2.2.2.1.symm.trans uR.2.2.2.1,
      uL.2.2.1.symm.trans uR.2.2.1, uL.2.1.symm.trans uR.2.1, uL.1.symm.trans uR.1⟩
  · rintro ⟨e4, e3, e2, e1, e0⟩
    rw [e4, e3, e2, e1, e0]

/-- Every element with tag `29 ≤ d4 ≤ 41` and bounded lower digits strictly lies in
`(tgt3P q / 4, tgt3P q / 2)`. -/
lemma pack3P_strict_bounds {q d4 d3 d2 d1 d0 : ℕ}
    (h4lo : 29 ≤ d4) (h4hi : d4 ≤ 41)
    (h3 : d3 ≤ q) (h2 : d2 ≤ q) (h1 : d1 ≤ q) (h0 : d0 ≤ 2) :
    tgt3P q < 4 * pack3P q d4 d3 d2 d1 d0 ∧ 2 * pack3P q d4 d3 d2 d1 d0 < tgt3P q := by
  unfold tgt3P pack3P
  dsimp only
  set R := 3 * q + 1 with hR_def
  have hR : 1 ≤ R := by omega
  have hR2 : 1 ≤ R * R := Nat.mul_pos hR hR
  have hR3 : 1 ≤ R * (R * R) := Nat.mul_pos hR hR2
  set M := 7 * (R * (R * R)) with hM_def
  have hM : 7 ≤ M := by omega
  have hd3R : d3 + 1 ≤ R := by omega
  have hd2R : d2 < R := by omega
  have hd1R : d1 < R := by omega
  have hqR : q + 1 ≤ R := by omega
  have hlow_x : d0 + 7 * (d1 + R * (d2 + R * d3)) < M := by
    have s1 : d2 + R * d3 < R * R := by nlinarith
    have s2 : d1 + R * (d2 + R * d3) < R * (R * R) := by nlinarith
    nlinarith
  have hlow_t : 2 + 7 * (q + R * (q + R * q)) < M := by
    have s1 : q + R * q < R * R := by nlinarith
    have s2 : q + R * (q + R * q) < R * (R * R) := by nlinarith
    nlinarith
  have hx : d0 + 7 * (d1 + R * (d2 + R * (d3 + R * d4))) =
      d4 * M + (d0 + 7 * (d1 + R * (d2 + R * d3))) := by rw [hM_def]; ring
  have ht : 2 + 7 * (q + R * (q + R * (q + R * 100))) =
      100 * M + (2 + 7 * (q + R * (q + R * q))) := by rw [hM_def]; ring
  rw [hx, ht]
  constructor <;> nlinarith

/-- The only 3-element multisets from `{29, 30, 33, 38, 41}` summing to `100` are
`{29, 30, 41}` and `{29, 33, 38}`. -/
lemma tag_triple_cases {a b c : ℕ}
    (ha : a = 29 ∨ a = 30 ∨ a = 33 ∨ a = 38 ∨ a = 41)
    (hb : b = 29 ∨ b = 30 ∨ b = 33 ∨ b = 38 ∨ b = 41)
    (hc : c = 29 ∨ c = 30 ∨ c = 33 ∨ c = 38 ∨ c = 41)
    (hsum : a + b + c = 100) :
    ([a, b, c].Perm [29, 30, 41]) ∨ ([a, b, c].Perm [29, 33, 38]) := by
  have p123 : ∀ x y z : ℕ, [x, y, z].Perm [x, y, z] := fun _ _ _ => List.Perm.refl _
  have p132 : ∀ x y z : ℕ, [x, z, y].Perm [x, y, z] :=
    fun _ _ _ => List.Perm.cons _ (List.Perm.swap _ _ _)
  have p213 : ∀ x y z : ℕ, [y, x, z].Perm [x, y, z] := fun _ _ _ => List.Perm.swap _ _ _
  have p231 : ∀ x y z : ℕ, [y, z, x].Perm [x, y, z] :=
    fun _ _ _ => (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  have p312 : ∀ x y z : ℕ, [z, x, y].Perm [x, y, z] :=
    fun _ _ _ => (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  have p321 : ∀ x y z : ℕ, [z, y, x].Perm [x, y, z] :=
    fun _ _ _ => (List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | exact Or.inl (p123 29 30 41)
    | exact Or.inl (p132 29 30 41)
    | exact Or.inl (p213 29 30 41)
    | exact Or.inl (p231 29 30 41)
    | exact Or.inl (p312 29 30 41)
    | exact Or.inl (p321 29 30 41)
    | exact Or.inr (p123 29 33 38)
    | exact Or.inr (p132 29 33 38)
    | exact Or.inr (p213 29 33 38)
    | exact Or.inr (p231 29 33 38)
    | exact Or.inr (p312 29 33 38)
    | exact Or.inr (p321 29 33 38)

/-- Unpacking digits of `elemWA`. -/
lemma unpack_elemWA {q y z : ℕ} (hy : y < q) (hz : z < q) :
    unpack0 (elemWA q y z) = 0 ∧ unpack1 q (elemWA q y z) = q - z ∧
    unpack2 q (elemWA q y z) = q - y ∧ unpack3 q (elemWA q y z) = 0 ∧
    unpack4 q (elemWA q y z) = 29 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemWD`. -/
lemma unpack_elemWD {q y z : ℕ} (hy : y < q) (hz : z < q) :
    unpack0 (elemWD q y z) = 2 ∧ unpack1 q (elemWD q y z) = q - z ∧
    unpack2 q (elemWD q y z) = q - y ∧ unpack3 q (elemWD q y z) = 0 ∧
    unpack4 q (elemWD q y z) = 29 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemH`. -/
lemma unpack_elemH {q x y z : ℕ} (hx : x < q) (hy : y < q) (hz : z < q) :
    unpack0 (elemH q x y z) = 0 ∧ unpack1 q (elemH q x y z) = z ∧
    unpack2 q (elemH q x y z) = y ∧ unpack3 q (elemH q x y z) = q - x ∧
    unpack4 q (elemH q x y z) = 30 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemPD`. -/
lemma unpack_elemPD {q i : ℕ} (hi : i < q) :
    unpack0 (elemPD q i) = 0 ∧ unpack1 q (elemPD q i) = 0 ∧
    unpack2 q (elemPD q i) = 0 ∧ unpack3 q (elemPD q i) = i ∧
    unpack4 q (elemPD q i) = 41 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemPA`. -/
lemma unpack_elemPA {q i : ℕ} (hi : i < q) :
    unpack0 (elemPA q i) = 2 ∧ unpack1 q (elemPA q i) = 0 ∧
    unpack2 q (elemPA q i) = 0 ∧ unpack3 q (elemPA q i) = i ∧
    unpack4 q (elemPA q i) = 41 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemYA`. -/
lemma unpack_elemYA {q j : ℕ} (hj : j < q) :
    unpack0 (elemYA q j) = 1 ∧ unpack1 q (elemYA q j) = 0 ∧
    unpack2 q (elemYA q j) = j ∧ unpack3 q (elemYA q j) = q ∧
    unpack4 q (elemYA q j) = 33 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemYD`. -/
lemma unpack_elemYD {q j : ℕ} (hj : j < q) :
    unpack0 (elemYD q j) = 0 ∧ unpack1 q (elemYD q j) = 0 ∧
    unpack2 q (elemYD q j) = j ∧ unpack3 q (elemYD q j) = q ∧
    unpack4 q (elemYD q j) = 33 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemZA`. -/
lemma unpack_elemZA {q k : ℕ} (hk : k < q) :
    unpack0 (elemZA q k) = 1 ∧ unpack1 q (elemZA q k) = k ∧
    unpack2 q (elemZA q k) = 0 ∧ unpack3 q (elemZA q k) = 0 ∧
    unpack4 q (elemZA q k) = 38 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-- Unpacking digits of `elemZD`. -/
lemma unpack_elemZD {q k : ℕ} (hk : k < q) :
    unpack0 (elemZD q k) = 0 ∧ unpack1 q (elemZD q k) = k ∧
    unpack2 q (elemZD q k) = 0 ∧ unpack3 q (elemZD q k) = 0 ∧
    unpack4 q (elemZD q k) = 38 :=
  unpack_pack3P (by omega) (by omega) (by omega) (by omega)

/-! ### 5. Helper Lemmas on `threeDMValidCheck` and Instance Properties -/

/-- Semantic characterization of `threeDMValidCheck`. -/
lemma threeDMValidCheck_iff (inst : ThreeDMInstance) :
    threeDMValidCheck inst = true ↔
      (∀ t ∈ inst.triples, t.1 < inst.size ∧ t.2.1 < inst.size ∧ t.2.2 < inst.size) ∧
      (∀ i < inst.size, 1 ≤ inst.triples.countP fun t => t.1 == i) ∧
      (∀ j < inst.size, 1 ≤ inst.triples.countP fun t => t.2.1 == j) ∧
      (∀ k < inst.size, 1 ≤ inst.triples.countP fun t => t.2.2 == k) := by
  simp only [threeDMValidCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]

/-- On an invalid `ThreeDMInstance`, `threeDMToThreePartition` returns `[1]`. -/
lemma threeDMToThreePartition_of_invalid {inst : ThreeDMInstance}
    (hv : threeDMValidCheck inst ≠ true) :
    threeDMToThreePartition inst = [1] := by
  unfold threeDMToThreePartition
  rw [ite_eq_right hv]

/-- On a valid `ThreeDMInstance` of size `0`, `threeDMToThreePartition` returns `[10, 10, 10]`. -/
lemma threeDMToThreePartition_of_zero {inst : ThreeDMInstance}
    (hv : threeDMValidCheck inst = true) (hq : inst.size = 0) :
    threeDMToThreePartition inst = [10, 10, 10] := by
  unfold threeDMToThreePartition
  simp [hv, hq]

/-- Decomposition of `threeDMToThreePartition` into its 9 typed sublists for valid `q ≥ 1`. -/
lemma threeDMToThreePartition_eq {inst : ThreeDMInstance}
    (hv : threeDMValidCheck inst = true) (hq : 1 ≤ inst.size) :
    let q := inst.size
    let M := inst.triples
    threeDMToThreePartition inst =
      (M.map fun t => elemWA q t.2.1 t.2.2) ++ (M.map fun t => elemWD q t.2.1 t.2.2) ++
      (M.map fun t => elemH q t.1 t.2.1 t.2.2) ++
      ((List.range q).map fun i => elemPD q i) ++
      ((List.range q).flatMap fun i =>
        List.replicate ((M.countP fun t => t.1 == i) - 1) (elemPA q i)) ++
      ((List.range q).map fun j => elemYA q j) ++
      ((List.range q).flatMap fun j =>
        List.replicate ((M.countP fun t => t.2.1 == j) - 1) (elemYD q j)) ++
      ((List.range q).map fun k => elemZA q k) ++
      ((List.range q).flatMap fun k =>
        List.replicate ((M.countP fun t => t.2.2 == k) - 1) (elemZD q k)) := by
  have hq0 : (inst.size == 0) = false := beq_false_of_ne (by omega)
  simp [threeDMToThreePartition, hv, hq0, elemWA, elemWD, elemH, elemPD, elemPA, elemYA, elemYD,
    elemZA, elemZD]

private lemma sum_countP_eq_length {α : Type*} (L : List α) (f : α → ℕ) (q : ℕ)
    (hlt : ∀ a ∈ L, f a < q) :
    ((List.range q).map fun i => L.countP fun a => f a == i).sum = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : f x < q := hlt x List.mem_cons_self
    have hxs : ∀ a ∈ xs, f a < q := fun a ha => hlt a (List.mem_cons_of_mem x ha)
    have hstep : ((List.range q).map fun i => (x :: xs).countP fun a => f a == i) =
        (List.range q).map fun i =>
          (if f x == i then 1 else 0) + xs.countP fun a => f a == i := by
      refine List.map_congr_left fun i _ => ?_
      simp [List.countP_cons]; omega
    rw [hstep, List.sum_map_add, ih hxs, List.length_cons]
    have hone : ((List.range q).map fun i => if f x == i then 1 else 0).sum = 1 := by
      have hfilt : ((List.range q).map fun i => if f x == i then 1 else 0).sum =
          ((List.range q).filter fun i => f x == i).length := by
        clear hxs ih hstep hx
        induction List.range q with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases hfx : (f x == a)
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact iha
          · simp only [↓reduceIte, List.length_cons]; omega
      rw [hfilt]
      have hfeq : (List.range q).filter (fun i => f x == i) = [f x] := by
        have hnd : ((List.range q).filter fun i => f x == i).Nodup := List.nodup_range.filter _
        have hperm : ((List.range q).filter fun i => f x == i).Perm [f x] :=
          (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).2 fun i => by
            simp only [List.mem_filter, List.mem_range, beq_iff_eq, List.mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hx, h.symm⟩⟩
        exact hperm.eq_singleton
      rw [hfeq]; rfl
    omega

private lemma sum_countP_mul_eq_sum {α : Type*} (L : List α) (f : α → ℕ) (q : ℕ)
    (hlt : ∀ a ∈ L, f a < q) :
    ((List.range q).map fun i => (L.countP fun a => f a == i) * i).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : f x < q := hlt x List.mem_cons_self
    have hxs : ∀ a ∈ xs, f a < q := fun a ha => hlt a (List.mem_cons_of_mem x ha)
    have hstep : ((List.range q).map fun i => ((x :: xs).countP fun a => f a == i) * i) =
        (List.range q).map fun i =>
          (if f x == i then i else 0) + (xs.countP fun a => f a == i) * i := by
      refine List.map_congr_left fun i _ => ?_
      simp only [List.countP_cons]
      cases (f x == i) <;> simp [Nat.add_mul, Nat.add_comm]
    rw [hstep, List.sum_map_add, ih hxs, List.map_cons, List.sum_cons]
    have hfx : ((List.range q).map fun i => if f x == i then i else 0).sum = f x := by
      have hgen : ∀ l : List ℕ, l.Nodup → f x ∈ l →
          (l.map fun i => if f x == i then i else 0).sum = f x := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons a as iha =>
          obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.1 hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases hax : f x = a
          · subst hax
            have hzero : (as.map fun i => if f x == i then i else 0).sum = 0 :=
              List.sum_eq_zero fun y hy => by
                obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
                have hne : (f x == i) = false := beq_false_of_ne fun h => ha_not (h ▸ hi)
                simp [hne]
            simp only [beq_self_eq_true, ↓reduceIte, hzero, Nat.add_zero]
          · have hne : (f x == a) = false := beq_false_of_ne hax
            have hmem' : f x ∈ as := by
              rcases List.mem_cons.1 hmem with rfl | hm
              · exact absurd rfl hax
              · exact hm
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact iha hnd_as hmem'
      exact hgen (List.range q) List.nodup_range (List.mem_range.2 hx)
    omega

private lemma count_flatMap_eq {α β : Type*} [BEq β] (l : List α) (f : α → List β) (e : β) :
    (l.flatMap f).count e = (l.map fun a => (f a).count e).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.count_append, ih]

private lemma sum_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_pack3P_list {α : Type*} (q : ℕ) (L : List α)
    (f4 f3 f2 f1 f0 : α → ℕ) :
    (L.map fun a => pack3P q (f4 a) (f3 a) (f2 a) (f1 a) (f0 a)).sum =
      pack3P q (L.map f4).sum (L.map f3).sum (L.map f2).sum (L.map f1).sum (L.map f0).sum := by
  induction L with
  | nil => simp [pack3P]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold pack3P; ring

/-- Exact multiplicity of `e` in a `flatMap` of `List.replicate` over an injective map `val`. -/
lemma count_replicate_flatMap {q : ℕ} (cnt : ℕ → ℕ) (val : ℕ → ℕ)
    (hinj : ∀ i < q, ∀ j < q, val i = val j → i = j) (e : ℕ) :
    ((List.range q).flatMap fun i => List.replicate (cnt i) (val i)).count e =
      if h : ∃ i < q, val i = e then cnt h.choose else 0 := by
  rw [count_flatMap_eq]
  have hgen : ∀ (l : List ℕ), l.Nodup → (∀ i ∈ l, i < q) →
      (l.map fun i => (List.replicate (cnt i) (val i)).count e).sum =
        if h : ∃ i ∈ l, val i = e then cnt h.choose else 0 := by
    intro l hnd hlt
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.1 hnd
      have ha_lt : a < q := hlt a List.mem_cons_self
      have has_lt : ∀ i ∈ as, i < q := fun i hi => hlt i (List.mem_cons_of_mem a hi)
      rw [List.map_cons, List.sum_cons, List.count_replicate, ih hnd_as has_lt]
      by_cases hva : val a = e
      · have hno : ¬ ∃ i ∈ as, val i = e := by
          rintro ⟨i, hi, hvi⟩
          exact ha_not ((hinj a ha_lt i (has_lt i hi) (hva.trans hvi.symm)) ▸ hi)
        have hex : ∃ i ∈ a :: as, val i = e := ⟨a, List.mem_cons_self, hva⟩
        rw [dite_eq_right hno, dite_eq_left hex, ite_eq_left (beq_iff_eq.2 hva), Nat.add_zero]
        have hch := hex.choose_spec
        have heq : hex.choose = a := hinj _ (hlt _ hch.1) _ ha_lt (hch.2.trans hva.symm)
        rw [heq]
      · rw [ite_eq_right (by simpa using hva), Nat.zero_add]
        by_cases hhas : ∃ i ∈ as, val i = e
        · have hex : ∃ i ∈ a :: as, val i = e :=
            let ⟨i, hi, hv⟩ := hhas; ⟨i, List.mem_cons_of_mem a hi, hv⟩
          rw [dite_eq_left hhas, dite_eq_left hex]
          have h1 := hhas.choose_spec
          have h2 := hex.choose_spec
          have heq : hhas.choose = hex.choose :=
            hinj _ (has_lt _ h1.1) _ (hlt _ h2.1) (h1.2.trans h2.2.symm)
          rw [heq]
        · have hno : ¬ ∃ i ∈ a :: as, val i = e := by
            rintro ⟨i, hi, hv⟩
            rcases List.mem_cons.1 hi with rfl | hi'
            · exact hva hv
            · exact hhas ⟨i, hi', hv⟩
          rw [dite_eq_right hhas, dite_eq_right hno]
  simpa only [List.mem_range] using
    hgen (List.range q) List.nodup_range (fun i hi => List.mem_range.1 hi)

/-- Exact length, sum, and strict `(T / 4, T / 2)` bounds of `threeDMToThreePartition inst`
whenever `threeDMValidCheck inst = true` and `1 ≤ inst.size`. -/
theorem threeDMToThreePartition_props {inst : ThreeDMInstance}
    (hv : threeDMValidCheck inst = true) (hq : 1 ≤ inst.size) :
    let S := threeDMToThreePartition inst
    let q := inst.size
    let m := inst.triples.length
    1 ≤ m ∧ S.length = 3 * (2 * m) ∧ S.sum = (2 * m) * tgt3P q ∧
      ∀ s ∈ S, tgt3P q < 4 * s ∧ 2 * s < tgt3P q := by
  obtain ⟨hlt, hcx, hcy, hcz⟩ := (threeDMValidCheck_iff inst).1 hv
  set q := inst.size
  set M := inst.triples
  set m := M.length
  have hm_pos : 1 ≤ m := by
    have h0 := hcx 0 (by omega)
    have hle := List.countP_le_length (p := fun t : ℕ × ℕ × ℕ => t.1 == 0) (l := M)
    omega
  have hS_eq := threeDMToThreePartition_eq hv hq
  have hsum_cx := sum_countP_eq_length M Prod.fst q (fun t ht => (hlt t ht).1)
  have hsum_cy := sum_countP_eq_length M (fun t => t.2.1) q (fun t ht => (hlt t ht).2.1)
  have hsum_cz := sum_countP_eq_length M (fun t => t.2.2) q (fun t ht => (hlt t ht).2.2)
  have hsub_len : ∀ (f : ℕ → ℕ), (∀ i < q, 1 ≤ f i) →
      ((List.range q).map fun i => f i - 1).sum + q = ((List.range q).map f).sum := by
    intro f hf
    have h1 : ((List.range q).map f).sum = ((List.range q).map fun i => (f i - 1) + 1).sum := by
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have := hf i (List.mem_range.1 hi); omega
    rw [h1, List.sum_map_add]
    simp
  have hlenPA : ((List.range q).flatMap fun i =>
      List.replicate ((M.countP fun t => t.1 == i) - 1) (elemPA q i)).length + q = m := by
    rw [List.length_flatMap]
    simpa [List.length_replicate, Function.comp_def, hsum_cx] using
      hsub_len (fun i => M.countP fun t => t.1 == i) hcx
  have hlenYD : ((List.range q).flatMap fun j =>
      List.replicate ((M.countP fun t => t.2.1 == j) - 1) (elemYD q j)).length + q = m := by
    rw [List.length_flatMap]
    simpa [List.length_replicate, Function.comp_def, hsum_cy] using
      hsub_len (fun j => M.countP fun t => t.2.1 == j) hcy
  have hlenZD : ((List.range q).flatMap fun k =>
      List.replicate ((M.countP fun t => t.2.2 == k) - 1) (elemZD q k)).length + q = m := by
    rw [List.length_flatMap]
    simpa [List.length_replicate, Function.comp_def, hsum_cz] using
      hsub_len (fun k => M.countP fun t => t.2.2 == k) hcz
  refine ⟨hm_pos, ?_, ?_, ?_⟩
  · rw [hS_eq]
    dsimp only [q, M, m] at hlenPA hlenYD hlenZD ⊢
    simp only [List.length_append, List.length_map, List.length_range]
    omega
  · rw [hS_eq]
    simp only [List.sum_append]
    have hsubX : (M.map fun t => q - t.1).sum + (M.map Prod.fst).sum = m * q := by
      rw [← List.sum_map_add]
      have heq : (M.map fun t => q - t.1 + t.1) = M.map fun _ => q :=
        List.map_congr_left fun t ht => by have := (hlt t ht).1; omega
      rw [heq]; simp [m]
    have hsubY : (M.map fun t => q - t.2.1).sum + (M.map fun t => t.2.1).sum = m * q := by
      rw [← List.sum_map_add]
      have heq : (M.map fun t => q - t.2.1 + t.2.1) = M.map fun _ => q :=
        List.map_congr_left fun t ht => by have := (hlt t ht).2.1; omega
      rw [heq]; simp [m]
    have hsubZ : (M.map fun t => q - t.2.2).sum + (M.map fun t => t.2.2).sum = m * q := by
      rw [← List.sum_map_add]
      have heq : (M.map fun t => q - t.2.2 + t.2.2) = M.map fun _ => q :=
        List.map_congr_left fun t ht => by have := (hlt t ht).2.2; omega
      rw [heq]; simp [m]
    have hsum_WA : (M.map fun t => elemWA q t.2.1 t.2.2).sum =
        pack3P q (29 * m) 0 (m * q - (M.map fun t => t.2.1).sum)
          (m * q - (M.map fun t => t.2.2).sum) 0 := by
      have h1 := sum_pack3P_list q M (fun _ => 29) (fun _ => 0) (fun t => q - t.2.1)
        (fun t => q - t.2.2) (fun _ => 0)
      simpa [elemWA, m, show (M.map fun t => q - t.2.1).sum = m * q - (M.map fun t => t.2.1).sum
        by omega, show (M.map fun t => q - t.2.2).sum = m * q - (M.map fun t => t.2.2).sum by
        omega, Nat.mul_comm] using h1
    have hsum_WD : (M.map fun t => elemWD q t.2.1 t.2.2).sum =
        pack3P q (29 * m) 0 (m * q - (M.map fun t => t.2.1).sum)
          (m * q - (M.map fun t => t.2.2).sum) (2 * m) := by
      have h1 := sum_pack3P_list q M (fun _ => 29) (fun _ => 0) (fun t => q - t.2.1)
        (fun t => q - t.2.2) (fun _ => 2)
      simpa [elemWD, m, show (M.map fun t => q - t.2.1).sum = m * q - (M.map fun t => t.2.1).sum
        by omega, show (M.map fun t => q - t.2.2).sum = m * q - (M.map fun t => t.2.2).sum by
        omega, Nat.mul_comm] using h1
    have hsum_H : (M.map fun t => elemH q t.1 t.2.1 t.2.2).sum =
        pack3P q (30 * m) (m * q - (M.map Prod.fst).sum) (M.map fun t => t.2.1).sum
          (M.map fun t => t.2.2).sum 0 := by
      have h1 := sum_pack3P_list q M (fun _ => 30) (fun t => q - t.1) (fun t => t.2.1)
        (fun t => t.2.2) (fun _ => 0)
      simpa [elemH, m, show (M.map fun t => q - t.1).sum = m * q - (M.map Prod.fst).sum by omega,
        Nat.mul_comm] using h1
    have hsum_P : ((List.range q).map fun i => elemPD q i).sum +
        ((List.range q).flatMap fun i =>
          List.replicate ((M.countP fun t => t.1 == i) - 1) (elemPA q i)).sum =
        pack3P q (41 * m) (M.map Prod.fst).sum 0 0 (2 * (m - q)) := by
      have hrep : ((List.range q).flatMap fun i =>
          List.replicate ((M.countP fun t => t.1 == i) - 1) (elemPA q i)).sum =
          ((List.range q).map fun i => ((M.countP fun t => t.1 == i) - 1) * elemPA q i).sum := by
        rw [sum_flatMap_eq]
        congr 1; refine List.map_congr_left fun i _ => by simp [List.sum_replicate]
      rw [hrep, ← List.sum_map_add]
      have hcomb : ((List.range q).map fun i =>
          elemPD q i + ((M.countP fun t => t.1 == i) - 1) * elemPA q i) =
          (List.range q).map fun i =>
            pack3P q (41 * (M.countP fun t => t.1 == i)) ((M.countP fun t => t.1 == i) * i)
              0 0 (2 * ((M.countP fun t => t.1 == i) - 1)) := by
        refine List.map_congr_left fun i hi => ?_
        have h1 := hcx i (List.mem_range.1 hi)
        unfold elemPD elemPA pack3P
        set c := M.countP fun t => t.1 == i
        obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        rw [hd]; simp only [Nat.add_sub_cancel]; ring
      rw [hcomb, sum_pack3P_list]
      have h4 : ((List.range q).map fun i => 41 * M.countP fun t => t.1 == i).sum = 41 * m := by
        rw [show (fun i => 41 * M.countP fun t => t.1 == i) =
          (41 * ·) ∘ (fun i => M.countP fun t => t.1 == i) from rfl, ← List.map_map,
          List.sum_map_mul_left, List.map_id', hsum_cx]
      have h3 := sum_countP_mul_eq_sum M Prod.fst q (fun t ht => (hlt t ht).1)
      have h0 : ((List.range q).map fun i => 2 * ((M.countP fun t => t.1 == i) - 1)).sum =
          2 * (m - q) := by
        rw [show (fun i => 2 * ((M.countP fun t => t.1 == i) - 1)) =
          (2 * ·) ∘ (fun i => (M.countP fun t => t.1 == i) - 1) from rfl, ← List.map_map,
          List.sum_map_mul_left, List.map_id']
        have hs := hsub_len (fun i => M.countP fun t => t.1 == i) hcx
        rw [hsum_cx] at hs
        have : ((List.range q).map fun i => (M.countP fun t => t.1 == i) - 1).sum = m - q := by
          omega
        rw [this]
      rw [h4, h3, h0]; simp
    have hsum_Y : ((List.range q).map fun j => elemYA q j).sum +
        ((List.range q).flatMap fun j =>
          List.replicate ((M.countP fun t => t.2.1 == j) - 1) (elemYD q j)).sum =
        pack3P q (33 * m) (m * q) (M.map fun t => t.2.1).sum 0 q := by
      have hrep : ((List.range q).flatMap fun j =>
          List.replicate ((M.countP fun t => t.2.1 == j) - 1) (elemYD q j)).sum =
          ((List.range q).map fun j => ((M.countP fun t => t.2.1 == j) - 1) * elemYD q j).sum := by
        rw [sum_flatMap_eq]
        congr 1; refine List.map_congr_left fun j _ => by simp [List.sum_replicate]
      rw [hrep, ← List.sum_map_add]
      have hcomb : ((List.range q).map fun j =>
          elemYA q j + ((M.countP fun t => t.2.1 == j) - 1) * elemYD q j) =
          (List.range q).map fun j =>
            pack3P q (33 * (M.countP fun t => t.2.1 == j)) ((M.countP fun t => t.2.1 == j) * q)
              ((M.countP fun t => t.2.1 == j) * j) 0 1 := by
        refine List.map_congr_left fun j hj => ?_
        have h1 := hcy j (List.mem_range.1 hj)
        unfold elemYA elemYD pack3P
        set c := M.countP fun t => t.2.1 == j
        obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        rw [hd]; simp only [Nat.add_sub_cancel]; ring
      rw [hcomb, sum_pack3P_list]
      have h4 : ((List.range q).map fun j => 33 * M.countP fun t => t.2.1 == j).sum = 33 * m := by
        rw [show (fun j => 33 * M.countP fun t => t.2.1 == j) =
          (33 * ·) ∘ (fun j => M.countP fun t => t.2.1 == j) from rfl, ← List.map_map,
          List.sum_map_mul_left, List.map_id', hsum_cy]
      have h3 : ((List.range q).map fun j => (M.countP fun t => t.2.1 == j) * q).sum = m * q := by
        rw [show (fun j => (M.countP fun t => t.2.1 == j) * q) =
          (· * q) ∘ (fun j => M.countP fun t => t.2.1 == j) from rfl, ← List.map_map,
          List.sum_map_mul_right, List.map_id', hsum_cy]
      have h2 := sum_countP_mul_eq_sum M (fun t => t.2.1) q (fun t ht => (hlt t ht).2.1)
      rw [h4, h3, h2]; simp
    have hsum_Z : ((List.range q).map fun k => elemZA q k).sum +
        ((List.range q).flatMap fun k =>
          List.replicate ((M.countP fun t => t.2.2 == k) - 1) (elemZD q k)).sum =
        pack3P q (38 * m) 0 0 (M.map fun t => t.2.2).sum q := by
      have hrep : ((List.range q).flatMap fun k =>
          List.replicate ((M.countP fun t => t.2.2 == k) - 1) (elemZD q k)).sum =
          ((List.range q).map fun k => ((M.countP fun t => t.2.2 == k) - 1) * elemZD q k).sum := by
        rw [sum_flatMap_eq]
        congr 1; refine List.map_congr_left fun k _ => by simp [List.sum_replicate]
      rw [hrep, ← List.sum_map_add]
      have hcomb : ((List.range q).map fun k =>
          elemZA q k + ((M.countP fun t => t.2.2 == k) - 1) * elemZD q k) =
          (List.range q).map fun k =>
            pack3P q (38 * (M.countP fun t => t.2.2 == k)) 0 0
              ((M.countP fun t => t.2.2 == k) * k) 1 := by
        refine List.map_congr_left fun k hk => ?_
        have h1 := hcz k (List.mem_range.1 hk)
        unfold elemZA elemZD pack3P
        set c := M.countP fun t => t.2.2 == k
        obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        rw [hd]; simp only [Nat.add_sub_cancel]; ring
      rw [hcomb, sum_pack3P_list]
      have h4 : ((List.range q).map fun k => 38 * M.countP fun t => t.2.2 == k).sum = 38 * m := by
        rw [show (fun k => 38 * M.countP fun t => t.2.2 == k) =
          (38 * ·) ∘ (fun k => M.countP fun t => t.2.2 == k) from rfl, ← List.map_map,
          List.sum_map_mul_left, List.map_id', hsum_cz]
      have h1 := sum_countP_mul_eq_sum M (fun t => t.2.2) q (fun t ht => (hlt t ht).2.2)
      rw [h4, h1]; simp
    have hmq : q ≤ m := by omega
    have hregroup :
        (M.map fun t => elemWA q t.2.1 t.2.2).sum + (M.map fun t => elemWD q t.2.1 t.2.2).sum +
        (M.map fun t => elemH q t.1 t.2.1 t.2.2).sum +
        (((List.range q).map fun i => elemPD q i).sum +
          ((List.range q).flatMap fun i =>
            List.replicate ((M.countP fun t => t.1 == i) - 1) (elemPA q i)).sum) +
        (((List.range q).map fun j => elemYA q j).sum +
          ((List.range q).flatMap fun j =>
            List.replicate ((M.countP fun t => t.2.1 == j) - 1) (elemYD q j)).sum) +
        (((List.range q).map fun k => elemZA q k).sum +
          ((List.range q).flatMap fun k =>
            List.replicate ((M.countP fun t => t.2.2 == k) - 1) (elemZD q k)).sum) =
        (2 * m) * tgt3P q := by
      rw [hsum_WA, hsum_WD, hsum_H, hsum_P, hsum_Y, hsum_Z]
      rw [pack3P_add, pack3P_add, pack3P_add, pack3P_add, pack3P_add, tgt3P, mul_pack3P]
      congr 1 <;> (simp only [Nat.mul_assoc]; omega)
    linarith
  · intro s hs
    rw [hS_eq] at hs
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_replicate] at hs
    rcases hs with (((((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) |
        ⟨i, hi, rfl⟩) | ⟨i, hi, _, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, _, rfl⟩) |
        ⟨k, hk, rfl⟩) | ⟨k, hk, _, rfl⟩
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have := hlt t ht
      exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact pack3P_strict_bounds (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Papers.arxiv_2511_16812
