module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Sparse Quantum State Preparation

This module defines the quantum circuit model, resource metrics (size, ASAP depth, and exact
unitary inversion), bit-string and `(n, r)`-unary encodings (`Definition 1` of
`arXiv:2506.16964`), and sparse quantum state preparation specifications on top of
`Cslib.Quantum.Circuit` and `Cslib.Quantum.Qubits`.

## Main definitions

* `Papers.arxiv_2506_16964.elementaryGateSet`: arbitrary single-qubit gates and CNOT.
* `Papers.arxiv_2506_16964.IsElementary`, `Papers.arxiv_2506_16964.circuitSize`,
  `Papers.arxiv_2506_16964.circuitDepth`: gate-set membership, size, and ASAP circuit depth.
* `Papers.arxiv_2506_16964.dagger`: exact unitary inverse of a quantum circuit.
* `Papers.arxiv_2506_16964.bitStringToNat`, `Papers.arxiv_2506_16964.natToBitString`,
  `Papers.arxiv_2506_16964.bitSlice`, `Papers.arxiv_2506_16964.unaryEncode`,
  `Papers.arxiv_2506_16964.nrUnaryEncode`: big-endian bit strings, slices, unary encoding `e_x`,
  and `(n, r)`-unary encoding (`Definition 1`).
* `Papers.arxiv_2506_16964.SparseState`, `Papers.arxiv_2506_16964.PreparesWithAncillas`:
  exact `n`-qubit `d`-sparse quantum state preparation with `m` clean ancillary qubits.

## Main results

* `Papers.arxiv_2506_16964.circuitDepth_le_iff_validSchedule`: exact equivalence between ASAP
  wire-tracking depth and parallel layer schedules.
* `Papers.arxiv_2506_16964.circuitDepth_append_le`,
  `Papers.arxiv_2506_16964.circuitDepth_append_of_disjointWires`,
  `Papers.arxiv_2506_16964.circuitDepth_mapWires`,
  `Papers.arxiv_2506_16964.circuitDepth_dagger`: compositionality of circuit depth.
* `Papers.arxiv_2506_16964.eval_dagger_eval`, `Papers.arxiv_2506_16964.eval_eval_dagger`:
  exact uncomputation via circuit inversion.

## References

* Jingquan Luo, Guanzhong Li, Lvzhou Li, *Space-time tradeoff for sparse quantum state
  preparation*, arXiv:2506.16964 (2025).
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum Finset

/-! ### Elementary gate set and circuit resources -/

/-- The standard elementary gate set consisting of arbitrary single-qubit gates (`arity = 1`) and
the two-qubit `CNOT` gate (`Cslib.Quantum.Gate.cnot`). -/
def elementaryGateSet : Set (Σ k, Gate k) :=
  {p | p.1 = 1 ∨ p = ⟨2, Gate.cnot⟩}

/-- A circuit is elementary if every placed gate is a single-qubit gate or a CNOT gate. -/
def IsElementary {N : ℕ} (C : Circuit N) : Prop :=
  C.IsOver elementaryGateSet

theorem isElementary_nil {N : ℕ} : IsElementary ([] : Circuit N) := by
  intro g hg
  simp at hg

theorem isElementary_iff {N : ℕ} {C : Circuit N} :
    IsElementary C ↔
      ∀ g ∈ C, g.arity = 1 ∨ (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ :=
  Iff.rfl

theorem isElementary_cons {N : ℕ} {g : PlacedGate N} {C : Circuit N} :
    IsElementary (g :: C) ↔ (g.arity = 1 ∨ (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩) ∧
      IsElementary C := by
  simp [IsElementary, Circuit.IsOver, elementaryGateSet]

theorem isElementary_append {N : ℕ} {C D : Circuit N} :
    IsElementary (C ++ D) ↔ IsElementary C ∧ IsElementary D := by
  constructor
  · intro h
    exact ⟨fun g hg => h g (List.mem_append_left _ hg),
      fun g hg => h g (List.mem_append_right _ hg)⟩
  · rintro ⟨hC, hD⟩ g hg
    rcases List.mem_append.mp hg with hgC | hgD
    · exact hC g hgC
    · exact hD g hgD

theorem isElementary_flatten {N : ℕ} {L : List (Circuit N)} :
    IsElementary L.flatten ↔ ∀ C ∈ L, IsElementary C := by
  induction L with
  | nil => simp [isElementary_nil]
  | cons C L ih => simp [isElementary_append, ih]

theorem isElementary_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m}
    (hC : IsElementary C) : IsElementary (Circuit.mapWires e C) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact hC g' hg'

/-- The gate count (size) of a quantum circuit. -/
def circuitSize {N : ℕ} (C : Circuit N) : ℕ :=
  C.length

@[simp] theorem circuitSize_nil {N : ℕ} : circuitSize ([] : Circuit N) = 0 := by
  simp [circuitSize]

@[simp] theorem circuitSize_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    circuitSize (g :: C) = circuitSize C + 1 := by
  simp [circuitSize]

@[simp] theorem circuitSize_append {N : ℕ} (C D : Circuit N) :
    circuitSize (C ++ D) = circuitSize C + circuitSize D := by
  simp [circuitSize]

@[simp] theorem circuitSize_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    circuitSize (Circuit.mapWires e C) = circuitSize C := by
  simp [circuitSize, Circuit.mapWires]

theorem circuitSize_flatten {N : ℕ} (L : List (Circuit N)) :
    circuitSize L.flatten = (L.map circuitSize).sum := by
  induction L with
  | nil => simp
  | cons C L ih => simp [circuitSize_append, ih]

/-! ### Wire-tracking ASAP circuit depth and parallel schedules -/

/-- A gate touches qubit `q`. -/
def GateTouches {N : ℕ} (g : PlacedGate N) (q : Fin N) : Prop :=
  ∃ i, g.wires i = q

/-- Two placed gates share at least one qubit wire. -/
def SharesWire {N : ℕ} (g₁ g₂ : PlacedGate N) : Prop :=
  ∃ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a = g₂.wires b

theorem sharesWire_symm {N : ℕ} {g₁ g₂ : PlacedGate N} (h : SharesWire g₁ g₂) :
    SharesWire g₂ g₁ := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem sharesWire_mapWires_iff {m N : ℕ} (e : Fin m ↪ Fin N) (g₁ g₂ : PlacedGate m) :
    SharesWire (g₁.mapWires e) (g₂.mapWires e) ↔ SharesWire g₁ g₂ := by
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, e.injective hab⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, congrArg e hab⟩

/-- A circuit touches qubit `q`. -/
def CircuitTouches {N : ℕ} (C : Circuit N) (q : Fin N) : Prop :=
  ∃ g ∈ C, GateTouches g q

theorem circuitTouches_iff {N : ℕ} {C : Circuit N} {q : Fin N} :
    CircuitTouches C q ↔ ∃ g ∈ C, ∃ i, g.wires i = q :=
  Iff.rfl

@[simp] theorem circuitTouches_nil {N : ℕ} (q : Fin N) :
    ¬CircuitTouches ([] : Circuit N) q := by
  rintro ⟨g, hg, _⟩; simp at hg

theorem circuitTouches_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) (q : Fin N) :
    CircuitTouches (g :: C) q ↔ (∃ i, g.wires i = q) ∨ CircuitTouches C q := by
  constructor
  · rintro ⟨g', hg', hq⟩
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact Or.inl hq
    · exact Or.inr ⟨g', hg', hq⟩
  · rintro (hq | ⟨g', hg', hq⟩)
    · exact ⟨g, by simp, hq⟩
    · exact ⟨g', by simp [hg'], hq⟩

theorem circuitTouches_append {N : ℕ} (C D : Circuit N) (q : Fin N) :
    CircuitTouches (C ++ D) q ↔ CircuitTouches C q ∨ CircuitTouches D q := by
  constructor
  · rintro ⟨g, hg, hq⟩
    rcases List.mem_append.mp hg with hgC | hgD
    · exact Or.inl ⟨g, hgC, hq⟩
    · exact Or.inr ⟨g, hgD, hq⟩
  · rintro (⟨g, hg, hq⟩ | ⟨g, hg, hq⟩)
    · exact ⟨g, List.mem_append_left _ hg, hq⟩
    · exact ⟨g, List.mem_append_right _ hg, hq⟩

theorem circuitTouches_flatten {N : ℕ} (L : List (Circuit N)) (q : Fin N) :
    CircuitTouches L.flatten q ↔ ∃ C ∈ L, CircuitTouches C q := by
  induction L with
  | nil => simp
  | cons C L ih => simp [circuitTouches_append, ih]

/-- Two circuits act on disjoint sets of qubits. -/
def DisjointWires {N : ℕ} (C D : Circuit N) : Prop :=
  ∀ q, ¬(CircuitTouches C q ∧ CircuitTouches D q)

theorem disjointWires_iff {N : ℕ} {C D : Circuit N} :
    DisjointWires C D ↔ ∀ q, ¬(CircuitTouches C q ∧ CircuitTouches D q) :=
  Iff.rfl

theorem disjointWires_symm {N : ℕ} {C D : Circuit N} (h : DisjointWires C D) :
    DisjointWires D C := fun q ⟨hD, hC⟩ => h q ⟨hC, hD⟩

theorem disjointWires_nil_left {N : ℕ} (C : Circuit N) : DisjointWires [] C := by
  intro q ⟨⟨g, hg, _⟩, _⟩; simp at hg

theorem disjointWires_nil_right {N : ℕ} (C : Circuit N) : DisjointWires C [] :=
  disjointWires_symm (disjointWires_nil_left C)

theorem disjointWires_append_left {N : ℕ} {C₁ C₂ D : Circuit N}
    (h₁ : DisjointWires C₁ D) (h₂ : DisjointWires C₂ D) : DisjointWires (C₁ ++ C₂) D := by
  intro q ⟨⟨g, hg, hq⟩, hD⟩
  rcases List.mem_append.mp hg with hg₁ | hg₂
  · exact h₁ q ⟨⟨g, hg₁, hq⟩, hD⟩
  · exact h₂ q ⟨⟨g, hg₂, hq⟩, hD⟩

theorem disjointWires_append_right {N : ℕ} {C D₁ D₂ : Circuit N}
    (h₁ : DisjointWires C D₁) (h₂ : DisjointWires C D₂) : DisjointWires C (D₁ ++ D₂) :=
  disjointWires_symm (disjointWires_append_left (disjointWires_symm h₁) (disjointWires_symm h₂))

theorem circuitTouches_mapWires_imp {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m} {q : Fin N}
    (h : CircuitTouches (Circuit.mapWires e C) q) : ∃ i : Fin m, e i = q := by
  obtain ⟨g, hg, a, ha⟩ := h
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  exact ⟨g'.wires a, ha⟩

theorem disjointWires_mapWires {m₁ m₂ N : ℕ} {e₁ : Fin m₁ ↪ Fin N} {e₂ : Fin m₂ ↪ Fin N}
    (he : ∀ i j, e₁ i ≠ e₂ j) (C₁ : Circuit m₁) (C₂ : Circuit m₂) :
    DisjointWires (Circuit.mapWires e₁ C₁) (Circuit.mapWires e₂ C₂) := by
  intro q ⟨h₁, h₂⟩
  obtain ⟨i, hi⟩ := circuitTouches_mapWires_imp e₁ h₁
  obtain ⟨j, hj⟩ := circuitTouches_mapWires_imp e₂ h₂
  exact he i j (hi.trans hj.symm)

/-- Update wire timestamps when scheduling a single placed gate `g` as soon as possible. -/
noncomputable def stepWireDepths {N : ℕ} (t : Fin N → ℕ) (g : PlacedGate N) : Fin N → ℕ :=
  let d := Finset.univ.sup (fun i : Fin g.arity => t (g.wires i)) + 1
  fun q => @ite ℕ (GateTouches g q) (Classical.propDecidable _) d (t q)

/-- The per-wire ASAP completion depth after running circuit `C`. -/
noncomputable def wireDepths {N : ℕ} (C : Circuit N) : Fin N → ℕ :=
  C.foldl stepWireDepths (fun _ => 0)

/-- The ASAP circuit depth (minimum number of parallel layers of wire-disjoint gates). -/
noncomputable def circuitDepth {N : ℕ} (C : Circuit N) : ℕ :=
  Finset.univ.sup (wireDepths C)

/-- A circuit `C` admits a valid parallel schedule of at most `D` layers if each non-nullary gate
can be assigned a layer index `< D` that strictly increases along every wire-sharing dependency. -/
def ValidSchedule {N : ℕ} (C : Circuit N) (D : ℕ) : Prop :=
  ∃ s : Fin C.length → ℕ,
    (∀ i, 0 < (C.get i).arity → s i < D) ∧
    (∀ i j : Fin C.length, i.val < j.val → SharesWire (C.get i) (C.get j) → s i < s j)

private theorem wireDepths_append_singleton {N : ℕ} (C : Circuit N) (g : PlacedGate N) :
    wireDepths (C ++ [g]) = stepWireDepths (wireDepths C) g := by
  simp [wireDepths, List.foldl_append]

private theorem wireDepths_mono_append_singleton {N : ℕ} (C : Circuit N) (g : PlacedGate N)
    (q : Fin N) : wireDepths C q ≤ wireDepths (C ++ [g]) q := by
  rw [wireDepths_append_singleton]
  simp only [stepWireDepths]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    exact le_trans (Finset.le_sup (f := fun j : Fin g.arity => wireDepths C (g.wires j))
      (Finset.mem_univ i)) (Nat.le_succ _)
  · exact le_rfl

private theorem wireDepths_take_mono {N : ℕ} (C : Circuit N) {a b : ℕ} (hab : a ≤ b) (q : Fin N) :
    wireDepths (C.take a) q ≤ wireDepths (C.take b) q := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle := ih (Nat.lt_succ_iff.mp hlt)
      by_cases hb : b < C.length
      · rw [List.take_succ_eq_append_getElem hb]
        exact le_trans hle (wireDepths_mono_append_singleton _ _ q)
      · have : C.take (b + 1) = C.take b := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [this]; exact hle

private theorem wireDepths_le_of_validSchedule {N : ℕ} (C : Circuit N) (D : ℕ)
    (s : Fin C.length → ℕ)
    (hsD : ∀ i, 0 < (C.get i).arity → s i < D)
    (hsOrd : ∀ i j : Fin C.length, i.val < j.val → SharesWire (C.get i) (C.get j) → s i < s j) :
    ∀ q : Fin N,
      (¬CircuitTouches C q → wireDepths C q = 0) ∧
      (∀ i : Fin C.length, GateTouches (C.get i) q →
        (∀ k : Fin C.length, i.val < k.val → ¬GateTouches (C.get k) q) →
        wireDepths C q ≤ s i + 1) := by
  induction C using List.reverseRecOn with
  | nil =>
    intro q
    exact ⟨fun _ => rfl, fun i => Fin.elim0 i⟩
  | append_singleton C g ih =>
    have hlen : (C ++ [g]).length = C.length + 1 := by simp
    let s' : Fin C.length → ℕ := fun i => s ⟨i.val, by rw [hlen]; omega⟩
    have hget : ∀ i : Fin C.length,
        (C ++ [g]).get ⟨i.val, by rw [hlen]; omega⟩ = C.get i := fun i => by
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
    have hlast : (C ++ [g]).get ⟨C.length, by rw [hlen]; omega⟩ = g := by
      simp [List.get_eq_getElem]
    have ih' := ih s'
      (fun i hi => by
        have h1 := hsD ⟨i.val, by rw [hlen]; omega⟩
        rw [hget i] at h1
        exact h1 hi)
      (fun i j hij hsh => by
        have h1 := hsOrd ⟨i.val, by rw [hlen]; omega⟩ ⟨j.val, by rw [hlen]; omega⟩ hij
        rw [hget i, hget j] at h1
        exact h1 hsh)
    intro q
    constructor
    · intro hnt
      rw [wireDepths_append_singleton]
      have hntg : ¬GateTouches g q := fun hg => hnt ⟨g, by simp, hg⟩
      have hntC : ¬CircuitTouches C q := fun ⟨g', hg', hq⟩ =>
        hnt ⟨g', List.mem_append_left _ hg', hq⟩
      simp only [stepWireDepths]
      rw [ite_eq_right hntg]
      exact (ih' q).1 hntC
    · intro i hi hmax
      rw [wireDepths_append_singleton]
      simp only [stepWireDepths]
      by_cases hq : GateTouches g q
      · rw [ite_eq_left hq]
        have hi_eq : i.val = C.length := by
          by_contra hne
          have hlt : i.val < C.length := by have h := i.isLt; simp at h; omega
          have hlast_t : GateTouches ((C ++ [g]).get ⟨C.length, by rw [hlen]; omega⟩) q := by
            rw [hlast]; exact hq
          exact hmax ⟨C.length, by rw [hlen]; omega⟩ hlt hlast_t
        have his : s i = s ⟨C.length, by rw [hlen]; omega⟩ := congrArg s (Fin.ext hi_eq)
        rw [his]
        refine Nat.succ_le_succ (Finset.sup_le fun a _ => ?_)
        by_cases htouch : CircuitTouches C (g.wires a)
        · classical
          have hex : ∃ k : Fin C.length, GateTouches (C.get k) (g.wires a) := by
            obtain ⟨g', hg', ha'⟩ := htouch
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg'
            exact ⟨⟨k, hk⟩, ha'⟩
          let S : Finset (Fin C.length) :=
            Finset.univ.filter fun k => GateTouches (C.get k) (g.wires a)
          have hS : S.Nonempty := by
            obtain ⟨k, hk⟩ := hex
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          let kmax := S.max' hS
          have hkmax_mem : GateTouches (C.get kmax) (g.wires a) :=
            (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
          have hkmax_last : ∀ k : Fin C.length, kmax.val < k.val →
              ¬GateTouches (C.get k) (g.wires a) := by
            intro k hk hgk
            have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩)
            exact absurd hk (not_lt.mpr hle)
          have hle1 := (ih' (g.wires a)).2 kmax hkmax_mem hkmax_last
          obtain ⟨b, hb⟩ := hkmax_mem
          have hlt2 : s' kmax < s ⟨C.length, by rw [hlen]; omega⟩ := by
            have h1 := hsOrd ⟨kmax.val, by rw [hlen]; omega⟩ ⟨C.length, by rw [hlen]; omega⟩
              kmax.isLt
            rw [hget kmax, hlast] at h1
            exact h1 ⟨b, a, hb⟩
          omega
        · rw [(ih' (g.wires a)).1 htouch]
          exact Nat.zero_le _
      · rw [ite_eq_right hq]
        have hilt : i.val < C.length := by
          have hne : i.val ≠ C.length := by
            intro heq
            have hgi : (C ++ [g]).get i = g := by
              have : i = ⟨C.length, by rw [hlen]; omega⟩ := Fin.ext heq
              rw [this, hlast]
            exact hq (hgi ▸ hi)
          have h := i.isLt; simp at h; omega
        let i' : Fin C.length := ⟨i.val, hilt⟩
        have hi' : GateTouches (C.get i') q := by
          have hgi : (C ++ [g]).get i = C.get i' := hget i'
          exact hgi ▸ hi
        have hmax' : ∀ k : Fin C.length, i'.val < k.val → ¬GateTouches (C.get k) q := by
          intro k hk hgk
          have hgk' : GateTouches ((C ++ [g]).get ⟨k.val, by rw [hlen]; omega⟩) q := by
            rw [hget k]; exact hgk
          exact hmax ⟨k.val, by rw [hlen]; omega⟩ hk hgk'
        have hle := (ih' q).2 i' hi' hmax'
        have hseq : s' i' = s i := congrArg s (Fin.ext rfl)
        omega

/-- **Exact equivalence between ASAP circuit depth and parallel schedules**: `circuitDepth C ≤ D`
if and only if `C` admits a valid schedule using at most `D` layers. -/
theorem circuitDepth_le_iff_validSchedule {N : ℕ} (C : Circuit N) (D : ℕ) :
    circuitDepth C ≤ D ↔ ValidSchedule C D := by
  constructor
  · intro hD
    let s : Fin C.length → ℕ := fun i =>
      Finset.univ.sup fun a : Fin (C.get i).arity => wireDepths (C.take i.val) ((C.get i).wires a)
    refine ⟨s, ?_, ?_⟩
    · intro i hi
      let a₀ : Fin (C.get i).arity := ⟨0, hi⟩
      have htake : C.take (i.val + 1) = C.take i.val ++ [C.get i] := by
        rw [List.take_succ_eq_append_getElem i.isLt, List.get_eq_getElem]
      have h1 : s i + 1 = wireDepths (C.take (i.val + 1)) ((C.get i).wires a₀) := by
        rw [htake, wireDepths_append_singleton]
        simp only [stepWireDepths, s]
        rw [ite_eq_left ⟨a₀, rfl⟩]
      have h2 : wireDepths (C.take (i.val + 1)) ((C.get i).wires a₀) ≤
          wireDepths C ((C.get i).wires a₀) := by
        have := wireDepths_take_mono C (show i.val + 1 ≤ C.length by omega) ((C.get i).wires a₀)
        simpa [List.take_length] using this
      have h3 : wireDepths C ((C.get i).wires a₀) ≤ circuitDepth C :=
        Finset.le_sup (f := wireDepths C) (Finset.mem_univ _)
      omega
    · intro i j hij ⟨a, b, hab⟩
      have htake : C.take (i.val + 1) = C.take i.val ++ [C.get i] := by
        rw [List.take_succ_eq_append_getElem i.isLt, List.get_eq_getElem]
      have h1 : s i + 1 = wireDepths (C.take (i.val + 1)) ((C.get i).wires a) := by
        rw [htake, wireDepths_append_singleton]
        simp only [stepWireDepths, s]
        rw [ite_eq_left ⟨a, rfl⟩]
      have h2 : wireDepths (C.take (i.val + 1)) ((C.get i).wires a) ≤
          wireDepths (C.take j.val) ((C.get j).wires b) := by
        rw [hab]
        exact wireDepths_take_mono C (by omega) _
      have h3 : wireDepths (C.take j.val) ((C.get j).wires b) ≤ s j :=
        Finset.le_sup
          (f := fun b' : Fin (C.get j).arity => wireDepths (C.take j.val) ((C.get j).wires b'))
          (Finset.mem_univ b)
      omega
  · rintro ⟨s, hsD, hsOrd⟩
    refine Finset.sup_le fun q _ => ?_
    have hq := wireDepths_le_of_validSchedule C D s hsD hsOrd q
    by_cases htouch : CircuitTouches C q
    · classical
      have hex : ∃ k : Fin C.length, GateTouches (C.get k) q := by
        obtain ⟨g, hg, ha⟩ := htouch
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
        exact ⟨⟨k, hk⟩, ha⟩
      let S : Finset (Fin C.length) := Finset.univ.filter fun k => GateTouches (C.get k) q
      have hS : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let kmax := S.max' hS
      have hkmax_mem : GateTouches (C.get kmax) q :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hkmax_last : ∀ k : Fin C.length, kmax.val < k.val → ¬GateTouches (C.get k) q := by
        intro k hk hgk
        have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩)
        exact absurd hk (not_lt.mpr hle)
      have hle1 := hq.2 kmax hkmax_mem hkmax_last
      obtain ⟨a, _⟩ := hkmax_mem
      have hlt2 := hsD kmax (Nat.zero_lt_of_lt a.isLt)
      omega
    · rw [hq.1 htouch]; exact Nat.zero_le _

@[simp] theorem circuitDepth_nil {N : ℕ} : circuitDepth ([] : Circuit N) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [circuitDepth_le_iff_validSchedule]
  exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem circuitDepth_singleton_le {N : ℕ} (g : PlacedGate N) : circuitDepth [g] ≤ 1 := by
  rw [circuitDepth_le_iff_validSchedule]
  refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun i j hij _ => ?_⟩
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
  omega

/-- Sequential composition adds circuit depths. -/
theorem circuitDepth_append_le {N : ℕ} (C D : Circuit N) :
    circuitDepth (C ++ D) ≤ circuitDepth C + circuitDepth D := by
  rw [circuitDepth_le_iff_validSchedule]
  obtain ⟨s₁, hs₁D, hs₁O⟩ := (circuitDepth_le_iff_validSchedule C (circuitDepth C)).mp le_rfl
  obtain ⟨s₂, hs₂D, hs₂O⟩ := (circuitDepth_le_iff_validSchedule D (circuitDepth D)).mp le_rfl
  let s : Fin (C ++ D).length → ℕ := fun i =>
    if h : i.val < C.length then s₁ ⟨i.val, h⟩
    else circuitDepth C + s₂ ⟨i.val - C.length, by have := i.isLt; simp at this; omega⟩
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    simp only [s]
    split_ifs with h
    · have hget : (C ++ D).get i = C.get ⟨i.val, h⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left h]
      rw [hget] at hi
      have := hs₁D ⟨i.val, h⟩ hi
      omega
    · have hge : C.length ≤ i.val := not_lt.mp h
      have hi' : i.val - C.length < D.length := by have := i.isLt; simp at this; omega
      have hget : (C ++ D).get i = D.get ⟨i.val - C.length, hi'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hge]
      rw [hget] at hi
      have := hs₂D ⟨i.val - C.length, hi'⟩ hi
      omega
  · intro i j hij hsh
    simp only [s]
    split_ifs with hi hj hj
    · have hgi : (C ++ D).get i = C.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      have hgj : (C ++ D).get j = C.get ⟨j.val, hj⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hj]
      rw [hgi, hgj] at hsh
      exact hs₁O ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hsh
    · have hgi : (C ++ D).get i = C.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      obtain ⟨a, _, _⟩ := hsh
      have hi_pos : 0 < (C.get ⟨i.val, hi⟩).arity := by
        rw [← hgi]; exact Nat.zero_lt_of_lt a.isLt
      have := hs₁D ⟨i.val, hi⟩ hi_pos
      omega
    · omega
    · have hgei : C.length ≤ i.val := not_lt.mp hi
      have hgej : C.length ≤ j.val := not_lt.mp hj
      have hi' : i.val - C.length < D.length := by have := i.isLt; simp at this; omega
      have hj' : j.val - C.length < D.length := by have := j.isLt; simp at this; omega
      have hgi : (C ++ D).get i = D.get ⟨i.val - C.length, hi'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgei]
      have hgj : (C ++ D).get j = D.get ⟨j.val - C.length, hj'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgej]
      rw [hgi, hgj] at hsh
      have hlt' : (⟨i.val - C.length, hi'⟩ : Fin D.length).val <
          (⟨j.val - C.length, hj'⟩ : Fin D.length).val := by
        change i.val - C.length < j.val - C.length; omega
      have := hs₂O ⟨i.val - C.length, hi'⟩ ⟨j.val - C.length, hj'⟩ hlt' hsh
      omega

/-- Parallel composition on disjoint qubits takes the maximum circuit depth. -/
theorem circuitDepth_append_of_disjointWires {N : ℕ} {C D : Circuit N}
    (h : DisjointWires C D) :
    circuitDepth (C ++ D) ≤ max (circuitDepth C) (circuitDepth D) := by
  rw [circuitDepth_le_iff_validSchedule]
  obtain ⟨s₁, hs₁D, hs₁O⟩ := (circuitDepth_le_iff_validSchedule C (circuitDepth C)).mp le_rfl
  obtain ⟨s₂, hs₂D, hs₂O⟩ := (circuitDepth_le_iff_validSchedule D (circuitDepth D)).mp le_rfl
  let s : Fin (C ++ D).length → ℕ := fun i =>
    if hlt : i.val < C.length then s₁ ⟨i.val, hlt⟩
    else s₂ ⟨i.val - C.length, by have := i.isLt; simp at this; omega⟩
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    simp only [s]
    split_ifs with hlt
    · have hget : (C ++ D).get i = C.get ⟨i.val, hlt⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [hget] at hi
      exact lt_of_lt_of_le (hs₁D ⟨i.val, hlt⟩ hi) (le_max_left _ _)
    · have hge : C.length ≤ i.val := not_lt.mp hlt
      have hi' : i.val - C.length < D.length := by have := i.isLt; simp at this; omega
      have hget : (C ++ D).get i = D.get ⟨i.val - C.length, hi'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hge]
      rw [hget] at hi
      exact lt_of_lt_of_le (hs₂D ⟨i.val - C.length, hi'⟩ hi) (le_max_right _ _)
  · intro i j hij hsh
    simp only [s]
    split_ifs with hi hj hj
    · have hgi : (C ++ D).get i = C.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      have hgj : (C ++ D).get j = C.get ⟨j.val, hj⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hj]
      rw [hgi, hgj] at hsh
      exact hs₁O ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hsh
    · exfalso
      have hgej : C.length ≤ j.val := not_lt.mp hj
      have hj' : j.val - C.length < D.length := by have := j.isLt; simp at this; omega
      have hgi : (C ++ D).get i = C.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      have hgj : (C ++ D).get j = D.get ⟨j.val - C.length, hj'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgej]
      rw [hgi, hgj] at hsh
      obtain ⟨a, b, hab⟩ := hsh
      exact h ((C.get ⟨i.val, hi⟩).wires a)
        ⟨⟨C.get ⟨i.val, hi⟩, List.get_mem C ⟨i.val, hi⟩, a, rfl⟩,
         ⟨D.get ⟨j.val - C.length, hj'⟩, List.get_mem D ⟨j.val - C.length, hj'⟩, b, hab.symm⟩⟩
    · omega
    · have hgei : C.length ≤ i.val := not_lt.mp hi
      have hgej : C.length ≤ j.val := not_lt.mp hj
      have hi' : i.val - C.length < D.length := by have := i.isLt; simp at this; omega
      have hj' : j.val - C.length < D.length := by have := j.isLt; simp at this; omega
      have hgi : (C ++ D).get i = D.get ⟨i.val - C.length, hi'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgei]
      have hgj : (C ++ D).get j = D.get ⟨j.val - C.length, hj'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgej]
      rw [hgi, hgj] at hsh
      have hlt' : (⟨i.val - C.length, hi'⟩ : Fin D.length).val <
          (⟨j.val - C.length, hj'⟩ : Fin D.length).val := by
        change i.val - C.length < j.val - C.length; omega
      exact hs₂O ⟨i.val - C.length, hi'⟩ ⟨j.val - C.length, hj'⟩ hlt' hsh

/-- Flattening a list of pairwise wire-disjoint circuits preserves the maximum depth. -/
theorem circuitDepth_flatten_le_of_pairwise {N : ℕ} (L : List (Circuit N)) (D : ℕ)
    (hP : L.Pairwise DisjointWires) (hD : ∀ C ∈ L, circuitDepth C ≤ D) :
    circuitDepth L.flatten ≤ D := by
  induction L with
  | nil => simp
  | cons C L ih =>
    obtain ⟨hC, hL⟩ := List.pairwise_cons.mp hP
    have hdisj : DisjointWires C L.flatten := by
      intro q ⟨hqC, g, hg, hqg⟩
      obtain ⟨C', hC', hg'⟩ := List.mem_flatten.mp hg
      exact hC C' hC' q ⟨hqC, g, hg', hqg⟩
    calc circuitDepth (C ++ L.flatten)
        ≤ max (circuitDepth C) (circuitDepth L.flatten) :=
          circuitDepth_append_of_disjointWires hdisj
      _ ≤ D := max_le (hD C (by simp)) (ih hL fun C' hC' => hD C' (by simp [hC']))

/-- Embedding a circuit on a subset of wires preserves circuit depth. -/
theorem circuitDepth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    circuitDepth (Circuit.mapWires e C) = circuitDepth C := by
  apply Nat.le_antisymm
  · rw [circuitDepth_le_iff_validSchedule]
    obtain ⟨s, hsD, hsO⟩ := (circuitDepth_le_iff_validSchedule C (circuitDepth C)).mp le_rfl
    have hlen : (Circuit.mapWires e C).length = C.length := List.length_map _
    have hget : ∀ i : Fin (Circuit.mapWires e C).length,
        (Circuit.mapWires e C).get i = (C.get (i.cast hlen)).mapWires e := fun i => by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      simp [Circuit.mapWires]
      rfl
    refine ⟨fun i => s (i.cast hlen), ?_, ?_⟩
    · intro i hi
      rw [hget i] at hi
      exact hsD (i.cast hlen) hi
    · intro i j hij hsh
      rw [hget i, hget j, sharesWire_mapWires_iff] at hsh
      exact hsO (i.cast hlen) (j.cast hlen) hij hsh
  · rw [circuitDepth_le_iff_validSchedule]
    obtain ⟨s, hsD, hsO⟩ :=
      (circuitDepth_le_iff_validSchedule (Circuit.mapWires e C)
        (circuitDepth (Circuit.mapWires e C))).mp le_rfl
    have hlen : C.length = (Circuit.mapWires e C).length := (List.length_map _).symm
    have hget : ∀ i : Fin C.length,
        (Circuit.mapWires e C).get (i.cast hlen) = (C.get i).mapWires e := fun i => by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      simp [Circuit.mapWires]
      rfl
    refine ⟨fun i => s (i.cast hlen), ?_, ?_⟩
    · intro i hi
      have hi' : 0 < ((Circuit.mapWires e C).get (i.cast hlen)).arity := by
        rw [hget i]; exact hi
      exact hsD (i.cast hlen) hi'
    · intro i j hij hsh
      have hsh' : SharesWire ((Circuit.mapWires e C).get (i.cast hlen))
          ((Circuit.mapWires e C).get (j.cast hlen)) := by
        rw [hget i, hget j, sharesWire_mapWires_iff]; exact hsh
      exact hsO (i.cast hlen) (j.cast hlen) hij hsh'

theorem circuitDepth_le_circuitSize {N : ℕ} (C : Circuit N) :
    circuitDepth C ≤ circuitSize C := by
  induction C with
  | nil => simp
  | cons g C ih =>
    have h : circuitDepth (g :: C) ≤ circuitDepth [g] + circuitDepth C :=
      circuitDepth_append_le [g] C
    have h1 := circuitDepth_singleton_le g
    rw [circuitSize_cons]
    omega

/-! ### Exact unitary inverse (`dagger`) of a quantum circuit -/

/-- The exact unitary inverse of a placed gate: same arity and wires, adjoint unitary matrix. -/
noncomputable def placedGateDagger {N : ℕ} (g : PlacedGate N) : PlacedGate N :=
  ⟨g.arity, star g.gate, g.wires⟩

@[simp] theorem placedGateDagger_arity {N : ℕ} (g : PlacedGate N) :
    (placedGateDagger g).arity = g.arity := by
  simp [placedGateDagger]

theorem placedGateDagger_sig {N : ℕ} (g : PlacedGate N) :
    (⟨(placedGateDagger g).arity, (placedGateDagger g).gate⟩ : Σ k, Gate k) =
      ⟨g.arity, star g.gate⟩ := by
  simp [placedGateDagger]

/-- The exact unitary inverse of a circuit: reverse the gate list and take adjoints. -/
noncomputable def dagger {N : ℕ} (C : Circuit N) : Circuit N :=
  (C.map placedGateDagger).reverse

@[simp] theorem placedGateDagger_dagger {N : ℕ} (g : PlacedGate N) :
    placedGateDagger (placedGateDagger g) = g := by
  cases g with | mk arity gate wires =>
  simp only [placedGateDagger, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
  exact Subtype.ext (Matrix.conjTranspose_conjTranspose _)

@[simp] theorem dagger_nil {N : ℕ} : dagger ([] : Circuit N) = [] := by
  simp [dagger]

theorem dagger_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    dagger (g :: C) = dagger C ++ [placedGateDagger g] := by
  simp [dagger]

theorem dagger_append {N : ℕ} (C D : Circuit N) :
    dagger (C ++ D) = dagger D ++ dagger C := by
  simp [dagger]

@[simp] theorem dagger_dagger {N : ℕ} (C : Circuit N) : dagger (dagger C) = C := by
  simp [dagger, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem circuitSize_dagger {N : ℕ} (C : Circuit N) :
    circuitSize (dagger C) = circuitSize C := by
  simp [circuitSize, dagger]

theorem sharesWire_dagger_iff {N : ℕ} (g₁ g₂ : PlacedGate N) :
    SharesWire (placedGateDagger g₁) (placedGateDagger g₂) ↔ SharesWire g₁ g₂ :=
  Iff.rfl

theorem circuitTouches_dagger {N : ℕ} (C : Circuit N) (q : Fin N) :
    CircuitTouches (dagger C) q ↔ CircuitTouches C q := by
  constructor
  · rintro ⟨g, hg, hq⟩
    simp only [dagger, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact ⟨g', hg', hq⟩
  · rintro ⟨g, hg, hq⟩
    refine ⟨placedGateDagger g, ?_, hq⟩
    simp only [dagger, List.mem_reverse, List.mem_map]
    exact ⟨g, hg, rfl⟩

theorem disjointWires_dagger_left {N : ℕ} {C D : Circuit N} (h : DisjointWires C D) :
    DisjointWires (dagger C) D := fun q ⟨hC, hD⟩ => h q ⟨(circuitTouches_dagger C q).mp hC, hD⟩

theorem disjointWires_dagger_right {N : ℕ} {C D : Circuit N} (h : DisjointWires C D) :
    DisjointWires C (dagger D) :=
  disjointWires_symm (disjointWires_dagger_left (disjointWires_symm h))

private theorem star_cnot : star Gate.cnot = Gate.cnot := by
  apply Subtype.ext
  ext y x
  simp only [Unitary.coe_star, Matrix.star_apply, Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply]
  change star (if x = Function.update y 1 (y 1 ^^ y 0) then (1 : ℂ) else 0) =
    if y = Function.update x 1 (x 1 ^^ x 0) then 1 else 0
  have hiff : (x = Function.update y 1 (y 1 ^^ y 0)) ↔ (y = Function.update x 1 (x 1 ^^ x 0)) := by
    constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> simp
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

theorem isElementary_dagger {N : ℕ} {C : Circuit N} (hC : IsElementary C) :
    IsElementary (dagger C) := by
  intro g hg
  simp only [dagger, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have h' := hC g' hg'
  simp only [elementaryGateSet, Set.mem_ofPred_eq] at h' ⊢
  rcases h' with h1 | h2
  · exact Or.inl h1
  · right
    cases g' with | mk arity gate wires =>
    simp only [Sigma.mk.inj_iff] at h2
    obtain ⟨rfl, hgate⟩ := h2
    have hgate' : gate = Gate.cnot := eq_of_heq hgate
    subst hgate'
    simp [placedGateDagger, star_cnot]

theorem placedGateDagger_matrix {N : ℕ} (g : PlacedGate N) :
    (placedGateDagger g).matrix = star g.matrix := by
  cases g with | mk arity gate wires =>
  apply Subtype.ext
  ext y x
  change (place wires (star gate) : Matrix _ _ ℂ) y x =
    star ((place wires gate : Matrix _ _ ℂ) x y)
  rw [place_apply, place_apply]
  have hiff : (∀ j, (¬∃ i, wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, wires i = j) → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rfl
  · simp

theorem matrix_dagger_mul {N : ℕ} (C : Circuit N) :
    Circuit.matrix (dagger C) * Circuit.matrix C = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [dagger_cons, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, placedGateDagger_matrix]
    calc star g.matrix * Circuit.matrix (dagger C) * (Circuit.matrix C * g.matrix)
        = star g.matrix * (Circuit.matrix (dagger C) * Circuit.matrix C) * g.matrix := by
          simp [mul_assoc]
      _ = star g.matrix * g.matrix := by rw [ih, mul_one]
      _ = 1 := Subtype.ext (Unitary.coe_star_mul_self g.matrix)

theorem matrix_mul_dagger {N : ℕ} (C : Circuit N) :
    Circuit.matrix C * Circuit.matrix (dagger C) = 1 := by
  simpa [dagger_dagger] using matrix_dagger_mul (dagger C)

theorem eval_dagger_eval {N : ℕ} (C : Circuit N) (ψ : Qubits N) :
    Circuit.eval (dagger C) (Circuit.eval C ψ) = ψ := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, matrix_dagger_mul, unitaryEquiv_one]

theorem eval_eval_dagger {N : ℕ} (C : Circuit N) (ψ : Qubits N) :
    Circuit.eval C (Circuit.eval (dagger C) ψ) = ψ := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, matrix_mul_dagger, unitaryEquiv_one]

private theorem circuitDepth_dagger_le {N : ℕ} (C : Circuit N) :
    circuitDepth (dagger C) ≤ circuitDepth C := by
  rw [circuitDepth_le_iff_validSchedule]
  obtain ⟨s, hsD, hsO⟩ := (circuitDepth_le_iff_validSchedule C (circuitDepth C)).mp le_rfl
  have hlen : (dagger C).length = C.length := by simp [dagger]
  let revIdx : Fin (dagger C).length → Fin C.length :=
    fun i => ⟨C.length - 1 - i.val, by have := i.isLt; omega⟩
  have hget : ∀ i : Fin (dagger C).length,
      (dagger C).get i = placedGateDagger (C.get (revIdx i)) := by
    intro i
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [dagger, revIdx]
  refine ⟨fun i => circuitDepth C - 1 - s (revIdx i), ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [hget i] at hi
    have hlt := hsD (revIdx i) hi
    omega
  · intro i j hij hsh
    dsimp only
    have hri : (revIdx j).val < (revIdx i).val := by
      change C.length - 1 - j.val < C.length - 1 - i.val
      have := j.isLt; omega
    rw [hget i, hget j, sharesWire_dagger_iff] at hsh
    have hlt_s : s (revIdx j) < s (revIdx i) := hsO (revIdx j) (revIdx i) hri (sharesWire_symm hsh)
    obtain ⟨a, _, _⟩ := hsh
    have hi_pos : 0 < (C.get (revIdx i)).arity := Nat.zero_lt_of_lt a.isLt
    have hlt_D := hsD (revIdx i) hi_pos
    omega

/-- Taking the exact unitary inverse preserves circuit depth. -/
theorem circuitDepth_dagger {N : ℕ} (C : Circuit N) :
    circuitDepth (dagger C) = circuitDepth C :=
  Nat.le_antisymm (circuitDepth_dagger_le C)
    (by simpa [dagger_dagger] using circuitDepth_dagger_le (dagger C))

/-! ### Classical and diagonal circuit actions -/

/-- A circuit acts as a classical permutation `f` on computational basis states. -/
def ActsClassically {N : ℕ} (C : Circuit N) (f : (Fin N → Bool) → (Fin N → Bool)) : Prop :=
  ∀ x, Circuit.eval C (ket x) = ket (f x)

theorem actsClassically_iff {N : ℕ} {C : Circuit N} {f : (Fin N → Bool) → (Fin N → Bool)} :
    ActsClassically C f ↔ ∀ x, Circuit.eval C (ket x) = ket (f x) :=
  Iff.rfl

theorem actsClassically_apply {N : ℕ} {C : Circuit N} {f : (Fin N → Bool) → (Fin N → Bool)}
    (h : ActsClassically C f) (x : Fin N → Bool) : Circuit.eval C (ket x) = ket (f x) :=
  h x

/-- A circuit acts diagonally with phase `φ x` on each computational basis state `|x⟩`. -/
def ActsDiagonally {N : ℕ} (C : Circuit N) (φ : (Fin N → Bool) → ℂ) : Prop :=
  ∀ x, Circuit.eval C (ket x) = φ x • ket x

theorem actsDiagonally_iff {N : ℕ} {C : Circuit N} {φ : (Fin N → Bool) → ℂ} :
    ActsDiagonally C φ ↔ ∀ x, Circuit.eval C (ket x) = φ x • ket x :=
  Iff.rfl

theorem actsDiagonally_apply {N : ℕ} {C : Circuit N} {φ : (Fin N → Bool) → ℂ}
    (h : ActsDiagonally C φ) (x : Fin N → Bool) : Circuit.eval C (ket x) = φ x • ket x :=
  h x

theorem actsClassically_nil {N : ℕ} : ActsClassically ([] : Circuit N) id := fun x => by simp

theorem actsClassically_append {N : ℕ} {C D : Circuit N}
    {f g : (Fin N → Bool) → (Fin N → Bool)}
    (hC : ActsClassically C f) (hD : ActsClassically D g) :
    ActsClassically (C ++ D) (g ∘ f) := fun x => by
  rw [Circuit.eval_append, hC, hD]; rfl

theorem actsClassically_dagger {N : ℕ} {C : Circuit N}
    {f g : (Fin N → Bool) → (Fin N → Bool)}
    (hC : ActsClassically C f) (hfg : ∀ x, f (g x) = x) :
    ActsClassically (dagger C) g := fun x => by
  calc Circuit.eval (dagger C) (ket x)
      = Circuit.eval (dagger C) (ket (f (g x))) := by rw [hfg]
    _ = Circuit.eval (dagger C) (Circuit.eval C (ket (g x))) := by rw [hC]
    _ = ket (g x) := eval_dagger_eval C _

theorem actsClassically_dagger_of_involutive {N : ℕ} {C : Circuit N}
    {f : (Fin N → Bool) → (Fin N → Bool)}
    (hC : ActsClassically C f) (hf : Function.Involutive f) :
    ActsClassically (dagger C) f :=
  actsClassically_dagger hC hf

theorem actsClassically_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m}
    {f : (Fin m → Bool) → (Fin m → Bool)} (hC : ActsClassically C f) :
    ActsClassically (Circuit.mapWires e C) (fun x => glue e (f (x ∘ e)) x) := by
  intro x
  have hx : ket x = embedState e x (ket (x ∘ e)) := by
    rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl e x)]
  rw [hx, Circuit.eval_mapWires_embedState, hC, embedState_ket]

theorem actsDiagonally_append {N : ℕ} {C D : Circuit N} {φ ψ : (Fin N → Bool) → ℂ}
    (hC : ActsDiagonally C φ) (hD : ActsDiagonally D ψ) :
    ActsDiagonally (C ++ D) (fun x => φ x * ψ x) := fun x => by
  dsimp only
  rw [Circuit.eval_append, hC, map_smul, hD, smul_smul, mul_comm]

theorem eval_eq_sum_of_actsClassically {N : ℕ} {C : Circuit N}
    {f : (Fin N → Bool) → (Fin N → Bool)} (hC : ActsClassically C f)
    {ι : Type*} (s : Finset ι) (α : ι → ℂ) (q : ι → Fin N → Bool) :
    Circuit.eval C (∑ i ∈ s, α i • ket (q i)) = ∑ i ∈ s, α i • ket (f (q i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hC]

/-! ### Bit-string encodings, unary encoding, and `(n, r)`-unary encoding (`Definition 1`) -/

/-- Big-endian natural value of an `n`-bit string `x = x_0 x_1 ⋯ x_{n-1}` (MSB at index `0`). -/
def bitStringToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0

/-- Big-endian `n`-bit representation of a natural number `v` (MSB at index `0`). -/
def natToBitString (n v : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit v (n - 1 - i.val)

theorem natToBitString_testBit (n v : ℕ) (i : Fin n) :
    natToBitString n v i = Nat.testBit v (n - 1 - i.val) := by
  unfold natToBitString; rfl

private theorem bitStringToNat_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitStringToNat x =
      (if x 0 then 2 ^ n else 0) + bitStringToNat (fun i : Fin n => x i.succ) := by
  rw [bitStringToNat, Fin.sum_univ_succ]
  congr 1
  rw [bitStringToNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : n + 1 - 1 - i.succ.val = n - 1 - i.val := by simp; omega
  rw [heq]

theorem bitStringToNat_lt {n : ℕ} (x : Fin n → Bool) : bitStringToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitStringToNat]
  | succ n ih =>
    rw [bitStringToNat_succ]
    have htail := ih (fun i : Fin n => x i.succ)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ']; ring
    split_ifs <;> omega

theorem natToBitString_bitStringToNat {n : ℕ} (x : Fin n → Bool) :
    natToBitString n (bitStringToNat x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have hsplit := bitStringToNat_succ x
    have htail_lt := bitStringToNat_lt (fun i : Fin n => x i.succ)
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [natToBitString, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hsplit]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact Nat.testBit_lt_two_pow htail_lt
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (by positivity)]
        simp [Nat.div_eq_of_lt htail_lt]
    · intro j
      have heq : n + 1 - 1 - j.succ.val = n - 1 - j.val := by simp; omega
      have hlt : n - 1 - j.val < n := by omega
      simp only [natToBitString, heq, hsplit]
      have hih := congrFun (ih (fun k : Fin n => x k.succ)) j
      simp only [natToBitString] at hih
      cases hx0 : x 0
      · simpa using hih
      · simp only [↓reduceIte]
        have hadd : (2 ^ n + bitStringToNat (fun k : Fin n => x k.succ)).testBit (n - 1 - j.val) =
            (bitStringToNat (fun k : Fin n => x k.succ)).testBit (n - 1 - j.val) := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ n = 2 ^ (n - 1 - j.val) * (2 * 2 ^ j.val) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [hpow, Nat.mul_add_div (by positivity), Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
          have hmod : (2 * 2 ^ j.val + bitStringToNat (fun k : Fin n => x k.succ) /
              2 ^ (n - 1 - j.val)) % 2 =
              (bitStringToNat (fun k : Fin n => x k.succ) / 2 ^ (n - 1 - j.val)) % 2 := by
            rw [mul_comm 2, Nat.mul_add_mod_self_right]
          rw [hmod]
        rw [hadd, hih]

theorem bitStringToNat_natToBitString {n v : ℕ} (hv : v < 2 ^ n) :
    bitStringToNat (natToBitString n v) = v := by
  induction n generalizing v with
  | zero => simp [bitStringToNat]; omega
  | succ n ih =>
    have hsplit : bitStringToNat (natToBitString (n + 1) v) =
        (if v.testBit n then 2 ^ n else 0) + bitStringToNat (natToBitString n (v % 2 ^ n)) := by
      rw [bitStringToNat_succ]
      congr 1
      congr 1
      funext i
      have heq : n + 1 - 1 - i.succ.val = n - 1 - i.val := by simp; omega
      have hlt : n - 1 - i.val < n := by omega
      simp only [natToBitString]
      rw [heq, Nat.testBit_mod_two_pow]
      simp [hlt]
    rw [hsplit, ih (Nat.mod_lt v (by positivity))]
    have hdiv_lt : v / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hv
    have h01 : v / 2 ^ n = 0 ∨ v / 2 ^ n = 1 := by
      generalize v / 2 ^ n = q at hdiv_lt ⊢; omega
    have htb : v.testBit n = decide (v / 2 ^ n = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htb]
    have hdm := Nat.div_add_mod v (2 ^ n)
    rcases h01 with h0 | h1
    · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [h0, mul_zero, zero_add] at hdm
      exact hdm
    · simp only [h1, decide_true, ↓reduceIte]
      rw [h1, mul_one] at hdm
      exact hdm

theorem bitStringToNat_injective {n : ℕ} : Function.Injective (@bitStringToNat n) := by
  intro x y h
  rw [← natToBitString_bitStringToNat x, ← natToBitString_bitStringToNat y, h]

theorem bitStringToNat_zero {n : ℕ} : bitStringToNat (fun _ : Fin n => false) = 0 := by
  simp [bitStringToNat]

theorem natToBitString_zero (n : ℕ) : natToBitString n 0 = fun _ => false := by
  funext i; simp [natToBitString]

/-- The substring `x[j : k]` of an `n`-bit string `x`, for `0 ≤ j ≤ k ≤ n`. -/
def bitSlice {n : ℕ} (x : Fin n → Bool) (j k : ℕ) (hk : k ≤ n) : Fin (k - j) → Bool :=
  fun i => x ⟨j + i.val, by omega⟩

theorem bitSlice_get {n : ℕ} (x : Fin n → Bool) (j k : ℕ) (hk : k ≤ n) (i : Fin (k - j)) :
    bitSlice x j k hk i = x ⟨j + i.val, by omega⟩ := by
  unfold bitSlice; rfl

/-- The `m`-bit unary (one-hot) encoding `e_i` of `i`: bit `i` is `true` and all others are
`false`. When `m = 2^n` and `0 ≤ i < 2^n`, this is the standard unary encoding of `i`. -/
def unaryEncode (m i : ℕ) : Fin m → Bool :=
  fun j => decide (j.val = i)

@[simp] theorem unaryEncode_apply (m i : ℕ) (j : Fin m) :
    unaryEncode m i j = decide (j.val = i) := by
  simp [unaryEncode]

/-- The `(n, r)`-unary encoding of an `n`-bit string `x` when `r > 0` divides `n`
(`Definition 1`, `main.tex:287-289`): a `(n / r) * 2^r`-bit string concatenating
`e_{x[jr : (j+1)r]}` for `0 ≤ j < n / r`. -/
def nrUnaryEncode (n r : ℕ) (_hr : 0 < r) (hdvd : r ∣ n) (x : Fin n → Bool) :
    Fin ((n / r) * 2 ^ r) → Bool :=
  fun idx =>
    let j := idx.val / 2 ^ r
    let ℓ := idx.val % 2 ^ r
    have hj : (j + 1) * r ≤ n := by
      have hlt : idx.val < 2 ^ r * (n / r) := mul_comm (n / r) (2 ^ r) ▸ idx.isLt
      have hjlt : j < n / r := Nat.div_lt_of_lt_mul hlt
      calc (j + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hjlt
        _ = n := Nat.div_mul_cancel hdvd
    decide (ℓ = bitStringToNat (bitSlice x (j * r) ((j + 1) * r) hj))

/-- General block count `⌈n / r⌉` for splitting `n` bits into blocks of width at most `r`. -/
def nrBlockCount (n r : ℕ) : ℕ :=
  (n + r - 1) / r

/-- Width of block `j` when splitting `n` bits into `nrBlockCount n r` blocks of width `≤ r`:
full width `r` for `j < n / r`, and remainder width `n % r` for the final block if `r ∤ n`. -/
def nrBlockWidth (n r j : ℕ) : ℕ :=
  min r (n - j * r)

/-- Total unary register length for the padded-free `(n, r)`-unary encoding (no divisibility
hypothesis needed): `(n / r) * 2^r` if `r ∣ n`, or `(n / r) * 2^r + 2^(n % r)` otherwise. -/
def nrUnaryLen (n r : ℕ) : ℕ :=
  (n / r) * 2 ^ r + if n % r = 0 then 0 else 2 ^ (n % r)

theorem nrUnaryLen_of_dvd {n r : ℕ} (hdvd : r ∣ n) :
    nrUnaryLen n r = (n / r) * 2 ^ r := by
  simp [nrUnaryLen, Nat.mod_eq_zero_of_dvd hdvd]

private theorem two_pow_div_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * 2 ^ a ≤ a * 2 ^ b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
    have hm : 1 ≤ m := le_trans ha hle
    have h1 : (m + 1) * 2 ^ a ≤ 2 * (m * 2 ^ a) := by
      have : m + 1 ≤ 2 * m := by omega
      calc (m + 1) * 2 ^ a ≤ (2 * m) * 2 ^ a := Nat.mul_le_mul_right _ this
        _ = 2 * (m * 2 ^ a) := by ring
    calc (m + 1) * 2 ^ a ≤ 2 * (m * 2 ^ a) := h1
      _ ≤ 2 * (a * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = a * 2 ^ (m + 1) := by rw [pow_succ']; ring

/-- For all `r ≥ 1` and `n`, the non-dividing unary length never exceeds `n * 2^r / r`. -/
theorem nrUnaryLen_le {n r : ℕ} (hr : 0 < r) :
    nrUnaryLen n r * r ≤ n * 2 ^ r := by
  unfold nrUnaryLen
  split_ifs with hmod
  · rw [add_zero, mul_right_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
  · have hrem_pos : 1 ≤ n % r := Nat.pos_of_ne_zero hmod
    have hrem_lt : n % r < r := Nat.mod_lt n hr
    have hkey := two_pow_div_mono hrem_pos (Nat.le_of_lt hrem_lt)
    have hdm := Nat.div_add_mod n r
    calc ((n / r) * 2 ^ r + 2 ^ (n % r)) * r
        = (n / r) * r * 2 ^ r + r * 2 ^ (n % r) := by ring
      _ ≤ (n / r) * r * 2 ^ r + (n % r) * 2 ^ r := Nat.add_le_add_left hkey _
      _ = (r * (n / r) + n % r) * 2 ^ r := by ring
      _ = n * 2 ^ r := by rw [hdm]

/-- Padded-free general `(n, r)`-unary encoding for arbitrary `n` and `r > 0`. -/
def nrUnaryEncodeGen (n r : ℕ) (_hr : 0 < r) (x : Fin n → Bool) :
    Fin (nrUnaryLen n r) → Bool :=
  fun idx =>
    if h : idx.val < (n / r) * 2 ^ r then
      let j := idx.val / 2 ^ r
      let ℓ := idx.val % 2 ^ r
      have hj : (j + 1) * r ≤ n := by
        have hlt : idx.val < 2 ^ r * (n / r) := mul_comm (n / r) (2 ^ r) ▸ h
        have hjlt : j < n / r := Nat.div_lt_of_lt_mul hlt
        calc (j + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hjlt
          _ ≤ n := Nat.div_mul_le_self n r
      decide (ℓ = bitStringToNat (bitSlice x (j * r) ((j + 1) * r) hj))
    else
      let ℓ := idx.val - (n / r) * 2 ^ r
      decide (ℓ = bitStringToNat (bitSlice x ((n / r) * r) n le_rfl))

/-! ### Sparse quantum states and exact state preparation (`Eq. (2)`, `main.tex:143-146`) -/

/-- An `n`-qubit `d`-sparse quantum state: `d` distinct `n`-bit basis strings `q_i` with normalized
complex amplitudes `α_i` satisfying `∑_i ‖α_i‖² = 1`. -/
structure SparseState (n d : ℕ) where
  /-- Amplitudes `α_0, …, α_{d-1}`. -/
  amp : Fin d → ℂ
  /-- Distinct `n`-bit computational basis strings `q_0, …, q_{d-1}`. -/
  basis : Fin d ↪ (Fin n → Bool)
  /-- Normalization `∑_{i=0}^{d-1} |α_i|² = 1`. -/
  norm_sq_eq_one : ∑ i : Fin d, ‖amp i‖ ^ 2 = 1

namespace SparseState

/-- The `n`-qubit state vector `∑_{i=0}^{d-1} α_i |q_i⟩ ∈ ℂ^{{0,1}^n}`. -/
noncomputable def toQubits {n d : ℕ} (ψ : SparseState n d) : Qubits n :=
  ∑ i : Fin d, ψ.amp i • ket (ψ.basis i)

theorem norm_toQubits {n d : ℕ} (ψ : SparseState n d) : ‖ψ.toQubits‖ = 1 := by
  have horth : Orthonormal ℂ (fun i : Fin d => ket (ψ.basis i)) := by
    refine ⟨fun i => norm_ket _, fun i j hij => ?_⟩
    dsimp only
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [ket_apply]
    split_ifs with h1 h2
    · exact absurd (ψ.basis.injective (h1.symm.trans h2)) hij
    · simp
    · simp
    · simp
  have hsq : ‖ψ.toQubits‖ ^ 2 = 1 := by
    rw [toQubits, ← @inner_self_eq_norm_sq ℂ, Orthonormal.inner_sum horth, map_sum]
    have : ∑ i : Fin d, RCLike.re (starRingEnd ℂ (ψ.amp i) * ψ.amp i) =
        ∑ i : Fin d, ‖ψ.amp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.conj_mul]
      norm_cast
    rw [this, ψ.norm_sq_eq_one]
  nlinarith [norm_nonneg ψ.toQubits]

theorem card_le_two_pow {n d : ℕ} (ψ : SparseState n d) : d ≤ 2 ^ n := by
  have hcard := Fintype.card_le_of_injective ψ.basis ψ.basis.injective
  simpa [Fintype.card_fin, Fintype.card_bool] using hcard

theorem pos_d {n d : ℕ} (ψ : SparseState n d) : 0 < d := by
  by_contra h
  have hd : d = 0 := by omega
  subst hd
  have := ψ.norm_sq_eq_one
  simp at this

end SparseState

/-- Exact quantum state preparation of `ψ : Qubits n` using `m` clean ancillary qubits
(`Eq. (2)`, `main.tex:145`): `U |0⟩^n |0⟩^m = |ψ⟩ |0⟩^m`. -/
def PreparesWithAncillas {n m : ℕ} (C : Circuit (n + m)) (ψ : Qubits n) : Prop :=
  Circuit.eval C (ket (fun _ : Fin (n + m) => false)) =
    embedState (blockEmb 0 (by omega : 0 + n ≤ n + m)) (fun _ => false) ψ

/-- Embedding `|x⟩_n ⊗ |0⟩_m` into `Fin (n + m) → Bool`. -/
def padZeros {n m : ℕ} (x : Fin n → Bool) : Fin (n + m) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

theorem padZeros_lt {n m : ℕ} (x : Fin n → Bool) {i : Fin (n + m)} (h : i.val < n) :
    padZeros x i = x ⟨i.val, h⟩ := by
  simp [padZeros, h]

theorem padZeros_ge {n m : ℕ} (x : Fin n → Bool) {i : Fin (n + m)} (h : n ≤ i.val) :
    padZeros x i = false := by
  have hnot : ¬i.val < n := by omega
  simp [padZeros, hnot]

theorem preparesWithAncillas_iff {n m : ℕ} (C : Circuit (n + m)) (ψ : Qubits n) :
    PreparesWithAncillas C ψ ↔
      Circuit.eval C (ket (fun _ : Fin (n + m) => false)) =
        embedState (blockEmb 0 (by omega : 0 + n ≤ n + m)) (fun _ => false) ψ := by
  unfold PreparesWithAncillas; rfl

theorem nrUnaryEncode_block {n r : ℕ} (hr : 0 < r) (hdvd : r ∣ n) (x : Fin n → Bool)
    (j : Fin (n / r)) (ℓ : Fin (2 ^ r))
    (hj : (j.val + 1) * r ≤ n) :
    nrUnaryEncode n r hr hdvd x ⟨j.val * 2 ^ r + ℓ.val, by
      have hlt : j.val + 1 ≤ n / r := j.isLt
      have hmul : (j.val + 1) * 2 ^ r ≤ (n / r) * 2 ^ r := Nat.mul_le_mul_right _ hlt
      have : j.val * 2 ^ r + ℓ.val < (j.val + 1) * 2 ^ r := by rw [Nat.add_mul, one_mul]; omega
      omega⟩ =
      decide (ℓ.val = bitStringToNat (bitSlice x (j.val * r) ((j.val + 1) * r) hj)) := by
  unfold nrUnaryEncode
  have hpos : 0 < 2 ^ r := by positivity
  have hdiv : (j.val * 2 ^ r + ℓ.val) / 2 ^ r = j.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ℓ.isLt, add_zero]
  have hmod : (j.val * 2 ^ r + ℓ.val) % 2 ^ r = ℓ.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
  have harg : ∀ m (hm : (m + 1) * r ≤ n), m = j.val →
      bitStringToNat (bitSlice x (m * r) ((m + 1) * r) hm) =
        bitStringToNat (bitSlice x (j.val * r) ((j.val + 1) * r) hj) := by
    rintro _ _ rfl; rfl
  simp only [hmod]
  rw [harg _ _ hdiv]

theorem nrUnaryEncodeGen_fullBlock {n r : ℕ} (hr : 0 < r) (x : Fin n → Bool)
    (j : Fin (n / r)) (ℓ : Fin (2 ^ r)) (hj : (j.val + 1) * r ≤ n) :
    nrUnaryEncodeGen n r hr x ⟨j.val * 2 ^ r + ℓ.val, by
      have h1 : j.val * 2 ^ r + ℓ.val < (n / r) * 2 ^ r := by
        have hlt : j.val + 1 ≤ n / r := j.isLt
        have hmul : (j.val + 1) * 2 ^ r ≤ (n / r) * 2 ^ r := Nat.mul_le_mul_right _ hlt
        have : j.val * 2 ^ r + ℓ.val < (j.val + 1) * 2 ^ r := by rw [Nat.add_mul, one_mul]; omega
        omega
      unfold nrUnaryLen; omega⟩ =
      decide (ℓ.val = bitStringToNat (bitSlice x (j.val * r) ((j.val + 1) * r) hj)) := by
  unfold nrUnaryEncodeGen
  have hlt : j.val * 2 ^ r + ℓ.val < (n / r) * 2 ^ r := by
    have h1 : j.val + 1 ≤ n / r := j.isLt
    have hmul : (j.val + 1) * 2 ^ r ≤ (n / r) * 2 ^ r := Nat.mul_le_mul_right _ h1
    have : j.val * 2 ^ r + ℓ.val < (j.val + 1) * 2 ^ r := by rw [Nat.add_mul, one_mul]; omega
    omega
  have hpos : 0 < 2 ^ r := by positivity
  have hdiv : (j.val * 2 ^ r + ℓ.val) / 2 ^ r = j.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ℓ.isLt, add_zero]
  have hmod : (j.val * 2 ^ r + ℓ.val) % 2 ^ r = ℓ.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.isLt]
  have harg : ∀ m (hm : (m + 1) * r ≤ n), m = j.val →
      bitStringToNat (bitSlice x (m * r) ((m + 1) * r) hm) =
        bitStringToNat (bitSlice x (j.val * r) ((j.val + 1) * r) hj) := by
    rintro _ _ rfl; rfl
  simp only [hlt, ↓reduceDIte, hmod]
  rw [harg _ _ hdiv]

theorem nrUnaryEncodeGen_remBlock {n r : ℕ} (hr : 0 < r) (hmod : n % r ≠ 0) (x : Fin n → Bool)
    (ℓ : Fin (2 ^ (n % r))) :
    nrUnaryEncodeGen n r hr x ⟨(n / r) * 2 ^ r + ℓ.val, by
      unfold nrUnaryLen; simp only [hmod, ↓reduceIte]; omega⟩ =
      decide (ℓ.val = bitStringToNat (bitSlice x ((n / r) * r) n le_rfl)) := by
  unfold nrUnaryEncodeGen
  have hge : ¬((n / r) * 2 ^ r + ℓ.val < (n / r) * 2 ^ r) := by omega
  simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem nrUnaryLen_of_not_dvd {n r : ℕ} (hmod : n % r ≠ 0) :
    nrUnaryLen n r = (n / r) * 2 ^ r + 2 ^ (n % r) := by
  simp [nrUnaryLen, hmod]

theorem SparseState.toQubits_eq_sum {n d : ℕ} (ψ : SparseState n d) :
    ψ.toQubits = ∑ i : Fin d, ψ.amp i • ket (ψ.basis i) := by
  unfold SparseState.toQubits; rfl

theorem glue_blockEmb_zero_false {n m : ℕ} (x : Fin n → Bool) :
    glue (blockEmb 0 (by omega : 0 + n ≤ n + m)) x (fun _ => false) = padZeros x := by
  funext i
  rw [glue_blockEmb_apply]
  simp [padZeros]

theorem embedState_blockEmb_zero_ket {n m : ℕ} (x : Fin n → Bool) :
    embedState (blockEmb 0 (by omega : 0 + n ≤ n + m)) (fun _ => false) (ket x) =
      ket (padZeros x) := by
  rw [embedState_ket, glue_blockEmb_zero_false]

end Papers.arxiv_2506_16964
