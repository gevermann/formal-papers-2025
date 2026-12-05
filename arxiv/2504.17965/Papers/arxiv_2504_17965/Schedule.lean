module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.Gates
import Mathlib.Tactic.FinCases

/-!
# Structured Parallel Circuit Schedules and Resource Cost Model

This module defines `PrimitiveOp`, `GateCosts`, and `CircuitSchedule` on top of
`Cslib.Quantum.Circuit`, linking each structured quantum Fisher-Yates algorithm directly to:

1. Its exact unitary circuit semantics `CircuitSchedule.toCircuit : Cslib.Quantum.Circuit N`,
2. Its exact gate count `CircuitSchedule.gateCount gc`,
3. Its exact cycle count / circuit depth `CircuitSchedule.cycleCount gc`, and
4. Disjoint-wire parallelism validity `CircuitSchedule.IsValid` (`main.tex:529`).

## Main definitions

* `Papers.arxiv_2504_17965.PrimitiveOp`: primitive gate set `{X, H, RY, RZ, CX, CH, CRY, C^c X}`.
* `Papers.arxiv_2504_17965.GateCosts`: architecture-dependent gate/cycle cost assignment.
* `Papers.arxiv_2504_17965.CircuitSchedule`: sequential/parallel circuit schedule IR.
* `Papers.arxiv_2504_17965.multiCtrlSwapSchedule`: 3-gate `2 CX + C^{c+1}X` schedule for
  `C^c(SWAP)`.

## Main results

* `Papers.arxiv_2504_17965.CircuitSchedule.toCircuit_mapWires`,
  `Papers.arxiv_2504_17965.CircuitSchedule.isValid_mapWires`,
  `Papers.arxiv_2504_17965.CircuitSchedule.gateCount_mapWires`,
  `Papers.arxiv_2504_17965.CircuitSchedule.cycleCount_mapWires`: wire-embedding invariance.
* `Papers.arxiv_2504_17965.eval_multiCtrlSwapSchedule_mapWires_ket`: exact basis action of
  a placed `multiCtrlSwapSchedule`.
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.Quantum Finset

/-- Primitive quantum gate operations in the paper's resource-analysis gate set (`main.tex:606`). -/
inductive PrimitiveOp (N : ℕ) : Type
  /-- Single-qubit Pauli-`X` gate. -/
  | x (w : Fin N)
  /-- Single-qubit Hadamard `H` gate. -/
  | h (w : Fin N)
  /-- Single-qubit `RY(θ)` rotation gate. -/
  | ry (θ : ℝ) (w : Fin N)
  /-- Single-qubit `RZ(θ)` rotation gate. -/
  | rz (θ : ℝ) (w : Fin N)
  /-- Two-qubit `CX` gate (control `c`, target `t`). -/
  | cx (c t : Fin N) (hct : c ≠ t)
  /-- Two-qubit zero-controlled Hadamard `CH` gate (control `c`, target `t`). -/
  | chZero (c t : Fin N) (hct : c ≠ t)
  /-- Two-qubit controlled rotation `CRY(θ)` gate (control `c`, target `t`). -/
  | cry (θ : ℝ) (c t : Fin N) (hct : c ≠ t)
  /-- Multi-controlled `X` gate `C^c_{pattern}(X)` on `c + 1` distinct wires. -/
  | mcx (c : ℕ) (pattern : Fin c → Bool) (wires : Fin (c + 1) ↪ Fin N)

/-- Lowering a `PrimitiveOp N` to a `Cslib.Quantum.PlacedGate N`. -/
noncomputable def PrimitiveOp.toPlacedGate {N : ℕ} : PrimitiveOp N → PlacedGate N
  | .x w => ⟨1, Gate.not, singleEmb w⟩
  | .h w => ⟨1, Gate.hadamard, singleEmb w⟩
  | .ry θ w => ⟨1, ryGate θ, singleEmb w⟩
  | .rz θ w => ⟨1, rzGate θ, singleEmb w⟩
  | .cx c t hct => ⟨2, Gate.cnot, pairEmb c t hct⟩
  | .chZero c t hct => ⟨2, ctrlZeroGate Gate.hadamard, pairEmb c t hct⟩
  | .cry θ c t hct => ⟨2, Gate.controlled (ryGate θ), pairEmb c t hct⟩
  | .mcx c pat wires => ⟨c + 1, multiCtrlNotGate c pat, wires⟩

/-- Set of qubit wires touched by a `PrimitiveOp N`. -/
def PrimitiveOp.wiresFinset {N : ℕ} : PrimitiveOp N → Finset (Fin N)
  | .x w => {w}
  | .h w => {w}
  | .ry _ w => {w}
  | .rz _ w => {w}
  | .cx c t _ => {c, t}
  | .chZero c t _ => {c, t}
  | .cry _ c t _ => {c, t}
  | .mcx _ _ wires => Finset.univ.image wires

/-- Embedding a `PrimitiveOp M` into a larger `N`-qubit register via `e : Fin M ↪ Fin N`. -/
def PrimitiveOp.mapWires {M N : ℕ} (e : Fin M ↪ Fin N) : PrimitiveOp M → PrimitiveOp N
  | .x w => .x (e w)
  | .h w => .h (e w)
  | .ry θ w => .ry θ (e w)
  | .rz θ w => .rz θ (e w)
  | .cx c t hct => .cx (e c) (e t) (fun h ↦ hct (e.injective h))
  | .chZero c t hct => .chZero (e c) (e t) (fun h ↦ hct (e.injective h))
  | .cry θ c t hct => .cry θ (e c) (e t) (fun h ↦ hct (e.injective h))
  | .mcx c pat wires => .mcx c pat (wires.trans e)

/-- `PrimitiveOp.mapWires` commutes with `toPlacedGate`. -/
theorem PrimitiveOp.toPlacedGate_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (op : PrimitiveOp M) :
    (op.mapWires e).toPlacedGate = op.toPlacedGate.mapWires e := by
  cases op with
  | x w =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; rfl
  | h w =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; rfl
  | ry θ w =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; rfl
  | rz θ w =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; rfl
  | cx c t hct =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; fin_cases i <;> rfl
  | chZero c t hct =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; fin_cases i <;> rfl
  | cry θ c t hct =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq,
      true_and]
    ext i; fin_cases i <;> rfl
  | mcx c pat wires =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]

/-- `PrimitiveOp.mapWires` maps `wiresFinset` by `Finset.image e`. -/
theorem PrimitiveOp.wiresFinset_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (op : PrimitiveOp M) :
    (op.mapWires e).wiresFinset = op.wiresFinset.image e := by
  cases op <;> simp [mapWires, wiresFinset, Finset.image_image]

/-- Architecture-dependent gate/cycle cost assignment for the paper's primitive gates
(`main.tex:486,606-624`). -/
@[ext]
structure GateCosts : Type where
  /-- Cost of a single-qubit `X` gate. -/
  x : ℕ
  /-- Cost of a single-qubit `H` gate. -/
  h : ℕ
  /-- Cost of a single-qubit `RY` gate. -/
  ry : ℕ
  /-- Cost of a single-qubit `RZ` gate. -/
  rz : ℕ
  /-- Cost of a two-qubit `CX` gate. -/
  cx : ℕ
  /-- Cost of a two-qubit `CH` gate. -/
  ch : ℕ
  /-- Cost of a two-qubit `CRY` gate. -/
  cry : ℕ
  /-- Cost of a `c`-controlled `X` gate `C^c X`. -/
  mcx : ℕ → ℕ

/-- Cost of a `PrimitiveOp N` under `gc : GateCosts`. -/
def PrimitiveOp.cost (gc : GateCosts) {N : ℕ} : PrimitiveOp N → ℕ
  | .x _ => gc.x
  | .h _ => gc.h
  | .ry _ _ => gc.ry
  | .rz _ _ => gc.rz
  | .cx _ _ _ => gc.cx
  | .chZero _ _ _ => gc.ch
  | .cry _ _ _ _ => gc.cry
  | .mcx c _ _ => gc.mcx c

/-- `PrimitiveOp.mapWires` preserves cost. -/
@[simp]
theorem PrimitiveOp.cost_mapWires (gc : GateCosts) {M N : ℕ} (e : Fin M ↪ Fin N)
    (op : PrimitiveOp M) : (op.mapWires e).cost gc = op.cost gc := by
  cases op <;> rfl

@[simp] theorem PrimitiveOp.toPlacedGate_x {N : ℕ} (w : Fin N) :
    (PrimitiveOp.x w).toPlacedGate = ⟨1, Gate.not, singleEmb w⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_h {N : ℕ} (w : Fin N) :
    (PrimitiveOp.h w).toPlacedGate = ⟨1, Gate.hadamard, singleEmb w⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_ry {N : ℕ} (θ : ℝ) (w : Fin N) :
    (PrimitiveOp.ry θ w).toPlacedGate = ⟨1, ryGate θ, singleEmb w⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_rz {N : ℕ} (θ : ℝ) (w : Fin N) :
    (PrimitiveOp.rz θ w).toPlacedGate = ⟨1, rzGate θ, singleEmb w⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_cx {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.cx c t hct).toPlacedGate = ⟨2, Gate.cnot, pairEmb c t hct⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_chZero {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.chZero c t hct).toPlacedGate =
      ⟨2, ctrlZeroGate Gate.hadamard, pairEmb c t hct⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_cry {N : ℕ} (θ : ℝ) (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.cry θ c t hct).toPlacedGate =
      ⟨2, Gate.controlled (ryGate θ), pairEmb c t hct⟩ := by rfl
@[simp] theorem PrimitiveOp.toPlacedGate_mcx {N c : ℕ} (pat : Fin c → Bool)
    (wires : Fin (c + 1) ↪ Fin N) :
    (PrimitiveOp.mcx c pat wires).toPlacedGate = ⟨c + 1, multiCtrlNotGate c pat, wires⟩ := by rfl

@[simp] theorem PrimitiveOp.cost_x (gc : GateCosts) {N : ℕ} (w : Fin N) :
    (PrimitiveOp.x w).cost gc = gc.x := by rfl
@[simp] theorem PrimitiveOp.cost_h (gc : GateCosts) {N : ℕ} (w : Fin N) :
    (PrimitiveOp.h w).cost gc = gc.h := by rfl
@[simp] theorem PrimitiveOp.cost_ry (gc : GateCosts) {N : ℕ} (θ : ℝ) (w : Fin N) :
    (PrimitiveOp.ry θ w).cost gc = gc.ry := by rfl
@[simp] theorem PrimitiveOp.cost_rz (gc : GateCosts) {N : ℕ} (θ : ℝ) (w : Fin N) :
    (PrimitiveOp.rz θ w).cost gc = gc.rz := by rfl
@[simp] theorem PrimitiveOp.cost_cx (gc : GateCosts) {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.cx c t hct).cost gc = gc.cx := by rfl
@[simp] theorem PrimitiveOp.cost_chZero (gc : GateCosts) {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.chZero c t hct).cost gc = gc.ch := by rfl
@[simp] theorem PrimitiveOp.cost_cry (gc : GateCosts) {N : ℕ} (θ : ℝ) (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.cry θ c t hct).cost gc = gc.cry := by rfl
@[simp] theorem PrimitiveOp.cost_mcx (gc : GateCosts) {N c : ℕ} (pat : Fin c → Bool)
    (wires : Fin (c + 1) ↪ Fin N) :
    (PrimitiveOp.mcx c pat wires).cost gc = gc.mcx c := by rfl

@[simp] theorem PrimitiveOp.wiresFinset_x {N : ℕ} (w : Fin N) :
    (PrimitiveOp.x w).wiresFinset = {w} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_h {N : ℕ} (w : Fin N) :
    (PrimitiveOp.h w).wiresFinset = {w} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_ry {N : ℕ} (θ : ℝ) (w : Fin N) :
    (PrimitiveOp.ry θ w).wiresFinset = {w} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_rz {N : ℕ} (θ : ℝ) (w : Fin N) :
    (PrimitiveOp.rz θ w).wiresFinset = {w} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_cx {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.cx c t hct).wiresFinset = {c, t} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_chZero {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.chZero c t hct).wiresFinset = {c, t} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_cry {N : ℕ} (θ : ℝ) (c t : Fin N) (hct : c ≠ t) :
    (PrimitiveOp.cry θ c t hct).wiresFinset = {c, t} := by rfl
@[simp] theorem PrimitiveOp.wiresFinset_mcx {N c : ℕ} (pat : Fin c → Bool)
    (wires : Fin (c + 1) ↪ Fin N) :
    (PrimitiveOp.mcx c pat wires).wiresFinset = Finset.univ.image wires := by rfl

/-- A structured quantum circuit schedule on `N` qubits supporting sequential composition and
parallel composition of subcircuits on pairwise disjoint qubits (`main.tex:529`). -/
inductive CircuitSchedule (N : ℕ) : Type
  /-- Empty circuit. -/
  | empty
  /-- Single primitive gate. -/
  | single (op : PrimitiveOp N)
  /-- Sequential composition (first `s₁`, then `s₂`). -/
  | seq (s₁ s₂ : CircuitSchedule N)
  /-- Parallel execution of a list of subcircuits acting on pairwise disjoint wire sets. -/
  | par (branches : List (CircuitSchedule N))

/-- Sequential concatenation of a list of schedules. -/
def CircuitSchedule.ofList {N : ℕ} : List (CircuitSchedule N) → CircuitSchedule N
  | [] => .empty
  | s :: rest => .seq s (ofList rest)

/-- Lowering a `CircuitSchedule N` to a `Cslib.Quantum.Circuit N`. -/
noncomputable def CircuitSchedule.toCircuit {N : ℕ} : CircuitSchedule N → Circuit N
  | .empty => []
  | .single op => [op.toPlacedGate]
  | .seq s₁ s₂ => s₁.toCircuit ++ s₂.toCircuit
  | .par branches => branches.flatMap CircuitSchedule.toCircuit

/-- Set of qubit wires touched by a `CircuitSchedule N`. -/
def CircuitSchedule.wiresFinset {N : ℕ} : CircuitSchedule N → Finset (Fin N)
  | .empty => ∅
  | .single op => op.wiresFinset
  | .seq s₁ s₂ => s₁.wiresFinset ∪ s₂.wiresFinset
  | .par branches => branches.foldr (fun s acc ↦ s.wiresFinset ∪ acc) ∅

/-- Parallelism validity: every `par` node executes branches on pairwise disjoint wire sets. -/
def CircuitSchedule.IsValid {N : ℕ} : CircuitSchedule N → Prop
  | .empty => True
  | .single _ => True
  | .seq s₁ s₂ => s₁.IsValid ∧ s₂.IsValid
  | .par branches =>
      (∀ s ∈ branches, s.IsValid) ∧
      branches.Pairwise (fun s₁ s₂ ↦ Disjoint s₁.wiresFinset s₂.wiresFinset)

/-- Total gate count `G(W)` of a `CircuitSchedule N` under `gc : GateCosts`. -/
def CircuitSchedule.gateCount (gc : GateCosts) {N : ℕ} : CircuitSchedule N → ℕ
  | .empty => 0
  | .single op => op.cost gc
  | .seq s₁ s₂ => s₁.gateCount gc + s₂.gateCount gc
  | .par branches => (branches.map (CircuitSchedule.gateCount gc)).sum

/-- Total cycle count / circuit depth `C(W)` of a `CircuitSchedule N` under `gc : GateCosts`. -/
def CircuitSchedule.cycleCount (gc : GateCosts) {N : ℕ} : CircuitSchedule N → ℕ
  | .empty => 0
  | .single op => op.cost gc
  | .seq s₁ s₂ => s₁.cycleCount gc + s₂.cycleCount gc
  | .par branches => branches.foldr (fun s acc ↦ max (s.cycleCount gc) acc) 0

/-- Embedding a `CircuitSchedule M` into an `N`-qubit register via `e : Fin M ↪ Fin N`. -/
def CircuitSchedule.mapWires {M N : ℕ} (e : Fin M ↪ Fin N) :
    CircuitSchedule M → CircuitSchedule N
  | .empty => .empty
  | .single op => .single (op.mapWires e)
  | .seq s₁ s₂ => .seq (s₁.mapWires e) (s₂.mapWires e)
  | .par branches => .par (branches.map (CircuitSchedule.mapWires e))

/-- `toCircuit` of `ofList` equals `flatMap toCircuit`. -/
theorem CircuitSchedule.toCircuit_ofList {N : ℕ} (l : List (CircuitSchedule N)) :
    (CircuitSchedule.ofList l).toCircuit = l.flatMap CircuitSchedule.toCircuit := by
  induction l with
  | nil => simp [ofList, toCircuit]
  | cons s rest ih => simp [ofList, toCircuit, ih]

/-- `toCircuit` of the empty schedule is empty. -/
@[simp] theorem CircuitSchedule.toCircuit_empty {N : ℕ} :
    (CircuitSchedule.empty : CircuitSchedule N).toCircuit = [] := by simp [toCircuit]

/-- `toCircuit` of a single-gate schedule is a singleton circuit. -/
@[simp] theorem CircuitSchedule.toCircuit_single {N : ℕ} (op : PrimitiveOp N) :
    (CircuitSchedule.single op).toCircuit = [op.toPlacedGate] := by simp [toCircuit]

/-- `toCircuit` of sequential composition is circuit concatenation. -/
@[simp] theorem CircuitSchedule.toCircuit_seq {N : ℕ} (s₁ s₂ : CircuitSchedule N) :
    (CircuitSchedule.seq s₁ s₂).toCircuit = s₁.toCircuit ++ s₂.toCircuit := by simp [toCircuit]

/-- `toCircuit` of parallel composition flattens the branch circuits. -/
@[simp] theorem CircuitSchedule.toCircuit_par {N : ℕ} (branches : List (CircuitSchedule N)) :
    (CircuitSchedule.par branches).toCircuit = branches.flatMap CircuitSchedule.toCircuit := by
  simp [toCircuit]

/-- `gateCount` of the empty schedule is `0`. -/
@[simp] theorem CircuitSchedule.gateCount_empty (gc : GateCosts) {N : ℕ} :
    (CircuitSchedule.empty : CircuitSchedule N).gateCount gc = 0 := by simp [gateCount]

/-- `gateCount` of a single-gate schedule is the primitive operation cost. -/
@[simp] theorem CircuitSchedule.gateCount_single (gc : GateCosts) {N : ℕ} (op : PrimitiveOp N) :
    (CircuitSchedule.single op).gateCount gc = op.cost gc := by simp [gateCount]

/-- `gateCount` of sequential composition is the sum of branch gate counts. -/
@[simp] theorem CircuitSchedule.gateCount_seq (gc : GateCosts) {N : ℕ}
    (s₁ s₂ : CircuitSchedule N) :
    (CircuitSchedule.seq s₁ s₂).gateCount gc = s₁.gateCount gc + s₂.gateCount gc := by
  simp [gateCount]

/-- `gateCount` of parallel composition is the sum of branch gate counts. -/
@[simp] theorem CircuitSchedule.gateCount_par (gc : GateCosts) {N : ℕ}
    (branches : List (CircuitSchedule N)) :
    (CircuitSchedule.par branches).gateCount gc =
      (branches.map (CircuitSchedule.gateCount gc)).sum := by simp [gateCount]

/-- `cycleCount` of the empty schedule is `0`. -/
@[simp] theorem CircuitSchedule.cycleCount_empty (gc : GateCosts) {N : ℕ} :
    (CircuitSchedule.empty : CircuitSchedule N).cycleCount gc = 0 := by simp [cycleCount]

/-- `cycleCount` of a single-gate schedule is the primitive operation cost. -/
@[simp] theorem CircuitSchedule.cycleCount_single (gc : GateCosts) {N : ℕ} (op : PrimitiveOp N) :
    (CircuitSchedule.single op).cycleCount gc = op.cost gc := by simp [cycleCount]

/-- `cycleCount` of sequential composition is the sum of branch cycle counts. -/
@[simp] theorem CircuitSchedule.cycleCount_seq (gc : GateCosts) {N : ℕ}
    (s₁ s₂ : CircuitSchedule N) :
    (CircuitSchedule.seq s₁ s₂).cycleCount gc = s₁.cycleCount gc + s₂.cycleCount gc := by
  simp [cycleCount]

/-- `cycleCount` of parallel composition is the maximum over branches. -/
@[simp] theorem CircuitSchedule.cycleCount_par (gc : GateCosts) {N : ℕ}
    (branches : List (CircuitSchedule N)) :
    (CircuitSchedule.par branches).cycleCount gc =
      branches.foldr (fun s acc ↦ max (s.cycleCount gc) acc) 0 := by simp [cycleCount]

/-- `wiresFinset` of the empty schedule is empty. -/
@[simp] theorem CircuitSchedule.wiresFinset_empty {N : ℕ} :
    (CircuitSchedule.empty : CircuitSchedule N).wiresFinset = ∅ := by simp [wiresFinset]

/-- `wiresFinset` of a single-gate schedule is the primitive operation's wire set. -/
@[simp] theorem CircuitSchedule.wiresFinset_single {N : ℕ} (op : PrimitiveOp N) :
    (CircuitSchedule.single op).wiresFinset = op.wiresFinset := by simp [wiresFinset]

/-- `wiresFinset` of sequential composition is the union of wire sets. -/
@[simp] theorem CircuitSchedule.wiresFinset_seq {N : ℕ} (s₁ s₂ : CircuitSchedule N) :
    (CircuitSchedule.seq s₁ s₂).wiresFinset = s₁.wiresFinset ∪ s₂.wiresFinset := by
  simp [wiresFinset]

/-- `wiresFinset` of parallel composition is the union of branch wire sets. -/
@[simp] theorem CircuitSchedule.wiresFinset_par {N : ℕ} (branches : List (CircuitSchedule N)) :
    (CircuitSchedule.par branches).wiresFinset =
      branches.foldr (fun s acc ↦ s.wiresFinset ∪ acc) ∅ := by simp [wiresFinset]

/-- The empty schedule is valid. -/
theorem CircuitSchedule.isValid_empty {N : ℕ} :
    (CircuitSchedule.empty : CircuitSchedule N).IsValid := by
  simp [IsValid]

/-- A single-gate schedule is valid. -/
theorem CircuitSchedule.isValid_single {N : ℕ} (op : PrimitiveOp N) :
    (CircuitSchedule.single op).IsValid := by
  simp [IsValid]

/-- Sequential composition is valid iff both parts are valid. -/
theorem CircuitSchedule.isValid_seq_iff {N : ℕ} (s₁ s₂ : CircuitSchedule N) :
    (CircuitSchedule.seq s₁ s₂).IsValid ↔ s₁.IsValid ∧ s₂.IsValid := by
  simp [IsValid]

/-- Parallel composition is valid iff all branches are valid and touch pairwise disjoint wires. -/
theorem CircuitSchedule.isValid_par_iff {N : ℕ} (branches : List (CircuitSchedule N)) :
    (CircuitSchedule.par branches).IsValid ↔
      (∀ s ∈ branches, s.IsValid) ∧
      branches.Pairwise (fun s₁ s₂ ↦ Disjoint s₁.wiresFinset s₂.wiresFinset) := by
  simp [IsValid]

/-- `gateCount` of `ofList` equals the sum of branch gate counts. -/
theorem CircuitSchedule.gateCount_ofList (gc : GateCosts) {N : ℕ}
    (l : List (CircuitSchedule N)) :
    (CircuitSchedule.ofList l).gateCount gc = (l.map (CircuitSchedule.gateCount gc)).sum := by
  induction l with
  | nil => simp [ofList]
  | cons s rest ih => simp [ofList, ih]

/-- `cycleCount` of `ofList` equals the sum of branch cycle counts. -/
theorem CircuitSchedule.cycleCount_ofList (gc : GateCosts) {N : ℕ}
    (l : List (CircuitSchedule N)) :
    (CircuitSchedule.ofList l).cycleCount gc = (l.map (CircuitSchedule.cycleCount gc)).sum := by
  induction l with
  | nil => simp [ofList]
  | cons s rest ih => simp [ofList, ih]

/-- `wiresFinset` of `ofList` equals the union of element wire sets. -/
theorem CircuitSchedule.wiresFinset_ofList {N : ℕ} (l : List (CircuitSchedule N)) :
    (CircuitSchedule.ofList l).wiresFinset =
      l.foldr (fun s acc ↦ s.wiresFinset ∪ acc) ∅ := by
  induction l with
  | nil => simp [ofList]
  | cons s rest ih => simp [ofList, ih]

/-- `IsValid` for `ofList`. -/
theorem CircuitSchedule.isValid_ofList {N : ℕ} {l : List (CircuitSchedule N)}
    (hl : ∀ s ∈ l, s.IsValid) : (CircuitSchedule.ofList l).IsValid := by
  induction l with
  | nil => simp [ofList, IsValid]
  | cons s rest ih =>
    simp only [ofList, IsValid]
    exact ⟨hl s List.mem_cons_self, ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)⟩

/-- `toCircuit` commutes with `CircuitSchedule.mapWires`. -/
theorem CircuitSchedule.toCircuit_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) :
    ∀ s : CircuitSchedule M, (s.mapWires e).toCircuit = s.toCircuit.mapWires e
  | .empty => by simp [mapWires]
  | .single op => by
    simp [mapWires, Circuit.mapWires, PrimitiveOp.toPlacedGate_mapWires]
  | .seq s₁ s₂ => by
    simp [mapWires, Circuit.mapWires, List.map_append,
      toCircuit_mapWires e s₁, toCircuit_mapWires e s₂]
  | .par branches => by
    have hrec : ∀ b ∈ branches, (b.mapWires e).toCircuit = b.toCircuit.mapWires e :=
      fun b _ ↦ toCircuit_mapWires e b
    simp only [mapWires, toCircuit, Circuit.mapWires, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr hrec

/-- `wiresFinset` of `mapWires` is `Finset.image e`. -/
theorem CircuitSchedule.wiresFinset_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) :
    ∀ s : CircuitSchedule M, (s.mapWires e).wiresFinset = s.wiresFinset.image e
  | .empty => by simp [mapWires]
  | .single op => by simp [mapWires, PrimitiveOp.wiresFinset_mapWires]
  | .seq s₁ s₂ => by
    simp [mapWires, Finset.image_union,
      wiresFinset_mapWires e s₁, wiresFinset_mapWires e s₂]
  | .par branches => by
    have hrec : ∀ b ∈ branches, (b.mapWires e).wiresFinset = b.wiresFinset.image e :=
      fun b _ ↦ wiresFinset_mapWires e b
    simp only [mapWires, wiresFinset]
    induction branches with
    | nil => simp
    | cons b rest ih =>
      simp [Finset.image_union, hrec b List.mem_cons_self,
        ih fun t ht ↦ hrec t (List.mem_cons_of_mem _ ht)]

/-- `CircuitSchedule.mapWires` preserves `IsValid`. -/
theorem CircuitSchedule.isValid_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) :
    ∀ {s : CircuitSchedule M}, s.IsValid → (s.mapWires e).IsValid
  | .empty, _ => by simp [mapWires, IsValid]
  | .single _, _ => by simp [mapWires, IsValid]
  | .seq s₁ s₂, hs => by
    simp only [IsValid] at hs
    simp only [mapWires, IsValid]
    exact ⟨isValid_mapWires e hs.1, isValid_mapWires e hs.2⟩
  | .par branches, hs => by
    have hrec : ∀ b ∈ branches, b.IsValid → (b.mapWires e).IsValid :=
      fun b _ hb ↦ isValid_mapWires e hb
    simp only [IsValid] at hs
    obtain ⟨hmem, hpw⟩ := hs
    simp only [mapWires, IsValid]
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      exact hrec b₀ hb₀ (hmem b₀ hb₀)
    · rw [List.pairwise_map]
      refine hpw.imp ?_
      intro a b hab
      rw [wiresFinset_mapWires, wiresFinset_mapWires]
      refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hz2
      have huv : v = u := e.injective hve
      subst huv
      exact Finset.disjoint_left.mp hab hu hv

/-- `CircuitSchedule.mapWires` preserves `gateCount`. -/
@[simp]
theorem CircuitSchedule.gateCount_mapWires (gc : GateCosts) {M N : ℕ} (e : Fin M ↪ Fin N) :
    ∀ s : CircuitSchedule M, (s.mapWires e).gateCount gc = s.gateCount gc
  | .empty => by simp [mapWires]
  | .single op => by simp [mapWires]
  | .seq s₁ s₂ => by
    simp [mapWires, gateCount_mapWires gc e s₁, gateCount_mapWires gc e s₂]
  | .par branches => by
    have hrec : ∀ b ∈ branches, (b.mapWires e).gateCount gc = b.gateCount gc :=
      fun b _ ↦ gateCount_mapWires gc e b
    simp only [mapWires, gateCount, List.map_map]
    congr 1
    exact List.map_congr_left hrec

/-- `CircuitSchedule.mapWires` preserves `cycleCount`. -/
@[simp]
theorem CircuitSchedule.cycleCount_mapWires (gc : GateCosts) {M N : ℕ} (e : Fin M ↪ Fin N) :
    ∀ s : CircuitSchedule M, (s.mapWires e).cycleCount gc = s.cycleCount gc
  | .empty => by simp [mapWires]
  | .single op => by simp [mapWires]
  | .seq s₁ s₂ => by
    simp [mapWires, cycleCount_mapWires gc e s₁, cycleCount_mapWires gc e s₂]
  | .par branches => by
    have hrec : ∀ b ∈ branches, (b.mapWires e).cycleCount gc = b.cycleCount gc :=
      fun b _ ↦ cycleCount_mapWires gc e b
    simp only [mapWires, cycleCount]
    induction branches with
    | nil => rfl
    | cons b rest ih =>
      simp [hrec b List.mem_cons_self, ih fun t ht ↦ hrec t (List.mem_cons_of_mem _ ht)]

/-- Every wire in `s.wiresFinset` stays within `Finset.univ.image e` after `mapWires e`. -/
theorem CircuitSchedule.wiresFinset_mapWires_subset {M N : ℕ} (e : Fin M ↪ Fin N)
    (s : CircuitSchedule M) : (s.mapWires e).wiresFinset ⊆ Finset.univ.image e := by
  rw [wiresFinset_mapWires]
  exact Finset.image_subset_image (Finset.subset_univ _)

/-- 3-gate `CircuitSchedule` for a `c`-controlled `SWAP` (`2 CX + C^{c+1}X`, `main.tex:481`). -/
def multiCtrlSwapSchedule (c : ℕ) (pattern : Fin c → Bool) : CircuitSchedule (c + 2) :=
  CircuitSchedule.ofList
    [ .single (.cx ⟨c, by omega⟩ ⟨c + 1, by omega⟩ (fin_c_ne_c_succ c)),
      .single (.mcx (c + 1) (Fin.snoc pattern true) (mcxSwapWires c)),
      .single (.cx ⟨c, by omega⟩ ⟨c + 1, by omega⟩ (fin_c_ne_c_succ c)) ]

/-- `multiCtrlSwapSchedule` lowers to `multiCtrlSwapCircuit`. -/
theorem multiCtrlSwapSchedule_toCircuit (c : ℕ) (pattern : Fin c → Bool) :
    (multiCtrlSwapSchedule c pattern).toCircuit = multiCtrlSwapCircuit c pattern := by
  rw [multiCtrlSwapCircuit_eq]
  simp [multiCtrlSwapSchedule, CircuitSchedule.ofList]

/-- `multiCtrlSwapSchedule` is valid. -/
theorem multiCtrlSwapSchedule_isValid (c : ℕ) (pattern : Fin c → Bool) :
    (multiCtrlSwapSchedule c pattern).IsValid := by
  simp [multiCtrlSwapSchedule, CircuitSchedule.ofList, CircuitSchedule.IsValid]

/-- Gate count of `multiCtrlSwapSchedule`: `2 G(CX) + G(C^{c+1}X)` (`main.tex:487`). -/
@[simp]
theorem multiCtrlSwapSchedule_gateCount (gc : GateCosts) (c : ℕ) (pattern : Fin c → Bool) :
    (multiCtrlSwapSchedule c pattern).gateCount gc = 2 * gc.cx + gc.mcx (c + 1) := by
  simp [multiCtrlSwapSchedule, CircuitSchedule.ofList]
  omega

/-- Cycle count of `multiCtrlSwapSchedule`: `2 C(CX) + C(C^{c+1}X)` (`main.tex:538`). -/
@[simp]
theorem multiCtrlSwapSchedule_cycleCount (gc : GateCosts) (c : ℕ) (pattern : Fin c → Bool) :
    (multiCtrlSwapSchedule c pattern).cycleCount gc = 2 * gc.cx + gc.mcx (c + 1) := by
  simp [multiCtrlSwapSchedule, CircuitSchedule.ofList]
  omega

/-- Evaluating `multiCtrlSwapSchedule` mapped onto wires `e` acts as `multiCtrlSwapGate`. -/
theorem eval_multiCtrlSwapSchedule_mapWires_ket {N c : ℕ} (pattern : Fin c → Bool)
    (e : Fin (c + 2) ↪ Fin N) (x : Fin N → Bool) :
    ((multiCtrlSwapSchedule c pattern).mapWires e).toCircuit.eval (ket x) =
      ket (if ∀ i : Fin c, x (e ⟨i.val, by omega⟩) = pattern i then
        fun j ↦
          if j = e ⟨c, by omega⟩ then x (e ⟨c + 1, by omega⟩)
          else if j = e ⟨c + 1, by omega⟩ then x (e ⟨c, by omega⟩)
          else x j
      else x) := by
  rw [CircuitSchedule.toCircuit_mapWires, multiCtrlSwapSchedule_toCircuit]
  have hmat :
      ((multiCtrlSwapCircuit c pattern).mapWires e).matrix =
        (⟨c + 2, multiCtrlSwapGate c pattern, e⟩ : PlacedGate N).matrix := by
    apply Subtype.ext
    ext y z
    rw [Circuit.matrix_mapWires, multiCtrlSwapCircuit_matrix, PlacedGate.matrix_apply]
    by_cases h : AgreeOff e y z
    · have h' : ∀ j, (¬∃ i, e i = j) → y j = z j := fun j hj ↦ h j fun i hi ↦ hj ⟨i, hi⟩
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬∀ j, (¬∃ i, e i = j) → y j = z j := fun hall ↦
        h fun j hj ↦ hall j fun ⟨i, hi⟩ ↦ hj i hi
      rw [ite_eq_right h, ite_eq_right h']
  have heval :
      ((multiCtrlSwapCircuit c pattern).mapWires e).eval (ket x) =
        (⟨c + 2, multiCtrlSwapGate c pattern, e⟩ : PlacedGate N).eval (ket x) := by
    simp [Circuit.eval, PlacedGate.eval, hmat]
  rw [heval, eval_placedMultiCtrlSwap_ket]

end Papers.arxiv_2504_17965
