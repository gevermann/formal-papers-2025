module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16136.Gates

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Layered Parallel Quantum Circuits and Hadamard Conjugation

This module defines wire-disjoint parallel gate layers (`GateLayer`) and layered quantum circuits
(`LayeredCircuit`) over the elementary gate set `{H, CNOT, CCZ, Toffoli}` of `arXiv:2501.16136`,
compiling directly to `Cslib.Quantum.Circuit` with exact circuit depth, gate-count tracking,
parallel composition, reversal, CCZ-to-Toffoli translation, and Hadamard conjugation.

## Main definitions

* `Papers.arxiv_2501_16136.GateLayer`: a single parallel layer of wire-disjoint `PaperGate`s.
* `Papers.arxiv_2501_16136.LayeredCircuit`: a sequence of parallel layers with `depth`,
  `cczCount`, `toffoliCount`, `mapWires`, `reverse`, `parallel`, `parallelList`, and
  `cczToToffoli`.
* `Papers.arxiv_2501_16136.LayeredCircuit.hadamardLayer`: parallel layer of Hadamards on an
  embedded register.

## Main results

* `Papers.arxiv_2501_16136.LayeredCircuit.eval_parallel`, `depth_parallel`, `cczCount_parallel`:
  parallel execution of wire-disjoint circuits runs in depth `max d₁ d₂`.
* `Papers.arxiv_2501_16136.LayeredCircuit.eval_cczToToffoli`, `toffoliCount_cczToToffoli`,
  `depth_cczToToffoli_le`: lossless translation from `{H, CNOT, CCZ}` to `{H, CNOT, Toffoli}`.
* `Papers.arxiv_2501_16136.LayeredCircuit.eval_hadamardConj_phase`: Section 3.1 Hadamard
  conjugation turning a diagonal phase polynomial into target-register XOR.
-/

public section

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Finset

/-! ### Parallel gate layers -/

/-- A single parallel layer of quantum gates on `n` qubits whose wire sets are pairwise disjoint. -/
@[ext]
structure GateLayer (n : ℕ) where
  /-- The gates executed simultaneously in this layer. -/
  gates : List (PaperGate n)
  /-- Pairwise wire disjointness guaranteeing parallel executability in depth 1. -/
  disjoint : gates.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires

namespace GateLayer

/-- The empty parallel layer. -/
def empty (n : ℕ) : GateLayer n :=
  ⟨[], List.Pairwise.nil⟩

theorem gates_empty (n : ℕ) : (empty n).gates = [] := by rfl

/-- A single-gate parallel layer. -/
def singleton {n : ℕ} (g : PaperGate n) : GateLayer n :=
  ⟨[g], List.pairwise_singleton _ _⟩

/-- Compile a `GateLayer n` to a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCircuit {n : ℕ} (L : GateLayer n) : Circuit n :=
  L.gates.map PaperGate.toPlacedGate

/-- Evaluate a `GateLayer n` on `Qubits n`. -/
noncomputable def eval {n : ℕ} (L : GateLayer n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval L.toCircuit

/-- All qubit wires touched by any gate in the layer. -/
def wires {n : ℕ} (L : GateLayer n) : Finset (Fin n) :=
  L.gates.foldr (fun g acc ↦ g.wires ∪ acc) ∅

theorem mem_wires_iff {n : ℕ} (L : GateLayer n) (j : Fin n) :
    j ∈ L.wires ↔ ∃ g ∈ L.gates, j ∈ g.wires := by
  unfold wires
  induction L.gates with
  | nil => simp
  | cons g gs ih => simp [ih]

/-- Remap every gate in a layer along an embedding `e : Fin m ↪ Fin N`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (L : GateLayer m) : GateLayer N :=
  ⟨L.gates.map (PaperGate.mapWires e), by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun h ↦ by
      rw [PaperGate.wires_mapWires, PaperGate.wires_mapWires]
      exact (Finset.disjoint_map e).mpr h⟩

theorem toCircuit_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (L : GateLayer m) :
    (L.mapWires e).toCircuit = Circuit.mapWires e L.toCircuit := by
  simp only [toCircuit, mapWires, Circuit.mapWires, List.map_map]
  congr 1
  funext g
  exact PaperGate.toPlacedGate_mapWires e g

theorem wires_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (L : GateLayer m) :
    (L.mapWires e).wires = L.wires.map e := by
  ext j
  simp only [mem_wires_iff, mapWires, List.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hj⟩
    rw [PaperGate.wires_mapWires, Finset.mem_map] at hj
    rcases hj with ⟨i, hi, rfl⟩
    exact ⟨i, ⟨g, hg, hi⟩, rfl⟩
  · rintro ⟨i, ⟨g, hg, hi⟩, rfl⟩
    exact ⟨g.mapWires e, ⟨g, hg, rfl⟩, by
      rw [PaperGate.wires_mapWires]
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩

/-- Merge two wire-disjoint layers into a single parallel depth-1 layer. -/
def merge {n : ℕ} (L₁ L₂ : GateLayer n) (hdisj : Disjoint L₁.wires L₂.wires) : GateLayer n :=
  ⟨L₁.gates ++ L₂.gates, by
    rw [List.pairwise_append]
    refine ⟨L₁.disjoint, L₂.disjoint, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    exact Finset.disjoint_of_subset_left
      (fun j hj ↦ (L₁.mem_wires_iff j).mpr ⟨g₁, hg₁, hj⟩)
      (Finset.disjoint_of_subset_right
        (fun j hj ↦ (L₂.mem_wires_iff j).mpr ⟨g₂, hg₂, hj⟩) hdisj)⟩

theorem toCircuit_merge {n : ℕ} (L₁ L₂ : GateLayer n) (hdisj : Disjoint L₁.wires L₂.wires) :
    (L₁.merge L₂ hdisj).toCircuit = L₁.toCircuit ++ L₂.toCircuit := by
  simp [merge, toCircuit]

@[simp]
theorem eval_empty {n : ℕ} (ψ : Qubits n) : (empty n).eval ψ = ψ := by
  simp [empty, eval, toCircuit]

@[simp]
theorem eval_singleton {n : ℕ} (g : PaperGate n) (ψ : Qubits n) :
    (singleton g).eval ψ = g.toPlacedGate.eval ψ := by
  simp [singleton, eval, toCircuit]

theorem eval_merge {n : ℕ} (L₁ L₂ : GateLayer n) (hdisj : Disjoint L₁.wires L₂.wires)
    (ψ : Qubits n) : (L₁.merge L₂ hdisj).eval ψ = L₂.eval (L₁.eval ψ) := by
  simp [eval, toCircuit_merge, Circuit.eval_append]

theorem eval_mk_cons {n : ℕ} (g : PaperGate n) (gs : List (PaperGate n))
    (hpw : (g :: gs).Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) (ψ : Qubits n) :
    (⟨g :: gs, hpw⟩ : GateLayer n).eval ψ =
      (⟨gs, (List.pairwise_cons.mp hpw).2⟩ : GateLayer n).eval (g.toPlacedGate.eval ψ) := by
  simp [eval, toCircuit, Circuit.eval_cons]

@[simp]
theorem wires_empty (n : ℕ) : (empty n).wires = ∅ := by rfl

@[simp]
theorem wires_singleton {n : ℕ} (g : PaperGate n) : (singleton g).wires = g.wires := by
  simp [singleton, wires]

theorem wires_merge {n : ℕ} (L₁ L₂ : GateLayer n) (hdisj : Disjoint L₁.wires L₂.wires) :
    (L₁.merge L₂ hdisj).wires = L₁.wires ∪ L₂.wires := by
  ext j
  simp [mem_wires_iff, merge, or_and_right, exists_or]

/-- Number of CCZ gates in a layer. -/
def cczCount {n : ℕ} (L : GateLayer n) : ℕ :=
  (L.gates.filter PaperGate.isCcz).length

/-- Number of Toffoli gates in a layer. -/
def toffoliCount {n : ℕ} (L : GateLayer n) : ℕ :=
  (L.gates.filter PaperGate.isToffoli).length

/-- Number of CNOT gates in a layer. -/
def cnotCount {n : ℕ} (L : GateLayer n) : ℕ :=
  (L.gates.filter PaperGate.isCnot).length

/-- Number of Hadamard gates in a layer. -/
def hadamardCount {n : ℕ} (L : GateLayer n) : ℕ :=
  (L.gates.filter PaperGate.isHadamard).length

@[simp]
theorem cczCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (L : GateLayer m) :
    (L.mapWires e).cczCount = L.cczCount := by
  simp only [cczCount, mapWires, List.filter_map]
  have h : PaperGate.isCcz ∘ PaperGate.mapWires e = PaperGate.isCcz := by
    funext g; exact PaperGate.isCcz_mapWires e g
  simp [h]

@[simp]
theorem toffoliCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (L : GateLayer m) :
    (L.mapWires e).toffoliCount = L.toffoliCount := by
  simp only [toffoliCount, mapWires, List.filter_map]
  have h : PaperGate.isToffoli ∘ PaperGate.mapWires e = PaperGate.isToffoli := by
    funext g; exact PaperGate.isToffoli_mapWires e g
  simp [h]

@[simp]
theorem cczCount_merge {n : ℕ} (L₁ L₂ : GateLayer n) (h : Disjoint L₁.wires L₂.wires) :
    (L₁.merge L₂ h).cczCount = L₁.cczCount + L₂.cczCount := by
  simp [cczCount, merge, List.filter_append]

@[simp]
theorem toffoliCount_merge {n : ℕ} (L₁ L₂ : GateLayer n) (h : Disjoint L₁.wires L₂.wires) :
    (L₁.merge L₂ h).toffoliCount = L₁.toffoliCount + L₂.toffoliCount := by
  simp [toffoliCount, merge, List.filter_append]

/-- Predicate asserting that every gate in a layer is a CNOT gate. -/
def IsCnotOnly {n : ℕ} (L : GateLayer n) : Prop :=
  ∀ g ∈ L.gates, g.isCnot = true

/-- Predicate asserting that every gate in a layer belongs to `{CNOT, CCZ}`. -/
def IsCnotCcz {n : ℕ} (L : GateLayer n) : Prop :=
  ∀ g ∈ L.gates, g.isCnot = true ∨ g.isCcz = true

/-- Predicate asserting that every gate in a layer belongs to `{H, CNOT, CCZ}`. -/
def IsHadamardCnotCcz {n : ℕ} (L : GateLayer n) : Prop :=
  ∀ g ∈ L.gates, g.isHadamard = true ∨ g.isCnot = true ∨ g.isCcz = true

/-- Predicate asserting that every gate in a layer belongs to `{H, CNOT, Toffoli}`. -/
def IsHadamardCnotToffoli {n : ℕ} (L : GateLayer n) : Prop :=
  ∀ g ∈ L.gates, g.isHadamard = true ∨ g.isCnot = true ∨ g.isToffoli = true

theorem isCnotOnly_mk {n : ℕ} {gs : List (PaperGate n)}
    (hpw : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires)
    (h : ∀ g ∈ gs, g.isCnot = true) : (⟨gs, hpw⟩ : GateLayer n).IsCnotOnly :=
  h

theorem isCnotOnly_merge {n : ℕ} {L₁ L₂ : GateLayer n} (h : Disjoint L₁.wires L₂.wires)
    (h₁ : L₁.IsCnotOnly) (h₂ : L₂.IsCnotOnly) : (L₁.merge L₂ h).IsCnotOnly := by
  intro g hg
  simp only [merge, List.mem_append] at hg
  exact hg.elim (h₁ g) (h₂ g)

theorem isCnotOnly_to_isCnotCcz {n : ℕ} {L : GateLayer n} (h : L.IsCnotOnly) : L.IsCnotCcz :=
  fun g hg ↦ Or.inl (h g hg)

theorem isCnotCcz_to_isHadamardCnotCcz {n : ℕ} {L : GateLayer n} (h : L.IsCnotCcz) :
    L.IsHadamardCnotCcz :=
  fun g hg ↦ Or.inr (h g hg)

@[simp]
theorem cczCount_singleton {n : ℕ} (g : PaperGate n) :
    (singleton g).cczCount = if g.isCcz then 1 else 0 := by
  unfold cczCount singleton; cases hg : g.isCcz <;> simp [hg]

@[simp]
theorem toffoliCount_singleton {n : ℕ} (g : PaperGate n) :
    (singleton g).toffoliCount = if g.isToffoli then 1 else 0 := by
  unfold toffoliCount singleton; cases hg : g.isToffoli <;> simp [hg]

theorem cczCount_eq_zero_of_isCnotOnly {n : ℕ} {L : GateLayer n} (h : L.IsCnotOnly) :
    L.cczCount = 0 := by
  unfold cczCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  have hc := h g hg
  cases g <;> simp_all

theorem toffoliCount_eq_zero_of_isHadamardCnotCcz {n : ℕ} {L : GateLayer n}
    (h : L.IsHadamardCnotCcz) : L.toffoliCount = 0 := by
  unfold toffoliCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro g hg
  have hc := h g hg
  cases g <;> simp_all

private theorem gate_matrix_comm_list {n : ℕ} (g : PaperGate n) (gs : List (PaperGate n))
    (h : ∀ g' ∈ gs, Disjoint g.wires g'.wires) :
    g.toPlacedGate.matrix * Circuit.matrix (gs.map PaperGate.toPlacedGate) =
      Circuit.matrix (gs.map PaperGate.toPlacedGate) * g.toPlacedGate.matrix := by
  induction gs with
  | nil => simp [Circuit.matrix_nil]
  | cons g' gs' ih =>
    simp only [List.map_cons, Circuit.matrix_cons]
    have h1 := PaperGate.matrix_comm_of_disjoint (h g' List.mem_cons_self)
    have h2 := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    calc
      g.toPlacedGate.matrix *
          (Circuit.matrix (gs'.map PaperGate.toPlacedGate) * g'.toPlacedGate.matrix)
        = (g.toPlacedGate.matrix * Circuit.matrix (gs'.map PaperGate.toPlacedGate)) *
            g'.toPlacedGate.matrix := by group
      _ = (Circuit.matrix (gs'.map PaperGate.toPlacedGate) * g.toPlacedGate.matrix) *
            g'.toPlacedGate.matrix := by rw [h2]
      _ = Circuit.matrix (gs'.map PaperGate.toPlacedGate) *
            (g.toPlacedGate.matrix * g'.toPlacedGate.matrix) := by group
      _ = Circuit.matrix (gs'.map PaperGate.toPlacedGate) *
            (g'.toPlacedGate.matrix * g.toPlacedGate.matrix) := by rw [h1]
      _ = Circuit.matrix (gs'.map PaperGate.toPlacedGate) * g'.toPlacedGate.matrix *
            g.toPlacedGate.matrix := by group

/-- Every `GateLayer` is self-inverse because its gates act on disjoint wires and each elementary
gate is involutive. -/
theorem matrix_mul_self {n : ℕ} (L : GateLayer n) :
    Circuit.matrix L.toCircuit * Circuit.matrix L.toCircuit = 1 := by
  have hcomm : ∀ gs : List (PaperGate n),
      (gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) →
      Circuit.matrix (gs.map PaperGate.toPlacedGate) *
        Circuit.matrix (gs.map PaperGate.toPlacedGate) = 1 := by
    intro gs hpw
    induction gs with
    | nil => simp [Circuit.matrix_nil]
    | cons g gs ih =>
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hg, hgs⟩
      have hcomm_gs := gate_matrix_comm_list g gs hg
      simp only [List.map_cons, Circuit.matrix_cons]
      calc
        Circuit.matrix (gs.map PaperGate.toPlacedGate) * g.toPlacedGate.matrix *
            (Circuit.matrix (gs.map PaperGate.toPlacedGate) * g.toPlacedGate.matrix)
          = Circuit.matrix (gs.map PaperGate.toPlacedGate) *
              (g.toPlacedGate.matrix * Circuit.matrix (gs.map PaperGate.toPlacedGate)) *
              g.toPlacedGate.matrix := by group
        _ = Circuit.matrix (gs.map PaperGate.toPlacedGate) *
              (Circuit.matrix (gs.map PaperGate.toPlacedGate) * g.toPlacedGate.matrix) *
              g.toPlacedGate.matrix := by rw [hcomm_gs]
        _ = (Circuit.matrix (gs.map PaperGate.toPlacedGate) *
              Circuit.matrix (gs.map PaperGate.toPlacedGate)) *
              (g.toPlacedGate.matrix * g.toPlacedGate.matrix) := by group
        _ = 1 * 1 := by rw [ih hgs, g.matrix_mul_self]
        _ = 1 := one_mul 1
  exact hcomm L.gates L.disjoint

theorem eval_eval {n : ℕ} (L : GateLayer n) (ψ : Qubits n) :
    L.eval (L.eval ψ) = ψ := by
  rw [eval, Circuit.eval, ← unitaryEquiv_mul, L.matrix_mul_self, unitaryEquiv_one]

/-- Two wire-disjoint layers commute as unitaries. -/
theorem matrix_comm_of_disjoint {n : ℕ} {L₁ L₂ : GateLayer n}
    (hdisj : Disjoint L₁.wires L₂.wires) :
    Circuit.matrix L₁.toCircuit * Circuit.matrix L₂.toCircuit =
      Circuit.matrix L₂.toCircuit * Circuit.matrix L₁.toCircuit := by
  have hgate : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.wires g₂.wires := by
    intro g₁ hg₁ g₂ hg₂
    exact Finset.disjoint_of_subset_left
      (fun j hj ↦ (L₁.mem_wires_iff j).mpr ⟨g₁, hg₁, hj⟩)
      (Finset.disjoint_of_subset_right
        (fun j hj ↦ (L₂.mem_wires_iff j).mpr ⟨g₂, hg₂, hj⟩) hdisj)
  have hlist : ∀ gs₁ gs₂ : List (PaperGate n),
      (∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, Disjoint g₁.wires g₂.wires) →
      Circuit.matrix (gs₁.map PaperGate.toPlacedGate) *
        Circuit.matrix (gs₂.map PaperGate.toPlacedGate) =
      Circuit.matrix (gs₂.map PaperGate.toPlacedGate) *
        Circuit.matrix (gs₁.map PaperGate.toPlacedGate) := by
    intro gs₁ gs₂ h
    induction gs₁ with
    | nil => simp [Circuit.matrix_nil]
    | cons g₁ gs₁ ih₁ =>
      simp only [List.map_cons, Circuit.matrix_cons]
      have htail := ih₁ (fun a ha b hb ↦ h a (List.mem_cons_of_mem _ ha) b hb)
      have hhead := gate_matrix_comm_list g₁ gs₂ (fun b hb ↦ h g₁ List.mem_cons_self b hb)
      calc
        Circuit.matrix (gs₁.map PaperGate.toPlacedGate) * g₁.toPlacedGate.matrix *
            Circuit.matrix (gs₂.map PaperGate.toPlacedGate)
          = Circuit.matrix (gs₁.map PaperGate.toPlacedGate) *
              (g₁.toPlacedGate.matrix * Circuit.matrix (gs₂.map PaperGate.toPlacedGate)) := by
            group
        _ = Circuit.matrix (gs₁.map PaperGate.toPlacedGate) *
              (Circuit.matrix (gs₂.map PaperGate.toPlacedGate) * g₁.toPlacedGate.matrix) := by
            rw [hhead]
        _ = (Circuit.matrix (gs₁.map PaperGate.toPlacedGate) *
              Circuit.matrix (gs₂.map PaperGate.toPlacedGate)) * g₁.toPlacedGate.matrix := by
            group
        _ = (Circuit.matrix (gs₂.map PaperGate.toPlacedGate) *
              Circuit.matrix (gs₁.map PaperGate.toPlacedGate)) * g₁.toPlacedGate.matrix := by
            rw [htail]
        _ = Circuit.matrix (gs₂.map PaperGate.toPlacedGate) *
              (Circuit.matrix (gs₁.map PaperGate.toPlacedGate) * g₁.toPlacedGate.matrix) := by
            group
  exact hlist L₁.gates L₂.gates hgate

private theorem pairwise_hadamard_ccz_targets {n : ℕ} (gs : List (PaperGate n))
    (hpw : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) :
    (gs.filterMap (fun
      | .ccz _ _ c _ _ _ => some (PaperGate.hadamard c)
      | _ => none)).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) := by
  induction hpw with
  | nil => exact List.Pairwise.nil
  | @cons g gs hg hgs ih =>
    cases g with
    | ccz a b c hab hac hbc =>
      simp only [List.filterMap_cons, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro g' hg'
      rw [List.mem_filterMap] at hg'
      rcases hg' with ⟨g2, hg2, hmap⟩
      cases g2 with
      | ccz a2 b2 c2 hab2 hac2 hbc2 =>
        simp only [Option.some.injEq] at hmap
        subst hmap
        exact Finset.disjoint_of_subset_left (by simp)
          (Finset.disjoint_of_subset_right (by simp) (hg _ hg2))
      | hadamard _ => cases hmap
      | cnot _ _ _ => cases hmap
      | toffoli _ _ _ _ _ _ => cases hmap
    | hadamard _ => simpa using ih
    | cnot _ _ _ => simpa using ih
    | toffoli _ _ _ _ _ _ => simpa using ih

/-- Replace every CCZ gate in a single layer by `H · Toffoli · H` on its third wire, returning 1
layer if the layer has no CCZ gates or 3 layers otherwise. -/
def cczToToffoli {n : ℕ} (L : GateLayer n) : List (GateLayer n) :=
  if L.cczCount = 0 then [L]
  else
    let hPre : List (PaperGate n) := L.gates.filterMap fun
      | .ccz _ _ c _ _ _ => some (PaperGate.hadamard c)
      | _ => none
    let mid : List (PaperGate n) := L.gates.map fun
      | .ccz a b c hab hac hbc => .toffoli a b c hab hac hbc
      | g => g
    have hdisjM : mid.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires := by
      rw [List.pairwise_map]
      exact L.disjoint.imp fun {g₁ g₂} h ↦ by
        cases g₁ <;> cases g₂ <;> simpa using h
    [⟨hPre, pairwise_hadamard_ccz_targets L.gates L.disjoint⟩,
      ⟨mid, hdisjM⟩,
      ⟨hPre, pairwise_hadamard_ccz_targets L.gates L.disjoint⟩]

end GateLayer

/-! ### Layered quantum circuits -/

/-- A layered parallel quantum circuit on `n` qubits: a sequence of wire-disjoint parallel gate
layers, whose circuit depth is its number of layers. -/
@[ext]
structure LayeredCircuit (n : ℕ) where
  /-- Sequence of parallel gate layers executed from first to last. -/
  layers : List (GateLayer n)

namespace LayeredCircuit

/-- The empty layered circuit (depth 0). -/
def empty (n : ℕ) : LayeredCircuit n := ⟨[]⟩

/-- A circuit consisting of a single parallel layer (depth 1). -/
def ofLayer {n : ℕ} (L : GateLayer n) : LayeredCircuit n := ⟨[L]⟩

/-- A circuit consisting of a single gate (depth 1). -/
def ofGate {n : ℕ} (g : PaperGate n) : LayeredCircuit n := ⟨[GateLayer.singleton g]⟩

/-- Sequential composition of two layered circuits. -/
def append {n : ℕ} (C₁ C₂ : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C₁.layers ++ C₂.layers⟩

/-- Parallel depth of a layered circuit (number of layers). -/
def depth {n : ℕ} (C : LayeredCircuit n) : ℕ := C.layers.length

/-- Compile a `LayeredCircuit n` to a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCircuit {n : ℕ} (C : LayeredCircuit n) : Circuit n :=
  (C.layers.map GateLayer.toCircuit).flatten

/-- Evaluate a `LayeredCircuit n` on `Qubits n`. -/
noncomputable def eval {n : ℕ} (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval C.toCircuit

/-- All qubit wires touched by any gate in the layered circuit. -/
def wires {n : ℕ} (C : LayeredCircuit n) : Finset (Fin n) :=
  C.layers.foldr (fun L acc ↦ L.wires ∪ acc) ∅

/-- Total CCZ gate count across all layers. -/
def cczCount {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.layers.map GateLayer.cczCount).sum

/-- Total Toffoli gate count across all layers. -/
def toffoliCount {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.layers.map GateLayer.toffoliCount).sum

/-- Total CNOT gate count across all layers. -/
def cnotCount {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.layers.map GateLayer.cnotCount).sum

/-- Total Hadamard gate count across all layers. -/
def hadamardCount {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  (C.layers.map GateLayer.hadamardCount).sum

/-- Every gate in the circuit is a CNOT gate. -/
def IsCnotOnly {n : ℕ} (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, L.IsCnotOnly

/-- Every gate in the circuit belongs to `{CNOT, CCZ}`. -/
def IsCnotCcz {n : ℕ} (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, L.IsCnotCcz

/-- Every gate in the circuit belongs to `{H, CNOT, CCZ}`. -/
def IsHadamardCnotCcz {n : ℕ} (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, L.IsHadamardCnotCcz

/-- Every gate in the circuit belongs to `{H, CNOT, Toffoli}`. -/
def IsHadamardCnotToffoli {n : ℕ} (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, L.IsHadamardCnotToffoli

@[simp]
theorem depth_empty (n : ℕ) : (empty n).depth = 0 := by rfl

theorem depth_mk {n : ℕ} (Ls : List (GateLayer n)) :
    (⟨Ls⟩ : LayeredCircuit n).depth = Ls.length := by rfl

theorem isCnotOnly_mk {n : ℕ} (Ls : List (GateLayer n)) (h : ∀ L ∈ Ls, L.IsCnotOnly) :
    (⟨Ls⟩ : LayeredCircuit n).IsCnotOnly :=
  h

@[simp]
theorem depth_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).depth = 1 := by rfl

@[simp]
theorem depth_ofGate {n : ℕ} (g : PaperGate n) : (ofGate g).depth = 1 := by rfl

@[simp]
theorem depth_append {n : ℕ} (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth :=
  List.length_append

@[simp]
theorem cczCount_empty (n : ℕ) : (empty n).cczCount = 0 := by rfl

@[simp]
theorem cczCount_append {n : ℕ} (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).cczCount = C₁.cczCount + C₂.cczCount := by
  simp [cczCount, append, List.map_append, List.sum_append]

@[simp]
theorem cczCount_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).cczCount = L.cczCount := by
  simp [cczCount, ofLayer]

@[simp]
theorem cczCount_ofGate {n : ℕ} (g : PaperGate n) :
    (ofGate g).cczCount = if g.isCcz then 1 else 0 := by
  simp [cczCount, ofGate]

@[simp]
theorem toffoliCount_empty (n : ℕ) : (empty n).toffoliCount = 0 := by rfl

@[simp]
theorem toffoliCount_append {n : ℕ} (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).toffoliCount = C₁.toffoliCount + C₂.toffoliCount := by
  simp [toffoliCount, append, List.map_append, List.sum_append]

@[simp]
theorem toffoliCount_ofLayer {n : ℕ} (L : GateLayer n) :
    (ofLayer L).toffoliCount = L.toffoliCount := by
  simp [toffoliCount, ofLayer]

@[simp]
theorem toffoliCount_ofGate {n : ℕ} (g : PaperGate n) :
    (ofGate g).toffoliCount = if g.isToffoli then 1 else 0 := by
  simp [toffoliCount, ofGate]

@[simp]
theorem wires_empty (n : ℕ) : (empty n).wires = ∅ := by rfl

@[simp]
theorem wires_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).wires = L.wires := by
  simp [wires, ofLayer]

@[simp]
theorem wires_ofGate {n : ℕ} (g : PaperGate n) : (ofGate g).wires = g.wires := by
  simp [wires, ofGate]

theorem wires_append {n : ℕ} (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).wires = C₁.wires ∪ C₂.wires := by
  rcases C₁ with ⟨Ls₁⟩; rcases C₂ with ⟨Ls₂⟩
  unfold wires append
  induction Ls₁ with
  | nil => simp
  | cons L Ls ih => simp [ih, Finset.union_assoc]

theorem isCnotOnly_empty (n : ℕ) : (empty n).IsCnotOnly := by
  intro L hL; cases hL

theorem isCnotOnly_ofLayer {n : ℕ} {L : GateLayer n} (h : L.IsCnotOnly) :
    (ofLayer L).IsCnotOnly := by
  intro L' hL'; simp only [ofLayer, List.mem_singleton] at hL'; exact hL' ▸ h

theorem isCnotOnly_append {n : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h₁ : C₁.IsCnotOnly) (h₂ : C₂.IsCnotOnly) : (C₁.append C₂).IsCnotOnly := by
  intro L hL; simp only [append, List.mem_append] at hL; exact hL.elim (h₁ L) (h₂ L)

theorem isCnotOnly_to_isCnotCcz {n : ℕ} {C : LayeredCircuit n} (h : C.IsCnotOnly) : C.IsCnotCcz :=
  fun L hL ↦ GateLayer.isCnotOnly_to_isCnotCcz (h L hL)

theorem isCnotCcz_empty (n : ℕ) : (empty n).IsCnotCcz := by
  intro L hL; cases hL

theorem isCnotCcz_ofLayer {n : ℕ} {L : GateLayer n} (h : L.IsCnotCcz) : (ofLayer L).IsCnotCcz := by
  intro L' hL'; simp only [ofLayer, List.mem_singleton] at hL'; exact hL' ▸ h

theorem isCnotCcz_ofGate {n : ℕ} {g : PaperGate n} (h : g.isCnot = true ∨ g.isCcz = true) :
    (ofGate g).IsCnotCcz := by
  intro L hL g' hg'
  simp only [ofGate, List.mem_singleton] at hL
  subst hL
  simp only [GateLayer.singleton, List.mem_singleton] at hg'
  exact hg' ▸ h

theorem isCnotCcz_append {n : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h₁ : C₁.IsCnotCcz) (h₂ : C₂.IsCnotCcz) : (C₁.append C₂).IsCnotCcz := by
  intro L hL; simp only [append, List.mem_append] at hL; exact hL.elim (h₁ L) (h₂ L)

theorem isCnotCcz_to_isHadamardCnotCcz {n : ℕ} {C : LayeredCircuit n} (h : C.IsCnotCcz) :
    C.IsHadamardCnotCcz :=
  fun L hL ↦ GateLayer.isCnotCcz_to_isHadamardCnotCcz (h L hL)

theorem isHadamardCnotCcz_ofLayer {n : ℕ} {L : GateLayer n} (h : L.IsHadamardCnotCcz) :
    (ofLayer L).IsHadamardCnotCcz := by
  intro L' hL'; simp only [ofLayer, List.mem_singleton] at hL'; exact hL' ▸ h

theorem isHadamardCnotCcz_append {n : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h₁ : C₁.IsHadamardCnotCcz) (h₂ : C₂.IsHadamardCnotCcz) : (C₁.append C₂).IsHadamardCnotCcz := by
  intro L hL; simp only [append, List.mem_append] at hL; exact hL.elim (h₁ L) (h₂ L)

theorem cczCount_eq_zero_of_isCnotOnly {n : ℕ} {C : LayeredCircuit n} (h : C.IsCnotOnly) :
    C.cczCount = 0 := by
  unfold cczCount
  exact List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨L, hL, rfl⟩
    exact GateLayer.cczCount_eq_zero_of_isCnotOnly (h L hL)

theorem toffoliCount_eq_zero_of_isHadamardCnotCcz {n : ℕ} {C : LayeredCircuit n}
    (h : C.IsHadamardCnotCcz) : C.toffoliCount = 0 := by
  unfold toffoliCount
  exact List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨L, hL, rfl⟩
    exact GateLayer.toffoliCount_eq_zero_of_isHadamardCnotCcz (h L hL)

@[simp]
theorem toCircuit_empty (n : ℕ) : (empty n).toCircuit = [] := by rfl

@[simp]
theorem toCircuit_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).toCircuit = L.toCircuit := by
  simp [ofLayer, toCircuit]

@[simp]
theorem toCircuit_ofGate {n : ℕ} (g : PaperGate n) :
    (ofGate g).toCircuit = [g.toPlacedGate] := by
  simp [ofGate, toCircuit, GateLayer.singleton, GateLayer.toCircuit]

@[simp]
theorem toCircuit_append {n : ℕ} (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit := by
  simp [append, toCircuit, List.map_append, List.flatten_append]

@[simp]
theorem eval_nil {n : ℕ} (ψ : Qubits n) : (⟨[]⟩ : LayeredCircuit n).eval ψ = ψ := by
  simp [eval, toCircuit]

@[simp]
theorem eval_empty {n : ℕ} (ψ : Qubits n) : (empty n).eval ψ = ψ := by
  simp [empty]

@[simp]
theorem eval_ofLayer {n : ℕ} (L : GateLayer n) (ψ : Qubits n) :
    (ofLayer L).eval ψ = L.eval ψ := by
  simp [eval, GateLayer.eval]

@[simp]
theorem eval_ofGate {n : ℕ} (g : PaperGate n) (ψ : Qubits n) :
    (ofGate g).eval ψ = g.toPlacedGate.eval ψ := by
  simp [eval]

theorem eval_append {n : ℕ} (C₁ C₂ : LayeredCircuit n) (ψ : Qubits n) :
    (C₁.append C₂).eval ψ = C₂.eval (C₁.eval ψ) := by
  simp [eval, Circuit.eval_append]

theorem eval_cons {n : ℕ} (L : GateLayer n) (Ls : List (GateLayer n)) (ψ : Qubits n) :
    (⟨L :: Ls⟩ : LayeredCircuit n).eval ψ = (⟨Ls⟩ : LayeredCircuit n).eval (L.eval ψ) := by
  have h : (⟨L :: Ls⟩ : LayeredCircuit n) = (ofLayer L).append ⟨Ls⟩ := rfl
  rw [h, eval_append, eval_ofLayer]

theorem mem_wires_iff {n : ℕ} (C : LayeredCircuit n) (j : Fin n) :
    j ∈ C.wires ↔ ∃ L ∈ C.layers, j ∈ L.wires := by
  unfold wires
  induction C.layers with
  | nil => simp
  | cons L Ls ih => simp [ih]

/-- Remap all wires of a layered circuit along an embedding `e : Fin m ↪ Fin N`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) : LayeredCircuit N :=
  ⟨C.layers.map (GateLayer.mapWires e)⟩

@[simp]
theorem depth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).depth = C.depth :=
  List.length_map _

@[simp]
theorem cczCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).cczCount = C.cczCount := by
  simp [cczCount, mapWires, List.map_map, Function.comp_def]

@[simp]
theorem toffoliCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).toffoliCount = C.toffoliCount := by
  simp [toffoliCount, mapWires, List.map_map, Function.comp_def]

theorem toCircuit_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).toCircuit = Circuit.mapWires e C.toCircuit := by
  rcases C with ⟨Ls⟩
  induction Ls with
  | nil => simp [mapWires, toCircuit, Circuit.mapWires]
  | cons L Ls ih =>
    simp only [mapWires, toCircuit, List.map_cons, List.flatten_cons] at ih ⊢
    rw [GateLayer.toCircuit_mapWires, ih]
    simp [Circuit.mapWires]

theorem eval_mapWires_ket {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    {f : (Fin m → Bool) → Fin m → Bool} {φ : (Fin m → Bool) → ℂ}
    (hC : ∀ z, C.eval (ket z) = φ z • ket (f z)) (x : Fin N → Bool) :
    (C.mapWires e).eval (ket x) = φ (x ∘ e) • ket (glue e (f (x ∘ e)) x) := by
  ext y
  rw [eval, toCircuit_mapWires, Circuit.eval_ket_apply, Circuit.matrix_mapWires,
    PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hcol : (Circuit.matrix C.toCircuit : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) =
      φ (x ∘ e) * if y ∘ e = f (x ∘ e) then 1 else 0 := by
    have h := congr_arg (fun ψ : Qubits m ↦ ψ.ofLp (y ∘ e)) (hC (x ∘ e))
    simpa [eval, Circuit.eval_ket_apply, ket_apply] using h
  by_cases ha : AgreeOff e y x
  · simp only [ha, ↓reduceIte, hcol]
    have hiff : y ∘ e = f (x ∘ e) ↔ y = glue e (f (x ∘ e)) x := by
      constructor
      · intro h
        rw [← h, glue_comp_of_agreeOff ha]
      · intro h
        rw [h, glue_comp]
    simp [hiff]
  · simp only [ha, ↓reduceIte]
    have hne : y ≠ glue e (f (x ∘ e)) x := by
      intro h
      rw [h] at ha
      exact ha (agreeOff_glue e (f (x ∘ e)) x)
    simp [hne]

theorem eval_mapWires_perm_ket {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    {f : (Fin m → Bool) → Fin m → Bool}
    (hC : ∀ z, C.eval (ket z) = ket (f z)) (x : Fin N → Bool) :
    (C.mapWires e).eval (ket x) = ket (glue e (f (x ∘ e)) x) := by
  simpa using eval_mapWires_ket e C (φ := fun _ ↦ 1) (fun z ↦ by simpa using hC z) x

theorem eval_mapWires_phase_ket {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    {φ : (Fin m → Bool) → ℂ} {P : (Fin m → Bool) → Prop}
    (hC : ∀ z, P z → C.eval (ket z) = φ z • ket z) {x : Fin N → Bool} (hx : P (x ∘ e)) :
    (C.mapWires e).eval (ket x) = φ (x ∘ e) • ket x := by
  ext y
  rw [eval, toCircuit_mapWires, Circuit.eval_ket_apply, Circuit.matrix_mapWires,
    PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hcol : (Circuit.matrix C.toCircuit : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) =
      φ (x ∘ e) * if y ∘ e = x ∘ e then 1 else 0 := by
    have h := congr_arg (fun ψ : Qubits m ↦ ψ.ofLp (y ∘ e)) (hC (x ∘ e) hx)
    simpa [eval, Circuit.eval_ket_apply, ket_apply] using h
  by_cases ha : AgreeOff e y x
  · simp only [ha, ↓reduceIte, hcol]
    have hiff : y ∘ e = x ∘ e ↔ y = x := by
      constructor
      · intro h
        rw [← glue_comp_of_agreeOff ha, h, glue_comp_of_agreeOff (AgreeOff.refl e x)]
      · intro h; rw [h]
    simp [hiff]
  · simp only [ha, ↓reduceIte]
    have hne : y ≠ x := fun h ↦ ha (h ▸ AgreeOff.refl e x)
    simp [hne]

theorem wires_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).wires = C.wires.map e := by
  ext j
  simp only [mem_wires_iff, mapWires, List.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, hj⟩
    rw [GateLayer.wires_mapWires, Finset.mem_map] at hj
    rcases hj with ⟨i, hi, rfl⟩
    exact ⟨i, ⟨L, hL, hi⟩, rfl⟩
  · rintro ⟨i, ⟨L, hL, hi⟩, rfl⟩
    exact ⟨L.mapWires e, ⟨L, hL, rfl⟩, by
      rw [GateLayer.wires_mapWires]
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩

theorem isCnotOnly_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : LayeredCircuit m}
    (h : C.IsCnotOnly) : (C.mapWires e).IsCnotOnly := by
  intro L hL
  simp only [mapWires, List.mem_map] at hL
  rcases hL with ⟨L₀, hL₀, rfl⟩
  intro g hg
  simp only [GateLayer.mapWires, List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩
  rw [PaperGate.isCnot_mapWires]
  exact h L₀ hL₀ g₀ hg₀

theorem isCnotCcz_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) {C : LayeredCircuit m}
    (h : C.IsCnotCcz) : (C.mapWires e).IsCnotCcz := by
  intro L hL
  simp only [mapWires, List.mem_map] at hL
  rcases hL with ⟨L₀, hL₀, rfl⟩
  intro g hg
  simp only [GateLayer.mapWires, List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩
  rw [PaperGate.isCnot_mapWires, PaperGate.isCcz_mapWires]
  exact h L₀ hL₀ g₀ hg₀

/-- Reverse a layered circuit: executes every layer in reverse order (exact inverse unitary). -/
def reverse {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C.layers.reverse⟩

@[simp]
theorem depth_reverse {n : ℕ} (C : LayeredCircuit n) : C.reverse.depth = C.depth :=
  List.length_reverse

@[simp]
theorem cczCount_reverse {n : ℕ} (C : LayeredCircuit n) : C.reverse.cczCount = C.cczCount := by
  simp [cczCount, reverse, List.map_reverse, List.sum_reverse]

@[simp]
theorem toffoliCount_reverse {n : ℕ} (C : LayeredCircuit n) :
    C.reverse.toffoliCount = C.toffoliCount := by
  simp [toffoliCount, reverse, List.map_reverse, List.sum_reverse]

theorem eval_reverse_eval {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.reverse.eval (C.eval ψ) = ψ := by
  rcases C with ⟨Ls⟩
  induction Ls generalizing ψ with
  | nil => simp [reverse]
  | cons L Ls ih =>
    have hrev : (⟨L :: Ls⟩ : LayeredCircuit n).reverse =
        (⟨Ls⟩ : LayeredCircuit n).reverse.append (ofLayer L) := by
      simp [reverse, append, ofLayer]
    rw [hrev, eval_cons, eval_append, ih, eval_ofLayer, GateLayer.eval_eval]

theorem eval_eval_reverse {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval (C.reverse.eval ψ) = ψ := by
  have h := eval_reverse_eval C.reverse ψ
  simpa [reverse] using h

theorem isCnotOnly_reverse {n : ℕ} {C : LayeredCircuit n} (h : C.IsCnotOnly) :
    C.reverse.IsCnotOnly := by
  intro L hL
  exact h L (List.mem_reverse.mp hL)

theorem wires_reverse {n : ℕ} (C : LayeredCircuit n) : C.reverse.wires = C.wires := by
  ext j
  simp [mem_wires_iff, reverse]

theorem isCnotCcz_reverse {n : ℕ} {C : LayeredCircuit n} (h : C.IsCnotCcz) :
    C.reverse.IsCnotCcz := by
  intro L hL
  exact h L (List.mem_reverse.mp hL)

/-- Zip two lists of wire-disjoint layers into a single layered circuit of depth
`max L₁.length L₂.length`. -/
private def zipLayers {n : ℕ} :
    (Ls₁ Ls₂ : List (GateLayer n)) →
    (∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, Disjoint L₁.wires L₂.wires) → List (GateLayer n)
  | [], Ls₂, _ => Ls₂
  | Ls₁, [], _ => Ls₁
  | L₁ :: Ls₁, L₂ :: Ls₂, h =>
      L₁.merge L₂ (h L₁ List.mem_cons_self L₂ List.mem_cons_self) ::
        zipLayers Ls₁ Ls₂ (fun a ha b hb ↦
          h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

private theorem zipLayers_length {n : ℕ} (Ls₁ Ls₂ : List (GateLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, Disjoint L₁.wires L₂.wires) :
    (zipLayers Ls₁ Ls₂ h).length = max Ls₁.length Ls₂.length := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.length_cons, ih]
      omega

private theorem zipLayers_cczCount {n : ℕ} (Ls₁ Ls₂ : List (GateLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, Disjoint L₁.wires L₂.wires) :
    ((zipLayers Ls₁ Ls₂ h).map GateLayer.cczCount).sum =
      (Ls₁.map GateLayer.cczCount).sum + (Ls₂.map GateLayer.cczCount).sum := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.map_cons, List.sum_cons, GateLayer.cczCount_merge, ih]
      ring

private theorem zipLayers_eval {n : ℕ} (Ls₁ Ls₂ : List (GateLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, Disjoint L₁.wires L₂.wires) (ψ : Qubits n) :
    (⟨zipLayers Ls₁ Ls₂ h⟩ : LayeredCircuit n).eval ψ =
      (⟨Ls₂⟩ : LayeredCircuit n).eval ((⟨Ls₁⟩ : LayeredCircuit n).eval ψ) := by
  have hcomm_layer_list : ∀ (L : GateLayer n) (Ms : List (GateLayer n)),
      (∀ M ∈ Ms, Disjoint L.wires M.wires) →
      ∀ φ, L.eval ((⟨Ms⟩ : LayeredCircuit n).eval φ) =
        (⟨Ms⟩ : LayeredCircuit n).eval (L.eval φ) := by
    intro L Ms hM
    induction Ms with
    | nil => intro φ; simp
    | cons M Ms ih =>
      intro φ
      rw [eval_cons, eval_cons, ih (fun x hx ↦ hM x (List.mem_cons_of_mem _ hx))]
      congr 1
      have hm := GateLayer.matrix_comm_of_disjoint (hM M List.mem_cons_self)
      simp only [GateLayer.eval, Circuit.eval]
      rw [← unitaryEquiv_mul, hm, unitaryEquiv_mul]
  induction Ls₁ generalizing Ls₂ ψ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers]
      rw [eval_cons, eval_cons, eval_cons, ih]
      have hmerge : (L₁.merge L₂ (h L₁ List.mem_cons_self L₂ List.mem_cons_self)).eval ψ =
          L₂.eval (L₁.eval ψ) := by
        simp [GateLayer.eval, GateLayer.toCircuit_merge, Circuit.eval_append]
      rw [hmerge]
      congr 1
      exact (hcomm_layer_list L₂ Ls₁
        (fun a ha ↦ (h a (List.mem_cons_of_mem _ ha) L₂ List.mem_cons_self).symm)
        (L₁.eval ψ)).symm

private theorem zipLayers_wires {n : ℕ} (Ls₁ Ls₂ : List (GateLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, Disjoint L₁.wires L₂.wires) :
    (⟨zipLayers Ls₁ Ls₂ h⟩ : LayeredCircuit n).wires =
      (⟨Ls₁⟩ : LayeredCircuit n).wires ∪ (⟨Ls₂⟩ : LayeredCircuit n).wires := by
  induction Ls₁ generalizing Ls₂ with
  | nil =>
    ext j; simp [zipLayers, mem_wires_iff]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil =>
      ext j; simp [zipLayers, mem_wires_iff]
    | cons L₂ Ls₂ =>
      ext j
      have htail := Finset.ext_iff.mp
        (ih Ls₂ (fun a ha b hb ↦ h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))) j
      simp only [zipLayers, mem_wires_iff, List.mem_cons, Finset.mem_union] at htail ⊢
      constructor
      · rintro ⟨L, rfl | hL, hj⟩
        · rw [GateLayer.mem_wires_iff] at hj
          rcases hj with ⟨g, hg, hgj⟩
          simp only [GateLayer.merge, List.mem_append] at hg
          rcases hg with hg | hg
          · exact Or.inl ⟨L₁, Or.inl rfl, (L₁.mem_wires_iff j).mpr ⟨g, hg, hgj⟩⟩
          · exact Or.inr ⟨L₂, Or.inl rfl, (L₂.mem_wires_iff j).mpr ⟨g, hg, hgj⟩⟩
        · rcases htail.mp ⟨L, hL, hj⟩ with ⟨L', hL', hj'⟩ | ⟨L', hL', hj'⟩
          · exact Or.inl ⟨L', Or.inr hL', hj'⟩
          · exact Or.inr ⟨L', Or.inr hL', hj'⟩
      · rintro (⟨L, hL | hL, hj⟩ | ⟨L, hL | hL, hj⟩)
        · rw [hL, GateLayer.mem_wires_iff] at hj
          rcases hj with ⟨g, hg, hgj⟩
          refine ⟨L₁.merge L₂ _, Or.inl rfl, ?_⟩
          rw [GateLayer.mem_wires_iff]
          exact ⟨g, List.mem_append_left _ hg, hgj⟩
        · rcases htail.mpr (Or.inl ⟨L, hL, hj⟩) with ⟨L', hL', hj'⟩
          exact ⟨L', Or.inr hL', hj'⟩
        · rw [hL, GateLayer.mem_wires_iff] at hj
          rcases hj with ⟨g, hg, hgj⟩
          refine ⟨L₁.merge L₂ _, Or.inl rfl, ?_⟩
          rw [GateLayer.mem_wires_iff]
          exact ⟨g, List.mem_append_right _ hg, hgj⟩
        · rcases htail.mpr (Or.inr ⟨L, hL, hj⟩) with ⟨L', hL', hj'⟩
          exact ⟨L', Or.inr hL', hj'⟩

/-- Parallel composition of two wire-disjoint layered circuits on `n` qubits. -/
def parallel {n : ℕ} (C₁ C₂ : LayeredCircuit n) (hdisj : Disjoint C₁.wires C₂.wires) :
    LayeredCircuit n :=
  ⟨zipLayers C₁.layers C₂.layers (fun L₁ hL₁ L₂ hL₂ ↦
    Finset.disjoint_of_subset_left (fun j hj ↦ (C₁.mem_wires_iff j).mpr ⟨L₁, hL₁, hj⟩)
      (Finset.disjoint_of_subset_right (fun j hj ↦ (C₂.mem_wires_iff j).mpr ⟨L₂, hL₂, hj⟩)
        hdisj))⟩

@[simp]
theorem depth_parallel {n : ℕ} (C₁ C₂ : LayeredCircuit n) (h : Disjoint C₁.wires C₂.wires) :
    (C₁.parallel C₂ h).depth = max C₁.depth C₂.depth :=
  zipLayers_length _ _ _

@[simp]
theorem cczCount_parallel {n : ℕ} (C₁ C₂ : LayeredCircuit n) (h : Disjoint C₁.wires C₂.wires) :
    (C₁.parallel C₂ h).cczCount = C₁.cczCount + C₂.cczCount :=
  zipLayers_cczCount _ _ _

theorem eval_parallel {n : ℕ} (C₁ C₂ : LayeredCircuit n) (h : Disjoint C₁.wires C₂.wires)
    (ψ : Qubits n) :
    (C₁.parallel C₂ h).eval ψ = C₂.eval (C₁.eval ψ) :=
  zipLayers_eval _ _ _ ψ

theorem wires_parallel {n : ℕ} (C₁ C₂ : LayeredCircuit n) (h : Disjoint C₁.wires C₂.wires) :
    (C₁.parallel C₂ h).wires = C₁.wires ∪ C₂.wires :=
  zipLayers_wires _ _ _

private theorem zipLayers_forall {n : ℕ} (P : GateLayer n → Prop)
    (hmerge : ∀ L₁ L₂ h, P L₁ → P L₂ → P (L₁.merge L₂ h))
    (Ls₁ Ls₂ : List (GateLayer n))
    (hd : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, Disjoint L₁.wires L₂.wires)
    (h1 : ∀ L ∈ Ls₁, P L) (h2 : ∀ L ∈ Ls₂, P L) :
    ∀ L ∈ zipLayers Ls₁ Ls₂ hd, P L := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simpa [zipLayers] using h2
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simpa [zipLayers] using h1
    | cons L₂ Ls₂ =>
      intro L hL
      simp only [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | hL
      · exact hmerge L₁ L₂ _ (h1 L₁ List.mem_cons_self) (h2 L₂ List.mem_cons_self)
      · exact ih Ls₂ _ (fun a ha ↦ h1 a (List.mem_cons_of_mem _ ha))
          (fun b hb ↦ h2 b (List.mem_cons_of_mem _ hb)) L hL

theorem isCnotOnly_parallel {n : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h : Disjoint C₁.wires C₂.wires) (h₁ : C₁.IsCnotOnly) (h₂ : C₂.IsCnotOnly) :
    (C₁.parallel C₂ h).IsCnotOnly :=
  zipLayers_forall GateLayer.IsCnotOnly (fun _ _ _ ↦ GateLayer.isCnotOnly_merge _)
    C₁.layers C₂.layers _ h₁ h₂

theorem isCnotCcz_parallel {n : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h : Disjoint C₁.wires C₂.wires) (h₁ : C₁.IsCnotCcz) (h₂ : C₂.IsCnotCcz) :
    (C₁.parallel C₂ h).IsCnotCcz :=
  zipLayers_forall GateLayer.IsCnotCcz
    (fun _ _ _ hL₁ hL₂ g hg ↦ by
      simp only [GateLayer.merge, List.mem_append] at hg
      exact hg.elim (hL₁ g) (hL₂ g))
    C₁.layers C₂.layers _ h₁ h₂

/-- Parallel composition of a list of pairwise wire-disjoint layered circuits, returning both the
composite circuit and its wire-set identity. -/
private def parallelListAux {n : ℕ} :
    (Cs : List (LayeredCircuit n)) →
    Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires) →
    { R : LayeredCircuit n // R.wires = Cs.foldr (fun D acc ↦ D.wires ∪ acc) ∅ }
  | [], _ => ⟨empty n, rfl⟩
  | C :: Cs, hpw =>
      let rest := parallelListAux Cs (List.pairwise_cons.mp hpw).2
      have hdisj : Disjoint C.wires rest.1.wires := by
        rw [rest.2]
        have hhead := (List.pairwise_cons.mp hpw).1
        clear rest hpw
        induction Cs with
        | nil => simp
        | cons D Ds ih =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hhead D List.mem_cons_self, ih (fun x hx ↦ hhead x (List.mem_cons_of_mem _ hx))⟩
      ⟨C.parallel rest.1 hdisj, by rw [wires_parallel, rest.2]; rfl⟩

/-- Parallel composition of a list of pairwise wire-disjoint layered circuits. -/
def parallelList {n : ℕ} (Cs : List (LayeredCircuit n))
    (hpw : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires)) : LayeredCircuit n :=
  (parallelListAux Cs hpw).1

theorem depth_parallelList_le {n : ℕ} (Cs : List (LayeredCircuit n))
    (hpw : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires)) {d : ℕ}
    (hd : ∀ C ∈ Cs, C.depth ≤ d) :
    (parallelList Cs hpw).depth ≤ d := by
  induction Cs with
  | nil => simp [parallelList, parallelListAux]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, depth_parallel]
    exact max_le (hd C List.mem_cons_self)
      (ih (List.pairwise_cons.mp hpw).2 (fun D hD ↦ hd D (List.mem_cons_of_mem _ hD)))

theorem eval_parallelList {n : ℕ} (Cs : List (LayeredCircuit n))
    (hpw : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires)) (ψ : Qubits n) :
    (parallelList Cs hpw).eval ψ = Cs.foldl (fun acc C ↦ C.eval acc) ψ := by
  induction Cs generalizing ψ with
  | nil => simp [parallelList, parallelListAux]
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux, eval_parallel, List.foldl_cons]
    exact ih (List.pairwise_cons.mp hpw).2 (C.eval ψ)

theorem isCnotOnly_parallelList {n : ℕ} (Cs : List (LayeredCircuit n))
    (hpw : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires))
    (hc : ∀ C ∈ Cs, C.IsCnotOnly) :
    (parallelList Cs hpw).IsCnotOnly := by
  induction Cs with
  | nil => intro L hL; cases hL
  | cons C Cs ih =>
    simp only [parallelList, parallelListAux]
    exact isCnotOnly_parallel _ (hc C List.mem_cons_self)
      (ih (List.pairwise_cons.mp hpw).2 (fun D hD ↦ hc D (List.mem_cons_of_mem _ hD)))

theorem wires_parallelList {n : ℕ} (Cs : List (LayeredCircuit n))
    (hpw : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires)) :
    (parallelList Cs hpw).wires = Cs.foldr (fun D acc ↦ D.wires ∪ acc) ∅ :=
  (parallelListAux Cs hpw).2

/-! ### Converting CCZ gates to Toffoli gates via Eq. `eq:ccz_toffoli` -/

/-- Translate a `{H, CNOT, CCZ}` layered circuit to a `{H, CNOT, Toffoli}` layered circuit using
Equation `eq:ccz_toffoli`. -/
def cczToToffoli {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n :=
  ⟨(C.layers.map GateLayer.cczToToffoli).flatten⟩

private theorem eval_layer_cczToToffoli {n : ℕ} (L : GateLayer n) (ψ : Qubits n) :
    (⟨L.cczToToffoli⟩ : LayeredCircuit n).eval ψ = L.eval ψ := by
  unfold GateLayer.cczToToffoli
  split_ifs with h0
  · simp [eval_cons]
  · simp only [eval_cons, eval_nil]
    have hmain : ∀ (gs : List (PaperGate n))
        (hpw : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires)
        (hdisjH : (gs.filterMap (fun
          | .ccz _ _ c _ _ _ => some (PaperGate.hadamard c)
          | _ => none)).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires))
        (hdisjM : (gs.map (fun
          | .ccz a b c hab hac hbc => PaperGate.toffoli a b c hab hac hbc
          | g => g)).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires))
        (φ : Qubits n),
        (GateLayer.mk _ hdisjH).eval
          ((GateLayer.mk _ hdisjM).eval ((GateLayer.mk _ hdisjH).eval φ)) =
        (GateLayer.mk gs hpw).eval φ := by
      intro gs hpw
      induction gs with
      | nil =>
        intro _ _ φ
        simp [GateLayer.eval, GateLayer.toCircuit]
      | cons g gs ih =>
        intro hdisjH hdisjM φ
        have hpw' := List.pairwise_cons.mp hpw
        have hdisjH' : (gs.filterMap (fun
            | .ccz _ _ c _ _ _ => some (PaperGate.hadamard c)
            | _ => none)).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) := by
          cases g with
          | ccz _ _ _ _ _ _ => exact (List.pairwise_cons.mp hdisjH).2
          | hadamard _ => exact hdisjH
          | cnot _ _ _ => exact hdisjH
          | toffoli _ _ _ _ _ _ => exact hdisjH
        have hdisjM' : (gs.map (fun
            | .ccz a b c hab hac hbc => PaperGate.toffoli a b c hab hac hbc
            | g => g)).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires) :=
          (List.pairwise_cons.mp hdisjM).2
        have hcomm_list : ∀ (g0 : PaperGate n) (ks : List (PaperGate n)),
            (∀ k ∈ ks, Disjoint g0.wires k.wires) →
            ∀ v, g0.toPlacedGate.eval (Circuit.eval (ks.map PaperGate.toPlacedGate) v) =
              Circuit.eval (ks.map PaperGate.toPlacedGate) (g0.toPlacedGate.eval v) := by
          intro g0 ks hks v
          induction ks generalizing v with
          | nil => simp
          | cons k ks ihk =>
            simp only [List.map_cons, Circuit.eval_cons]
            have h1 : g0.toPlacedGate.eval (k.toPlacedGate.eval v) =
                k.toPlacedGate.eval (g0.toPlacedGate.eval v) := by
              simp only [PlacedGate.eval]
              rw [← unitaryEquiv_mul,
                PaperGate.matrix_comm_of_disjoint (hks k List.mem_cons_self), unitaryEquiv_mul]
            rw [ihk (fun x hx ↦ hks x (List.mem_cons_of_mem _ hx)), h1]
        have hcomm_tail : ∀ (g0 : PaperGate n),
            (∀ x ∈ gs, Disjoint g0.wires x.wires) →
            (∀ v, g0.toPlacedGate.eval ((GateLayer.mk _ hdisjH').eval v) =
              (GateLayer.mk _ hdisjH').eval (g0.toPlacedGate.eval v)) ∧
            (∀ v, g0.toPlacedGate.eval ((GateLayer.mk _ hdisjM').eval v) =
              (GateLayer.mk _ hdisjM').eval (g0.toPlacedGate.eval v)) := by
          intro g0 hg0
          constructor
          · intro v
            apply hcomm_list
            intro k hk
            rw [List.mem_filterMap] at hk
            rcases hk with ⟨x, hx, hkx⟩
            cases x with
            | ccz a2 b2 c2 _ _ _ =>
              simp only [Option.some.injEq] at hkx
              subst hkx
              exact Finset.disjoint_of_subset_right (by simp) (hg0 _ hx)
            | hadamard _ => cases hkx
            | cnot _ _ _ => cases hkx
            | toffoli _ _ _ _ _ _ => cases hkx
          · intro v
            apply hcomm_list
            intro k hk
            rw [List.mem_map] at hk
            rcases hk with ⟨x, hx, rfl⟩
            cases x <;> simpa using hg0 _ hx
        cases g with
        | ccz a b c hab hac hbc =>
          have hsub : ∀ x ∈ gs, Disjoint (PaperGate.hadamard c).wires x.wires := fun x hx ↦
            Finset.disjoint_of_subset_left (by simp) (hpw'.1 x hx)
          have hsubT : ∀ x ∈ gs, Disjoint (PaperGate.toffoli a b c hab hac hbc).wires x.wires :=
            fun x hx ↦ by simpa using hpw'.1 x hx
          have hcH := (hcomm_tail (.hadamard c) hsub).1
          have hcM := (hcomm_tail (.hadamard c) hsub).2
          have hcT := (hcomm_tail (.toffoli a b c hab hac hbc) hsubT).1
          simp only [GateLayer.eval, GateLayer.toCircuit, List.filterMap_cons, List.map_cons,
            Circuit.eval_cons] at hcH hcM hcT ih ⊢
          have hstep : (PaperGate.hadamard c).toPlacedGate.eval
              ((PaperGate.toffoli a b c hab hac hbc).toPlacedGate.eval
                ((PaperGate.hadamard c).toPlacedGate.eval φ)) =
              (PaperGate.ccz a b c hab hac hbc).toPlacedGate.eval φ := by
            simpa [Circuit.eval_cons, Circuit.eval_nil] using
              hadamard_toffoli_hadamard_eq_ccz a b c hab hac hbc φ
          rw [hcM, hcT, hcH, hstep]
          exact ih hpw'.2 hdisjH' hdisjM' _
        | hadamard t | cnot t _ _ | toffoli t _ _ _ _ _ =>
          have hc := (hcomm_tail _ hpw'.1).1
          simp only [GateLayer.eval, GateLayer.toCircuit, List.filterMap_cons, List.map_cons,
            Circuit.eval_cons] at hc ih ⊢
          rw [hc]
          exact ih hpw'.2 hdisjH' hdisjM' _
    exact hmain L.gates L.disjoint _ _ ψ

theorem eval_cczToToffoli {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.cczToToffoli.eval ψ = C.eval ψ := by
  rcases C with ⟨Ls⟩
  induction Ls generalizing ψ with
  | nil => simp [cczToToffoli]
  | cons L Ls ih =>
    have hsplit : (⟨L :: Ls⟩ : LayeredCircuit n).cczToToffoli =
        (⟨L.cczToToffoli⟩ : LayeredCircuit n).append (⟨Ls⟩ : LayeredCircuit n).cczToToffoli := by
      simp [cczToToffoli, append]
    rw [hsplit, eval_append, eval_layer_cczToToffoli, eval_cons, ih]

theorem depth_cczToToffoli_le {n : ℕ} (C : LayeredCircuit n) :
    C.cczToToffoli.depth ≤ 3 * C.depth := by
  rcases C with ⟨Ls⟩
  induction Ls with
  | nil => simp [cczToToffoli, depth]
  | cons L Ls ih =>
    simp only [cczToToffoli, depth, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons] at ih ⊢
    have hL : L.cczToToffoli.length ≤ 3 := by
      unfold GateLayer.cczToToffoli
      split_ifs <;> simp
    omega

theorem toffoliCount_cczToToffoli {n : ℕ} (C : LayeredCircuit n) (h0 : C.toffoliCount = 0) :
    C.cczToToffoli.toffoliCount = C.cczCount := by
  rcases C with ⟨Ls⟩
  induction Ls with
  | nil => simp [cczToToffoli, toffoliCount, cczCount]
  | cons L Ls ih =>
    simp only [toffoliCount, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h0
    have hL : (L.cczToToffoli.map GateLayer.toffoliCount).sum = L.cczCount := by
      unfold GateLayer.cczToToffoli
      split_ifs with hc
      · simp [h0.1, hc]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hH0 : ∀ gs : List (PaperGate n),
            ((gs.filterMap fun
              | .ccz _ _ c _ _ _ => some (PaperGate.hadamard c)
              | _ => none).filter PaperGate.isToffoli).length = 0 := by
          intro gs
          induction gs with
          | nil => rfl
          | cons g gs ihg => cases g <;> simpa using ihg
        have hM : ∀ gs : List (PaperGate n),
            (∀ g ∈ gs, g.isToffoli = false) →
            ((gs.map fun
              | .ccz a b c hab hac hbc => .toffoli a b c hab hac hbc
              | g => g).filter PaperGate.isToffoli).length =
              (gs.filter PaperGate.isCcz).length := by
          intro gs hgt
          induction gs with
          | nil => rfl
          | cons g gs ihg =>
            have htail : ∀ x ∈ gs, x.isToffoli = false :=
              fun x hx ↦ hgt x (List.mem_cons_of_mem _ hx)
            cases g with
            | hadamard _ => simp [ihg htail]
            | cnot _ _ _ => simp [ihg htail]
            | ccz _ _ _ _ _ _ => simp [ihg htail]
            | toffoli _ _ _ _ _ _ =>
              have h0 := hgt _ List.mem_cons_self
              simp at h0
        simp only [GateLayer.toffoliCount, GateLayer.cczCount, hH0]
        rw [zero_add, add_zero]
        apply hM L.gates
        intro g hg
        have hnil : L.gates.filter PaperGate.isToffoli = [] :=
          List.length_eq_zero_iff.mp h0.1
        exact Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp hnil g hg)
    simp only [cczToToffoli, toffoliCount, cczCount, List.map_cons, List.flatten_cons,
      List.map_append, List.sum_append, List.sum_cons] at ih ⊢
    rw [hL, ih h0.2]

theorem isHadamardCnotToffoli_cczToToffoli {n : ℕ} (C : LayeredCircuit n) :
    C.cczToToffoli.IsHadamardCnotToffoli := by
  intro L hL
  simp only [cczToToffoli, List.mem_flatten, List.mem_map] at hL
  rcases hL with ⟨_, ⟨L₀, _, rfl⟩, hL⟩
  unfold GateLayer.cczToToffoli at hL
  split_ifs at hL with hc
  · simp only [List.mem_singleton] at hL
    subst hL
    intro g hg
    cases g with
    | hadamard _ => exact Or.inl (by simp)
    | cnot _ _ _ => exact Or.inr (Or.inl (by simp))
    | toffoli _ _ _ _ _ _ => exact Or.inr (Or.inr (by simp))
    | ccz _ _ _ _ _ _ =>
      exfalso
      have hpos : 0 < L.cczCount := by
        unfold GateLayer.cczCount
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, by simp⟩)
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · intro g hg
      rw [List.mem_filterMap] at hg
      rcases hg with ⟨x, _, hx⟩
      cases x with
      | ccz _ _ c _ _ _ =>
        simp only [Option.some.injEq] at hx
        subst hx
        exact Or.inl (by simp)
      | hadamard _ => cases hx
      | cnot _ _ _ => cases hx
      | toffoli _ _ _ _ _ _ => cases hx
    · intro g hg
      rw [List.mem_map] at hg
      rcases hg with ⟨x, _, rfl⟩
      cases x with
      | hadamard _ => exact Or.inl (by simp)
      | cnot _ _ _ => exact Or.inr (Or.inl (by simp))
      | ccz _ _ _ _ _ _ => exact Or.inr (Or.inr (by simp))
      | toffoli _ _ _ _ _ _ => exact Or.inr (Or.inr (by simp))
    · intro g hg
      rw [List.mem_filterMap] at hg
      rcases hg with ⟨x, _, hx⟩
      cases x with
      | ccz _ _ c _ _ _ =>
        simp only [Option.some.injEq] at hx
        subst hx
        exact Or.inl (by simp)
      | hadamard _ => cases hx
      | cnot _ _ _ => cases hx
      | toffoli _ _ _ _ _ _ => cases hx

/-! ### Parallel Hadamard layer and Hadamard conjugation of phase polynomials -/

/-- A single parallel layer applying Hadamard to every wire in the image of `e : Fin m ↪ Fin N`. -/
def hadamardLayer {m N : ℕ} (e : Fin m ↪ Fin N) : GateLayer N :=
  ⟨(List.finRange m).map (fun i ↦ PaperGate.hadamard (e i)), by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun h ↦ by
      simp [e.injective.ne h]⟩

theorem hadamardLayer_isHadamard {m N : ℕ} (e : Fin m ↪ Fin N) :
    (hadamardLayer e).IsHadamardCnotCcz := by
  intro g hg
  simp only [hadamardLayer, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl⟩
  exact Or.inl (by simp)

@[simp]
theorem hadamardLayer_cczCount {m N : ℕ} (e : Fin m ↪ Fin N) :
    (hadamardLayer e).cczCount = 0 := by
  simp only [GateLayer.cczCount, hadamardLayer, List.filter_map]
  have h : List.filter (PaperGate.isCcz ∘ fun i : Fin m ↦ PaperGate.hadamard (e i))
      (List.finRange m) = [] := by
    rw [List.filter_eq_nil_iff]
    intro _ _
    simp
  simp [h]

@[simp]
theorem hadamardLayer_toffoliCount {m N : ℕ} (e : Fin m ↪ Fin N) :
    (hadamardLayer e).toffoliCount = 0 := by
  simp only [GateLayer.toffoliCount, hadamardLayer, List.filter_map]
  have h : List.filter (PaperGate.isToffoli ∘ fun i : Fin m ↦ PaperGate.hadamard (e i))
      (List.finRange m) = [] := by
    rw [List.filter_eq_nil_iff]
    intro _ _
    simp
  simp [h]

/-- Exact action of `hadamardLayer e` on a computational basis state `|x⟩`: uniform superposition
over all assignments `z : Fin m → Bool` on wires `e` with phase `(-1)^(z · (x ∘ e))`. -/
theorem eval_hadamardLayer_ket {m N : ℕ} (e : Fin m ↪ Fin N) (x : Fin N → Bool) :
    (hadamardLayer e).eval (ket x) =
      ∑ z : Fin m → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
          zmod2Phase (∑ i : Fin m, bitEquiv.symm (z i) * bitEquiv.symm (x (e i)))) •
        ket (glue e z x) := by
  induction m generalizing x with
  | zero =>
    have hcirc : (hadamardLayer e).toCircuit = [] := rfl
    rw [GateLayer.eval, hcirc, Circuit.eval_nil]
    have huniq : ∀ z : Fin 0 → Bool, glue e z x = x := by
      intro z
      funext j
      exact glue_of_not e z x (fun i ↦ Fin.elim0 i)
    simp [huniq]
  | succ m ih =>
    let e' : Fin m ↪ Fin N := Fin.succEmb m |>.trans e
    have hcirc : (hadamardLayer e).toCircuit =
        (PaperGate.hadamard (e 0)).toPlacedGate :: (hadamardLayer e').toCircuit := by
      simp [hadamardLayer, GateLayer.toCircuit, List.finRange_succ, List.map_map, e',
        Function.comp_def]
    rw [GateLayer.eval, hcirc, Circuit.eval_cons, PaperGate.eval_hadamard_ket, map_sum]
    have hstep : ∀ u : Bool,
        Circuit.eval (hadamardLayer e').toCircuit
          (((if u && x (e 0) then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update x (e 0) u)) =
        ∑ z : Fin m → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) *
            zmod2Phase (bitEquiv.symm u * bitEquiv.symm (x (e 0)) +
              ∑ i : Fin m, bitEquiv.symm (z i) * bitEquiv.symm (x (e i.succ)))) •
          ket (glue e (Fin.cons u z) x) := by
      intro u
      rw [map_smul, ← GateLayer.eval, ih e' (Function.update x (e 0) u), Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [smul_smul]
      have hphase : (if u && x (e 0) then (-1 : ℂ) else 1) =
          zmod2Phase (bitEquiv.symm u * bitEquiv.symm (x (e 0))) := by
        cases u <;> cases x (e 0) <;>
          simp [bitEquiv_symm_false, bitEquiv_symm_true]
      have hxs : ∀ i : Fin m, Function.update x (e 0) u (e' i) = x (e i.succ) := by
        intro i
        have hne : e' i ≠ e 0 := e.injective.ne (Fin.succ_ne_zero i)
        exact Function.update_of_ne hne u x
      have hglue : glue e' z (Function.update x (e 0) u) = glue e (Fin.cons u z) x := by
        funext j
        by_cases hj0 : j = e 0
        · subst hj0
          have hnot : ∀ i : Fin m, e' i ≠ e 0 := fun i ↦ e.injective.ne (Fin.succ_ne_zero i)
          rw [glue_of_not e' z _ hnot, Function.update_self, glue_apply_emb, Fin.cons_zero]
        · by_cases hje : ∃ i : Fin m, e' i = j
          · rcases hje with ⟨i, rfl⟩
            rw [glue_apply_emb]
            change z i = glue e (Fin.cons u z) x (e i.succ)
            rw [glue_apply_emb, Fin.cons_succ]
          · have hnot' : ∀ i : Fin m, e' i ≠ j := fun i hi ↦ hje ⟨i, hi⟩
            have hnot : ∀ i : Fin (m + 1), e i ≠ j := by
              intro i
              refine Fin.cases ?_ ?_ i
              · exact Ne.symm hj0
              · intro k; exact hnot' k
            rw [glue_of_not e' z _ hnot', Function.update_of_ne hj0, glue_of_not e _ x hnot]
      simp_rw [hxs]
      rw [hglue]
      congr 1
      rw [hphase, zmod2Phase_add, pow_succ]
      ring
    simp_rw [hstep]
    rw [← Fintype.sum_prod_type']
    let eqv : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨u, z⟩ ↦ by
          ext
          · simp
          · simp
        right_inv := fun f ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    refine Fintype.sum_equiv eqv _ _ fun ⟨u, z⟩ ↦ ?_
    simp only [eqv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Hadamard conjugation theorem (Section 3.1, `main.tex:365-376`): if a circuit `C` acts
diagonally on states `glue e z x` with phase `(-1)^(∑ i, z i * v i)`, then conjugating `C` on
register `e` by `hadamardLayer e` transforms `|x⟩` into `|glue e (fun i ↦ x (e i) ⊕ v i) x⟩`. -/
theorem eval_hadamardConj_phase {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit N)
    (x : Fin N → Bool) (v : Fin m → ZMod 2)
    (hC : ∀ z : Fin m → Bool,
      C.eval (ket (glue e z x)) =
        zmod2Phase (∑ i : Fin m, bitEquiv.symm (z i) * v i) • ket (glue e z x)) :
    ((ofLayer (hadamardLayer e)).append (C.append (ofLayer (hadamardLayer e)))).eval (ket x) =
      ket (glue e (fun i ↦ x (e i) ^^ bitEquiv (v i)) x) := by
  simp only [eval_append, eval_ofLayer]
  rw [eval_hadamardLayer_ket, map_sum]
  have hmid : ∑ z : Fin m → Bool,
      C.eval (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        zmod2Phase (∑ i : Fin m, bitEquiv.symm (z i) * bitEquiv.symm (x (e i)))) •
        ket (glue e z x)) =
      (hadamardLayer e).eval (ket (glue e (fun i ↦ x (e i) ^^ bitEquiv (v i)) x)) := by
    rw [eval_hadamardLayer_ket]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, hC z, smul_smul]
    have hglue : glue e z (glue e (fun i ↦ x (e i) ^^ bitEquiv (v i)) x) = glue e z x := by
      funext j
      by_cases hj : ∃ i, e i = j
      · rcases hj with ⟨i, rfl⟩
        simp [glue_apply_emb]
      · have hnot : ∀ i, e i ≠ j := fun i hi ↦ hj ⟨i, hi⟩
        simp [glue_of_not e _ _ hnot]
    rw [hglue]
    congr 1
    rw [mul_assoc, ← zmod2Phase_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [glue_apply_emb]
    have hxor : ∀ (b : Bool) (w : ZMod 2),
        bitEquiv.symm (b ^^ bitEquiv w) = bitEquiv.symm b + w := by
      intro b w
      have h0 : bitEquiv (0 : ZMod 2) = false := by
        rw [← bitEquiv_symm_false]; exact bitEquiv.apply_symm_apply false
      have h1 : bitEquiv (1 : ZMod 2) = true := by
        rw [← bitEquiv_symm_true]; exact bitEquiv.apply_symm_apply true
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← bitEquiv.symm_apply_apply w]
      generalize bitEquiv w = u
      cases b <;> cases u <;>
        simp [bitEquiv_symm_false, bitEquiv_symm_true, h0, h1, h11]
    rw [hxor, mul_add]
  rw [hmid, GateLayer.eval_eval]

end LayeredCircuit

end Papers.arxiv_2501_16136
