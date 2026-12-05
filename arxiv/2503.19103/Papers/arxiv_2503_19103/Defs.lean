module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Gregory Emdin, Viktoriia
   Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin,
   "Simplifier: A New Tool for Boolean Circuit Simplification", arXiv:2503.19103,
   https://arxiv.org/abs/2503.19103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Pebbling
public import CslibFrontier.Computability.Circuit.Program
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions for Boolean Circuit Simplification (`arXiv:2503.19103`)

This module defines structural notions on straight-line circuit programs (`Cslib.Circuits.Program`)
and their computation DAGs (`Cslib.Circuits.Program.dag`) used in Sections 3.2 and 3.3 of
Averkov, Emdin, Krivogornitsyna, Kulikov, Kurmazov, Smal, and Vaskin,
*Simplifier: A New Tool for Boolean Circuit Simplification* (`arXiv:2503.19103`,
`main.tex`).

## Main definitions

* `HasPositiveArity`: every internal gate of a program has at least one input wire (satisfied by
  both AIG and BENCH circuits).
* `AscendingPath`: an upward directed path in `p.dag` from a gate toward its ancestors/inputs.
* `generatedSet` (`g(X)`): the set of wires structurally determined by a subset `X` of wires
  (`main.tex:620-624`).
* `frontier`: the boundary of a `generatedSet`-closed subset of wires.
* `IsMinimalGeneratorFor`, `IsProperSubcircuitGenerator`, `generatorsOfSize` (`S_k(v)`), and
  `generatorsOfSizeLe` (`S_{\le k}(v)`) (`main.tex:626-631`).
* `depDegree` (`dd(v, X)`): the dependency degree of a wire `v` on a wire set `X` (`main.tex:708`).
* `InducesSubcircuit`, `subcircuitInputs`, `subcircuitOutputs`, and `IsKSubcircuit`
  (`main.tex:562-571`).

## Main results

* `mem_generatedSet_input`, `mem_generatedSet_gate`, `mem_generatedSet_gate_of_pos`: structural
  characterizations of `g(X)`.
* `generatedSet_mono`, `subset_generatedSet`, `generatedSet_idem`: closure-operator laws for `g`.
* `exists_ascendingPath_of_mem_generatedSet` and `eqOn_generatedSet_of_gate_eq`: verification that
  `generatedSet p X` satisfies both defining properties in `main.tex:620-624`.
* `frontier_generatedSet_subset`, `generatedSet_frontier`, `frontier_generatedSet_of_minimal`:
  frontier characterization of minimal generators.
-/

public section

namespace Papers.arxiv_2503_19103

open Cslib.Circuits

section ProgramBasics

variable {σ : Signature} {n g : ℕ}

/-- Every internal gate of `p` has positive arity (no `0`-ary constant gates). Both AIG and BENCH
circuits satisfy this property. -/
def HasPositiveArity (p : Program σ n g) : Prop :=
  ∀ j : Fin g, 0 < σ.Arity (p.lines j).op

/-- `HasPositiveArity` is decidable for every finite program. -/
instance instDecidableHasPositiveArity (p : Program σ n g) : Decidable (HasPositiveArity p) :=
  inferInstanceAs (Decidable (∀ j : Fin g, 0 < σ.Arity (p.lines j).op))

/-- Every gate in a positive-arity program has positive arity. -/
theorem HasPositiveArity.arity_pos {p : Program σ n g} (hp : HasPositiveArity p) (j : Fin g) :
    0 < σ.Arity (p.lines j).op :=
  hp j

/-- Every internal gate of a positive-arity program has at least one immediate predecessor. -/
theorem HasPositiveArity.exists_pred {p : Program σ n g} (hp : HasPositiveArity p) (j : Fin g) :
    ∃ u, p.dag.Adj u (.gate j) := by
  refine ⟨(p.lines j).wires ⟨0, hp j⟩, ?_⟩
  exact Program.dag_adj_gate.mpr ⟨⟨0, hp j⟩, rfl⟩

/-- If every operation symbol in `σ` has positive arity, then every program over `σ` satisfies
`HasPositiveArity`. -/
theorem hasPositiveArity_of_forall_pos (h : ∀ op : σ.Op, 0 < σ.Arity op) (p : Program σ n g) :
    HasPositiveArity p :=
  fun j => h (p.lines j).op

/-- Injectivity of `Wire.castSucc`. -/
theorem wire_castSucc_injective :
    Function.Injective (Wire.castSucc (inputCount := n) (gateCount := g)) := by
  intro a b h
  cases a with
  | input i =>
    cases b with
    | input i' =>
      simp only [Wire.castSucc_input, Wire.input.injEq] at h
      exact congrArg Wire.input h
    | gate j' => simp [Wire.castSucc] at h
  | gate j =>
    cases b with
    | input i' => simp [Wire.castSucc] at h
    | gate j' =>
      simp only [Wire.castSucc_gate, Wire.gate.injEq] at h
      exact congrArg Wire.gate (Fin.castSucc_injective g h)

/-- `Wire.gate (Fin.last g)` is not in the range of `Wire.castSucc`. -/
theorem wire_castSucc_ne_last (w : Wire n g) :
    w.castSucc ≠ Wire.gate (Fin.last g) := by
  cases w with
  | input i => simp [Wire.castSucc]
  | gate j =>
    simp only [Wire.castSucc, ne_eq, Wire.gate.injEq]
    exact Fin.castSucc_ne_last j

/-- Decidability of `p.dag.Adj`. -/
instance instDecidableRelDagAdj (p : Program σ n g) : DecidableRel p.dag.Adj := by
  intro u v
  cases v with
  | input i => exact isFalse (p.not_dag_adj_input u i)
  | gate j => exact decidable_of_iff (∃ k, (p.lines j).wires k = u) Program.dag_adj_gate.symm

end ProgramBasics

section AscendingPaths

variable {σ : Signature} {n g : ℕ}

/-- An ascending path in the computation DAG `p.dag` from `v` upward to `u`, where each step moves
from a gate to one of its immediate predecessors (`p.dag.Adj w v`). -/
inductive AscendingPath (p : Program σ n g) : Wire n g → Wire n g → Type where
  /-- The trivial zero-step ascending path at a wire. -/
  | nil (v : Wire n g) : AscendingPath p v v
  /-- A step from `v` to a predecessor `w` followed by an ascending path from `w` to `u`. -/
  | cons {v w u : Wire n g} (h : p.dag.Adj w v) (rest : AscendingPath p w u) :
      AscendingPath p v u

namespace AscendingPath

/-- The list of wires visited by an ascending path, from start to end. -/
def vertices {p : Program σ n g} : ∀ {v u : Wire n g}, AscendingPath p v u → List (Wire n g)
  | _, _, .nil v => [v]
  | _, _, .cons (v := v) _ rest => v :: rest.vertices

/-- Membership of a wire in an ascending path. -/
instance {p : Program σ n g} {v u : Wire n g} : Membership (Wire n g) (AscendingPath p v u) where
  mem π x := x ∈ π.vertices

@[simp] theorem vertices_nil (p : Program σ n g) (v : Wire n g) :
    (AscendingPath.nil (p := p) v).vertices = [v] := by
  rw [vertices]

@[simp] theorem vertices_cons {p : Program σ n g} {v w u : Wire n g}
    (h : p.dag.Adj w v) (rest : AscendingPath p w u) :
    (AscendingPath.cons h rest).vertices = v :: rest.vertices := by
  rw [vertices]

@[simp] theorem mem_nil_iff {p : Program σ n g} {v x : Wire n g} :
    x ∈ (AscendingPath.nil (p := p) v) ↔ x = v := by
  change x ∈ (AscendingPath.nil (p := p) v).vertices ↔ x = v
  simp

@[simp] theorem mem_cons_iff {p : Program σ n g} {v w u x : Wire n g}
    (h : p.dag.Adj w v) (rest : AscendingPath p w u) :
    x ∈ AscendingPath.cons h rest ↔ x = v ∨ x ∈ rest := by
  change x ∈ (AscendingPath.cons h rest).vertices ↔ x = v ∨ x ∈ rest.vertices
  simp

/-- The start wire belongs to the ascending path. -/
theorem start_mem {p : Program σ n g} {v u : Wire n g} (π : AscendingPath p v u) : v ∈ π := by
  cases π <;> simp

/-- The end wire belongs to the ascending path. -/
theorem end_mem {p : Program σ n g} {v u : Wire n g} (π : AscendingPath p v u) : u ∈ π := by
  induction π with
  | nil v => simp
  | cons h rest ih => exact (mem_cons_iff h rest).mpr (Or.inr ih)

/-- Concatenation of two ascending paths. -/
def append {p : Program σ n g} :
    ∀ {v w u : Wire n g}, AscendingPath p v w → AscendingPath p w u → AscendingPath p v u
  | _, _, _, .nil _, σ => σ
  | _, _, _, .cons h rest, σ => .cons h (rest.append σ)

@[simp] theorem append_nil {p : Program σ n g} {v u : Wire n g} (σ : AscendingPath p v u) :
    (AscendingPath.nil v).append σ = σ := by
  rw [append]

@[simp] theorem append_cons {p : Program σ n g} {v w z u : Wire n g}
    (h : p.dag.Adj w v) (rest : AscendingPath p w z) (σ : AscendingPath p z u) :
    (AscendingPath.cons h rest).append σ = .cons h (rest.append σ) := by
  rw [append]

/-- Membership in a concatenated ascending path. -/
theorem mem_append_iff {p : Program σ n g} {v w u x : Wire n g}
    (π : AscendingPath p v w) (σ : AscendingPath p w u) :
    x ∈ π.append σ ↔ x ∈ π ∨ x ∈ σ := by
  induction π with
  | nil v =>
    rw [append_nil, mem_nil_iff]
    exact ⟨Or.inr, fun h => h.elim (fun hx => hx ▸ σ.start_mem) id⟩
  | cons h rest ih =>
    simp only [append_cons, mem_cons_iff, ih, or_assoc]

/-- An ascending path from `v` to `u` witnesses `Relation.ReflTransGen p.dag.Adj u v`. -/
theorem toReflTransGen {p : Program σ n g} {v u : Wire n g} (π : AscendingPath p v u) :
    Relation.ReflTransGen p.dag.Adj u v := by
  induction π with
  | nil _ => exact .refl
  | cons h _ ih => exact ih.tail h

/-- A nonempty ascending path witnesses `Relation.TransGen p.dag.Adj u v`. -/
theorem toTransGen_of_ne {p : Program σ n g} {v u : Wire n g}
    (π : AscendingPath p v u) (hne : v ≠ u) : Relation.TransGen p.dag.Adj u v := by
  cases Relation.reflTransGen_iff_eq_or_transGen.mp π.toReflTransGen with
  | inl heq => exact absurd heq hne
  | inr htr => exact htr

/-- Splitting an ascending path at any wire it visits. -/
theorem split_of_mem {p : Program σ n g} {v u x : Wire n g}
    (π : AscendingPath p v u) (hx : x ∈ π) :
    ∃ (π₁ : AscendingPath p v x) (π₂ : AscendingPath p x u),
      (∀ y ∈ π₁, y ∈ π) ∧ (∀ y ∈ π₂, y ∈ π) := by
  induction π with
  | nil v =>
    have hxv : x = v := mem_nil_iff.mp hx
    subst hxv
    exact ⟨.nil x, .nil x, fun _ hy => hy, fun _ hy => hy⟩
  | cons h rest ih =>
    rcases (mem_cons_iff h rest).mp hx with rfl | hx'
    · exact ⟨.nil x, .cons h rest, fun _ hy => by rw [mem_nil_iff.mp hy]; exact start_mem _,
        fun _ hy => hy⟩
    · obtain ⟨π₁, π₂, h₁, h₂⟩ := ih hx'
      exact ⟨.cons h π₁, π₂,
        fun y hy => (mem_cons_iff h rest).mpr ((mem_cons_iff h π₁).mp hy |>.imp_right (h₁ y)),
        fun y hy => (mem_cons_iff h rest).mpr (Or.inr (h₂ y hy))⟩

/-- Splitting an ascending path at its *first* visit to a wire set `S`. -/
theorem split_first_mem {p : Program σ n g} {v u : Wire n g} {S : Finset (Wire n g)}
    (π : AscendingPath p v u) (hS : ∃ x ∈ S, x ∈ π) :
    ∃ (x : Wire n g) (π₁ : AscendingPath p v x) (π₂ : AscendingPath p x u),
      x ∈ S ∧ (∀ y ∈ π₁, y ≠ x → y ∉ S) ∧ (∀ y ∈ π₁, y ∈ π) ∧ (∀ y ∈ π₂, y ∈ π) := by
  induction π with
  | nil v =>
    obtain ⟨x, hxS, hxv⟩ := hS
    have hxv' : x = v := mem_nil_iff.mp hxv
    subst hxv'
    exact ⟨x, .nil x, .nil x, hxS, fun y hy hne => absurd (mem_nil_iff.mp hy) hne,
      fun _ hy => hy, fun _ hy => hy⟩
  | @cons v w u h rest ih =>
    by_cases hv : v ∈ S
    · exact ⟨v, .nil v, .cons h rest, hv, fun y hy hne => absurd (mem_nil_iff.mp hy) hne,
        fun _ hy => by rw [mem_nil_iff.mp hy]; exact start_mem _, fun _ hy => hy⟩
    · have hS' : ∃ x ∈ S, x ∈ rest := by
        obtain ⟨x, hxS, hx⟩ := hS
        rcases (mem_cons_iff h rest).mp hx with rfl | hx'
        · exact absurd hxS hv
        · exact ⟨x, hxS, hx'⟩
      obtain ⟨x, π₁, π₂, hxS, hfirst, h₁, h₂⟩ := ih hS'
      refine ⟨x, .cons h π₁, π₂, hxS, ?_, ?_, ?_⟩
      · intro y hy hne
        rcases (mem_cons_iff h π₁).mp hy with rfl | hy'
        · exact hv
        · exact hfirst y hy' hne
      · intro y hy
        exact (mem_cons_iff h rest).mpr ((mem_cons_iff h π₁).mp hy |>.imp_right (h₁ y))
      · intro y hy
        exact (mem_cons_iff h rest).mpr (Or.inr (h₂ y hy))

/-- No wire can have a strict ascending path to itself. -/
theorem not_transGen_self (p : Program σ n g) (v : Wire n g) :
    ¬ Relation.TransGen p.dag.Adj v v :=
  (p.wellFounded_dag.transGen.irrefl).irrefl v

/-- Acyclicity: if there are ascending paths both from `v` to `u` and from `u` to `v`, then
`v = u`. -/
theorem eq_of_ascendingPath_both {p : Program σ n g} {v u : Wire n g}
    (π₁ : AscendingPath p v u) (π₂ : AscendingPath p u v) : v = u := by
  by_contra hne
  have h₁ : Relation.TransGen p.dag.Adj u v := π₁.toTransGen_of_ne hne
  have h₂ : Relation.TransGen p.dag.Adj v u := π₂.toTransGen_of_ne (Ne.symm hne)
  exact not_transGen_self p u (h₁.trans h₂)

/-- Construct an ascending path from `Relation.ReflTransGen p.dag.Adj u v`. -/
theorem nonempty_of_reflTransGen {p : Program σ n g} {v u : Wire n g}
    (h : Relation.ReflTransGen p.dag.Adj u v) : Nonempty (AscendingPath p v u) := by
  induction h with
  | refl => exact ⟨.nil u⟩
  | tail _ hadj ih =>
    obtain ⟨π⟩ := ih
    exact ⟨.cons hadj π⟩

/-- In a program with positive gate arities, every wire has an ascending path to some input. -/
theorem exists_to_input {p : Program σ n g} (hp : HasPositiveArity p) (v : Wire n g) :
    ∃ (i : Fin n), Nonempty (AscendingPath p v (.input i)) := by
  refine p.wire_induction (P := fun w => ∃ i : Fin n, Nonempty (AscendingPath p w (.input i)))
    (fun i => ⟨i, ⟨.nil (.input i)⟩⟩) ?_ v
  intro j ih
  let k : Fin (σ.Arity (p.lines j).op) := ⟨0, hp j⟩
  obtain ⟨i, ⟨π⟩⟩ := ih k
  exact ⟨i, ⟨.cons (Program.dag_adj_gate.mpr ⟨k, rfl⟩) π⟩⟩

/-- Any ascending path from `v` to `u` visits only ancestors of `v` that are descendants of `u`. -/
theorem reflTransGen_of_mem {p : Program σ n g} {v u x : Wire n g}
    (π : AscendingPath p v u) (hx : x ∈ π) :
    Relation.ReflTransGen p.dag.Adj x v ∧ Relation.ReflTransGen p.dag.Adj u x := by
  obtain ⟨π₁, π₂, -, -⟩ := π.split_of_mem hx
  exact ⟨π₁.toReflTransGen, π₂.toReflTransGen⟩

/-- A strict ancestor of `w` cannot appear on an ascending path from `v` to `w`. -/
theorem ne_of_mem_of_transGen {p : Program σ n g} {v w x : Wire n g}
    (π : AscendingPath p v w) (hx : x ∈ π) (h : Relation.TransGen p.dag.Adj x w) : False := by
  have hwx : Relation.ReflTransGen p.dag.Adj w x := (π.reflTransGen_of_mem hx).2
  cases Relation.reflTransGen_iff_eq_or_transGen.mp hwx with
  | inl heq => exact not_transGen_self p x (heq ▸ h)
  | inr htr => exact not_transGen_self p x (h.trans htr)

end AscendingPath

end AscendingPaths

section GeneratedSet

variable {σ : Signature} {n g : ℕ}

/-- The set `g(X)` of wires structurally generated by a subset `X` of wires of a program `p`
(`main.tex:620-624`): a wire lies in `g(X)` iff it lies in `X` or is a positive-arity internal gate
whose immediate predecessors all lie in `g(X)`. -/
@[expose] def generatedSet {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ}, Program σ n g → Finset (Wire n g) → Finset (Wire n g)
  | 0, .empty, X => X
  | g + 1, .gate p line, X =>
    let X₀ : Finset (Wire n g) := Finset.univ.filter fun w => w.castSucc ∈ X
    let G₀ := generatedSet p X₀
    let G₁ := G₀.map ⟨Wire.castSucc, wire_castSucc_injective⟩
    if Wire.gate (Fin.last g) ∈ X ∨
        (0 < σ.Arity line.op ∧ ∀ k : Fin (σ.Arity line.op), line.wires k ∈ G₀) then
      insert (Wire.gate (Fin.last g)) G₁
    else
      G₁

/-- Membership in `g(X)` for a wire inherited from the prefix of `p.gate line`. -/
theorem mem_generatedSet_gate_castSucc (p : Program σ n g) (line : Line σ n g)
    (X : Finset (Wire n (g + 1))) (w : Wire n g) :
    w.castSucc ∈ generatedSet (p.gate line) X ↔
      w ∈ generatedSet p (Finset.univ.filter fun u : Wire n g => u.castSucc ∈ X) := by
  rw [generatedSet]
  split_ifs
  · simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (hlast | ⟨u, hu, heq⟩)
      · exact absurd hlast (wire_castSucc_ne_last w)
      · exact wire_castSucc_injective heq ▸ hu
    · intro hw
      exact Or.inr ⟨w, hw, rfl⟩
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, heq⟩ => wire_castSucc_injective heq ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩

/-- Membership in `g(X)` for the final gate of `p.gate line`. -/
theorem mem_generatedSet_gate_last (p : Program σ n g) (line : Line σ n g)
    (X : Finset (Wire n (g + 1))) :
    Wire.gate (Fin.last g) ∈ generatedSet (p.gate line) X ↔
      Wire.gate (Fin.last g) ∈ X ∨
        (0 < σ.Arity line.op ∧
          ∀ k : Fin (σ.Arity line.op),
            line.wires k ∈ generatedSet p
              (Finset.univ.filter fun u : Wire n g => u.castSucc ∈ X)) := by
  rw [generatedSet]
  split_ifs with h
  · exact iff_of_true (Finset.mem_insert_self _ _) h
  · refine iff_of_false ?_ h
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ hu
    exact wire_castSucc_ne_last u hu

/-- An input wire belongs to `g(X)` if and only if it belongs to `X`. -/
@[simp] theorem mem_generatedSet_input (p : Program σ n g) (X : Finset (Wire n g)) (i : Fin n) :
    Wire.input i ∈ generatedSet p X ↔ Wire.input i ∈ X := by
  induction p with
  | empty => rw [generatedSet]
  | gate p line ih =>
    change (Wire.input i).castSucc ∈ generatedSet (p.gate line) X ↔ _
    rw [mem_generatedSet_gate_castSucc, ih]
    simp

/-- An internal gate belongs to `g(X)` iff it belongs to `X` or has positive arity with all its
argument wires in `g(X)`. -/
theorem mem_generatedSet_gate (p : Program σ n g) (X : Finset (Wire n g)) (j : Fin g) :
    Wire.gate j ∈ generatedSet p X ↔
      Wire.gate j ∈ X ∨
        (0 < σ.Arity (p.lines j).op ∧ ∀ k, (p.lines j).wires k ∈ generatedSet p X) := by
  induction p with
  | empty => exact j.elim0
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · rw [mem_generatedSet_gate_last, Program.lines_gate_last]
      simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        mem_generatedSet_gate_castSucc]
    · change (Wire.gate j₀).castSucc ∈ generatedSet (p.gate line) X ↔ _
      rw [mem_generatedSet_gate_castSucc, ih, Program.lines_gate_castSucc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wire.castSucc_gate,
        Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
        mem_generatedSet_gate_castSucc]

/-- Under `HasPositiveArity`, an internal gate belongs to `g(X)` iff it belongs to `X` or all its
predecessors in `p.dag` belong to `g(X)`. -/
theorem mem_generatedSet_gate_of_pos {p : Program σ n g} (hp : HasPositiveArity p)
    (X : Finset (Wire n g)) (j : Fin g) :
    Wire.gate j ∈ generatedSet p X ↔
      Wire.gate j ∈ X ∨ ∀ u, p.dag.Adj u (.gate j) → u ∈ generatedSet p X := by
  rw [mem_generatedSet_gate]
  constructor
  · rintro (hj | ⟨_, hk⟩)
    · exact Or.inl hj
    · refine Or.inr fun u hu => ?_
      obtain ⟨k, rfl⟩ := Program.dag_adj_gate.mp hu
      exact hk k
  · rintro (hj | hall)
    · exact Or.inl hj
    · exact Or.inr ⟨hp j, fun k => hall _ (Program.dag_adj_gate.mpr ⟨k, rfl⟩)⟩

/-- Every wire in `X` belongs to `g(X)`. -/
theorem subset_generatedSet (p : Program σ n g) (X : Finset (Wire n g)) :
    X ⊆ generatedSet p X := by
  intro w hw
  cases w with
  | input i => exact (mem_generatedSet_input p X i).mpr hw
  | gate j => exact (mem_generatedSet_gate p X j).mpr (Or.inl hw)

/-- `g` is monotone under set inclusion. -/
@[gcongr] theorem generatedSet_mono (p : Program σ n g) {X Y : Finset (Wire n g)} (h : X ⊆ Y) :
    generatedSet p X ⊆ generatedSet p Y := by
  intro w
  refine p.wire_induction (P := fun w => w ∈ generatedSet p X → w ∈ generatedSet p Y) ?_ ?_ w
  · intro i hi
    exact (mem_generatedSet_input p Y i).mpr (h ((mem_generatedSet_input p X i).mp hi))
  · intro j ih hj
    rcases (mem_generatedSet_gate p X j).mp hj with hjX | ⟨hpos, hall⟩
    · exact (mem_generatedSet_gate p Y j).mpr (Or.inl (h hjX))
    · exact (mem_generatedSet_gate p Y j).mpr (Or.inr ⟨hpos, fun k => ih k (hall k)⟩)

/-- `g(∅) = ∅` because no wire is generated without at least one seed wire. -/
@[simp] theorem generatedSet_empty (p : Program σ n g) : generatedSet p ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w
  refine p.wire_induction (P := fun w => w ∉ generatedSet p ∅) ?_ ?_ w
  · intro i; simp
  · intro j ih hj
    rcases (mem_generatedSet_gate p ∅ j).mp hj with hj0 | ⟨hpos, hall⟩
    · exact Finset.notMem_empty _ hj0
    · exact ih ⟨0, hpos⟩ (hall ⟨0, hpos⟩)

/-- If `Y ⊆ g(X)`, then `g(Y) ⊆ g(X)`. -/
theorem generatedSet_subset_of_subset (p : Program σ n g) {X Y : Finset (Wire n g)}
    (h : Y ⊆ generatedSet p X) : generatedSet p Y ⊆ generatedSet p X := by
  intro w
  refine p.wire_induction (P := fun w => w ∈ generatedSet p Y → w ∈ generatedSet p X) ?_ ?_ w
  · intro i hi
    exact h ((mem_generatedSet_input p Y i).mp hi)
  · intro j ih hj
    rcases (mem_generatedSet_gate p Y j).mp hj with hjY | ⟨hpos, hall⟩
    · exact h hjY
    · exact (mem_generatedSet_gate p X j).mpr (Or.inr ⟨hpos, fun k => ih k (hall k)⟩)

/-- `g` is idempotent: `g(g(X)) = g(X)`. -/
@[simp] theorem generatedSet_idem (p : Program σ n g) (X : Finset (Wire n g)) :
    generatedSet p (generatedSet p X) = generatedSet p X :=
  Finset.Subset.antisymm (generatedSet_subset_of_subset p Finset.Subset.rfl)
    (subset_generatedSet p (generatedSet p X))

/-- `g(Y) ⊆ g(X)` iff `Y ⊆ g(X)`. -/
theorem generatedSet_subset_iff (p : Program σ n g) {X Y : Finset (Wire n g)} :
    generatedSet p Y ⊆ generatedSet p X ↔ Y ⊆ generatedSet p X :=
  ⟨fun h => (subset_generatedSet p Y).trans h, generatedSet_subset_of_subset p⟩

/-- Bullet 1 of `main.tex:620-624`: every wire in `g(X)` either belongs to `X` or has an ancestor
in `X`. -/
theorem exists_ascendingPath_of_mem_generatedSet (p : Program σ n g) (X : Finset (Wire n g))
    {v : Wire n g} (hv : v ∈ generatedSet p X) :
    ∃ x ∈ X, Nonempty (AscendingPath p v x) := by
  revert hv
  refine p.wire_induction
    (P := fun v => v ∈ generatedSet p X → ∃ x ∈ X, Nonempty (AscendingPath p v x)) ?_ ?_ v
  · intro i hi
    exact ⟨.input i, (mem_generatedSet_input p X i).mp hi, ⟨.nil _⟩⟩
  · intro j ih hj
    rcases (mem_generatedSet_gate p X j).mp hj with hjX | ⟨hpos, hall⟩
    · exact ⟨.gate j, hjX, ⟨.nil _⟩⟩
    · let k : Fin (σ.Arity (p.lines j).op) := ⟨0, hpos⟩
      obtain ⟨x, hxX, ⟨π⟩⟩ := ih k (hall k)
      exact ⟨x, hxX, ⟨.cons (Program.dag_adj_gate.mpr ⟨k, rfl⟩) π⟩⟩

/-- Bullet 2 of `main.tex:620-624` (uniqueness): any two wire valuations agreeing on `X` and
satisfying the gate equations on `g(X) \ X` agree on all of `g(X)`. -/
theorem eqOn_generatedSet_of_gate_eq {U : Type*} (p : Program σ n g) (I : Interpretation σ U)
    (X : Finset (Wire n g)) {f₁ f₂ : Wire n g → U}
    (hX : ∀ u ∈ X, f₁ u = f₂ u)
    (hf₁ : ∀ j : Fin g, Wire.gate j ∈ generatedSet p X → Wire.gate j ∉ X →
      f₁ (.gate j) = I (p.lines j).op (fun k => f₁ ((p.lines j).wires k)))
    (hf₂ : ∀ j : Fin g, Wire.gate j ∈ generatedSet p X → Wire.gate j ∉ X →
      f₂ (.gate j) = I (p.lines j).op (fun k => f₂ ((p.lines j).wires k)))
    {v : Wire n g} (hv : v ∈ generatedSet p X) : f₁ v = f₂ v := by
  revert hv
  refine p.wire_induction (P := fun v => v ∈ generatedSet p X → f₁ v = f₂ v) ?_ ?_ v
  · intro i hi
    exact hX _ ((mem_generatedSet_input p X i).mp hi)
  · intro j ih hj
    by_cases hjX : Wire.gate j ∈ X
    · exact hX _ hjX
    · rcases (mem_generatedSet_gate p X j).mp hj with hmem | ⟨_, hall⟩
      · exact absurd hmem hjX
      · rw [hf₁ j hj hjX, hf₂ j hj hjX]
        congr 1
        funext k
        exact ih k (hall k)

/-- Semantic determination on full circuit traces: if two inputs produce the same values on `X`,
they produce the same values on every wire in `g(X)`. -/
theorem trace_eq_of_eqOn_generatedSet {U : Type*} (p : Program σ n g) (I : Interpretation σ U)
    (X : Finset (Wire n g)) {x y : Fin n → U}
    (hX : ∀ u ∈ X, p.trace I x u = p.trace I y u)
    {v : Wire n g} (hv : v ∈ generatedSet p X) : p.trace I x v = p.trace I y v :=
  eqOn_generatedSet_of_gate_eq p I X hX
    (fun j _ _ => p.trace_gate I x j) (fun j _ _ => p.trace_gate I y j) hv

end GeneratedSet

section ClosureAndFrontier

variable {σ : Signature} {n g : ℕ}

/-- A wire set `S` is `g`-closed if `g(S) = S`. -/
@[expose] def IsGenClosed (p : Program σ n g) (S : Finset (Wire n g)) : Prop :=
  generatedSet p S = S

/-- `IsGenClosed` is decidable for every finite wire set. -/
instance instDecidableIsGenClosed (p : Program σ n g) (S : Finset (Wire n g)) :
    Decidable (IsGenClosed p S) :=
  inferInstanceAs (Decidable (generatedSet p S = S))

/-- `generatedSet p X` is always `g`-closed. -/
theorem isGenClosed_generatedSet (p : Program σ n g) (X : Finset (Wire n g)) :
    IsGenClosed p (generatedSet p X) :=
  generatedSet_idem p X

/-- The intersection of two `g`-closed sets is `g`-closed. -/
theorem IsGenClosed.inter {p : Program σ n g} {A B : Finset (Wire n g)}
    (hA : IsGenClosed p A) (hB : IsGenClosed p B) : IsGenClosed p (A ∩ B) := by
  refine Finset.Subset.antisymm ?_ (subset_generatedSet p (A ∩ B))
  intro w hw
  exact Finset.mem_inter.mpr
    ⟨hA ▸ generatedSet_mono p Finset.inter_subset_left hw,
     hB ▸ generatedSet_mono p Finset.inter_subset_right hw⟩

/-- The frontier `∂S` of a wire set `S`: wires in `S` that are either original inputs or internal
gates having at least one predecessor outside `S`. -/
@[expose] def frontier (p : Program σ n g) (S : Finset (Wire n g)) : Finset (Wire n g) :=
  S.filter fun w =>
    (match w with
      | .input _ => true
      | .gate j => decide (∃ u, p.dag.Adj u (.gate j) ∧ u ∉ S)) = true

/-- An input wire lies in `frontier p S` iff it lies in `S`. -/
@[simp] theorem mem_frontier_input {p : Program σ n g} {S : Finset (Wire n g)} {i : Fin n} :
    Wire.input i ∈ frontier p S ↔ Wire.input i ∈ S := by
  simp [frontier]

/-- An internal gate lies in `frontier p S` iff it lies in `S` and has a predecessor outside `S`. -/
theorem mem_frontier_gate {p : Program σ n g} {S : Finset (Wire n g)} {j : Fin g} :
    Wire.gate j ∈ frontier p S ↔
      Wire.gate j ∈ S ∧ ∃ u, p.dag.Adj u (.gate j) ∧ u ∉ S := by
  simp [frontier]

/-- The frontier of `S` is a subset of `S`. -/
theorem frontier_subset (p : Program σ n g) (S : Finset (Wire n g)) : frontier p S ⊆ S :=
  Finset.filter_subset _ _

/-- The frontier of `g(X)` is contained in `X`. -/
theorem frontier_generatedSet_subset {p : Program σ n g} (hp : HasPositiveArity p)
    (X : Finset (Wire n g)) : frontier p (generatedSet p X) ⊆ X := by
  intro w hw
  cases w with
  | input i => exact (mem_generatedSet_input p X i).mp (mem_frontier_input.mp hw)
  | gate j =>
    obtain ⟨hj, u, hadj, hu⟩ := mem_frontier_gate.mp hw
    rcases (mem_generatedSet_gate_of_pos hp X j).mp hj with hjX | hall
    · exact hjX
    · exact absurd (hall u hadj) hu

/-- A `g`-closed set is regenerated by its frontier. -/
theorem generatedSet_frontier {p : Program σ n g} (hp : HasPositiveArity p)
    {S : Finset (Wire n g)} (hS : IsGenClosed p S) : generatedSet p (frontier p S) = S := by
  refine Finset.Subset.antisymm ((generatedSet_mono p (frontier_subset p S)).trans (by rw [hS])) ?_
  intro w
  refine p.wire_induction (P := fun w => w ∈ S → w ∈ generatedSet p (frontier p S)) ?_ ?_ w
  · intro i hi
    exact subset_generatedSet p _ (mem_frontier_input.mpr hi)
  · intro j ih hj
    by_cases hex : ∃ u, p.dag.Adj u (.gate j) ∧ u ∉ S
    · exact subset_generatedSet p _ (mem_frontier_gate.mpr ⟨hj, hex⟩)
    · push Not at hex
      refine (mem_generatedSet_gate_of_pos hp _ j).mpr (Or.inr fun u hadj => ?_)
      obtain ⟨k, rfl⟩ := Program.dag_adj_gate.mp hadj
      exact ih k (hex _ hadj)

end ClosureAndFrontier

section GeneratorsAndDepDegree

variable {σ : Signature} {n g : ℕ}

/-- `X` is a minimal generator for wire `v`: `v ∈ g(X)` and no proper subset `Y ⊂ X` satisfies
`v ∈ g(Y)` (`main.tex:626-631`). -/
structure IsMinimalGeneratorFor (p : Program σ n g) (v : Wire n g) (X : Finset (Wire n g)) :
    Prop where
  /-- `v` is structurally generated by `X`. -/
  mem : v ∈ generatedSet p X
  /-- No proper subset of `X` structurally generates `v`. -/
  minimal : ∀ Y ⊂ X, v ∉ generatedSet p Y

instance instDecidableIsMinimalGeneratorFor (p : Program σ n g) (v : Wire n g)
    (X : Finset (Wire n g)) : Decidable (IsMinimalGeneratorFor p v X) :=
  decidable_of_iff (v ∈ generatedSet p X ∧ ∀ Y ∈ X.ssubsets, v ∉ generatedSet p Y) <| by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun Y hY => h2 Y (Finset.mem_ssubsets.mpr hY)⟩
    · intro h
      exact ⟨h.mem, fun Y hY => h.minimal Y (Finset.mem_ssubsets.mp hY)⟩

/-- `X` is a proper subcircuit generator if there exists a wire `v` for which `X` is a minimal
generator (`main.tex:626-627`). -/
def IsProperSubcircuitGenerator (p : Program σ n g) (X : Finset (Wire n g)) : Prop :=
  ∃ v : Wire n g, IsMinimalGeneratorFor p v X

/-- Every minimal generator for a wire is a proper subcircuit generator. -/
theorem IsMinimalGeneratorFor.isProperSubcircuitGenerator {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (h : IsMinimalGeneratorFor p v X) :
    IsProperSubcircuitGenerator p X :=
  ⟨v, h⟩

/-- `S_k(v)`: the set of proper subcircuit generators of size `k` for wire `v` (`main.tex:631`). -/
def generatorsOfSize (p : Program σ n g) (k : ℕ) (v : Wire n g) :
    Finset (Finset (Wire n g)) :=
  Finset.univ.filter fun X => X.card = k ∧ IsMinimalGeneratorFor p v X

/-- `S_{\le k}(v)`: the set of proper subcircuit generators of size at most `k` for wire `v`. -/
def generatorsOfSizeLe (p : Program σ n g) (k : ℕ) (v : Wire n g) :
    Finset (Finset (Wire n g)) :=
  Finset.univ.filter fun X => X.card ≤ k ∧ IsMinimalGeneratorFor p v X

/-- Characterization of membership in `S_k(v)`. -/
theorem mem_generatorsOfSize {p : Program σ n g} {k : ℕ} {v : Wire n g}
    {X : Finset (Wire n g)} :
    X ∈ generatorsOfSize p k v ↔ X.card = k ∧ IsMinimalGeneratorFor p v X := by
  simp [generatorsOfSize]

/-- Characterization of membership in `S_{\le k}(v)`. -/
theorem mem_generatorsOfSizeLe {p : Program σ n g} {k : ℕ} {v : Wire n g}
    {X : Finset (Wire n g)} :
    X ∈ generatorsOfSizeLe p k v ↔ X.card ≤ k ∧ IsMinimalGeneratorFor p v X := by
  simp [generatorsOfSizeLe]

/-- `S_j(v) ⊆ S_{\le k}(v)` whenever `j ≤ k`. -/
theorem generatorsOfSize_subset_le (p : Program σ n g) {j k : ℕ} (hjk : j ≤ k) (v : Wire n g) :
    generatorsOfSize p j v ⊆ generatorsOfSizeLe p k v := by
  intro X hX
  rw [mem_generatorsOfSize] at hX
  exact mem_generatorsOfSizeLe.mpr ⟨hX.1 ▸ hjk, hX.2⟩

/-- Minimal generators can be tested by deleting one element at a time. -/
theorem isMinimalGeneratorFor_iff_erase {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} :
    IsMinimalGeneratorFor p v X ↔
      v ∈ generatedSet p X ∧ ∀ x ∈ X, v ∉ generatedSet p (X.erase x) := by
  constructor
  · rintro ⟨hv, hmin⟩
    exact ⟨hv, fun x hx => hmin (X.erase x) (Finset.erase_ssubset hx)⟩
  · rintro ⟨hv, herase⟩
    refine ⟨hv, fun Y hYX hvY => ?_⟩
    obtain ⟨x, hxX, hxY⟩ := Finset.exists_of_ssubset hYX
    have hsub : Y ⊆ X.erase x := Finset.subset_erase.mpr ⟨hYX.subset, hxY⟩
    exact herase x hxX (generatedSet_mono p hsub hvY)

/-- Any set `X` with `v ∈ g(X)` contains a minimal generator `Y ⊆ X` for `v`. -/
theorem exists_minimalGenerator_subset (p : Program σ n g) {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∈ generatedSet p X) :
    ∃ Y ⊆ X, IsMinimalGeneratorFor p v Y := by
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    by_cases hmin : ∀ Z ⊂ X, v ∉ generatedSet p Z
    · exact ⟨X, Finset.Subset.rfl, hv, hmin⟩
    · push Not at hmin
      obtain ⟨Z, hZX, hvZ⟩ := hmin
      have hlt : Z.card < m := hn ▸ Finset.card_lt_card hZX
      obtain ⟨Y, hYZ, hY⟩ := ih Z.card hlt hvZ rfl
      exact ⟨Y, hYZ.trans hZX.subset, hY⟩

/-- For a minimal generator `X` of `v`, the frontier of `g(X)` equals `X`. -/
theorem frontier_generatedSet_of_minimal {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X : Finset (Wire n g)} (hX : IsMinimalGeneratorFor p v X) :
    frontier p (generatedSet p X) = X := by
  have hsub := frontier_generatedSet_subset hp X
  by_contra hne
  have hssub : frontier p (generatedSet p X) ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hv : v ∈ generatedSet p (frontier p (generatedSet p X)) := by
    rw [generatedSet_frontier hp (isGenClosed_generatedSet p X)]
    exact hX.1
  exact hX.2 _ hssub hv

/-- Two minimal generators for the same wire with the same generated set must be equal. -/
theorem eq_of_generatedSet_eq_of_minimal {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X Y : Finset (Wire n g)}
    (hX : IsMinimalGeneratorFor p v X) (hY : IsMinimalGeneratorFor p v Y)
    (heq : generatedSet p X = generatedSet p Y) : X = Y := by
  rw [← frontier_generatedSet_of_minimal hp hX, ← frontier_generatedSet_of_minimal hp hY, heq]

/-- `{v}` is always a minimal generator for `v`. -/
theorem isMinimalGeneratorFor_singleton (p : Program σ n g) (v : Wire n g) :
    IsMinimalGeneratorFor p v {v} := by
  refine ⟨subset_generatedSet p {v} (Finset.mem_singleton_self v), fun Y hY => ?_⟩
  have hY0 : Y = ∅ := Finset.ssubset_singleton_iff.mp hY
  subst hY0
  simp

/-- A minimal generator for `v` of size at least `2` cannot contain `v`. -/
theorem notMem_of_isMinimalGeneratorFor {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hX : IsMinimalGeneratorFor p v X) (hcard : 2 ≤ X.card) :
    v ∉ X := by
  intro hvX
  have hssub : {v} ⊂ X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hvX, ?_⟩
    intro heq
    rw [← heq, Finset.card_singleton] at hcard
    omega
  exact hX.2 {v} hssub (subset_generatedSet p {v} (Finset.mem_singleton_self v))

/-- Every minimal generator is nonempty. -/
theorem card_pos_of_isMinimalGeneratorFor {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hX : IsMinimalGeneratorFor p v X) : 0 < X.card := by
  by_contra h0
  have hX0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  subst hX0
  have hv := hX.1
  simp at hv

/-- The dependency degree `dd(v, X)` of a wire `v` on a wire set `X` (`main.tex:708`):
the minimum cardinality of a subset `Y ⊆ X` such that `v ∈ g(Y)` (or `0` when `v ∉ g(X)`). -/
@[expose] def depDegree (p : Program σ n g) (v : Wire n g) (X : Finset (Wire n g)) : ℕ :=
  ((X.powerset.filter fun Y => v ∈ generatedSet p Y).image Finset.card).min.getD 0

/-- When `v ∈ g(X)`, there exists a subset `Y ⊆ X` of size `depDegree p v X` with `v ∈ g(Y)`. -/
theorem exists_subset_card_eq_depDegree {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∈ generatedSet p X) :
    ∃ Y ⊆ X, Y.card = depDegree p v X ∧ v ∈ generatedSet p Y := by
  let S := (X.powerset.filter fun Y => v ∈ generatedSet p Y).image Finset.card
  have hne : S.Nonempty := ⟨X.card, Finset.mem_image.mpr
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hv⟩, rfl⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hget : depDegree p v X = m := by
    change S.min.getD 0 = m
    rw [hm]
    rfl
  obtain ⟨Y, hY, hcard⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
  obtain ⟨hYX, hvY⟩ := Finset.mem_filter.mp hY
  exact ⟨Y, Finset.mem_powerset.mp hYX, hcard.trans hget.symm, hvY⟩

/-- Any subset `Y ⊆ X` generating `v` has size at least `depDegree p v X`. -/
theorem depDegree_le_of_subset {p : Program σ n g} {v : Wire n g}
    {X Y : Finset (Wire n g)} (hYX : Y ⊆ X) (hvY : v ∈ generatedSet p Y) :
    depDegree p v X ≤ Y.card := by
  let S := (X.powerset.filter fun Z => v ∈ generatedSet p Z).image Finset.card
  have hmem : Y.card ∈ S := Finset.mem_image.mpr
    ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYX, hvY⟩, rfl⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty ⟨Y.card, hmem⟩
  have hget : depDegree p v X = m := by
    change S.min.getD 0 = m
    rw [hm]
    rfl
  rw [hget]
  exact Finset.min_le_of_eq hmem hm

/-- `depDegree p v X = 0` when `v ∉ g(X)` (the totalized default value). -/
theorem depDegree_eq_zero_of_not_mem {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∉ generatedSet p X) : depDegree p v X = 0 := by
  have hempty : (X.powerset.filter fun Y => v ∈ generatedSet p Y) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro Y hY hvY
    exact hv (generatedSet_mono p (Finset.mem_powerset.mp hY) hvY)
  simp only [depDegree, hempty, Finset.image_empty, Finset.min_empty]
  rfl

/-- `depDegree p v X ≤ X.card` whenever `v ∈ g(X)`. -/
theorem depDegree_le_card {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∈ generatedSet p X) : depDegree p v X ≤ X.card :=
  depDegree_le_of_subset Finset.Subset.rfl hv

/-- `1 ≤ depDegree p v X` whenever `v ∈ g(X)`. -/
theorem one_le_depDegree {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∈ generatedSet p X) : 1 ≤ depDegree p v X := by
  obtain ⟨Y, -, hcard, hvY⟩ := exists_subset_card_eq_depDegree hv
  rw [← hcard]
  by_contra h0
  have hY0 : Y = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hY0
  simp at hvY

/-- `depDegree p v X = X.card` iff `X` is a minimal generator for `v` (assuming `v ∈ g(X)`). -/
theorem depDegree_eq_card_iff {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∈ generatedSet p X) :
    depDegree p v X = X.card ↔ IsMinimalGeneratorFor p v X := by
  constructor
  · intro heq
    refine ⟨hv, fun Y hYX hvY => ?_⟩
    have hle := depDegree_le_of_subset hYX.subset hvY
    have hlt := Finset.card_lt_card hYX
    omega
  · intro hmin
    refine Nat.le_antisymm (depDegree_le_card hv) ?_
    obtain ⟨Y, hYX, hcard, hvY⟩ := exists_subset_card_eq_depDegree hv
    by_cases heq : Y = X
    · rw [← hcard, heq]
    · exact absurd hvY (hmin.2 Y (Finset.ssubset_iff_subset_ne.mpr ⟨hYX, heq⟩))

/-- `depDegree p v X = 1` iff `v ∈ g({x})` for some `x ∈ X` (assuming `v ∈ g(X)`). -/
theorem depDegree_eq_one_iff {p : Program σ n g} {v : Wire n g}
    {X : Finset (Wire n g)} (hv : v ∈ generatedSet p X) :
    depDegree p v X = 1 ↔ ∃ x ∈ X, v ∈ generatedSet p {x} := by
  constructor
  · intro h1
    obtain ⟨Y, hYX, hcard, hvY⟩ := exists_subset_card_eq_depDegree hv
    rw [h1] at hcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨x, hYX (Finset.mem_singleton_self x), hvY⟩
  · rintro ⟨x, hxX, hvx⟩
    refine Nat.le_antisymm ?_ (one_le_depDegree hv)
    exact (depDegree_le_of_subset (Finset.singleton_subset_iff.mpr hxX) hvx).trans
      (by simp)

/-- Monotonicity of `depDegree` under `g`-implication: if `v ∈ g({u})` and `u ∈ g(X)`, then
`dd(v, X) ≤ dd(u, X)`. -/
theorem depDegree_le_of_mem_generatedSet_singleton {p : Program σ n g}
    {v u : Wire n g} {X : Finset (Wire n g)}
    (hvu : v ∈ generatedSet p {u}) (huX : u ∈ generatedSet p X) :
    depDegree p v X ≤ depDegree p u X := by
  obtain ⟨Y, hYX, hcard, huY⟩ := exists_subset_card_eq_depDegree huX
  rw [← hcard]
  have hvY : v ∈ generatedSet p Y :=
    generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr huY) hvu
  exact depDegree_le_of_subset hYX hvY

/-- Maximal elements of a finite family of wire sets under `generatedSet`-inclusion. -/
def maximalByGeneratedSet (p : Program σ n g) (F : Finset (Finset (Wire n g))) :
    Finset (Finset (Wire n g)) :=
  F.filter fun X => ∀ Y ∈ F, generatedSet p X ⊆ generatedSet p Y →
    generatedSet p Y ⊆ generatedSet p X

/-- Characterization of membership in `maximalByGeneratedSet p F`. -/
theorem mem_maximalByGeneratedSet {p : Program σ n g} {F : Finset (Finset (Wire n g))}
    {X : Finset (Wire n g)} :
    X ∈ maximalByGeneratedSet p F ↔
      X ∈ F ∧ ∀ Y ∈ F, generatedSet p X ⊆ generatedSet p Y →
        generatedSet p Y ⊆ generatedSet p X := by
  simp [maximalByGeneratedSet]

/-- Every element of a finite family `F` is dominated (in `generatedSet`-inclusion) by some maximal
element in `maximalByGeneratedSet p F`. -/
theorem exists_maximalByGeneratedSet_dominating (p : Program σ n g)
    {F : Finset (Finset (Wire n g))} {X : Finset (Wire n g)} (hX : X ∈ F) :
    ∃ M ∈ maximalByGeneratedSet p F, generatedSet p X ⊆ generatedSet p M := by
  let U := F.filter fun Y => generatedSet p X ⊆ generatedSet p Y
  have hUne : U.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, Finset.Subset.rfl⟩⟩
  obtain ⟨M, hMU, hMmax⟩ := Finset.exists_max_image U (fun Y => (generatedSet p Y).card) hUne
  obtain ⟨hMF, hXM⟩ := Finset.mem_filter.mp hMU
  refine ⟨M, mem_maximalByGeneratedSet.mpr ⟨hMF, fun Y hYF hMY => ?_⟩, hXM⟩
  have hYU : Y ∈ U := Finset.mem_filter.mpr ⟨hYF, hXM.trans hMY⟩
  have hcard : (generatedSet p Y).card ≤ (generatedSet p M).card := hMmax Y hYU
  exact (Finset.eq_of_subset_of_card_le hMY hcard).symm.subset

end GeneratorsAndDepDegree

section InducedSubcircuits

variable {σ : Signature} {n g o : ℕ}

/-- A subset `G` of wires induces a subcircuit of `p` (`main.tex:562-567`): for every internal gate
in `G`, either all of its predecessors belong to `G` or none of them belong to `G`. -/
@[expose] def InducesSubcircuit (p : Program σ n g) (G : Finset (Wire n g)) : Prop :=
  ∀ j : Fin g, Wire.gate j ∈ G →
    (∀ u, p.dag.Adj u (.gate j) → u ∈ G) ∨ (∀ u, p.dag.Adj u (.gate j) → u ∉ G)

instance instDecidableInducesSubcircuit (p : Program σ n g) (G : Finset (Wire n g)) :
    Decidable (InducesSubcircuit p G) :=
  inferInstanceAs (Decidable (∀ j : Fin g, Wire.gate j ∈ G →
    (∀ u, p.dag.Adj u (.gate j) → u ∈ G) ∨ (∀ u, p.dag.Adj u (.gate j) → u ∉ G)))

/-- Input gates of the subcircuit induced by `G`: wires in `G` with no predecessor in `G`
(`main.tex:568`). -/
@[expose] def subcircuitInputs (p : Program σ n g) (G : Finset (Wire n g)) : Finset (Wire n g) :=
  G.filter fun v => ∀ u, p.dag.Adj u v → u ∉ G

/-- Output gates of the subcircuit induced by `G` inside a circuit `c`: wires in `G` that have a
successor outside `G` or are designated outputs of `c` (`main.tex:569-570`). -/
@[expose] def subcircuitOutputs (c : Circuit σ n o) (G : Finset (Wire n c.size)) :
    Finset (Wire n c.size) :=
  G.filter fun v => (∃ w, w ∉ G ∧ c.program.dag.Adj v w) ∨ (∃ k, c.outputs k = v)

/-- `G` induces a `k`-subcircuit of `p`: `G` induces a subcircuit with `k` input gates
(`main.tex:571`). -/
@[expose] def IsKSubcircuit (p : Program σ n g) (k : ℕ) (G : Finset (Wire n g)) : Prop :=
  InducesSubcircuit p G ∧ (subcircuitInputs p G).card = k

/-- Characterization of `InducesSubcircuit`. -/
theorem inducesSubcircuit_iff {p : Program σ n g} {G : Finset (Wire n g)} :
    InducesSubcircuit p G ↔
      ∀ j : Fin g, Wire.gate j ∈ G →
        (∀ u, p.dag.Adj u (.gate j) → u ∈ G) ∨ (∀ u, p.dag.Adj u (.gate j) → u ∉ G) :=
  Iff.rfl

/-- Characterization of membership in `subcircuitInputs p G`. -/
theorem mem_subcircuitInputs {p : Program σ n g} {G : Finset (Wire n g)} {v : Wire n g} :
    v ∈ subcircuitInputs p G ↔ v ∈ G ∧ ∀ u, p.dag.Adj u v → u ∉ G := by
  simp [subcircuitInputs]

/-- Characterization of membership in `subcircuitOutputs c G`. -/
theorem mem_subcircuitOutputs {c : Circuit σ n o} {G : Finset (Wire n c.size)}
    {v : Wire n c.size} :
    v ∈ subcircuitOutputs c G ↔
      v ∈ G ∧ ((∃ w, w ∉ G ∧ c.program.dag.Adj v w) ∨ (∃ k, c.outputs k = v)) := by
  simp [subcircuitOutputs]

/-- Characterization of `IsKSubcircuit`. -/
theorem isKSubcircuit_iff {p : Program σ n g} {k : ℕ} {G : Finset (Wire n g)} :
    IsKSubcircuit p k G ↔ InducesSubcircuit p G ∧ (subcircuitInputs p G).card = k :=
  Iff.rfl

/-- Every wire of an induced subcircuit `G` is generated by `subcircuitInputs p G`. -/
theorem subset_generatedSet_subcircuitInputs {p : Program σ n g} (hp : HasPositiveArity p)
    {G : Finset (Wire n g)} (hG : InducesSubcircuit p G) :
    G ⊆ generatedSet p (subcircuitInputs p G) := by
  intro w
  refine p.wire_induction
    (P := fun w => w ∈ G → w ∈ generatedSet p (subcircuitInputs p G)) ?_ ?_ w
  · intro i hi
    exact subset_generatedSet p _ (Finset.mem_filter.mpr ⟨hi, fun u hu =>
      absurd hu (p.not_dag_adj_input u i)⟩)
  · intro j ih hj
    rcases hG j hj with hall | hnone
    · refine (mem_generatedSet_gate_of_pos hp _ j).mpr (Or.inr fun u hadj => ?_)
      obtain ⟨k, rfl⟩ := Program.dag_adj_gate.mp hadj
      exact ih k (hall _ hadj)
    · exact subset_generatedSet p _ (Finset.mem_filter.mpr ⟨hj, hnone⟩)

/-- For a `g`-closed induced subcircuit `G`, `g(subcircuitInputs p G) = G`. -/
theorem generatedSet_subcircuitInputs_eq {p : Program σ n g} (hp : HasPositiveArity p)
    {G : Finset (Wire n g)} (hG : InducesSubcircuit p G) (hcl : IsGenClosed p G) :
    generatedSet p (subcircuitInputs p G) = G := by
  have hsub : subcircuitInputs p G ⊆ G := Finset.filter_subset _ _
  exact Finset.Subset.antisymm ((generatedSet_mono p hsub).trans (by rw [hcl]))
    (subset_generatedSet_subcircuitInputs hp hG)

/-- On an induced subcircuit `G`, the subcircuit inputs coincide with `frontier p G`. -/
theorem subcircuitInputs_eq_frontier {p : Program σ n g} (hp : HasPositiveArity p)
    {G : Finset (Wire n g)} (hG : InducesSubcircuit p G) :
    subcircuitInputs p G = frontier p G := by
  ext w
  cases w with
  | input i =>
    simp [subcircuitInputs, p.not_dag_adj_input]
  | gate j =>
    rw [mem_frontier_gate]
    simp only [subcircuitInputs, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hnone⟩
      obtain ⟨u, hadj⟩ := hp.exists_pred j
      exact ⟨hj, u, hadj, hnone u hadj⟩
    · rintro ⟨hj, u, hadj, hu⟩
      refine ⟨hj, ?_⟩
      rcases hG j hj with hall | hnone
      · exact absurd (hall u hadj) hu
      · exact hnone

end InducedSubcircuits

end Papers.arxiv_2503_19103
