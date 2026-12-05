module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2510_07808.Defs
public import Papers.arxiv_2510_07808.QuantumCircuitTools
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shallow Quantum Circuit for `𝒟_host(𝒯)` (`prop:qnc0`)

This module constructs the layered shallow quantum circuit `hostCircuit` on `5 |V| - 1` qubits
for an arbitrary finite tree `T = (V, E)` of maximum degree at most `Δ ≥ 2`, and proves
Proposition 4.1 (`prop:qnc0`) of `arXiv:2510.07808` unconditionally under standard Lean axioms.

## Main definitions

* `treeEdgeEquiv`, `wireX`, `wireZ`, `wireW`, `wireA1`, `wireA2`: wire layout of the
  `(5 |V| - 1)`-qubit register (`X, Z, W` occupy the first `3 |V| - 1` qubits).
* `hostOutputEquiv`, `firstHostCoords`: bijection between the first `3 |V| - 1` qubits and
  `(V → Bool) × (V → Bool) × (T.edgeSet → Bool)`.
* `hostCircuitUnpadded`, `hostCircuit`: layered quantum circuits over `{H, CS, CNOT, Tof}` of
  depth `Δ + 3` (unpadded, using bipartition-staggered `Δ`-layer edge-colored scheduling of `U_T`)
  and exact depth `2 Δ + 1` (padded), both in `FH_2`.

## Main results

* `hostCircuitUnpadded_depth`, `hostCircuit_depth`, `hostCircuit_isOver`,
  `hostCircuit_arityAtMost`, `hostCircuit_isFH2`.
* `prop_qnc0` (`prop:qnc0`): measuring `hostCircuit T Δ |0^{5|V| - 1}⟩` in the computational basis
  yields `dHost T` as the exact marginal distribution of the first `3 |V| - 1` qubits.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-- Canonical list of all vertices of `V`. -/
private noncomputable def vertList (V : Type*) [Fintype V] : List V :=
  (List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm

private theorem vertList_nodup (V : Type*) [Fintype V] : (vertList V).Nodup :=
  (List.nodup_finRange _).map (Fintype.equivFin V).symm.injective

private theorem mem_vertList (V : Type*) [Fintype V] (v : V) : v ∈ vertList V :=
  List.mem_map.mpr ⟨Fintype.equivFin V v, List.mem_finRange _, by simp⟩

section HostCircuit

variable {V : Type*} [Fintype V] [Nonempty V]

omit [Nonempty V] in
/-- Number of edges in a finite tree is `|V| - 1`. -/
private theorem card_edgeSet_tree (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree) :
    Fintype.card T.edgeSet = Fintype.card V - 1 := by
  have h := hT.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card] at h
  omega

omit [Nonempty V] in
/-- Canonical equivalence `T.edgeSet ≃ Fin (|V| - 1)` for a finite tree `T`. -/
noncomputable def treeEdgeEquiv (T : SimpleGraph V) (hT : T.IsTree) :
    T.edgeSet ≃ Fin (Fintype.card V - 1) := by
  classical
  exact Fintype.equivFinOfCardEq (card_edgeSet_tree T hT)

/-- Wire index of `X_v` in the `(5|V| - 1)`-qubit register (`0 .. |V| - 1`). -/
noncomputable def wireX (v : V) : Fin (5 * Fintype.card V - 1) :=
  ⟨(Fintype.equivFin V v).1, by have := (Fintype.equivFin V v).2; omega⟩

/-- Wire index of `Z_v` in the `(5|V| - 1)`-qubit register (`|V| .. 2|V| - 1`). -/
noncomputable def wireZ (v : V) : Fin (5 * Fintype.card V - 1) :=
  ⟨Fintype.card V + (Fintype.equivFin V v).1, by have := (Fintype.equivFin V v).2; omega⟩

/-- Wire index of `W_e` in the `(5|V| - 1)`-qubit register (`2|V| .. 3|V| - 2`). -/
noncomputable def wireW (T : SimpleGraph V) (hT : T.IsTree) (e : T.edgeSet) :
    Fin (5 * Fintype.card V - 1) :=
  ⟨2 * Fintype.card V + (treeEdgeEquiv T hT e).1, by
    have := (treeEdgeEquiv T hT e).2; have := Fintype.card_pos (α := V); omega⟩

/-- Wire index of first ancilla `A1_v` (`3|V| - 1 .. 4|V| - 2`). -/
noncomputable def wireA1 (v : V) : Fin (5 * Fintype.card V - 1) :=
  ⟨(3 * Fintype.card V - 1) + (Fintype.equivFin V v).1, by
    have := (Fintype.equivFin V v).2; have := Fintype.card_pos (α := V); omega⟩

/-- Wire index of second ancilla `A2_v` (`4|V| - 1 .. 5|V| - 2`). -/
noncomputable def wireA2 (v : V) : Fin (5 * Fintype.card V - 1) :=
  ⟨(4 * Fintype.card V - 1) + (Fintype.equivFin V v).1, by
    have := (Fintype.equivFin V v).2; have := Fintype.card_pos (α := V); omega⟩

omit [Nonempty V] in
theorem wireX_val (v : V) : (wireX v).1 = (Fintype.equivFin V v).1 := by rfl

omit [Nonempty V] in
theorem wireZ_val (v : V) : (wireZ v).1 = Fintype.card V + (Fintype.equivFin V v).1 := by rfl

theorem wireW_val (T : SimpleGraph V) (hT : T.IsTree) (e : T.edgeSet) :
    (wireW T hT e).1 = 2 * Fintype.card V + (treeEdgeEquiv T hT e).1 := by rfl

theorem wireA1_val (v : V) :
    (wireA1 v).1 = (3 * Fintype.card V - 1) + (Fintype.equivFin V v).1 := by rfl

theorem wireA2_val (v : V) :
    (wireA2 v).1 = (4 * Fintype.card V - 1) + (Fintype.equivFin V v).1 := by rfl

omit [Nonempty V] in
theorem wire_block_ne_X_Z (v₁ v₂ : V) : wireX v₁ ≠ wireZ v₂ := by
  intro h; have := congrArg Fin.val h; rw [wireX_val, wireZ_val] at this
  have := (Fintype.equivFin V v₁).2; omega

theorem wire_block_ne_A1_A2 (v₁ v₂ : V) : wireA1 v₁ ≠ wireA2 v₂ := by
  intro h; have := congrArg Fin.val h; rw [wireA1_val, wireA2_val] at this
  have := (Fintype.equivFin V v₁).2; have := Fintype.card_pos (α := V); omega

theorem wire_block_ne_A1_X (v₁ v₂ : V) : wireA1 v₁ ≠ wireX v₂ := by
  intro h; have := congrArg Fin.val h; rw [wireA1_val, wireX_val] at this
  have := (Fintype.equivFin V v₂).2; have := Fintype.card_pos (α := V); omega

theorem wire_block_ne_A2_X (v₁ v₂ : V) : wireA2 v₁ ≠ wireX v₂ := by
  intro h; have := congrArg Fin.val h; rw [wireA2_val, wireX_val] at this
  have := (Fintype.equivFin V v₂).2; have := Fintype.card_pos (α := V); omega

theorem wire_block_ne_Z_W (T : SimpleGraph V) (hT : T.IsTree) (v : V) (e : T.edgeSet) :
    wireZ v ≠ wireW T hT e := by
  intro h; have := congrArg Fin.val h; rw [wireZ_val, wireW_val] at this
  have := (Fintype.equivFin V v).2; omega

private theorem wire_block_ne_X_W (T : SimpleGraph V) (hT : T.IsTree) (v : V) (e : T.edgeSet) :
    wireX v ≠ wireW T hT e := by
  intro h; have := congrArg Fin.val h; rw [wireX_val, wireW_val] at this
  have := (Fintype.equivFin V v).2; omega

private theorem wire_block_ne_A1_Z (v₁ v₂ : V) : wireA1 v₁ ≠ wireZ v₂ := by
  intro h; have := congrArg Fin.val h; rw [wireA1_val, wireZ_val] at this
  have := (Fintype.equivFin V v₂).2; omega

private theorem wire_block_ne_A2_Z (v₁ v₂ : V) : wireA2 v₁ ≠ wireZ v₂ := by
  intro h; have := congrArg Fin.val h; rw [wireA2_val, wireZ_val] at this
  have := (Fintype.equivFin V v₂).2; omega

private theorem wire_block_ne_A1_W (T : SimpleGraph V) (hT : T.IsTree) (v : V) (e : T.edgeSet) :
    wireA1 v ≠ wireW T hT e := by
  intro h; have := congrArg Fin.val h; rw [wireA1_val, wireW_val] at this
  have := (treeEdgeEquiv T hT e).2; have := Fintype.card_pos (α := V); omega

private theorem wire_block_ne_A2_W (T : SimpleGraph V) (hT : T.IsTree) (v : V) (e : T.edgeSet) :
    wireA2 v ≠ wireW T hT e := by
  intro h; have := congrArg Fin.val h; rw [wireA2_val, wireW_val] at this
  have := (treeEdgeEquiv T hT e).2; have := Fintype.card_pos (α := V); omega

omit [Nonempty V] in
private theorem wireZ_injective : Function.Injective (wireZ (V := V)) := fun u v h ↦ by
  have := congrArg Fin.val h; rw [wireZ_val, wireZ_val] at this
  exact (Fintype.equivFin V).injective (Fin.ext (by omega))

omit [Nonempty V] in
private theorem wireX_injective : Function.Injective (wireX (V := V)) := fun u v h ↦ by
  have := congrArg Fin.val h; rw [wireX_val, wireX_val] at this
  exact (Fintype.equivFin V).injective (Fin.ext this)

private theorem wireA1_injective : Function.Injective (wireA1 (V := V)) := fun u v h ↦ by
  have := congrArg Fin.val h; rw [wireA1_val, wireA1_val] at this
  exact (Fintype.equivFin V).injective (Fin.ext (by omega))

private theorem wireA2_injective : Function.Injective (wireA2 (V := V)) := fun u v h ↦ by
  have := congrArg Fin.val h; rw [wireA2_val, wireA2_val] at this
  exact (Fintype.equivFin V).injective (Fin.ext (by omega))

private theorem wireW_injective (T : SimpleGraph V) (hT : T.IsTree) :
    Function.Injective (wireW T hT) := fun e₁ e₂ h ↦ by
  have := congrArg Fin.val h; rw [wireW_val, wireW_val] at this
  exact (treeEdgeEquiv T hT).injective (Fin.ext (by omega))

/-- Canonical bijection between the first `3|V| - 1` qubit outcomes and `(X, Y, W)`. -/
noncomputable def hostOutputEquiv (T : SimpleGraph V) (hT : T.IsTree) :
    (Fin (3 * Fintype.card V - 1) → Bool) ≃
      (V → Bool) × (V → Bool) × (T.edgeSet → Bool) where
  toFun s :=
    (fun v ↦ s ⟨(Fintype.equivFin V v).1, by
        have := (Fintype.equivFin V v).2; have := Fintype.card_pos (α := V); omega⟩,
     fun v ↦ s ⟨Fintype.card V + (Fintype.equivFin V v).1, by
        have := (Fintype.equivFin V v).2; have := Fintype.card_pos (α := V); omega⟩,
     fun e ↦ s ⟨2 * Fintype.card V + (treeEdgeEquiv T hT e).1, by
        have := (treeEdgeEquiv T hT e).2; have := Fintype.card_pos (α := V); omega⟩)
  invFun xyw j :=
    if h1 : j.1 < Fintype.card V then
      xyw.1 ((Fintype.equivFin V).symm ⟨j.1, h1⟩)
    else if h2 : j.1 < 2 * Fintype.card V then
      xyw.2.1 ((Fintype.equivFin V).symm ⟨j.1 - Fintype.card V, by omega⟩)
    else
      xyw.2.2 ((treeEdgeEquiv T hT).symm ⟨j.1 - 2 * Fintype.card V, by have := j.2; omega⟩)
  left_inv s := by
    funext j; dsimp only
    split_ifs
    · congr 1; apply Fin.ext; simp only [Equiv.apply_symm_apply]
    · congr 1; apply Fin.ext; simp only [Equiv.apply_symm_apply]; omega
    · congr 1; apply Fin.ext; simp only [Equiv.apply_symm_apply]; omega
  right_inv := by
    rintro ⟨x, y, w⟩
    refine Prod.ext (funext fun v ↦ ?_) (Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_))
    · have hlt := (Fintype.equivFin V v).2; dsimp only; rw [dite_eq_left hlt]
      refine congrArg x ?_; rw [Equiv.symm_apply_eq]
    · have hlt := (Fintype.equivFin V v).2; dsimp only; split_ifs
      · omega
      · refine congrArg y ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by dsimp; omega)
      · omega
    · have hlt := (treeEdgeEquiv T hT e).2; dsimp only; split_ifs
      · omega
      · omega
      · refine congrArg w ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by dsimp; omega)

theorem hostOutputEquiv_symm_apply (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (j : Fin (3 * Fintype.card V - 1)) :
    (hostOutputEquiv T hT).symm (x, y, w) j =
      if h1 : j.1 < Fintype.card V then x ((Fintype.equivFin V).symm ⟨j.1, h1⟩)
      else if h2 : j.1 < 2 * Fintype.card V then
        y ((Fintype.equivFin V).symm ⟨j.1 - Fintype.card V, by omega⟩)
      else w ((treeEdgeEquiv T hT).symm ⟨j.1 - 2 * Fintype.card V, by have := j.2; omega⟩) := by
  rfl

/-- Restriction to the first `3|V| - 1` qubits of the `(5|V| - 1)`-qubit register. -/
def firstHostCoords (n : ℕ) (s : Fin (5 * n - 1) → Bool) : Fin (3 * n - 1) → Bool :=
  fun i ↦ s ⟨i.1, by have := i.2; omega⟩

theorem firstHostCoords_apply (n : ℕ) (s : Fin (5 * n - 1) → Bool) (i : Fin (3 * n - 1)) :
    firstHostCoords n s i = s ⟨i.1, by have := i.2; omega⟩ := by
  rfl

/-- Pack `(x, y, w, a1, a2)` into a full `(5|V| - 1)`-qubit computational-basis bitstring. -/
private noncomputable def packHostState (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) :
    Fin (5 * Fintype.card V - 1) → Bool := fun j ↦
  if h1 : j.1 < Fintype.card V then x ((Fintype.equivFin V).symm ⟨j.1, h1⟩)
  else if h2 : j.1 < 2 * Fintype.card V then
    y ((Fintype.equivFin V).symm ⟨j.1 - Fintype.card V, by omega⟩)
  else if h3 : j.1 < 3 * Fintype.card V - 1 then
    w ((treeEdgeEquiv T hT).symm ⟨j.1 - 2 * Fintype.card V, by omega⟩)
  else if h4 : j.1 < 4 * Fintype.card V - 1 then
    a1 ((Fintype.equivFin V).symm ⟨j.1 - (3 * Fintype.card V - 1), by omega⟩)
  else
    a2 ((Fintype.equivFin V).symm ⟨j.1 - (4 * Fintype.card V - 1), by have := j.2; omega⟩)

omit [Nonempty V] in
private theorem packHostState_wireX (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) (v : V) :
    packHostState T hT x y w a1 a2 (wireX v) = x v := by
  have hlt := (Fintype.equivFin V v).2
  dsimp only [packHostState]; split_ifs <;> try (rw [wireX_val] at *; omega)
  refine congrArg x ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [wireX_val])

omit [Nonempty V] in
private theorem packHostState_wireZ (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) (v : V) :
    packHostState T hT x y w a1 a2 (wireZ v) = y v := by
  have hlt := (Fintype.equivFin V v).2
  dsimp only [packHostState]; split_ifs <;> try (rw [wireZ_val] at *; omega)
  refine congrArg y ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [wireZ_val])

private theorem packHostState_wireW (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) (e : T.edgeSet) :
    packHostState T hT x y w a1 a2 (wireW T hT e) = w e := by
  have hlt := (treeEdgeEquiv T hT e).2; have hpos := Fintype.card_pos (α := V)
  dsimp only [packHostState]; split_ifs <;> try (rw [wireW_val] at *; omega)
  refine congrArg w ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [wireW_val])

private theorem packHostState_wireA1 (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) (v : V) :
    packHostState T hT x y w a1 a2 (wireA1 v) = a1 v := by
  have hlt := (Fintype.equivFin V v).2; have hpos := Fintype.card_pos (α := V)
  dsimp only [packHostState]; split_ifs <;> try (rw [wireA1_val] at *; omega)
  refine congrArg a1 ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [wireA1_val])

private theorem packHostState_wireA2 (T : SimpleGraph V) (hT : T.IsTree)
    (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) (v : V) :
    packHostState T hT x y w a1 a2 (wireA2 v) = a2 v := by
  have hlt := (Fintype.equivFin V v).2; have hpos := Fintype.card_pos (α := V)
  dsimp only [packHostState]; split_ifs <;> try (rw [wireA2_val] at *; omega)
  refine congrArg a2 ?_; rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [wireA2_val])

private theorem packHostState_equiv_symm (T : SimpleGraph V) (hT : T.IsTree)
    (s : Fin (5 * Fintype.card V - 1) → Bool) :
    packHostState T hT (fun v ↦ s (wireX v)) (fun v ↦ s (wireZ v))
      (fun e ↦ s (wireW T hT e)) (fun v ↦ s (wireA1 v)) (fun v ↦ s (wireA2 v)) = s := by
  funext j
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  dsimp only [packHostState]
  split_ifs with h1 h2 h3 h4
  · congr 1; apply Fin.ext; rw [wireX_val, Equiv.apply_symm_apply]
  · congr 1; apply Fin.ext; rw [wireZ_val, Equiv.apply_symm_apply]; dsimp; omega
  · congr 1; apply Fin.ext; rw [wireW_val, Equiv.apply_symm_apply]; dsimp; omega
  · congr 1; apply Fin.ext; rw [wireA1_val, Equiv.apply_symm_apply]; dsimp; omega
  · congr 1; apply Fin.ext; rw [wireA2_val, Equiv.apply_symm_apply]; dsimp; omega

/-- Bijection splitting the full `(5|V| - 1)`-qubit register into `(X, Y, W)` and `(A1, A2)`. -/
private noncomputable def fullHostEquiv (T : SimpleGraph V) (hT : T.IsTree) :
    (Fin (5 * Fintype.card V - 1) → Bool) ≃
      ((V → Bool) × (V → Bool) × (T.edgeSet → Bool)) × ((V → Bool) × (V → Bool)) where
  toFun s :=
    ((fun v ↦ s (wireX v), fun v ↦ s (wireZ v), fun e ↦ s (wireW T hT e)),
     (fun v ↦ s (wireA1 v), fun v ↦ s (wireA2 v)))
  invFun p := packHostState T hT p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
  left_inv s := packHostState_equiv_symm T hT s
  right_inv := by
    rintro ⟨⟨x, y, w⟩, ⟨a1, a2⟩⟩
    refine Prod.ext (Prod.ext (funext fun v ↦ packHostState_wireX ..)
      (Prod.ext (funext fun v ↦ packHostState_wireZ ..)
        (funext fun e ↦ packHostState_wireW ..)))
      (Prod.ext (funext fun v ↦ packHostState_wireA1 ..)
        (funext fun v ↦ packHostState_wireA2 ..))

private theorem hostOutputEquiv_firstHostCoords (T : SimpleGraph V) (hT : T.IsTree)
    (s : Fin (5 * Fintype.card V - 1) → Bool) :
    hostOutputEquiv T hT (firstHostCoords (Fintype.card V) s) = (fullHostEquiv T hT s).1 :=
  rfl

/-- Orient each edge `e` of a tree as `(u, v)` with `coloringTwo u = 0` and `coloringTwo v = 1`. -/
private noncomputable def orientEdge (T : SimpleGraph V) (hT : T.IsTree) (e : T.edgeSet) :
    { p : V × V // T.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 ∧
      hT.coloringTwo p.1 = 0 ∧ hT.coloringTwo p.2 = 1 } := by
  classical
  have hex : ∃ p : V × V, T.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 ∧
      hT.coloringTwo p.1 = 0 ∧ hT.coloringTwo p.2 = 1 := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hne : hT.coloringTwo a ≠ hT.coloringTwo b := hT.coloringTwo.valid he
      generalize ha : hT.coloringTwo a = ca
      generalize hb : hT.coloringTwo b = cb
      rw [ha, hb] at hne
      fin_cases ca <;> fin_cases cb
      · exact absurd rfl hne
      · exact ⟨(a, b), he, rfl, ha, hb⟩
      · exact ⟨(b, a), he.symm, Sym2.eq_swap, hb, ha⟩
      · exact absurd rfl hne
  exact ⟨hex.choose, hex.choose_spec⟩

omit [Fintype V] [Nonempty V] in
private theorem orientEdge_fst_mem (T : SimpleGraph V) (hT : T.IsTree) (e : T.edgeSet) :
    (orientEdge T hT e).1.1 ∈ (e : Sym2 V) :=
  Eq.mp (congrArg ((orientEdge T hT e).1.1 ∈ ·) (orientEdge T hT e).2.2.1) (Sym2.mem_mk_left _ _)

omit [Fintype V] [Nonempty V] in
private theorem orientEdge_snd_mem (T : SimpleGraph V) (hT : T.IsTree) (e : T.edgeSet) :
    (orientEdge T hT e).1.2 ∈ (e : Sym2 V) :=
  Eq.mp (congrArg ((orientEdge T hT e).1.2 ∈ ·) (orientEdge T hT e).2.2.1) (Sym2.mem_mk_right _ _)

omit [Nonempty V] in
/-- Canonical list of all edges of a tree `T`. -/
private noncomputable def edgeList (T : SimpleGraph V) (hT : T.IsTree) : List T.edgeSet :=
  (List.finRange (Fintype.card V - 1)).map (treeEdgeEquiv T hT).symm

omit [Nonempty V] in
private theorem edgeList_nodup (T : SimpleGraph V) (hT : T.IsTree) : (edgeList T hT).Nodup :=
  (List.nodup_finRange _).map (treeEdgeEquiv T hT).symm.injective

omit [Nonempty V] in
private theorem mem_edgeList (T : SimpleGraph V) (hT : T.IsTree) (e : T.edgeSet) :
    e ∈ edgeList T hT :=
  List.mem_map.mpr ⟨treeEdgeEquiv T hT e, List.mem_finRange _, by simp⟩

private theorem hostInitHWires_nodup :
    ((vertList V).map wireA1 ++ (vertList V).map wireA2 ++ (vertList V).map wireZ).Nodup := by
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨(vertList_nodup V).map wireA1_injective, (vertList_nodup V).map wireA2_injective, ?_⟩,
    (vertList_nodup V).map wireZ_injective, ?_⟩
  · intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact wire_block_ne_A1_A2 u v
  · intro a ha b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha1 | ha2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha1; exact wire_block_ne_A1_Z u v
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha2; exact wire_block_ne_A2_Z u v

/-- Layer `0`: Hadamard gates on `A1`, `A2`, and `Z`. -/
private noncomputable def hostInitHLayer : QuantumLayer (5 * Fintype.card V - 1) where
  gates :=
    ((vertList V).map wireA1 ++ (vertList V).map wireA2 ++ (vertList V).map wireZ).map placedH
  disjoint := List.pairwise_map.mpr (hostInitHWires_nodup.imp fun hne i j ↦ by
    rw [placedH_wires_eq, placedH_wires_eq]; exact hne)

/-- Toffoli gates computing `X_v := A1_v ∧ A2_v` for every `v : V`. -/
private noncomputable def hostTofGates : List (PlacedGate (5 * Fintype.card V - 1)) :=
  (vertList V).map fun v ↦
    placedTof (wireA1 v) (wireA2 v) (wireX v)
      (wire_block_ne_A1_A2 v v) (wire_block_ne_A1_X v v) (wire_block_ne_A2_X v v)

/-- Layer `ℓ` (`0 ≤ ℓ < Δ`) of the staggered `Δ`-layer `U_T` schedule. -/
private noncomputable def hostUTGates (T : SimpleGraph V) (hT : T.IsTree) {Δ : ℕ}
    (col : T.edgeSet → Fin Δ) (ℓ : Fin Δ) : List (PlacedGate (5 * Fintype.card V - 1)) :=
  ((edgeList T hT).filter fun e ↦ (col e).1 = ℓ.1).map (fun e ↦
      let u := (orientEdge T hT e).1.1
      placedCNOT (wireZ u) (wireW T hT e) (wire_block_ne_Z_W T hT u e)) ++
  ((edgeList T hT).filter fun e ↦ ((col e).1 + 1) % Δ = ℓ.1).map (fun e ↦
      let v := (orientEdge T hT e).1.2
      placedCNOT (wireZ v) (wireW T hT e) (wire_block_ne_Z_W T hT v e))

private theorem hostUTGates_disjoint (T : SimpleGraph V) (hT : T.IsTree) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (col : T.edgeSet → Fin Δ)
    (hcol : ∀ e₁ e₂ : T.edgeSet, ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) →
      e₁ ≠ e₂ → col e₁ ≠ col e₂)
    (ℓ : Fin Δ) :
    (hostUTGates T hT col ℓ).Pairwise fun g₁ g₂ ↦ ∀ i j, g₁.wires i ≠ g₂.wires j := by
  rw [hostUTGates, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine ((edgeList_nodup T hT).filter _).imp_of_mem ?_
    intro e₁ e₂ he₁ he₂ hne i j heq
    have hc₁ : (col e₁).1 = ℓ.1 := by simpa using (List.mem_filter.mp he₁).2
    have hc₂ : (col e₂).1 = ℓ.1 := by simpa using (List.mem_filter.mp he₂).2
    have hcol_eq : col e₁ = col e₂ := Fin.ext (hc₁.trans hc₂.symm)
    rcases placedCNOT_wires_cases _ i with hi | hi <;>
      rcases placedCNOT_wires_cases _ j with hj | hj <;> rw [hi, hj] at heq
    · have hu : (orientEdge T hT e₁).1.1 = (orientEdge T hT e₂).1.1 := wireZ_injective heq
      exact hcol e₁ e₂ _ (orientEdge_fst_mem T hT e₁) (hu ▸ orientEdge_fst_mem T hT e₂) hne hcol_eq
    · exact wire_block_ne_Z_W T hT _ e₂ heq
    · exact wire_block_ne_Z_W T hT _ e₁ heq.symm
    · exact hne (wireW_injective T hT heq)
  · rw [List.pairwise_map]
    refine ((edgeList_nodup T hT).filter _).imp_of_mem ?_
    intro e₁ e₂ he₁ he₂ hne i j heq
    have hc₁ : ((col e₁).1 + 1) % Δ = ℓ.1 := by simpa using (List.mem_filter.mp he₁).2
    have hc₂ : ((col e₂).1 + 1) % Δ = ℓ.1 := by simpa using (List.mem_filter.mp he₂).2
    have hcol_eq : col e₁ = col e₂ := by
      have h1 := (col e₁).2; have h2 := (col e₂).2
      apply Fin.ext
      by_cases h1' : (col e₁).1 + 1 < Δ <;> by_cases h2' : (col e₂).1 + 1 < Δ
      · rw [Nat.mod_eq_of_lt h1'] at hc₁; rw [Nat.mod_eq_of_lt h2'] at hc₂; omega
      · have he2 : (col e₂).1 + 1 = Δ := by omega
        rw [Nat.mod_eq_of_lt h1'] at hc₁; rw [he2, Nat.mod_self] at hc₂; omega
      · have he1 : (col e₁).1 + 1 = Δ := by omega
        rw [he1, Nat.mod_self] at hc₁; rw [Nat.mod_eq_of_lt h2'] at hc₂; omega
      · omega
    rcases placedCNOT_wires_cases _ i with hi | hi <;>
      rcases placedCNOT_wires_cases _ j with hj | hj <;> rw [hi, hj] at heq
    · have hv : (orientEdge T hT e₁).1.2 = (orientEdge T hT e₂).1.2 := wireZ_injective heq
      exact hcol e₁ e₂ _ (orientEdge_snd_mem T hT e₁) (hv ▸ orientEdge_snd_mem T hT e₂) hne hcol_eq
    · exact wire_block_ne_Z_W T hT _ e₂ heq
    · exact wire_block_ne_Z_W T hT _ e₁ heq.symm
    · exact hne (wireW_injective T hT heq)
  · intro g₁ hg₁ g₂ hg₂ i j heq
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hg₂
    have hc₁ : (col e₁).1 = ℓ.1 := by simpa using (List.mem_filter.mp he₁).2
    have hc₂ : ((col e₂).1 + 1) % Δ = ℓ.1 := by simpa using (List.mem_filter.mp he₂).2
    rcases placedCNOT_wires_cases _ i with hi | hi <;>
      rcases placedCNOT_wires_cases _ j with hj | hj <;> rw [hi, hj] at heq
    · have huv : (orientEdge T hT e₁).1.1 = (orientEdge T hT e₂).1.2 := wireZ_injective heq
      have h0 := (orientEdge T hT e₁).2.2.2.1
      have h1 := (orientEdge T hT e₂).2.2.2.2
      rw [huv, h1] at h0
      exact absurd h0 (by decide)
    · exact wire_block_ne_Z_W T hT _ e₂ heq
    · exact wire_block_ne_Z_W T hT _ e₁ heq.symm
    · have heeq : e₁ = e₂ := wireW_injective T hT heq
      subst heeq
      have hlt := (col e₁).2
      rw [hc₁] at hc₂
      by_cases hlt' : ℓ.1 + 1 < Δ
      · rw [Nat.mod_eq_of_lt hlt'] at hc₂; omega
      · have heq' : ℓ.1 + 1 = Δ := by omega
        rw [heq', Nat.mod_self] at hc₂; omega

/-- Parallel layer combining the Toffoli gates (on `A1, A2, X`) and layer `0` of `U_T`
(on `Z, W`). -/
private noncomputable def hostTofAndUT0Layer (T : SimpleGraph V) (hT : T.IsTree) {Δ : ℕ}
    (hΔ : 2 ≤ Δ) (col : T.edgeSet → Fin Δ)
    (hcol : ∀ e₁ e₂ : T.edgeSet, ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) →
      e₁ ≠ e₂ → col e₁ ≠ col e₂) :
    QuantumLayer (5 * Fintype.card V - 1) where
  gates := hostTofGates ++ hostUTGates T hT col ⟨0, by omega⟩
  disjoint := by
    rw [List.pairwise_append]
    refine ⟨?_, hostUTGates_disjoint T hT hΔ col hcol ⟨0, by omega⟩, ?_⟩
    · rw [hostTofGates, List.pairwise_map]
      refine (vertList_nodup V).imp fun {u v} hne i j heq ↦ ?_
      rcases placedTof_wires_cases _ _ _ i with hi | hi | hi <;>
        rcases placedTof_wires_cases _ _ _ j with hj | hj | hj <;> rw [hi, hj] at heq
      · exact hne (wireA1_injective heq)
      · exact wire_block_ne_A1_A2 u v heq
      · exact wire_block_ne_A1_X u v heq
      · exact wire_block_ne_A1_A2 v u heq.symm
      · exact hne (wireA2_injective heq)
      · exact wire_block_ne_A2_X u v heq
      · exact wire_block_ne_A1_X v u heq.symm
      · exact wire_block_ne_A2_X v u heq.symm
      · exact hne (wireX_injective heq)
    · intro g₁ hg₁ g₂ hg₂ i j heq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg₁
      have hzw : (∃ v : V, g₂.wires j = wireZ v) ∨
          (∃ e : T.edgeSet, g₂.wires j = wireW T hT e) := by
        rcases List.mem_append.mp hg₂ with hg2a | hg2b
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg2a
          rcases placedCNOT_wires_cases _ j with hj | hj
          · exact Or.inl ⟨_, hj⟩
          · exact Or.inr ⟨e, hj⟩
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg2b
          rcases placedCNOT_wires_cases _ j with hj | hj
          · exact Or.inl ⟨_, hj⟩
          · exact Or.inr ⟨e, hj⟩
      rcases placedTof_wires_cases _ _ _ i with hi | hi | hi <;>
        rcases hzw with ⟨v, hj⟩ | ⟨e, hj⟩ <;> rw [hi, hj] at heq
      · exact wire_block_ne_A1_Z u v heq
      · exact wire_block_ne_A1_W T hT u e heq
      · exact wire_block_ne_A2_Z u v heq
      · exact wire_block_ne_A2_W T hT u e heq
      · exact wire_block_ne_X_Z u v heq
      · exact wire_block_ne_X_W T hT u e heq

/-- Layer of `CS` gates between `X_v` and `Z_v` for every `v : V`. -/
private noncomputable def hostCSLayer : QuantumLayer (5 * Fintype.card V - 1) where
  gates := (vertList V).map fun v ↦ placedCS (wireX v) (wireZ v) (wire_block_ne_X_Z v v)
  disjoint := by
    rw [List.pairwise_map]
    refine (vertList_nodup V).imp fun {u v} hne i j heq ↦ ?_
    rcases placedCS_wires_cases _ i with hi | hi <;>
      rcases placedCS_wires_cases _ j with hj | hj <;> rw [hi, hj] at heq
    · exact hne (wireX_injective heq)
    · exact wire_block_ne_X_Z u v heq
    · exact wire_block_ne_X_Z v u heq.symm
    · exact hne (wireZ_injective heq)

/-- Final layer of Hadamard gates on `Z_v` for every `v : V`. -/
private noncomputable def hostFinalHLayer : QuantumLayer (5 * Fintype.card V - 1) where
  gates := ((vertList V).map wireZ).map placedH
  disjoint := List.pairwise_map.mpr
    (((vertList_nodup V).map wireZ_injective).imp fun h i j ↦ by
      rw [placedH_wires_eq, placedH_wires_eq]; exact h)

/-- Empty identity layer used to pad depth from `Δ + 3` to exact `2 Δ + 1` when `Δ > 2`. -/
private def emptyLayer (n : ℕ) : QuantumLayer n where
  gates := []
  disjoint := List.Pairwise.nil

/-- Unpadded layered quantum circuit for `dHost T` of exact depth `Δ + 3 ≤ 2 Δ + 1`. -/
noncomputable def hostCircuitUnpadded (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    LayeredQuantumCircuit (5 * Fintype.card V - 1) :=
  let hex := exists_edgeColoring_of_isAcyclic T hT.isAcyclic hdeg
  let col := hex.choose
  let hcol := hex.choose_spec
  let remUT : List (QuantumLayer (5 * Fintype.card V - 1)) :=
    (List.finRange (Δ - 1)).map fun k ↦
      ⟨hostUTGates T hT col ⟨k.1 + 1, by omega⟩,
       hostUTGates_disjoint T hT hΔ col hcol ⟨k.1 + 1, by omega⟩⟩
  ⟨[hostInitHLayer, hostTofAndUT0Layer T hT hΔ col hcol] ++ remUT ++
    [hostCSLayer, hostFinalHLayer]⟩

/-- The `prop:qnc0` layered quantum circuit for `dHost T` of exact depth `2 Δ + 1`, using only
`{H, CS, CNOT, Tof}`, with Hadamards strictly in the first and last layers (`FH_2`). -/
noncomputable def hostCircuit (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    LayeredQuantumCircuit (5 * Fintype.card V - 1) :=
  let hex := exists_edgeColoring_of_isAcyclic T hT.isAcyclic hdeg
  let col := hex.choose
  let hcol := hex.choose_spec
  let remUT : List (QuantumLayer (5 * Fintype.card V - 1)) :=
    (List.finRange (Δ - 1)).map fun k ↦
      ⟨hostUTGates T hT col ⟨k.1 + 1, by omega⟩,
       hostUTGates_disjoint T hT hΔ col hcol ⟨k.1 + 1, by omega⟩⟩
  let pad : List (QuantumLayer (5 * Fintype.card V - 1)) :=
    List.replicate (Δ - 2) (emptyLayer (5 * Fintype.card V - 1))
  ⟨[hostInitHLayer, hostTofAndUT0Layer T hT hΔ col hcol] ++ remUT ++
    [hostCSLayer] ++ pad ++ [hostFinalHLayer]⟩

theorem hostCircuitUnpadded_depth (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    (hostCircuitUnpadded T hT Δ hΔ hdeg).depth = Δ + 3 := by
  rw [LayeredQuantumCircuit.depth_eq]
  simp [hostCircuitUnpadded]
  omega

theorem hostCircuit_depth (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    (hostCircuit T hT Δ hΔ hdeg).depth = 2 * Δ + 1 := by
  rw [LayeredQuantumCircuit.depth_eq]
  simp [hostCircuit]
  omega

private theorem hostCircuit_toCircuit_eq_unpadded (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    (hostCircuit T hT Δ hΔ hdeg).toCircuit = (hostCircuitUnpadded T hT Δ hΔ hdeg).toCircuit := by
  simp only [LayeredQuantumCircuit.toCircuit_eq, hostCircuit, hostCircuitUnpadded,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hpad : (List.replicate (Δ - 2) (emptyLayer (5 * Fintype.card V - 1))).flatMap
      QuantumLayer.gates = [] := by
    induction (Δ - 2) with
    | zero => rfl
    | succ k _ => simp [List.replicate_succ, emptyLayer]
  rw [hpad, List.append_nil, List.append_assoc]

/-- Classification of every gate occurring in `hostCircuit T hT Δ hΔ hdeg` (used for both
gate-set membership and 2D geometric locality). -/
theorem mem_hostCircuit_toCircuit_iff (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ)
    {g : PlacedGate (5 * Fintype.card V - 1)}
    (hg : g ∈ (hostCircuit T hT Δ hΔ hdeg).toCircuit) :
    (∃ a, g = placedH a) ∨
    (∃ v : V, g = placedTof (wireA1 v) (wireA2 v) (wireX v)
      (wire_block_ne_A1_A2 v v) (wire_block_ne_A1_X v v) (wire_block_ne_A2_X v v)) ∨
    (∃ (e : T.edgeSet) (u : V), u ∈ (e : Sym2 V) ∧
      g = placedCNOT (wireZ u) (wireW T hT e) (wire_block_ne_Z_W T hT u e)) ∨
    (∃ v : V, g = placedCS (wireX v) (wireZ v) (wire_block_ne_X_Z v v)) := by
  rw [hostCircuit_toCircuit_eq_unpadded, LayeredQuantumCircuit.toCircuit_eq,
    hostCircuitUnpadded] at hg
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨L, hL, hgL⟩ := hg
  rcases hL with ((rfl | rfl) | hrem) | (rfl | rfl)
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hgL; exact Or.inl ⟨a, rfl⟩
  · rcases List.mem_append.mp hgL with htof | hut
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp htof; exact Or.inr (Or.inl ⟨v, rfl⟩)
    · rcases List.mem_append.mp hut with h1 | h2
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1
        exact Or.inr (Or.inr (Or.inl ⟨e, _, orientEdge_fst_mem T hT e, rfl⟩))
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2
        exact Or.inr (Or.inr (Or.inl ⟨e, _, orientEdge_snd_mem T hT e, rfl⟩))
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrem
    rcases List.mem_append.mp hgL with h1 | h2
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1
      exact Or.inr (Or.inr (Or.inl ⟨e, _, orientEdge_fst_mem T hT e, rfl⟩))
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2
      exact Or.inr (Or.inr (Or.inl ⟨e, _, orientEdge_snd_mem T hT e, rfl⟩))
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hgL; exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hgL; exact Or.inl ⟨a, rfl⟩

theorem hostCircuit_isOver (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    (hostCircuit T hT Δ hΔ hdeg).IsOver paperGateSet := by
  rw [LayeredQuantumCircuit.isOver_iff]
  intro g hg
  rcases mem_hostCircuit_toCircuit_iff T hT Δ hΔ hdeg hg with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact placedH_mem_paperGateSet _
  · exact placedTof_mem_paperGateSet ..
  · exact placedCNOT_mem_paperGateSet ..
  · exact placedCS_mem_paperGateSet ..

theorem hostCircuit_arityAtMost (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    (hostCircuit T hT Δ hΔ hdeg).ArityAtMost 3 := by
  rw [LayeredQuantumCircuit.arityAtMost_iff]
  intro g hg
  rcases mem_hostCircuit_toCircuit_iff T hT Δ hΔ hdeg hg with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp

private theorem gate_ne_hadamard_of_arity_ne_one {n : ℕ} (g : PlacedGate n) (h : g.arity ≠ 1) :
    (⟨g.arity, g.gate⟩ : Σ m, Gate m) ≠ ⟨1, Gate.hadamard⟩ := fun heq ↦
  h (congrArg Sigma.fst heq)

theorem hostCircuit_isFH2 (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    (hostCircuit T hT Δ hΔ hdeg).IsFourierHierarchy2 := by
  rw [LayeredQuantumCircuit.isFourierHierarchy2_iff]
  intro k hk hk0 hklast g hg
  have hlen : (hostCircuit T hT Δ hΔ hdeg).layers.length = 2 * Δ + 1 := by
    rw [← LayeredQuantumCircuit.depth_eq]; exact hostCircuit_depth T hT Δ hΔ hdeg
  refine gate_ne_hadamard_of_arity_ne_one g ?_
  let hex := exists_edgeColoring_of_isAcyclic T hT.isAcyclic hdeg
  let col := hex.choose
  let hcol := hex.choose_spec
  let remUT : List (QuantumLayer (5 * Fintype.card V - 1)) :=
    (List.finRange (Δ - 1)).map fun k' ↦
      ⟨hostUTGates T hT col ⟨k'.1 + 1, by omega⟩,
       hostUTGates_disjoint T hT hΔ col hcol ⟨k'.1 + 1, by omega⟩⟩
  let pad := List.replicate (Δ - 2) (emptyLayer (5 * Fintype.card V - 1))
  let Lmid := [hostTofAndUT0Layer T hT hΔ col hcol] ++ remUT ++ [hostCSLayer] ++ pad
  have hLmid_len : Lmid.length = 2 * Δ - 1 := by simp [Lmid, remUT, pad]; omega
  have hlayers : (hostCircuit T hT Δ hΔ hdeg).layers =
      ([hostInitHLayer] ++ Lmid) ++ [hostFinalHLayer] := by
    simp [hostCircuit, Lmid, remUT, pad, col]
  have hlt1 : k < ([hostInitHLayer] ++ Lmid).length := by simp [hLmid_len]; omega
  have hlt2 : k - 1 < Lmid.length := by omega
  have hget : ((hostCircuit T hT Δ hΔ hdeg).layers[k]'hk) = Lmid[k - 1]'hlt2 := by
    calc ((hostCircuit T hT Δ hΔ hdeg).layers[k]'hk)
        = (([hostInitHLayer] ++ Lmid) ++ [hostFinalHLayer])[k]'(by rwa [← hlayers]) := by
          simp only [hlayers]
      _ = ([hostInitHLayer] ++ Lmid)[k]'hlt1 := List.getElem_append_left hlt1
      _ = Lmid[k - 1]'hlt2 := List.getElem_append_right (by simp; omega)
  have hmem : Lmid[k - 1]'hlt2 ∈ Lmid := List.getElem_mem hlt2
  rw [hget] at hg
  simp only [Lmid, remUT, pad, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_replicate] at hmem
  rcases hmem with ((heq | ⟨_, _, heq⟩) | heq) | ⟨_, heq⟩
  · rw [heq] at hg
    rcases List.mem_append.mp hg with htof | hut
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htof; simp
    · rcases List.mem_append.mp hut with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp
  · rw [← heq] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp
  · rw [heq] at hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
  · rw [heq] at hg; simp [emptyLayer] at hg

/-- Evaluate the Toffoli list `hostTofGates` on `|0_X, z_Z, 0_W, a1_A1, a2_A2⟩`. -/
private theorem eval_hostTofGates (T : SimpleGraph V) (hT : T.IsTree)
    (z a1 a2 : V → Bool) :
    Circuit.eval (hostTofGates (V := V))
        (ket (packHostState T hT (fun _ ↦ false) z (fun _ ↦ false) a1 a2)) =
      ket (packHostState T hT (fun v ↦ a1 v && a2 v) z (fun _ ↦ false) a1 a2) := by
  classical
  suffices ∀ (L : List V) (_hL : L.Nodup) (x : V → Bool),
      Circuit.eval (L.map fun v ↦
          placedTof (wireA1 v) (wireA2 v) (wireX v)
            (wire_block_ne_A1_A2 v v) (wire_block_ne_A1_X v v) (wire_block_ne_A2_X v v))
        (ket (packHostState T hT x z (fun _ ↦ false) a1 a2)) =
      ket (packHostState T hT (fun v ↦ if v ∈ L then x v ^^ (a1 v && a2 v) else x v)
        z (fun _ ↦ false) a1 a2) by
    have h := this (vertList V) (vertList_nodup V) (fun _ ↦ false)
    rw [hostTofGates, h]
    congr 2
    funext v
    simp [mem_vertList]
  intro L
  induction L with
  | nil => intro _ x; simp
  | cons u L ih =>
    intro hL x
    obtain ⟨huL, hL'⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, Circuit.eval_cons, eval_placedTof_ket]
    have hupd :
        Function.update (packHostState T hT x z (fun _ ↦ false) a1 a2) (wireX u)
          (packHostState T hT x z (fun _ ↦ false) a1 a2 (wireX u) ^^
            (packHostState T hT x z (fun _ ↦ false) a1 a2 (wireA1 u) &&
              packHostState T hT x z (fun _ ↦ false) a1 a2 (wireA2 u))) =
        packHostState T hT (Function.update x u (x u ^^ (a1 u && a2 u)))
          z (fun _ ↦ false) a1 a2 := by
      rw [packHostState_wireX, packHostState_wireA1, packHostState_wireA2]
      apply (fullHostEquiv T hT).injective
      refine Prod.ext (Prod.ext (funext fun v ↦ ?_)
        (Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_)))
        (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
      · dsimp [fullHostEquiv]; rw [packHostState_wireX]
        by_cases hvu : v = u
        · subst hvu; simp
        · rw [Function.update_of_ne (fun h ↦ hvu (wireX_injective h)),
            Function.update_of_ne hvu, packHostState_wireX]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_X_Z u v).symm, packHostState_wireZ,
          packHostState_wireZ]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_X_W T hT u e).symm, packHostState_wireW,
          packHostState_wireW]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_A1_X v u), packHostState_wireA1,
          packHostState_wireA1]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_A2_X v u), packHostState_wireA2,
          packHostState_wireA2]
    rw [hupd, ih hL']; congr 2; funext v
    by_cases hvu : v = u
    · subst hvu; simp [huL]
    · simp [hvu]

/-- Evaluate any list of CNOT gates `Z_u → W_e` on a packed basis state. -/
private theorem eval_cnotPairs (T : SimpleGraph V) [DecidableEq T.edgeSet] (hT : T.IsTree)
    (x z a1 a2 : V → Bool) (pairs : List (V × T.edgeSet)) (w : T.edgeSet → Bool) :
    Circuit.eval (pairs.map fun p ↦ placedCNOT (wireZ p.1) (wireW T hT p.2)
        (wire_block_ne_Z_W T hT p.1 p.2))
        (ket (packHostState T hT x z w a1 a2)) =
      ket (packHostState T hT x z
        (fun e ↦ pairs.foldl (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) (w e))
        a1 a2) := by
  induction pairs generalizing w with
  | nil => simp
  | cons p pairs ih =>
    rw [List.map_cons, Circuit.eval_cons, eval_placedCNOT_ket]
    have hupd :
        Function.update (packHostState T hT x z w a1 a2) (wireW T hT p.2)
          (packHostState T hT x z w a1 a2 (wireW T hT p.2) ^^
            packHostState T hT x z w a1 a2 (wireZ p.1)) =
        packHostState T hT x z (Function.update w p.2 (w p.2 ^^ z p.1)) a1 a2 := by
      rw [packHostState_wireW, packHostState_wireZ]
      apply (fullHostEquiv T hT).injective
      refine Prod.ext (Prod.ext (funext fun v ↦ ?_)
        (Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_)))
        (Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_))
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_X_W T hT v p.2), packHostState_wireX,
          packHostState_wireX]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_Z_W T hT v p.2), packHostState_wireZ,
          packHostState_wireZ]
      · dsimp [fullHostEquiv]; rw [packHostState_wireW]
        by_cases hep : e = p.2
        · subst hep; simp
        · rw [Function.update_of_ne (fun h ↦ hep (wireW_injective T hT h)),
            Function.update_of_ne hep, packHostState_wireW]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_A1_W T hT v p.2), packHostState_wireA1,
          packHostState_wireA1]
      · dsimp [fullHostEquiv]
        rw [Function.update_of_ne (wire_block_ne_A2_W T hT v p.2), packHostState_wireA2,
          packHostState_wireA2]
    rw [hupd, ih]; congr 2; funext e; simp only [List.foldl_cons]
    by_cases hep : p.2 = e
    · subst hep; simp
    · simp [hep, Function.update_of_ne (Ne.symm hep)]

private theorem foldl_xor_init {α : Type*} (l : List α) (g : α → Bool) (b : Bool) :
    l.foldl (fun acc p ↦ acc ^^ g p) b = (b ^^ l.foldl (fun acc p ↦ acc ^^ g p) false) := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ g p), ih (g p), Bool.xor_assoc]

/-- All `U_T` layers combined XOR both endpoints of every edge `e` onto `W_e`, yielding
`edgeXor T z`. -/
private theorem eval_allUTLayers (T : SimpleGraph V) (hT : T.IsTree) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (col : T.edgeSet → Fin Δ) (x z a1 a2 : V → Bool) :
    Circuit.eval ((List.finRange Δ).flatMap fun ℓ ↦ hostUTGates T hT col ℓ)
        (ket (packHostState T hT x z (fun _ ↦ false) a1 a2)) =
      ket (packHostState T hT x z (edgeXor T z) a1 a2) := by
  classical
  let layerPairs (ℓ : Fin Δ) : List (V × T.edgeSet) :=
    ((edgeList T hT).filter fun e ↦ (col e).1 = ℓ.1).map (fun e ↦ ((orientEdge T hT e).1.1, e)) ++
    ((edgeList T hT).filter fun e ↦ ((col e).1 + 1) % Δ = ℓ.1).map
      (fun e ↦ ((orientEdge T hT e).1.2, e))
  let allPairs : List (V × T.edgeSet) := (List.finRange Δ).flatMap layerPairs
  have hflat : ((List.finRange Δ).flatMap fun ℓ ↦ hostUTGates T hT col ℓ) =
      allPairs.map fun p ↦ placedCNOT (wireZ p.1) (wireW T hT p.2)
        (wire_block_ne_Z_W T hT p.1 p.2) := by
    simp only [allPairs, List.map_flatMap]
    refine List.flatMap_congr fun ℓ _ ↦ ?_
    simp [hostUTGates, layerPairs, List.map_append, List.map_map, Function.comp_def]
  rw [hflat, eval_cnotPairs]; congr 2; funext e
  have hfold_filter_edge (P : T.edgeSet → Bool) (f : T.edgeSet → V) :
      (((edgeList T hT).filter P).map fun e' ↦ (f e', e')).foldl
        (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) false =
      if P e then z (f e) else false := by
    have hstep : ∀ (L : List T.edgeSet) (_ : L.Nodup) (b : Bool),
        (L.map fun e' ↦ (f e', e')).foldl
          (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) b =
        if e ∈ L then b ^^ z (f e) else b := by
      intro L; induction L with
      | nil => intro _ b; simp
      | cons a L ih =>
        intro hnd b; obtain ⟨haL, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.foldl_cons, List.mem_cons]
        by_cases hae : a = e
        · subst hae; simp only [↓reduceIte, true_or]; rw [ih hnd', ite_eq_right haL]
        · simp only [hae, Ne.symm hae, ↓reduceIte, false_or]; exact ih hnd' b
    rw [hstep _ ((edgeList_nodup T hT).filter P) false]; simp [List.mem_filter, mem_edgeList]
  have hfold_flatMap :
      allPairs.foldl (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) false =
        (List.finRange Δ).foldl (fun acc ℓ ↦
          acc ^^ (if (col e).1 = ℓ.1 then z (orientEdge T hT e).1.1 else false) ^^
            (if ((col e).1 + 1) % Δ = ℓ.1 then z (orientEdge T hT e).1.2 else false)) false := by
    suffices ∀ (Ls : List (Fin Δ)) (b : Bool),
        (Ls.flatMap layerPairs).foldl (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) b =
          Ls.foldl (fun acc ℓ ↦
            acc ^^ (if (col e).1 = ℓ.1 then z (orientEdge T hT e).1.1 else false) ^^
              (if ((col e).1 + 1) % Δ = ℓ.1 then z (orientEdge T hT e).1.2 else false)) b from
      this (List.finRange Δ) false
    have hfold_ite (l : List (V × T.edgeSet)) (b : Bool) :
        l.foldl (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) b =
          (b ^^ l.foldl (fun acc p ↦ if p.2 = e then acc ^^ z p.1 else acc) false) := by
      have hrewrite : (fun acc (p : V × T.edgeSet) ↦ if p.2 = e then acc ^^ z p.1 else acc) =
          (fun acc p ↦ acc ^^ (if p.2 = e then z p.1 else false)) := by
        funext acc p; split_ifs <;> simp
      rw [hrewrite]; exact foldl_xor_init l _ b
    intro Ls; induction Ls with
    | nil => intro b; simp
    | cons ℓ Ls ih =>
      intro b; rw [List.flatMap_cons, List.foldl_append, ih, List.foldl_cons]; congr 1
      dsimp only [layerPairs]
      rw [List.foldl_append, hfold_ite, hfold_ite _ b,
        hfold_filter_edge (fun e' ↦ decide ((col e').1 = ℓ.1)),
        hfold_filter_edge (fun e' ↦ decide (((col e').1 + 1) % Δ = ℓ.1))]
      simp
  rw [hfold_flatMap]
  have hsingle (k : Fin Δ) (val : Bool) :
      ∀ (Ls : List (Fin Δ)) (_ : Ls.Nodup) (b : Bool),
        Ls.foldl (fun acc ℓ ↦ acc ^^ (if k.1 = ℓ.1 then val else false)) b =
          if k ∈ Ls then b ^^ val else b := by
    intro Ls; induction Ls with
    | nil => intro _ b; simp
    | cons ℓ Ls ih =>
      intro hnd b; obtain ⟨hℓLs, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hk : k = ℓ
      · subst hk; simp only [↓reduceIte, true_or]; rw [ih hnd', ite_eq_right hℓLs]
      · have hkne : k.1 ≠ ℓ.1 := fun h ↦ hk (Fin.ext h)
        simp only [hkne, ↓reduceIte, Bool.xor_false, hk, false_or]; exact ih hnd' b
  have hsplit_fold (Ls : List (Fin Δ)) (f₁ f₂ : Fin Δ → Bool) (b : Bool) :
      Ls.foldl (fun acc ℓ ↦ acc ^^ f₁ ℓ ^^ f₂ ℓ) b =
        (b ^^ Ls.foldl (fun acc ℓ ↦ acc ^^ f₁ ℓ) false ^^
          Ls.foldl (fun acc ℓ ↦ acc ^^ f₂ ℓ) false) := by
    induction Ls generalizing b with
    | nil => simp
    | cons ℓ Ls ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (b ^^ f₁ ℓ ^^ f₂ ℓ), foldl_xor_init Ls f₁ (f₁ ℓ), foldl_xor_init Ls f₂ (f₂ ℓ)]
      cases b <;> cases f₁ ℓ <;> cases f₂ ℓ <;>
        cases Ls.foldl (fun acc x ↦ acc ^^ f₁ x) false <;>
        cases Ls.foldl (fun acc x ↦ acc ^^ f₂ x) false <;> rfl
  rw [hsplit_fold,
    hsingle (col e) (z (orientEdge T hT e).1.1) _ (List.nodup_finRange Δ) false,
    hsingle ⟨((col e).1 + 1) % Δ, Nat.mod_lt _ (by omega)⟩ (z (orientEdge T hT e).1.2)
      _ (List.nodup_finRange Δ) false]
  simp only [List.mem_finRange, ↓reduceIte, Bool.false_xor]
  have heq_e : e = ⟨s((orientEdge T hT e).1.1, (orientEdge T hT e).1.2),
      (orientEdge T hT e).2.1⟩ := Subtype.ext (orientEdge T hT e).2.2.1.symm
  conv_rhs => rw [heq_e]
  rw [edgeXor_mk]

omit [Nonempty V] in
/-- Evaluate the `CS` layer on a packed basis state. -/
private theorem eval_hostCSLayer (T : SimpleGraph V) (hT : T.IsTree)
    (x z : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) :
    Circuit.eval (hostCSLayer (V := V)).gates (ket (packHostState T hT x z w a1 a2)) =
      Complex.I ^ innerWeight x z • ket (packHostState T hT x z w a1 a2) := by
  classical
  suffices ∀ (L : List V) (_hL : L.Nodup),
      Circuit.eval (L.map fun v ↦ placedCS (wireX v) (wireZ v) (wire_block_ne_X_Z v v))
        (ket (packHostState T hT x z w a1 a2)) =
      Complex.I ^ (L.countP fun v ↦ x v && z v) • ket (packHostState T hT x z w a1 a2) by
    have h := this (vertList V) (vertList_nodup V)
    rw [hostCSLayer, h]
    congr 2
    rw [innerWeight_eq_sum, List.countP_eq_length_filter]
    have hcard : ((vertList V).filter fun v ↦ x v && z v).length =
        (Finset.univ.filter fun v : V ↦ (x v && z v) = true).card := by
      rw [← List.toFinset_card_of_nodup ((vertList_nodup V).filter _)]
      congr 1; ext v; simp [mem_vertList]
    rw [hcard, Finset.card_filter]
  intro L
  induction L with
  | nil => intro _; simp
  | cons u L ih =>
    intro hnd
    rw [List.map_cons, Circuit.eval_cons, eval_placedCS_ket, packHostState_wireX,
      packHostState_wireZ, map_smul, ih (List.nodup_cons.mp hnd).2, smul_smul, List.countP_cons]
    cases x u && z u <;> simp [pow_succ, mul_comm]

omit [Nonempty V] in
/-- Helper: number of ancilla pairs `(a1, a2)` with `a1 && a2 = x` is `3 ^ (|V| - |x|)`. -/
private theorem card_ancilla_and_eq [DecidableEq V] (x : V → Bool) :
    ((Finset.univ : Finset ((V → Bool) × (V → Bool))).filter
      fun p ↦ (fun v ↦ p.1 v && p.2 v) = x).card =
      3 ^ (Fintype.card V - hammingWeight x) := by
  have heq : ((Finset.univ : Finset ((V → Bool) × (V → Bool))).filter
        fun p ↦ (fun v ↦ p.1 v && p.2 v) = x).card =
      ∏ v : V, ((Finset.univ : Finset (Bool × Bool)).filter fun b ↦ (b.1 && b.2) = x v).card := by
    let e : ((V → Bool) × (V → Bool)) ≃ (V → Bool × Bool) :=
      ⟨fun p v ↦ (p.1 v, p.2 v), fun f ↦ (fun v ↦ (f v).1, fun v ↦ (f v).2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_piFinset]
    refine Finset.card_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun f hf ↦ ⟨e.symm f, ?_, e.apply_symm_apply f⟩)
    · exact Fintype.mem_piFinset.mpr fun v ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hp).2 v⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        funext fun v ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf v)).2⟩
  rw [heq]
  have hcoord (v : V) :
      ((Finset.univ : Finset (Bool × Bool)).filter fun b ↦ (b.1 && b.2) = x v).card =
        if x v then 1 else 3 := by cases x v <;> decide
  simp_rw [hcoord]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V ↦ x v = true)]
  have h1 : ∏ v ∈ Finset.univ.filter (fun v : V ↦ x v = true), (if x v then 1 else 3) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  have h2 : ∏ v ∈ Finset.univ.filter (fun v : V ↦ ¬x v = true), (if x v then 1 else 3) =
      3 ^ (Fintype.card V - hammingWeight x) := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ 3) fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2],
      Finset.prod_const]
    congr 1
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ x v = true)
    rw [Finset.card_univ] at hsum
    have hwt : (Finset.univ.filter fun v : V ↦ x v = true).card = hammingWeight x := by
      rw [hammingWeight_eq_sum, Finset.card_filter]
    omega
  rw [h1, one_mul, h2]

omit [Nonempty V] in
/-- Squared modulus of `i^⟨x,z₀⟩ (-1)^⟨y,z₀⟩ + i^⟨x,¬z₀⟩ (-1)^⟨y,¬z₀⟩`. -/
private theorem norm_sq_two_term_interference (x y z₀ : V → Bool) :
    ‖Complex.I ^ innerWeight x z₀ * (-1 : ℂ) ^ innerWeight y z₀ +
      Complex.I ^ innerWeight x (fun v ↦ !z₀ v) * (-1 : ℂ) ^ innerWeight y (fun v ↦ !z₀ v)‖ ^ 2 =
      if Odd (hammingWeight x) then (2 : ℝ)
      else if parityBool y = decide ((innerWeight z₀ x + hammingWeight x / 2) % 2 = 1) then 4
      else 0 := by
  set a : ℂ := Complex.I ^ innerWeight x z₀ * (-1 : ℂ) ^ innerWeight y z₀
  set b : ℂ := Complex.I ^ innerWeight x (fun v ↦ !z₀ v) *
      (-1 : ℂ) ^ innerWeight y (fun v ↦ !z₀ v)
  have ha_norm : ‖a‖ = 1 := by simp [a]
  have ha_ne : a ≠ 0 := by intro h; rw [h, norm_zero] at ha_norm; norm_num at ha_norm
  have hfactor : ‖a + b‖ ^ 2 = ‖1 + b * a⁻¹‖ ^ 2 := by
    have : a + b = (1 + b * a⁻¹) * a := by field_simp
    rw [this, norm_mul, ha_norm, mul_one]
  rw [hfactor]
  have hIx : innerWeight x (fun v ↦ !z₀ v) + innerWeight x z₀ = hammingWeight x :=
    innerWeight_not_right x z₀
  have hIy : innerWeight y (fun v ↦ !z₀ v) + innerWeight y z₀ = hammingWeight y :=
    innerWeight_not_right y z₀
  have hratio : b * a⁻¹ =
      Complex.I ^ (hammingWeight x : ℤ) * (-1 : ℂ) ^ (innerWeight x z₀ + hammingWeight y) := by
    have hneg1_inv : ((-1 : ℂ) ^ innerWeight y z₀)⁻¹ = (-1 : ℂ) ^ innerWeight y z₀ := by
      rw [← inv_pow, inv_neg, inv_one]
    have hIpow : Complex.I ^ innerWeight x (fun v ↦ !z₀ v) * (Complex.I ^ innerWeight x z₀)⁻¹ =
        Complex.I ^ (hammingWeight x : ℤ) * (-1 : ℂ) ^ innerWeight x z₀ := by
      rw [← zpow_natCast Complex.I (innerWeight x (fun v ↦ !z₀ v)),
        ← zpow_natCast Complex.I (innerWeight x z₀), ← div_eq_mul_inv,
        ← zpow_sub₀ Complex.I_ne_zero]
      have hsub : (innerWeight x (fun v ↦ !z₀ v) : ℤ) - (innerWeight x z₀ : ℤ) =
          (hammingWeight x : ℤ) - 2 * (innerWeight x z₀ : ℤ) := by omega
      rw [hsub, zpow_sub₀ Complex.I_ne_zero, zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by
        norm_num, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      have : ((-1 : ℂ) ^ innerWeight x z₀)⁻¹ = (-1 : ℂ) ^ innerWeight x z₀ := by
        rw [← inv_pow, inv_neg, inv_one]
      rw [this]
    have hneg1 : (-1 : ℂ) ^ innerWeight y (fun v ↦ !z₀ v) * ((-1 : ℂ) ^ innerWeight y z₀)⁻¹ =
        (-1 : ℂ) ^ hammingWeight y := by
      rw [hneg1_inv, ← pow_add, hIy]
    calc b * a⁻¹
        = (Complex.I ^ innerWeight x (fun v ↦ !z₀ v) * (Complex.I ^ innerWeight x z₀)⁻¹) *
            ((-1 : ℂ) ^ innerWeight y (fun v ↦ !z₀ v) * ((-1 : ℂ) ^ innerWeight y z₀)⁻¹) := by
          dsimp only [a, b]; rw [mul_inv]; ring
      _ = (Complex.I ^ (hammingWeight x : ℤ) * (-1 : ℂ) ^ innerWeight x z₀) *
            (-1 : ℂ) ^ hammingWeight y := by rw [hIpow, hneg1]
      _ = Complex.I ^ (hammingWeight x : ℤ) * (-1 : ℂ) ^ (innerWeight x z₀ + hammingWeight y) := by
          rw [pow_add]; ring
  rw [hratio, zpow_natCast]
  by_cases hodd : Odd (hammingWeight x)
  · rw [ite_eq_left hodd]
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_add, pow_mul, Complex.I_sq, pow_one, mul_assoc, mul_comm Complex.I, ← mul_assoc,
      ← pow_add]
    rcases Nat.even_or_odd (k + (innerWeight x z₀ + hammingWeight y)) with hE | hO
    · rw [Even.neg_one_pow hE, one_mul, Complex.sq_norm, Complex.normSq_apply]
      norm_num
    · rw [Odd.neg_one_pow hO, neg_one_mul, Complex.sq_norm, Complex.normSq_apply]
      norm_num
  · rw [ite_eq_right hodd]
    have heven : Even (hammingWeight x) := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := heven
    have hdiv : hammingWeight x / 2 = k := by omega
    rw [hdiv, hk, ← two_mul, pow_mul, Complex.I_sq, ← pow_add, innerWeight_comm z₀ x]
    have hiff : parityBool y = decide ((innerWeight x z₀ + k) % 2 = 1) ↔
        Even (k + (innerWeight x z₀ + hammingWeight y)) := by
      cases hp : parityBool y
      · rw [parityBool_eq_false_iff] at hp
        rw [eq_comm, decide_eq_false_iff_not, Nat.even_iff]
        omega
      · rw [parityBool_eq_true_iff] at hp
        rw [eq_comm, decide_eq_true_iff, Nat.even_iff]
        omega
    by_cases hmatch : parityBool y = decide ((innerWeight x z₀ + k) % 2 = 1)
    · rw [ite_eq_left hmatch, Even.neg_one_pow (hiff.mp hmatch)]
      norm_num
    · rw [ite_eq_right hmatch, Odd.neg_one_pow (Nat.not_even_iff_odd.mp (mt hiff.mpr hmatch))]
      norm_num

/-- **Proposition 4.1 (`prop:qnc0`)**: for any finite tree `T = (V, E)` of maximum degree `≤ Δ`
(`Δ ≥ 2`), `hostCircuit T hT Δ hΔ hdeg` has depth `2 Δ + 1`, uses only `{H, CS, CNOT, Tof}`,
applies Hadamards only in the first and last layers (`FH_2`), and measuring `C |0^{5|V| - 1}⟩`
in the computational basis produces `dHost T` as the exact marginal distribution of the first
`3 |V| - 1` qubits. -/
theorem prop_qnc0 [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ v : V, T.degree v ≤ Δ) :
    let C := hostCircuit T hT Δ hΔ hdeg
    C.depth = 2 * Δ + 1 ∧
    C.IsOver paperGateSet ∧
    C.ArityAtMost 3 ∧
    C.IsFourierHierarchy2 ∧
    (C.sampleZero.map (hostOutputEquiv T hT ∘ firstHostCoords (Fintype.card V))) = dHost T := by
  classical
  dsimp only
  refine ⟨hostCircuit_depth T hT Δ hΔ hdeg, hostCircuit_isOver T hT Δ hΔ hdeg,
    hostCircuit_arityAtMost T hT Δ hΔ hdeg, hostCircuit_isFH2 T hT Δ hΔ hdeg, ?_⟩
  set n := Fintype.card V
  set C := hostCircuit T hT Δ hΔ hdeg with hC_def
  have hn : 1 ≤ n := Fintype.card_pos
  let hex := exists_edgeColoring_of_isAcyclic T hT.isAcyclic hdeg
  let col := hex.choose
  have hC_split : C.toCircuit =
      hostInitHLayer.gates ++
      hostTofGates ++
      ((List.finRange Δ).flatMap fun ℓ ↦ hostUTGates T hT col ℓ) ++
      hostCSLayer.gates ++
      hostFinalHLayer.gates := by
    rw [hC_def, hostCircuit_toCircuit_eq_unpadded, LayeredQuantumCircuit.toCircuit_eq,
      hostCircuitUnpadded]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hostTofAndUT0Layer]
    have hrange : List.finRange Δ =
        ⟨0, by omega⟩ ::
          (List.finRange (Δ - 1)).map (fun k : Fin (Δ - 1) ↦ ⟨k.1 + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        cases i with
        | zero => simp
        | succ i => simp
    rw [hrange, List.flatMap_cons]
    simp only [List.flatMap_map, List.append_assoc, col]
  have hH_init :
      Circuit.eval hostInitHLayer.gates (ket (fun _ : Fin (5 * n - 1) ↦ false)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) •
          ∑ z : V → Bool, ∑ a1 : V → Bool, ∑ a2 : V → Bool,
            ket (packHostState T hT (fun _ ↦ false) z (fun _ ↦ false) a1 a2) := by
    have hlen : ((vertList V).map wireA1 ++ (vertList V).map wireA2 ++
        (vertList V).map wireZ).length = 3 * n := by
      simp [vertList, n]; ring
    rw [hostInitHLayer, eval_hadamardList_ket _ hostInitHWires_nodup, hlen]
    congr 1
    rw [← Fintype.sum_equiv (fullHostEquiv T hT).symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    have hpred (x z : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) :
        (∀ j, j ∉ ((vertList V).map wireA1 ++ (vertList V).map wireA2 ++
            (vertList V).map wireZ) →
          packHostState T hT x z w a1 a2 j = false) ↔
        (x = (fun _ ↦ false) ∧ w = (fun _ ↦ false)) := by
      constructor
      · intro h
        refine ⟨funext fun v ↦ ?_, funext fun e ↦ ?_⟩
        · rw [← packHostState_wireX T hT x z w a1 a2 v]
          refine h (wireX v) ?_
          simp only [List.mem_append, List.mem_map, not_or]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rintro ⟨u, _, hu⟩; exact wire_block_ne_A1_X u v hu
          · rintro ⟨u, _, hu⟩; exact wire_block_ne_A2_X u v hu
          · rintro ⟨u, _, hu⟩; exact wire_block_ne_X_Z v u hu.symm
        · rw [← packHostState_wireW T hT x z w a1 a2 e]
          refine h (wireW T hT e) ?_
          simp only [List.mem_append, List.mem_map, not_or]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rintro ⟨u, _, hu⟩; exact wire_block_ne_A1_W T hT u e hu
          · rintro ⟨u, _, hu⟩; exact wire_block_ne_A2_W T hT u e hu
          · rintro ⟨u, _, hu⟩; exact wire_block_ne_Z_W T hT u e hu
      · rintro ⟨rfl, rfl⟩ j hj
        dsimp only [packHostState]
        split_ifs with h1 h2 h3 h4
        · rfl
        · exfalso; apply hj
          refine List.mem_append_right _ (List.mem_map.mpr
            ⟨(Fintype.equivFin V).symm ⟨j.1 - Fintype.card V, by omega⟩, mem_vertList V _, ?_⟩)
          apply Fin.ext; rw [wireZ_val, Equiv.apply_symm_apply]; dsimp; omega
        · rfl
        · exfalso; apply hj
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
            ⟨(Fintype.equivFin V).symm ⟨j.1 - (3 * Fintype.card V - 1), by omega⟩,
              mem_vertList V _, ?_⟩))
          apply Fin.ext; rw [wireA1_val, Equiv.apply_symm_apply]; dsimp; omega
        · exfalso; apply hj
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
            ⟨(Fintype.equivFin V).symm ⟨j.1 - (4 * Fintype.card V - 1), by have := j.2; omega⟩,
              mem_vertList V _, ?_⟩))
          apply Fin.ext; rw [wireA2_val, Equiv.apply_symm_apply]; dsimp; omega
    simp only [fullHostEquiv, Equiv.coe_fn_symm_mk, Bool.false_and, List.countP_false]
    simp_rw [hpred]
    rw [Finset.sum_eq_single (fun _ : V ↦ false)]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (fun _ : T.edgeSet ↦ false)]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hamp (x y : V → Bool) (w : T.edgeSet → Bool) (a1 a2 : V → Bool) :
      (Circuit.run C.toCircuit (fun _ ↦ false)).ofLp (packHostState T hT x y w a1 a2) =
        if (fun v ↦ a1 v && a2 v) = x then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (4 * n) *
            ∑ z : V → Bool,
              if edgeXor T z = w then
                Complex.I ^ innerWeight x z * (-1 : ℂ) ^ innerWeight y z
              else 0
        else 0 := by
    rw [Circuit.run, hC_split, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      Circuit.eval_append, hH_init]
    have hstage234 :
        Circuit.eval hostCSLayer.gates
          (Circuit.eval ((List.finRange Δ).flatMap fun ℓ ↦ hostUTGates T hT col ℓ)
            (Circuit.eval hostTofGates
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) •
                ∑ z : V → Bool, ∑ a1' : V → Bool, ∑ a2' : V → Bool,
                  ket (packHostState T hT (fun _ ↦ false) z (fun _ ↦ false) a1' a2')))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) •
          ∑ z : V → Bool, ∑ a1' : V → Bool, ∑ a2' : V → Bool,
            Complex.I ^ innerWeight (fun v ↦ a1' v && a2' v) z •
              ket (packHostState T hT (fun v ↦ a1' v && a2' v) z (edgeXor T z) a1' a2') := by
      simp only [map_smul, map_sum, eval_hostTofGates, eval_allUTLayers T hT hΔ col,
        eval_hostCSLayer]
    rw [hstage234]
    have hfinalH_ket (x' z' : V → Bool) (w' : T.edgeSet → Bool) (a1' a2' : V → Bool) :
        (Circuit.eval hostFinalHLayer.gates
            (ket (packHostState T hT x' z' w' a1' a2'))).ofLp
          (packHostState T hT x y w a1 a2) =
        if x' = x ∧ w' = w ∧ a1' = a1 ∧ a2' = a2 then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ innerWeight y z'
        else 0 := by
      have hndZ : ((vertList V).map wireZ).Nodup := (vertList_nodup V).map wireZ_injective
      have hlenZ : ((vertList V).map wireZ).length = n := by simp [vertList, n]
      rw [hostFinalHLayer, eval_hadamardList_ket _ hndZ, hlenZ]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, ket_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hoff_iff :
          (∀ j, j ∉ (vertList V).map wireZ →
            packHostState T hT x y w a1 a2 j = packHostState T hT x' z' w' a1' a2' j) ↔
          (x' = x ∧ w' = w ∧ a1' = a1 ∧ a2' = a2) := by
        constructor
        · intro h
          refine ⟨funext fun v ↦ ?_, funext fun e ↦ ?_, funext fun v ↦ ?_, funext fun v ↦ ?_⟩
          · have hv := h (wireX v) (by simpa using fun u _ ↦ (wire_block_ne_X_Z v u).symm)
            rw [packHostState_wireX, packHostState_wireX] at hv; exact hv.symm
          · have he := h (wireW T hT e) (by simpa using fun u _ ↦ wire_block_ne_Z_W T hT u e)
            rw [packHostState_wireW, packHostState_wireW] at he; exact he.symm
          · have hv := h (wireA1 v) (by simpa using fun u _ ↦ (wire_block_ne_A1_Z v u).symm)
            rw [packHostState_wireA1, packHostState_wireA1] at hv; exact hv.symm
          · have hv := h (wireA2 v) (by simpa using fun u _ ↦ (wire_block_ne_A2_Z v u).symm)
            rw [packHostState_wireA2, packHostState_wireA2] at hv; exact hv.symm
        · rintro ⟨rfl, rfl, rfl, rfl⟩ j hj
          dsimp only [packHostState]
          split_ifs with h1 h2 h3 h4 <;> try rfl
          exfalso; apply hj
          refine List.mem_map.mpr ⟨(Fintype.equivFin V).symm ⟨j.1 - n, by omega⟩,
            mem_vertList V _, ?_⟩
          apply Fin.ext; rw [wireZ_val, Equiv.apply_symm_apply]; dsimp; omega
      rw [if_congr hoff_iff rfl rfl]
      split_ifs
      · congr 2
        rw [List.countP_map, innerWeight_eq_sum]
        have hcongr : (vertList V).countP
            (fun v ↦ packHostState T hT x' z' w' a1' a2' (wireZ v) &&
              packHostState T hT x y w a1 a2 (wireZ v)) =
            (vertList V).countP (fun v ↦ y v && z' v) :=
          List.countP_congr fun v _ ↦ by
            rw [packHostState_wireZ, packHostState_wireZ, Bool.and_comm]
        change (vertList V).countP
            (fun v ↦ packHostState T hT x' z' w' a1' a2' (wireZ v) &&
              packHostState T hT x y w a1 a2 (wireZ v)) = _
        rw [hcongr, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
          ((vertList_nodup V).filter _)]
        rw [show ((vertList V).filter fun v ↦ y v && z' v).toFinset =
            Finset.univ.filter (fun v : V ↦ (y v && z' v) = true) by ext v; simp [mem_vertList],
          Finset.card_filter]
      · simp
    simp only [map_smul, map_sum, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hfinalH_ket]
    have hinner (z : V → Bool) :
        (∑ a1' : V → Bool, ∑ a2' : V → Bool,
          Complex.I ^ innerWeight (fun v ↦ a1' v && a2' v) z *
            if (fun v ↦ a1' v && a2' v) = x ∧ edgeXor T z = w ∧ a1' = a1 ∧ a2' = a2 then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ innerWeight y z
            else 0) =
        if (fun v ↦ a1 v && a2 v) = x ∧ edgeXor T z = w then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            (Complex.I ^ innerWeight x z * (-1 : ℂ) ^ innerWeight y z)
        else 0 := by
      rw [Finset.sum_eq_single a1 (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single a2 (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hxw : (fun v ↦ a1 v && a2 v) = x ∧ edgeXor T z = w
      · rw [ite_eq_left ⟨hxw.1, hxw.2, rfl, rfl⟩, ite_eq_left hxw, hxw.1]; ring
      · rw [ite_eq_right (fun h ↦ hxw ⟨h.1, h.2.1⟩), ite_eq_right hxw, mul_zero]
    simp_rw [hinner]
    by_cases hax : (fun v ↦ a1 v && a2 v) = x
    · simp only [hax, true_and, ↓reduceIte, Finset.mul_sum, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs
      · rw [← mul_assoc, ← pow_add, show 3 * n + n = 4 * n by ring]
      · rfl
    · simp [hax]
  ext ⟨x, y, w⟩
  obtain ⟨z₀, hz₀⟩ := tree_edgeXor_fiber T hT w
  have hz₀_ne : z₀ ≠ (fun v ↦ !z₀ v) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h
    have hv := congrFun h v₀
    cases z₀ v₀ <;> simp at hv
  rw [PMF.map_apply, tsum_fintype]
  rw [← Fintype.sum_equiv (fullHostEquiv T hT).symm _ _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Function.comp_apply, hostOutputEquiv_firstHostCoords, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (x, y, w)]
  swap
  · intro p _ hp; simp [Ne.symm hp]
  swap
  · intro h; exact absurd (Finset.mem_univ _) h
  rw [Fintype.sum_prod_type]
  simp only [↓reduceIte, LayeredQuantumCircuit.sampleZero_eq, Circuit.measure_apply,
    fullHostEquiv, Equiv.coe_fn_symm_mk]
  have hsum_z :
      (∑ z : V → Bool,
        if edgeXor T z = w then Complex.I ^ innerWeight x z * (-1 : ℂ) ^ innerWeight y z else 0) =
      Complex.I ^ innerWeight x z₀ * (-1 : ℂ) ^ innerWeight y z₀ +
        Complex.I ^ innerWeight x (fun v ↦ !z₀ v) * (-1 : ℂ) ^ innerWeight y (fun v ↦ !z₀ v) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun z : V → Bool ↦ edgeXor T z = w) =
        {z₀, fun v ↦ !z₀ v} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hz₀ z
    rw [hfilt, Finset.sum_pair hz₀_ne]
  have hprob_each (a1 a2 : V → Bool) :
      ENNReal.ofReal (‖(Circuit.run C.toCircuit (fun _ ↦ false)).ofLp
        (packHostState T hT x y w a1 a2)‖ ^ 2) =
      if (fun v ↦ a1 v && a2 v) = x then
        ENNReal.ofReal (((2 : ℝ) ^ (4 * n))⁻¹ *
          if Odd (hammingWeight x) then (2 : ℝ)
          else if parityBool y = decide ((innerWeight z₀ x + hammingWeight x / 2) % 2 = 1) then 4
          else 0)
      else 0 := by
    rw [hamp x y w a1 a2]
    by_cases hax : (fun v ↦ a1 v && a2 v) = x
    · simp only [hax, ↓reduceIte]
      rw [hsum_z, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, ← pow_mul,
        inv_pow, mul_comm (4 * n) 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        norm_sq_two_term_interference]
    · simp [hax]
  have hLHS :
      (∑ a1 : V → Bool, ∑ a2 : V → Bool,
        ENNReal.ofReal (‖(Circuit.run C.toCircuit (fun _ ↦ false)).ofLp
          (packHostState T hT x y w a1 a2)‖ ^ 2)) =
      ((3 ^ (n - hammingWeight x) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (((2 : ℝ) ^ (4 * n))⁻¹ *
          if Odd (hammingWeight x) then (2 : ℝ)
          else if parityBool y = decide ((innerWeight z₀ x + hammingWeight x / 2) % 2 = 1) then 4
          else 0) := by
    simp_rw [hprob_each]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_ancilla_and_eq x]
  rw [hLHS, dHost_eq_bind, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  swap
  · intro x' _ hx'
    have h0 : ((uniformOfFintype (V → Bool)).bind fun z ↦
        (if Odd (hammingWeight x') then uniformOfFintype (V → Bool)
         else uniformParityPMF V
           (decide ((innerWeight z x' + hammingWeight x' / 2) % 2 = 1))).map
          (fun y' ↦ (x', y', edgeXor T z))) (x, y, w) = 0 := by
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype,
        Finset.sum_eq_zero fun y' _ ↦ by
          have : (x, y, w) ≠ (x', y', edgeXor T z) := fun h ↦ hx' (congrArg Prod.fst h).symm
          simp [this], mul_zero]
    rw [h0, mul_zero]
  swap
  · intro h; exact absurd (Finset.mem_univ _) h
  rw [PMF.bind_apply, tsum_fintype]
  have hinner_z (z : V → Bool) :
      ((if Odd (hammingWeight x) then uniformOfFintype (V → Bool)
        else uniformParityPMF V
          (decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1))).map
        (fun y' ↦ (x, y', edgeXor T z))) (x, y, w) =
      if edgeXor T z = w then
        if Odd (hammingWeight x) then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
        else if parityBool y = decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1) then
          ((2 ^ (n - 1) : ℕ) : ℝ≥0∞)⁻¹
        else 0
      else 0 := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · by_cases hw : edgeXor T z = w
      · simp only [hw, ↓reduceIte]
        by_cases hodd : Odd (hammingWeight x) <;>
          simp [hodd, uniformOfFintype_apply, uniformParityPMF_apply, n]
      · have hne : (x, y, w) ≠ (x, y, edgeXor T z) := fun h ↦ hw (congrArg (·.2.2) h).symm
        simp [hw, hne]
    · intro y' _ hy'
      have hne : (x, y, w) ≠ (x, y', edgeXor T z) := fun h ↦ hy' (congrArg (·.2.1) h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner_z, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool]
  have hfilt_z :
      (∑ z : V → Bool, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        if edgeXor T z = w then
          if Odd (hammingWeight x) then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
          else if parityBool y = decide ((innerWeight z x + hammingWeight x / 2) % 2 = 1) then
            ((2 ^ (n - 1) : ℕ) : ℝ≥0∞)⁻¹
          else 0
        else 0) =
      2 * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        if Odd (hammingWeight x) then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
        else if parityBool y = decide ((innerWeight z₀ x + hammingWeight x / 2) % 2 = 1) then
          ((2 ^ (n - 1) : ℕ) : ℝ≥0∞)⁻¹
        else 0) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun z : V → Bool ↦ edgeXor T z = w) =
        {z₀, fun v ↦ !z₀ v} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; exact hz₀ z
    rw [hfilt, Finset.sum_pair hz₀_ne]
    have hnot_par : ¬Odd (hammingWeight x) →
        (innerWeight (fun v ↦ !z₀ v) x + hammingWeight x / 2) % 2 =
          (innerWeight z₀ x + hammingWeight x / 2) % 2 := by
      intro hne
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hne
      have hsum : innerWeight (fun v ↦ !z₀ v) x + innerWeight z₀ x = hammingWeight x := by
        rw [innerWeight_comm (fun v ↦ !z₀ v), innerWeight_comm z₀]; exact innerWeight_not_right x z₀
      omega
    by_cases hodd : Odd (hammingWeight x)
    · simp only [hodd, ↓reduceIte]; rw [two_mul, mul_add]
    · simp only [hodd, ↓reduceIte, hnot_par hodd]; rw [two_mul, mul_add]
  rw [hfilt_z, quarterProductDist_apply]
  have hwt_le : hammingWeight x ≤ n := hammingWeight_le_card x
  have hq : ((1 / 4 : ℝ≥0∞) ^ hammingWeight x) * ((3 / 4 : ℝ≥0∞) ^ (n - hammingWeight x)) =
      ENNReal.ofReal ((3 : ℝ) ^ (n - hammingWeight x) / (2 : ℝ) ^ (2 * n)) := by
    rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div_pow, div_pow, one_div, inv_mul_eq_div, div_div, ← pow_add,
      Nat.sub_add_cancel hwt_le, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n]
  have hcast3 : ((3 ^ (n - hammingWeight x) : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((3 : ℝ) ^ (n - hammingWeight x)) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  have h2pow (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [hq, hcast3, ← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat], h2pow n, h2pow (n - 1)]
  by_cases hodd : Odd (hammingWeight x)
  · simp only [hodd, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4n : (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h4n]; field_simp
  · simp only [hodd, ↓reduceIte]
    by_cases hpar : parityBool y = decide ((innerWeight z₀ x + hammingWeight x / 2) % 2 = 1)
    · simp only [hpar, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h4n : (2 : ℝ) ^ (4 * n) =
          2 * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) := by
        rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega
      rw [h4n]; field_simp; ring
    · simp [hpar]

end HostCircuit

end Papers.arxiv_2510_07808
