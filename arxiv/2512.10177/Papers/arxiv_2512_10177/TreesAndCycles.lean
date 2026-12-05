module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2512_10177.Defs
import Papers.arxiv_2512_10177.EvenCycles
import Papers.arxiv_2512_10177.TreeSubdivision

/-!
# Bell Realizability of All Trees and Cycles (`thm:trees-cycles`)

This module formalizes Section 4's summary theorem (`thm:trees-cycles` of `arXiv:2512.10177v1`),
combining finite-base Bell realizability of all finite trees (`isBellRealizable_tree`) and all
cycle graphs `cycleGraph m` for `m ≥ 3` (`isBellRealizable_cycleGraph`). All results are proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-- Finite-base Bell realizability is preserved under graph isomorphism across universes. -/
theorem IsBellRealizableFinite.of_iso {W₁ : Type*} {W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : IsBellRealizableFinite H₁) (e : H₁ ≃g H₂) : IsBellRealizableFinite H₂ := by
  rw [isBellRealizableFinite_iff] at h ⊢
  obtain ⟨n, G, k, ⟨iso⟩⟩ := h
  exact ⟨n, G, k, ⟨iso.trans e⟩⟩

/-- Every graph isomorphic to `cycleGraph m` (`3 ≤ m`) is finite-base Bell-realizable. -/
theorem isBellRealizableFinite_of_iso_cycleGraph {V : Type*} {H : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (e : cycleGraph m ≃g H) : IsBellRealizableFinite H :=
  (isBellRealizable_cycleGraph m hm).of_iso e

/-- Every graph isomorphic to `cycleGraph m` (`3 ≤ m`) is Bell-realizable. -/
theorem isBellRealizable_of_iso_cycleGraph {V : Type*} {H : SimpleGraph V}
    {m : ℕ} (hm : 3 ≤ m) (e : cycleGraph m ≃g H) : IsBellRealizable H :=
  (isBellRealizableFinite_of_iso_cycleGraph hm e).isBellRealizable

/-- Theorem `thm:trees-cycles` (finite-base version): every finite tree and every graph
isomorphic to a cycle `cycleGraph m` (`3 ≤ m`) is realizable as a Bell coloring graph on a
finite base graph. -/
theorem isBellRealizableFinite_tree_or_cycle {V : Type*} [Finite V] (H : SimpleGraph V)
    (h : H.IsTree ∨ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (cycleGraph m ≃g H)) :
    IsBellRealizableFinite H := by
  rcases h with hT | ⟨m, hm, ⟨e⟩⟩
  · exact isBellRealizable_tree H hT
  · exact isBellRealizableFinite_of_iso_cycleGraph hm e

/-- Theorem `thm:trees-cycles`: every finite tree and every graph isomorphic to a cycle
`cycleGraph m` (`3 ≤ m`) is Bell-realizable. -/
theorem isBellRealizable_tree_or_cycle {V : Type*} [Finite V] (H : SimpleGraph V)
    (h : H.IsTree ∨ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (cycleGraph m ≃g H)) :
    IsBellRealizable H :=
  (isBellRealizableFinite_tree_or_cycle H h).isBellRealizable

/-- Every finite tree is Bell-realizable in its own vertex universe. -/
theorem isBellRealizable_of_isTree {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) :
    IsBellRealizable T :=
  (isBellRealizable_tree T hT).isBellRealizable

end Papers.arxiv_2512_10177
