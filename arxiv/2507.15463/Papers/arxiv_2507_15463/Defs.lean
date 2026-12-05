module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Core Definitions, Path-Splicing Combinators, and Quasi-Johnson Graphs

This module establishes the foundational graph-theoretic predicates, path-splicing combinators, and
quasi-Johnson graph carriers for the formalization of `arXiv:2507.15463v1` in Lean with standard
axioms:

1. **Hamilton-connectedness and paired 2-disjoint path covers**: `IsHamiltonConnected`,
   `IsP2CPaths`, `HasP2C`, `IsDisjointTerminalQuadruple`, and `IsPairedTwoCoverable`, together with
   isomorphism invariance, spanning monotonicity, and symmetry operations.
2. **Paired 2-coverability implies Hamilton-connectedness and complete graphs**: every paired
   2-coverable graph is Hamilton-connected (`IsPairedTwoCoverable.isHamiltonConnected`), and
   `completeGraph (Fin n)` is paired 2-coverable if and only if `4 ≤ n`
   (`isPairedTwoCoverable_completeGraph`, `isPairedTwoCoverable_completeGraph_iff`).
3. **Vertex-partition walk-splicing combinators**: edge-occurrence witnesses (`HasStepIn`) and
   general combinators splicing Hamiltonian paths and paired 2-disjoint path covers across a binary
   vertex partition, plus a two-set distinct-representatives helper (`exists_ne_mem_of_card`).
4. **Quasi-Johnson graphs**: `QuasiJohnsonVertex V A`, `ConsecutiveIn A`, and
   `quasiJohnsonGraph V A`, with level indexing (`quasiJohnsonLevel`), level embeddings from
   `SimpleGraph.johnsonGraph`, singleton isomorphism, order-convex induced subgraphs, threshold
   splits, complement duality, and exact vertex cardinality.

## Main declarations

- `Papers.arxiv_2507_15463.IsHamiltonConnected`, `Papers.arxiv_2507_15463.IsP2CPaths`,
  `Papers.arxiv_2507_15463.HasP2C`, `Papers.arxiv_2507_15463.IsDisjointTerminalQuadruple`,
  `Papers.arxiv_2507_15463.IsPairedTwoCoverable`
- `Papers.arxiv_2507_15463.IsPairedTwoCoverable.isHamiltonConnected`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_top_of_card`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_completeGraph`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_completeGraph_iff`
- `Papers.arxiv_2507_15463.HasStepIn`,
  `Papers.arxiv_2507_15463.hasStepIn_iff_exists_mem_edges`,
  `Papers.arxiv_2507_15463.HasStepIn.of_append_cons_of_notMem`,
  `Papers.arxiv_2507_15463.exists_step_after_split`,
  `Papers.arxiv_2507_15463.isHamiltonian_bridge`,
  `Papers.arxiv_2507_15463.isHamiltonian_splice`,
  `Papers.arxiv_2507_15463.hasP2C_of_two_hamiltonian`,
  `Papers.arxiv_2507_15463.hasP2C_bridge_one`,
  `Papers.arxiv_2507_15463.hasP2C_splice_hamiltonian`,
  `Papers.arxiv_2507_15463.hasP2C_cross_bridge`,
  `Papers.arxiv_2507_15463.hasP2C_hamiltonian_splice_p2c`,
  `Papers.arxiv_2507_15463.exists_ne_mem_of_card`
- `Papers.arxiv_2507_15463.QuasiJohnsonVertex`, `Papers.arxiv_2507_15463.ConsecutiveIn`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraph`, `Papers.arxiv_2507_15463.quasiJohnsonLevel`,
  `Papers.arxiv_2507_15463.quasiJohnsonLevelEmb`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphSingletonIso`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphConvexEmb`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphComplIso`,
  `Papers.arxiv_2507_15463.card_quasiJohnsonVertex`

## Source correspondence

- Section 1 (definitions of $J(n, k)$, $QJ(n, A)$, Hamilton-connectedness, $P2C(u, v; x, y)$, paired
  2-coverability, and the implication from paired 2-coverability to Hamilton-connectedness).
- Section 2, paired 2-coverability of $K_n$ for $n \ge 4$, and reusable structural decompositions of
  $J(n, k)$ and $QJ(n, A)$ used throughout Section 2.

## Formalization Notes

None in the definitions or complete-graph result formalized in this module.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Hamilton-Connectedness and Paired 2-Disjoint Path Cover Predicates -/

section CorePredicates

/-- A simple graph `G` on a nonempty vertex type `V` is **Hamilton-connected** if every pair of
distinct vertices is joined by a spanning simple path. Requiring `Nonempty V` excludes the empty
graph while including singleton graphs. -/
def IsHamiltonConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ ∀ w : V, w ∈ p.support

/-- Definitional unfolding of `IsHamiltonConnected`. -/
theorem isHamiltonConnected_def {V : Type*} (G : SimpleGraph V) :
    IsHamiltonConnected G =
      (Nonempty V ∧ ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsPath ∧ ∀ w : V, w ∈ p.support) :=
  rfl

/-- Under `[DecidableEq V]`, `IsHamiltonConnected G` is equivalent to `Nonempty V` together with
existence of a `SimpleGraph.Walk.IsHamiltonian` walk between any two distinct vertices. -/
@[simp, grind =]
theorem isHamiltonConnected_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsHamiltonConnected G ↔
      Nonempty V ∧ ∀ ⦃u v : V⦄, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian := by
  simp only [IsHamiltonConnected, SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]

/-- A Hamilton-connected graph has a nonempty vertex type. -/
theorem IsHamiltonConnected.nonempty {V : Type*} {G : SimpleGraph V}
    (hG : IsHamiltonConnected G) : Nonempty V :=
  hG.1

/-- Extract a spanning path between distinct vertices in a Hamilton-connected graph. -/
theorem IsHamiltonConnected.exists_isPath {V : Type*} {G : SimpleGraph V}
    (hG : IsHamiltonConnected G) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ w : V, w ∈ p.support :=
  hG.2 huv

/-- Extract a Hamiltonian walk between distinct vertices in a Hamilton-connected graph. -/
theorem IsHamiltonConnected.exists_isHamiltonian {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : IsHamiltonConnected G) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsHamiltonian :=
  (isHamiltonConnected_iff.mp hG).2 huv

/-- Every graph on a nonempty subsingleton vertex type is vacuously Hamilton-connected. -/
theorem isHamiltonConnected_of_subsingleton {V : Type*} [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : IsHamiltonConnected G :=
  ⟨‹Nonempty V›, fun _ _ huv ↦ (huv (Subsingleton.elim _ _)).elim⟩

/-- No graph on an empty vertex type is Hamilton-connected. -/
theorem not_isHamiltonConnected_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    ¬ IsHamiltonConnected G :=
  fun h ↦ not_nonempty_iff.mpr ‹IsEmpty V› h.1

/-- Adding edges preserves Hamilton-connectedness. -/
theorem IsHamiltonConnected.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : IsHamiltonConnected G) : IsHamiltonConnected H := by
  refine ⟨hG.1, fun u v huv ↦ ?_⟩
  obtain ⟨p, hp, hcov⟩ := hG.2 huv
  refine ⟨p.mapLe hle, ?_, fun w ↦ ?_⟩
  · simpa [SimpleGraph.Walk.isPath_def] using hp.support_nodup
  · simpa using hcov w

private lemma isHamiltonConnected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : IsHamiltonConnected G) : IsHamiltonConnected H := by
  obtain ⟨a₀⟩ := h.1
  refine ⟨⟨f a₀⟩, fun u v huv ↦ ?_⟩
  obtain ⟨p, hp, hcov⟩ := @h.2 (f.symm u) (f.symm v) (f.symm.injective.ne huv)
  let q : H.Walk u v := (p.map f.toHom).copy (f.apply_symm_apply u) (f.apply_symm_apply v)
  refine ⟨q, ?_, fun w ↦ ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simpa [q] using hp.support_nodup.map f.injective
  · simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
    exact ⟨f.symm w, hcov (f.symm w), f.apply_symm_apply w⟩

/-- Graph isomorphisms preserve Hamilton-connectedness. -/
theorem isHamiltonConnected_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsHamiltonConnected G ↔ IsHamiltonConnected H :=
  ⟨isHamiltonConnected_of_iso e, isHamiltonConnected_of_iso e.symm⟩

private lemma exists_spanning_path_top_list {V : Type*} :
    ∀ (l : List V) {u v : V}, u ≠ v → l.Nodup → u ∉ l → v ∉ l →
      ∃ p : (⊤ : SimpleGraph V).Walk u v, p.IsPath ∧ ∀ w : V, w ∈ p.support ↔ w = u ∨ w = v ∨ w ∈ l
  | [], u, v, huv, _, _, _ => by
    refine ⟨SimpleGraph.Walk.cons huv .nil, ?_, fun w ↦ ?_⟩
    · simp [huv]
    · simp
  | a :: l, u, v, huv, hnd, hu, hv => by
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hu hv
    have hua : u ≠ a := hu.1
    have hva : a ≠ v := fun h ↦ hv.1 h.symm
    obtain ⟨p, hp, hsupp⟩ := exists_spanning_path_top_list l hva hnd.2 hnd.1 hv.2
    have hu_not : u ∉ p.support := by
      rw [hsupp]
      rintro (rfl | rfl | hmem)
      · exact hua rfl
      · exact huv rfl
      · exact hu.2 hmem
    refine ⟨SimpleGraph.Walk.cons hua p, hp.cons hu_not, fun w ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hsupp]
    tauto

/-- Every complete graph `(⊤ : SimpleGraph V)` on a nonempty finite vertex type is
Hamilton-connected. -/
theorem isHamiltonConnected_top {V : Type*} [Finite V] [Nonempty V] :
    IsHamiltonConnected (⊤ : SimpleGraph V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨‹Nonempty V›, fun u v huv ↦ ?_⟩
  let rest : Finset V := (Finset.univ.erase u).erase v
  have hnd : rest.toList.Nodup := Finset.nodup_toList rest
  have hu : u ∉ rest.toList := by simp [rest, huv]
  have hv : v ∉ rest.toList := by simp [rest]
  obtain ⟨p, hp, hsupp⟩ := exists_spanning_path_top_list rest.toList huv hnd hu hv
  refine ⟨p, hp, fun w ↦ (hsupp w).mpr ?_⟩
  by_cases hwu : w = u
  · exact Or.inl hwu
  · by_cases hwv : w = v
    · exact Or.inr (Or.inl hwv)
    · refine Or.inr (Or.inr ?_)
      simp [rest, hwu, hwv]

/-- Two walks `p : u ↝ v` and `q : x ↝ y` in `G` form **paired 2-disjoint path cover (`P2C`)
paths** if both are simple paths, their vertex supports are disjoint, and every vertex of `G` lies
on `p` or `q`. -/
def IsP2CPaths {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) : Prop :=
  p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ ∀ w : V, w ∈ p.support ∨ w ∈ q.support

/-- Definitional unfolding of `IsP2CPaths`. -/
theorem isP2CPaths_def {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) :
    IsP2CPaths p q =
      (p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧
        ∀ w : V, w ∈ p.support ∨ w ∈ q.support) :=
  rfl

/-- Logical characterization of `IsP2CPaths`. -/
@[grind =]
theorem isP2CPaths_iff {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} :
    IsP2CPaths p q ↔
      p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧
        ∀ w : V, w ∈ p.support ∨ w ∈ q.support :=
  Iff.rfl

/-- Reversing the first path preserves `IsP2CPaths`. -/
theorem IsP2CPaths.symm_left {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (h : IsP2CPaths p q) :
    IsP2CPaths p.reverse q := by
  rcases h with ⟨hp, hq, hdisj, hcov⟩
  refine ⟨hp.reverse, hq, ?_, fun w ↦ ?_⟩
  · simpa using hdisj
  · simpa using hcov w

/-- Reversing the second path preserves `IsP2CPaths`. -/
theorem IsP2CPaths.symm_right {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (h : IsP2CPaths p q) :
    IsP2CPaths p q.reverse := by
  rcases h with ⟨hp, hq, hdisj, hcov⟩
  refine ⟨hp, hq.reverse, ?_, fun w ↦ ?_⟩
  · simpa using hdisj
  · simpa using hcov w

/-- Swapping the two paths preserves `IsP2CPaths`. -/
theorem IsP2CPaths.swap {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (h : IsP2CPaths p q) :
    IsP2CPaths q p := by
  rcases h with ⟨hp, hq, hdisj, hcov⟩
  exact ⟨hq, hp, hdisj.symm, fun w ↦ (hcov w).symm⟩

/-- Mapping `P2C` paths along a bijective graph homomorphism preserves `IsP2CPaths`. -/
theorem IsP2CPaths.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u v x y : V} {p : G.Walk u v} {q : G.Walk x y} (f : G →g H) (hf : Function.Bijective f)
    (h : IsP2CPaths p q) : IsP2CPaths (p.map f) (q.map f) := by
  rcases h with ⟨hp, hq, hdisj, hcov⟩
  refine ⟨?_, ?_, ?_, fun w ↦ ?_⟩
  · simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map hf.injective
  · simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hq.support_nodup.map hf.injective
  · intro w hw₁ hw₂
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hw₁ hw₂
    obtain ⟨a, ha, rfl⟩ := hw₁
    obtain ⟨b, hb, hab⟩ := hw₂
    exact hdisj ha (hf.injective hab ▸ hb)
  · obtain ⟨a, rfl⟩ := hf.surjective w
    simp only [SimpleGraph.Walk.support_map, List.mem_map]
    exact (hcov a).imp (fun ha ↦ ⟨a, ha, rfl⟩) (fun ha ↦ ⟨a, ha, rfl⟩)

/-- Pushing `P2C` paths into a supergraph `G ≤ H` preserves `IsP2CPaths`. -/
theorem IsP2CPaths.mono {V : Type*} {G H : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (hle : G ≤ H) (h : IsP2CPaths p q) :
    IsP2CPaths (p.mapLe hle) (q.mapLe hle) :=
  h.map (SimpleGraph.Hom.ofLE hle) bijective_id

/-- `HasP2C G u v x y` holds when `G` admits vertex-disjoint simple paths `u ↝ v` and `x ↝ y`
covering all vertices of `G` (denoted $P2C(u, v; x, y)$ in the source paper). -/
def HasP2C {V : Type*} (G : SimpleGraph V) (u v x y : V) : Prop :=
  ∃ (p : G.Walk u v) (q : G.Walk x y), IsP2CPaths p q

/-- Definitional unfolding of `HasP2C`. -/
theorem hasP2C_def {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    HasP2C G u v x y = ∃ (p : G.Walk u v) (q : G.Walk x y), IsP2CPaths p q :=
  rfl

/-- Logical characterization of `HasP2C`. -/
@[grind =]
theorem hasP2C_iff {V : Type*} {G : SimpleGraph V} {u v x y : V} :
    HasP2C G u v x y ↔ ∃ (p : G.Walk u v) (q : G.Walk x y), IsP2CPaths p q :=
  Iff.rfl

/-- Reversing the first terminal pair preserves `HasP2C`. -/
theorem HasP2C.symm_left {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : HasP2C G u v x y) : HasP2C G v u x y :=
  let ⟨p, q, hpq⟩ := h
  ⟨p.reverse, q, hpq.symm_left⟩

/-- Reversing the second terminal pair preserves `HasP2C`. -/
theorem HasP2C.symm_right {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : HasP2C G u v x y) : HasP2C G u v y x :=
  let ⟨p, q, hpq⟩ := h
  ⟨p, q.reverse, hpq.symm_right⟩

/-- Swapping the two terminal pairs preserves `HasP2C`. -/
theorem HasP2C.swap {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (h : HasP2C G u v x y) : HasP2C G x y u v :=
  let ⟨p, q, hpq⟩ := h
  ⟨q, p, hpq.swap⟩

/-- Graph isomorphisms preserve `HasP2C`. -/
theorem hasP2C_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v x y : V} :
    HasP2C G u v x y ↔ HasP2C H (e u) (e v) (e x) (e y) := by
  refine ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p.map e.toHom, q.map e.toHom, hpq.map e.toHom e.bijective⟩,
    fun ⟨p, q, hpq⟩ ↦ ?_⟩
  have hm := hpq.map e.symm.toHom e.symm.bijective
  refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
    (q.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y), ?_⟩
  rcases hm with ⟨hp, hq, hdisj, hcov⟩
  refine ⟨by simpa using hp, by simpa using hq, ?_, fun w ↦ ?_⟩
  · simpa using hdisj
  · simpa using hcov w

/-- Adding edges preserves `HasP2C`. -/
theorem HasP2C.mono {V : Type*} {G H : SimpleGraph V} {u v x y : V}
    (hle : G ≤ H) (h : HasP2C G u v x y) : HasP2C H u v x y :=
  let ⟨p, q, hpq⟩ := h
  ⟨p.mapLe hle, q.mapLe hle, hpq.mono hle⟩

/-- Four vertices `(u, v, x, y)` form a **disjoint terminal quadruple** if all four vertices are
pairwise distinct (equivalently, `S = {u, x}` and `T = {v, y}` are disjoint 2-element sets). -/
def IsDisjointTerminalQuadruple {V : Type*} (u v x y : V) : Prop :=
  u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y

/-- Definitional unfolding of `IsDisjointTerminalQuadruple`. -/
theorem isDisjointTerminalQuadruple_def {V : Type*} (u v x y : V) :
    IsDisjointTerminalQuadruple u v x y =
      (u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y) :=
  rfl

/-- Pairwise inequality characterization of `IsDisjointTerminalQuadruple`. -/
@[simp, grind =]
theorem isDisjointTerminalQuadruple_iff {V : Type*} {u v x y : V} :
    IsDisjointTerminalQuadruple u v x y ↔
      u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y :=
  Iff.rfl

/-- Swapping `u` and `v` preserves `IsDisjointTerminalQuadruple`. -/
theorem IsDisjointTerminalQuadruple.symm_left {V : Type*} {u v x y : V}
    (h : IsDisjointTerminalQuadruple u v x y) : IsDisjointTerminalQuadruple v u x y := by
  rcases h with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  exact ⟨huv.symm, hvx, hvy, hux, huy, hxy⟩

/-- Swapping `x` and `y` preserves `IsDisjointTerminalQuadruple`. -/
theorem IsDisjointTerminalQuadruple.symm_right {V : Type*} {u v x y : V}
    (h : IsDisjointTerminalQuadruple u v x y) : IsDisjointTerminalQuadruple u v y x := by
  rcases h with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  exact ⟨huv, huy, hux, hvy, hvx, hxy.symm⟩

/-- Swapping `(u, v)` with `(x, y)` preserves `IsDisjointTerminalQuadruple`. -/
theorem IsDisjointTerminalQuadruple.swap {V : Type*} {u v x y : V}
    (h : IsDisjointTerminalQuadruple u v x y) : IsDisjointTerminalQuadruple x y u v := by
  rcases h with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  exact ⟨hxy, hux.symm, hvx.symm, huy.symm, hvy.symm, huv⟩

/-- Finset formulation matching the source definition of disjoint 2-element terminal sets
`S = {u, x}` and `T = {v, y}`. -/
theorem isDisjointTerminalQuadruple_iff_finset {V : Type*} [DecidableEq V] {u v x y : V} :
    IsDisjointTerminalQuadruple u v x y ↔
      ({u, x} : Finset V).card = 2 ∧ ({v, y} : Finset V).card = 2 ∧
        Disjoint ({u, x} : Finset V) {v, y} := by
  have hpair (a b : V) : ({a, b} : Finset V).card = 2 ↔ a ≠ b := by
    by_cases hab : a = b
    · subst hab; simp
    · simp [Finset.card_pair hab, hab]
  simp only [isDisjointTerminalQuadruple_iff, hpair, Finset.disjoint_insert_left,
    Finset.mem_insert, Finset.mem_singleton, Finset.disjoint_singleton_left, not_or]
  tauto

/-- A finite type `V` admits four pairwise distinct vertices if and only if `4 ≤ Fintype.card V`. -/
theorem exists_isDisjointTerminalQuadruple_iff_card {V : Type*} [Fintype V] :
    (∃ u v x y : V, IsDisjointTerminalQuadruple u v x y) ↔ 4 ≤ Fintype.card V := by
  classical
  constructor
  · rintro ⟨u, v, x, y, huv, hux, huy, hvx, hvy, hxy⟩
    let s : Finset V := {u, v, x, y}
    have hs : s.card = 4 := by
      simp [s, huv, hux, huy, hvx, hvy, hxy]
    exact hs ▸ s.card_le_univ
  · intro hcard
    obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (n := 4) (by simpa)
    obtain ⟨u, s₁, hu, rfl, hs₁⟩ : ∃ u s₁, u ∉ s₁ ∧ s = insert u s₁ ∧ s₁.card = 3 := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact ⟨u, s.erase u, Finset.notMem_erase u s, (Finset.insert_erase hu).symm,
        by rw [Finset.card_erase_of_mem hu, hs]⟩
    obtain ⟨v, s₂, hv, rfl, hs₂⟩ : ∃ v s₂, v ∉ s₂ ∧ s₁ = insert v s₂ ∧ s₂.card = 2 := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s₁.card)
      exact ⟨v, s₁.erase v, Finset.notMem_erase v s₁, (Finset.insert_erase hv).symm,
        by rw [Finset.card_erase_of_mem hv, hs₁]⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs₂
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
    exact ⟨u, v, x, y, hu.1, hu.2.1, hu.2.2, hv.1, hv.2, hxy⟩

/-- A simple graph `G` is **paired 2-coverable** if it has at least four vertices and every disjoint
terminal quadruple `(u, v, x, y)` admits paired 2-disjoint path cover paths `P2C(u, v; x, y)`. -/
def IsPairedTwoCoverable {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ u v x y : V, IsDisjointTerminalQuadruple u v x y) ∧
    ∀ ⦃u v x y : V⦄, IsDisjointTerminalQuadruple u v x y → HasP2C G u v x y

/-- Definitional unfolding of `IsPairedTwoCoverable`. -/
theorem isPairedTwoCoverable_def {V : Type*} (G : SimpleGraph V) :
    IsPairedTwoCoverable G =
      ((∃ u v x y : V, IsDisjointTerminalQuadruple u v x y) ∧
        ∀ ⦃u v x y : V⦄, IsDisjointTerminalQuadruple u v x y → HasP2C G u v x y) :=
  rfl

/-- Logical characterization of `IsPairedTwoCoverable`. -/
@[grind =]
theorem isPairedTwoCoverable_iff {V : Type*} {G : SimpleGraph V} :
    IsPairedTwoCoverable G ↔
      (∃ u v x y : V, IsDisjointTerminalQuadruple u v x y) ∧
        ∀ ⦃u v x y : V⦄, IsDisjointTerminalQuadruple u v x y → HasP2C G u v x y :=
  Iff.rfl

/-- Cardinality formulation of `IsPairedTwoCoverable` on a finite vertex type. -/
theorem isPairedTwoCoverable_iff_card {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsPairedTwoCoverable G ↔
      4 ≤ Fintype.card V ∧
        ∀ ⦃u v x y : V⦄, IsDisjointTerminalQuadruple u v x y → HasP2C G u v x y := by
  rw [isPairedTwoCoverable_iff, exists_isDisjointTerminalQuadruple_iff_card]

/-- Disjoint 2-set formulation of `IsPairedTwoCoverable`, directly matching the source definition
over disjoint 2-element terminal sets `S = {u, x}` and `T = {v, y}`. -/
theorem isPairedTwoCoverable_iff_finset {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsPairedTwoCoverable G ↔
      (∃ u v x y : V, ({u, x} : Finset V).card = 2 ∧ ({v, y} : Finset V).card = 2 ∧
        Disjoint ({u, x} : Finset V) {v, y}) ∧
      ∀ ⦃u v x y : V⦄, ({u, x} : Finset V).card = 2 → ({v, y} : Finset V).card = 2 →
        Disjoint ({u, x} : Finset V) {v, y} → HasP2C G u v x y := by
  simp only [isPairedTwoCoverable_iff, isDisjointTerminalQuadruple_iff_finset, and_imp]

private lemma isPairedTwoCoverable_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : IsPairedTwoCoverable G) : IsPairedTwoCoverable H := by
  obtain ⟨⟨u₀, v₀, x₀, y₀, hq₀⟩, hcov⟩ := h
  refine ⟨⟨f u₀, f v₀, f x₀, f y₀, ?_⟩, fun u v x y hq ↦ ?_⟩
  · simp only [isDisjointTerminalQuadruple_iff, f.injective.ne_iff] at hq₀ ⊢
    exact hq₀
  · have hq' : IsDisjointTerminalQuadruple (f.symm u) (f.symm v) (f.symm x) (f.symm y) := by
      simp only [isDisjointTerminalQuadruple_iff, f.symm.injective.ne_iff]
      exact hq
    have hp2c := (hasP2C_iff_of_iso f).mp (hcov hq')
    simpa using hp2c

/-- Graph isomorphisms preserve `IsPairedTwoCoverable`. -/
theorem isPairedTwoCoverable_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsPairedTwoCoverable G ↔ IsPairedTwoCoverable H :=
  ⟨isPairedTwoCoverable_of_iso e, isPairedTwoCoverable_of_iso e.symm⟩

/-- Adding edges preserves `IsPairedTwoCoverable`. -/
theorem IsPairedTwoCoverable.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : IsPairedTwoCoverable G) : IsPairedTwoCoverable H :=
  ⟨hG.1, fun _ _ _ _ hq ↦ (hG.2 hq).mono hle⟩

end CorePredicates

/-! ### 2. Paired 2-Coverable Implies Hamilton-Connected and Complete Graphs -/

section ImplicationAndComplete

/-- Every paired 2-coverable graph has a finite vertex type, since all vertices are covered by two
finite walks. -/
theorem IsPairedTwoCoverable.finite {V : Type*} {G : SimpleGraph V}
    (hG : IsPairedTwoCoverable G) : Finite V := by
  classical
  obtain ⟨⟨u, v, x, y, hq⟩, hcov⟩ := hG
  obtain ⟨p, q, -, -, -, hall⟩ := hcov hq
  let ft : Fintype V :=
    ⟨(p.support ++ q.support).toFinset,
      fun w ↦ List.mem_toFinset.mpr (List.mem_append.mpr (hall w))⟩
  exact @Finite.of_fintype V ft

/-- Every paired 2-coverable graph is Hamilton-connected: given `u ≠ x`, choosing two distinct
vertices outside `{u, x}` produces an edge disjoint from `{u, x}`, and splicing that edge onto a
`P2C` cover yields a spanning path from `u` to `x`. -/
theorem IsPairedTwoCoverable.isHamiltonConnected {V : Type*} {G : SimpleGraph V}
    (hG : IsPairedTwoCoverable G) : IsHamiltonConnected G := by
  classical
  have : Finite V := hG.finite
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hcard, hcov⟩ := isPairedTwoCoverable_iff_card.mp hG
  obtain ⟨⟨u₀, _, _, _, _⟩, _⟩ := hG
  refine isHamiltonConnected_iff.mpr ⟨⟨u₀⟩, fun u x hux ↦ ?_⟩
  let rest : Finset V := (Finset.univ.erase u).erase x
  have hrest_card : 2 ≤ rest.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux.symm, Finset.mem_univ x⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := rest.exists_subset_card_eq hrest_card
  obtain ⟨v₀, y₀, hv₀y₀, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hv₀_rest : v₀ ∈ rest := hS_sub (hS_eq ▸ Finset.mem_insert_self v₀ {y₀})
  have hy₀_rest : y₀ ∈ rest :=
    hS_sub (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₀))
  simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true] at hv₀_rest hy₀_rest
  have hq₀ : IsDisjointTerminalQuadruple v₀ y₀ u x :=
    ⟨hv₀y₀, hv₀_rest.2, hv₀_rest.1, hy₀_rest.2, hy₀_rest.1, hux⟩
  obtain ⟨p₀, q₀, hp₀, -, hdisj₀, -⟩ := hcov hq₀
  cases p₀ with
  | nil => exact (hv₀y₀ rfl).elim
  | @cons _ w _ hadj p₀' =>
    have hw_supp : w ∈ (SimpleGraph.Walk.cons hadj p₀').support := by simp
    have hwu : w ≠ u := fun h ↦ hdisj₀ hw_supp (h ▸ q₀.start_mem_support)
    have hwx : w ≠ x := fun h ↦ hdisj₀ hw_supp (h ▸ q₀.end_mem_support)
    have hq₁ : IsDisjointTerminalQuadruple u v₀ x w :=
      ⟨hv₀_rest.2.symm, hux, hwu.symm, hv₀_rest.1, hadj.ne, hwx.symm⟩
    obtain ⟨p₁, q₁, hp₁, hq₁_path, hdisj₁, hall₁⟩ := hcov hq₁
    let H : G.Walk u x := p₁.append (SimpleGraph.Walk.cons hadj q₁.reverse)
    refine ⟨H, SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support.mpr ⟨?_, ?_⟩⟩
    · rw [SimpleGraph.Walk.isPath_append]
      refine ⟨hp₁, ?_, ?_⟩
      · simpa using hq₁_path.reverse
      · simpa using hdisj₁
    · intro z
      simp only [H, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
        List.mem_cons, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      rcases hall₁ z with hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inr hz)

/-- The complete graph `(⊤ : SimpleGraph V)` on a finite vertex type with `4 ≤ Fintype.card V` is
paired 2-coverable. -/
theorem isPairedTwoCoverable_top_of_card {V : Type*} [Fintype V] (h : 4 ≤ Fintype.card V) :
    IsPairedTwoCoverable (⊤ : SimpleGraph V) := by
  classical
  refine isPairedTwoCoverable_iff_card.mpr ⟨h, fun u v x y hq ↦ ?_⟩
  rcases hq with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  let rest : Finset V := (((Finset.univ.erase u).erase v).erase x).erase y
  have hnd : rest.toList.Nodup := Finset.nodup_toList rest
  have hx_not : x ∉ rest.toList := by simp [rest, hxy]
  have hy_not : y ∉ rest.toList := by simp [rest]
  obtain ⟨q, hq_path, hq_supp⟩ := exists_spanning_path_top_list rest.toList hxy hnd hx_not hy_not
  let p : (⊤ : SimpleGraph V).Walk u v := SimpleGraph.Walk.cons huv .nil
  refine ⟨p, q, ?_, hq_path, ?_, fun w ↦ ?_⟩
  · simp [p, huv]
  · intro w hwp hwq
    simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hwp
    rw [hq_supp] at hwq
    rcases hwp with rfl | rfl
    · rcases hwq with h | h | hmem
      · exact hux h
      · exact huy h
      · simp [rest] at hmem
    · rcases hwq with h | h | hmem
      · exact hvx h
      · exact hvy h
      · simp [rest] at hmem
  · simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, hq_supp]
    by_cases hwu : w = u
    · exact Or.inl (Or.inl hwu)
    · by_cases hwv : w = v
      · exact Or.inl (Or.inr hwv)
      · by_cases hwx : w = x
        · exact Or.inr (Or.inl hwx)
        · by_cases hwy : w = y
          · exact Or.inr (Or.inr (Or.inl hwy))
          · refine Or.inr (Or.inr (Or.inr ?_))
            simp [rest, hwu, hwv, hwx, hwy]

/-- The complete graph `completeGraph (Fin n)` is paired 2-coverable for every `4 ≤ n`. -/
theorem isPairedTwoCoverable_completeGraph {n : ℕ} (hn : 4 ≤ n) :
    IsPairedTwoCoverable (completeGraph (Fin n)) :=
  isPairedTwoCoverable_top_of_card (V := Fin n) (by simpa using hn)

/-- Complete characterization of paired 2-coverability for `completeGraph (Fin n)`:
`completeGraph (Fin n)` is paired 2-coverable if and only if `4 ≤ n`. -/
theorem isPairedTwoCoverable_completeGraph_iff {n : ℕ} :
    IsPairedTwoCoverable (completeGraph (Fin n)) ↔ 4 ≤ n :=
  ⟨fun h ↦ by simpa using (isPairedTwoCoverable_iff_card.mp h).1,
    isPairedTwoCoverable_completeGraph⟩

end ImplicationAndComplete

/-! ### 3. Partition and Walk-Splicing Combinators -/

section SplicingCombinators

/-- `HasStepIn S p` holds when the walk `p` traverses at least one edge `a ~ b` whose endpoints `a`
and `b` both lie in `S`. -/
def HasStepIn {V : Type*} {G : SimpleGraph V} (S : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  ∃ (a b : V) (hab : G.Adj a b) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
    a ∈ S ∧ b ∈ S ∧ p = p₁.append (SimpleGraph.Walk.cons hab p₂)

/-- Definitional unfolding of `HasStepIn`. -/
theorem hasStepIn_def {V : Type*} {G : SimpleGraph V} (S : Set V) {u v : V} (p : G.Walk u v) :
    HasStepIn S p =
      ∃ (a b : V) (hab : G.Adj a b) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
        a ∈ S ∧ b ∈ S ∧ p = p₁.append (SimpleGraph.Walk.cons hab p₂) :=
  rfl

/-- Logical characterization of `HasStepIn`. -/
@[grind =]
theorem hasStepIn_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V} {p : G.Walk u v} :
    HasStepIn S p ↔
      ∃ (a b : V) (hab : G.Adj a b) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
        a ∈ S ∧ b ∈ S ∧ p = p₁.append (SimpleGraph.Walk.cons hab p₂) :=
  Iff.rfl

/-- Every walk between distinct vertices contains at least one step in `Set.univ`. -/
theorem hasStepIn_univ_of_ne {V : Type*} {G : SimpleGraph V} {u v : V} (h : u ≠ v)
    (p : G.Walk u v) : HasStepIn Set.univ p := by
  cases p with
  | nil => exact (h rfl).elim
  | @cons _ b _ hab p₂ =>
    exact ⟨u, b, hab, .nil, p₂, Set.mem_univ u, Set.mem_univ b, rfl⟩

/-- Monotonicity of `HasStepIn` in the target vertex set `S`. -/
theorem HasStepIn.mono_set {V : Type*} {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {u v : V} {p : G.Walk u v} (hp : HasStepIn S p) : HasStepIn T p := by
  obtain ⟨a, b, hab, p₁, p₂, ha, hb, rfl⟩ := hp
  exact ⟨a, b, hab, p₁, p₂, hST ha, hST hb, rfl⟩

/-- Appending a walk on the right preserves `HasStepIn` on the left prefix. -/
theorem HasStepIn.append_left {V : Type*} {G : SimpleGraph V} {S : Set V} {u v w : V}
    {p : G.Walk u v} (q : G.Walk v w) (hp : HasStepIn S p) : HasStepIn S (p.append q) := by
  obtain ⟨a, b, hab, p₁, p₂, ha, hb, rfl⟩ := hp
  refine ⟨a, b, hab, p₁, p₂.append q, ha, hb, ?_⟩
  rw [← SimpleGraph.Walk.append_assoc]
  rfl

/-- Appending a walk on the left preserves `HasStepIn` on the right suffix. -/
theorem HasStepIn.append_right {V : Type*} {G : SimpleGraph V} {S : Set V} {u v w : V}
    (p : G.Walk u v) {q : G.Walk v w} (hq : HasStepIn S q) : HasStepIn S (p.append q) := by
  obtain ⟨a, b, hab, q₁, q₂, ha, hb, rfl⟩ := hq
  exact ⟨a, b, hab, p.append q₁, q₂, ha, hb, SimpleGraph.Walk.append_assoc p q₁ _⟩

/-- Prepending a single edge preserves `HasStepIn` on the tail walk. -/
theorem HasStepIn.cons_right {V : Type*} {G : SimpleGraph V} {S : Set V} {u v w : V}
    (huv : G.Adj u v) {q : G.Walk v w} (hq : HasStepIn S q) :
    HasStepIn S (SimpleGraph.Walk.cons huv q) := by
  obtain ⟨a, b, hab, q₁, q₂, ha, hb, rfl⟩ := hq
  exact ⟨a, b, hab, SimpleGraph.Walk.cons huv q₁, q₂, ha, hb, rfl⟩

/-- Reversing a walk preserves `HasStepIn`. -/
theorem HasStepIn.reverse {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    {p : G.Walk u v} (hp : HasStepIn S p) : HasStepIn S p.reverse := by
  obtain ⟨a, b, hab, p₁, p₂, ha, hb, rfl⟩ := hp
  refine ⟨b, a, hab.symm, p₂.reverse, p₁.reverse, hb, ha, ?_⟩
  have hcons : SimpleGraph.Walk.cons hab p₂ = (SimpleGraph.Walk.cons hab .nil).append p₂ := rfl
  rw [hcons, SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_append,
    ← SimpleGraph.Walk.append_assoc]
  rfl

/-- Mapping a walk along a graph homomorphism pushes `HasStepIn S` forward to any `T` containing
`f '' S`. -/
theorem HasStepIn.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {S : Set V} {T : Set W} (hST : ∀ x ∈ S, f x ∈ T) {u v : V}
    {p : G.Walk u v} (hp : HasStepIn S p) : HasStepIn T (p.map f) := by
  obtain ⟨a, b, hab, p₁, p₂, ha, hb, rfl⟩ := hp
  refine ⟨f a, f b, f.map_adj hab, p₁.map f, p₂.map f, hST a ha, hST b hb, ?_⟩
  simp [SimpleGraph.Walk.map_append]

/-- Mapping a walk with a step in `Set.univ` along `f` produces a step in `Set.range f`. -/
theorem HasStepIn.map_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} {p : G.Walk u v} (hp : HasStepIn Set.univ p) :
    HasStepIn (Set.range f) (p.map f) :=
  hp.map f fun x _ ↦ Set.mem_range_self x

/-- A walk `p` satisfies `HasStepIn S p` if and only if some edge `s(a, b) ∈ p.edges` has both
endpoints `a` and `b` in `S`. -/
theorem hasStepIn_iff_exists_mem_edges {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    {p : G.Walk u v} :
    HasStepIn S p ↔ ∃ a b : V, a ∈ S ∧ b ∈ S ∧ s(a, b) ∈ p.edges := by
  constructor
  · rintro ⟨a, b, hab, p₁, p₂, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, by simp [SimpleGraph.Walk.edges_append]⟩
  · induction p with
    | nil =>
      rintro ⟨_, _, -, -, h⟩
      simp at h
    | @cons x y z hxy q ih =>
      rintro ⟨a, b, ha, hb, hmem⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, hxy, .nil, q, ha, hb, rfl⟩
        · exact ⟨b, a, hxy, .nil, q, hb, ha, rfl⟩
      · exact (ih ⟨a, b, ha, hb, hmem⟩).cons_right hxy

/-- If `p₁.append (Walk.cons hab p₂)` contains an edge with both endpoints in `T` and `a ∉ T`,
then such an edge occurs in either `p₁` or `p₂`. -/
theorem HasStepIn.of_append_cons_of_notMem {V : Type*} {G : SimpleGraph V} {T : Set V}
    {u a b v : V} {hab : G.Adj a b} {p₁ : G.Walk u a} {p₂ : G.Walk b v}
    (hp : HasStepIn T (p₁.append (SimpleGraph.Walk.cons hab p₂))) (ha : a ∉ T) :
    HasStepIn T p₁ ∨ HasStepIn T p₂ := by
  obtain ⟨c, d, hc, hd, hmem⟩ := hasStepIn_iff_exists_mem_edges.mp hp
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.mem_append,
    List.mem_cons] at hmem
  rcases hmem with hmem₁ | heq | hmem₂
  · exact Or.inl (hasStepIn_iff_exists_mem_edges.mpr ⟨c, d, hc, hd, hmem₁⟩)
  · rcases Sym2.eq_iff.mp heq with ⟨hca, -⟩ | ⟨-, hda⟩
    · exact (ha (hca ▸ hc)).elim
    · exact (ha (hda ▸ hd)).elim
  · exact Or.inr (hasStepIn_iff_exists_mem_edges.mpr ⟨c, d, hc, hd, hmem₂⟩)

/-- If a simple path `p₁.append (Walk.cons hab p₂)` has length at least `2`, then at least one of
`p₁` or `p₂` has distinct endpoints (and therefore still contains an edge). -/
theorem exists_step_after_split {V : Type*} {G : SimpleGraph V} {u a b v : V}
    {hab : G.Adj a b} {p₁ : G.Walk u a} {p₂ : G.Walk b v}
    (hp : (p₁.append (SimpleGraph.Walk.cons hab p₂)).IsPath)
    (hlen : 2 ≤ (p₁.append (SimpleGraph.Walk.cons hab p₂)).length) :
    u ≠ a ∨ b ≠ v := by
  by_contra h
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  have hp₁ : p₁.Nil := SimpleGraph.Walk.isPath_iff_nil.mp hp.of_append_left
  have hp₂ : p₂.Nil := SimpleGraph.Walk.isPath_iff_nil.mp hp.of_append_right.of_cons
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    hp₁.length_eq_zero, hp₂.length_eq_zero] at hlen
  omega

/-- Corollary of `exists_step_after_split`: splitting one edge out of a simple path of length at
least `2` leaves a step in either `p₁` or `p₂`. -/
theorem hasStepIn_left_or_right_of_split {V : Type*} {G : SimpleGraph V} {u a b v : V}
    {hab : G.Adj a b} {p₁ : G.Walk u a} {p₂ : G.Walk b v}
    (hp : (p₁.append (SimpleGraph.Walk.cons hab p₂)).IsPath)
    (hlen : 2 ≤ (p₁.append (SimpleGraph.Walk.cons hab p₂)).length) :
    HasStepIn Set.univ p₁ ∨ HasStepIn Set.univ p₂ :=
  (exists_step_after_split hp hlen).imp (fun h ↦ hasStepIn_univ_of_ne h p₁)
    (fun h ↦ hasStepIn_univ_of_ne h p₂)

private lemma mem_support_map_of_mem {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v z : V} {p : G.Walk u v} (hz : z ∈ p.support) :
    f z ∈ (p.map f).support := by
  rw [SimpleGraph.Walk.support_map]
  exact List.mem_map_of_mem hz

private lemma support_append_cons {V : Type*} {G : SimpleGraph V} {u a b v : V}
    (p₁ : G.Walk u a) (hab : G.Adj a b) (p₂ : G.Walk b v) :
    (p₁.append (SimpleGraph.Walk.cons hab p₂)).support = p₁.support ++ p₂.support := by
  rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]

private lemma isPath_append_cons_iff {V : Type*} {G : SimpleGraph V} {u a b v : V}
    {p₁ : G.Walk u a} {hab : G.Adj a b} {p₂ : G.Walk b v} :
    (p₁.append (SimpleGraph.Walk.cons hab p₂)).IsPath ↔
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support := by
  rw [SimpleGraph.Walk.isPath_def, support_append_cons, List.nodup_append',
    ← SimpleGraph.Walk.isPath_def, ← SimpleGraph.Walk.isPath_def]

private lemma isPath_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact hp.support_nodup.map hf

private lemma support_map_disjoint_of_disjoint {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (hd : p.support.Disjoint q.support) :
    (p.map f).support.Disjoint (q.map f).support := by
  intro w hw₁ hw₂
  simp only [SimpleGraph.Walk.support_map, List.mem_map] at hw₁ hw₂
  obtain ⟨a, ha, rfl⟩ := hw₁
  obtain ⟨b, hb, hab⟩ := hw₂
  exact hd ha (hf hab ▸ hb)

private lemma support_map_disjoint_of_range_disjoint {V V₁ V₂ : Type*} {G : SimpleGraph V}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f₁ : G₁ →g G) (f₂ : G₂ →g G)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂)) {u₁ v₁ : V₁} {u₂ v₂ : V₂}
    (p₁ : G₁.Walk u₁ v₁) (p₂ : G₂.Walk u₂ v₂) :
    (p₁.map f₁).support.Disjoint (p₂.map f₂).support := by
  intro w hw₁ hw₂
  simp only [SimpleGraph.Walk.support_map, List.mem_map] at hw₁ hw₂
  obtain ⟨a, -, rfl⟩ := hw₁
  obtain ⟨b, -, hab⟩ := hw₂
  exact Set.disjoint_left.mp hdisj (Set.mem_range_self a) (hab ▸ Set.mem_range_self b)

/-- Bridging Hamiltonian walks across a vertex partition via a single cross-edge produces a
Hamiltonian walk in `G`. -/
theorem isHamiltonian_bridge {V V₁ V₂ : Type*} [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a : V₁} {a' v : V₂} {p₁ : G₁.Walk u a} {p₂ : G₂.Walk a' v}
    (hp₁ : p₁.IsHamiltonian) (hp₂ : p₂.IsHamiltonian) (hadj : G.Adj (f₁ a) (f₂ a')) :
    ((p₁.map f₁).append (SimpleGraph.Walk.cons hadj (p₂.map f₂))).IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
  refine ⟨isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₁ hf₁ hp₁.isPath,
    isPath_map_of_injective f₂ hf₂ hp₂.isPath,
    support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₁ p₂⟩, fun w ↦ ?_⟩
  rw [support_append_cons, List.mem_append, SimpleGraph.Walk.support_map,
    SimpleGraph.Walk.support_map, List.mem_map, List.mem_map]
  rcases hcov w with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
  · exact Or.inl ⟨z₁, hp₁.mem_support z₁, rfl⟩
  · exact Or.inr ⟨z₂, hp₂.mem_support z₂, rfl⟩

/-- Splicing a Hamiltonian walk of `G₂` into an edge `a ~ b` of a Hamiltonian walk of `G₁` across a
vertex partition produces a Hamiltonian walk in `G`. -/
theorem isHamiltonian_splice {V V₁ V₂ : Type*} [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a b v : V₁} {hab : G₁.Adj a b} {p₁ : G₁.Walk u a} {p₂ : G₁.Walk b v}
    {a' b' : V₂} {r : G₂.Walk a' b'}
    (hp : (p₁.append (SimpleGraph.Walk.cons hab p₂)).IsHamiltonian) (hr : r.IsHamiltonian)
    (ha : G.Adj (f₁ a) (f₂ a')) (hb : G.Adj (f₂ b') (f₁ b)) :
    ((p₁.map f₁).append (SimpleGraph.Walk.cons ha
      ((r.map f₂).append (SimpleGraph.Walk.cons hb (p₂.map f₁))))).IsHamiltonian := by
  obtain ⟨hp₁, hp₂, hdisj₁₂⟩ := isPath_append_cons_iff.mp hp.isPath
  have hr_p₂ : ((r.map f₂).append (SimpleGraph.Walk.cons hb (p₂.map f₁))).IsPath :=
    isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₂ hf₂ hr.isPath,
      isPath_map_of_injective f₁ hf₁ hp₂,
      (support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₂ r).symm⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
  refine ⟨isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₁ hf₁ hp₁, hr_p₂, ?_⟩, fun w ↦ ?_⟩
  · rw [support_append_cons, List.disjoint_append_right]
    exact ⟨support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₁ r,
      support_map_disjoint_of_disjoint f₁ hf₁ hdisj₁₂⟩
  · rw [support_append_cons, support_append_cons, List.mem_append, List.mem_append]
    rcases hcov w with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
    · have hz₁ := hp.mem_support z₁
      rw [support_append_cons, List.mem_append] at hz₁
      rcases hz₁ with hz₁ | hz₁
      · exact Or.inl (mem_support_map_of_mem f₁ hz₁)
      · exact Or.inr (Or.inr (mem_support_map_of_mem f₁ hz₁))
    · exact Or.inr (Or.inl (mem_support_map_of_mem f₂ (hr.mem_support z₂)))

/-- Independent Hamiltonian walks in the two parts of a vertex partition form `P2C` paths in `G`. -/
theorem isP2CPaths_of_two_hamiltonian {V V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u v : V₁} {x y : V₂} {p : G₁.Walk u v} {q : G₂.Walk x y}
    (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) :
    IsP2CPaths (p.map f₁) (q.map f₂) := by
  refine ⟨isPath_map_of_injective f₁ hf₁ hp.isPath, isPath_map_of_injective f₂ hf₂ hq.isPath,
    support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p q, fun w ↦ ?_⟩
  rcases hcov w with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
  · exact Or.inl (mem_support_map_of_mem f₁ (hp.mem_support z₁))
  · exact Or.inr (mem_support_map_of_mem f₂ (hq.mem_support z₂))

/-- `HasP2C` wrapper for `isP2CPaths_of_two_hamiltonian`. -/
theorem hasP2C_of_two_hamiltonian {V V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u v : V₁} {x y : V₂} {p : G₁.Walk u v} {q : G₂.Walk x y}
    (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) :
    HasP2C G (f₁ u) (f₁ v) (f₂ x) (f₂ y) :=
  ⟨p.map f₁, q.map f₂, isP2CPaths_of_two_hamiltonian f₁ f₂ hf₁ hf₂ hdisj hcov hp hq⟩

/-- Extending the start of the first walk in a `P2C` cover of `G₁` by a Hamiltonian walk of `G₂`
across a single cross-edge produces `P2C` paths in `G`. -/
theorem isP2CPaths_bridge_one {V V₁ V₂ : Type*} [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {a v x y : V₁} {u b : V₂} {p : G₁.Walk a v} {q : G₁.Walk x y} {r : G₂.Walk u b}
    (hpq : IsP2CPaths p q) (hr : r.IsHamiltonian) (hadj : G.Adj (f₂ b) (f₁ a)) :
    IsP2CPaths ((r.map f₂).append (SimpleGraph.Walk.cons hadj (p.map f₁))) (q.map f₁) := by
  rcases hpq with ⟨hp, hq, hdisj_pq, hcov₁⟩
  refine ⟨isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₂ hf₂ hr.isPath,
      isPath_map_of_injective f₁ hf₁ hp,
      (support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p r).symm⟩,
    isPath_map_of_injective f₁ hf₁ hq, ?_, fun w ↦ ?_⟩
  · rw [support_append_cons, List.disjoint_append_left]
    exact ⟨(support_map_disjoint_of_range_disjoint f₁ f₂ hdisj q r).symm,
      support_map_disjoint_of_disjoint f₁ hf₁ hdisj_pq⟩
  · rw [support_append_cons, List.mem_append]
    rcases hcov w with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
    · rcases hcov₁ z₁ with hz₁ | hz₁
      · exact Or.inl (Or.inr (mem_support_map_of_mem f₁ hz₁))
      · exact Or.inr (mem_support_map_of_mem f₁ hz₁)
    · exact Or.inl (Or.inl (mem_support_map_of_mem f₂ (hr.mem_support z₂)))

/-- `HasP2C` wrapper for `isP2CPaths_bridge_one`. -/
theorem hasP2C_bridge_one {V V₁ V₂ : Type*} [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {a v x y : V₁} {u b : V₂} {r : G₂.Walk u b}
    (hpq : HasP2C G₁ a v x y) (hr : r.IsHamiltonian) (hadj : G.Adj (f₂ b) (f₁ a)) :
    HasP2C G (f₂ u) (f₁ v) (f₁ x) (f₁ y) := by
  obtain ⟨p, q, hpq⟩ := hpq
  exact ⟨_, _, isP2CPaths_bridge_one f₁ f₂ hf₁ hf₂ hdisj hcov hpq hr hadj⟩

/-- Splicing a Hamiltonian walk of `G₂` into an edge `a ~ b` of the first walk in a `P2C` cover of
`G₁` produces `P2C` paths in `G`. -/
theorem isP2CPaths_splice_hamiltonian {V V₁ V₂ : Type*} [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a b v x y : V₁} {hab : G₁.Adj a b} {p₁ : G₁.Walk u a} {p₂ : G₁.Walk b v}
    {q : G₁.Walk x y} {a' b' : V₂} {r : G₂.Walk a' b'}
    (hpq : IsP2CPaths (p₁.append (SimpleGraph.Walk.cons hab p₂)) q) (hr : r.IsHamiltonian)
    (ha : G.Adj (f₁ a) (f₂ a')) (hb : G.Adj (f₂ b') (f₁ b)) :
    IsP2CPaths ((p₁.map f₁).append (SimpleGraph.Walk.cons ha
      ((r.map f₂).append (SimpleGraph.Walk.cons hb (p₂.map f₁))))) (q.map f₁) := by
  rcases hpq with ⟨hp, hq, hdisj_pq, hcov₁⟩
  obtain ⟨hp₁, hp₂, hdisj₁₂⟩ := isPath_append_cons_iff.mp hp
  rw [support_append_cons, List.disjoint_append_left] at hdisj_pq
  have hr_p₂ : ((r.map f₂).append (SimpleGraph.Walk.cons hb (p₂.map f₁))).IsPath :=
    isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₂ hf₂ hr.isPath,
      isPath_map_of_injective f₁ hf₁ hp₂,
      (support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₂ r).symm⟩
  refine ⟨isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₁ hf₁ hp₁, hr_p₂, ?_⟩,
    isPath_map_of_injective f₁ hf₁ hq, ?_, fun w ↦ ?_⟩
  · rw [support_append_cons, List.disjoint_append_right]
    exact ⟨support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₁ r,
      support_map_disjoint_of_disjoint f₁ hf₁ hdisj₁₂⟩
  · rw [support_append_cons, support_append_cons, List.disjoint_append_left,
      List.disjoint_append_left]
    exact ⟨support_map_disjoint_of_disjoint f₁ hf₁ hdisj_pq.1,
      (support_map_disjoint_of_range_disjoint f₁ f₂ hdisj q r).symm,
      support_map_disjoint_of_disjoint f₁ hf₁ hdisj_pq.2⟩
  · rw [support_append_cons, support_append_cons, List.mem_append, List.mem_append]
    rcases hcov w with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
    · rcases hcov₁ z₁ with hz₁ | hz₁
      · rw [support_append_cons, List.mem_append] at hz₁
        rcases hz₁ with hz₁ | hz₁
        · exact Or.inl (Or.inl (mem_support_map_of_mem f₁ hz₁))
        · exact Or.inl (Or.inr (Or.inr (mem_support_map_of_mem f₁ hz₁)))
      · exact Or.inr (mem_support_map_of_mem f₁ hz₁)
    · exact Or.inl (Or.inr (Or.inl
        (mem_support_map_of_mem f₂ (hr.mem_support z₂))))

/-- `HasP2C` wrapper for `isP2CPaths_splice_hamiltonian`. -/
theorem hasP2C_splice_hamiltonian {V V₁ V₂ : Type*} [DecidableEq V₂]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a b v x y : V₁} {hab : G₁.Adj a b} {p₁ : G₁.Walk u a} {p₂ : G₁.Walk b v}
    {q : G₁.Walk x y} {a' b' : V₂} {r : G₂.Walk a' b'}
    (hpq : IsP2CPaths (p₁.append (SimpleGraph.Walk.cons hab p₂)) q) (hr : r.IsHamiltonian)
    (ha : G.Adj (f₁ a) (f₂ a')) (hb : G.Adj (f₂ b') (f₁ b)) :
    HasP2C G (f₁ u) (f₁ v) (f₁ x) (f₁ y) :=
  ⟨_, _, isP2CPaths_splice_hamiltonian f₁ f₂ hf₁ hf₂ hdisj hcov hpq hr ha hb⟩

/-- Bridging two `P2C` covers across a vertex partition via two cross-edges produces `P2C` paths in
`G`. -/
theorem isP2CPaths_cross_bridge {V V₁ V₂ : Type*}
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a' x b' : V₁} {a v b y : V₂}
    {p₁ : G₁.Walk u a'} {q₁ : G₁.Walk x b'} {p₂ : G₂.Walk a v} {q₂ : G₂.Walk b y}
    (hpq₁ : IsP2CPaths p₁ q₁) (hpq₂ : IsP2CPaths p₂ q₂)
    (ha : G.Adj (f₁ a') (f₂ a)) (hb : G.Adj (f₁ b') (f₂ b)) :
    IsP2CPaths ((p₁.map f₁).append (SimpleGraph.Walk.cons ha (p₂.map f₂)))
      ((q₁.map f₁).append (SimpleGraph.Walk.cons hb (q₂.map f₂))) := by
  rcases hpq₁ with ⟨hp₁, hq₁, hdisj₁, hcov₁⟩
  rcases hpq₂ with ⟨hp₂, hq₂, hdisj₂, hcov₂⟩
  refine ⟨isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₁ hf₁ hp₁,
      isPath_map_of_injective f₂ hf₂ hp₂,
      support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₁ p₂⟩,
    isPath_append_cons_iff.mpr ⟨isPath_map_of_injective f₁ hf₁ hq₁,
      isPath_map_of_injective f₂ hf₂ hq₂,
      support_map_disjoint_of_range_disjoint f₁ f₂ hdisj q₁ q₂⟩,
    ?_, fun w ↦ ?_⟩
  · rw [support_append_cons, support_append_cons, List.disjoint_append_left,
      List.disjoint_append_right, List.disjoint_append_right]
    exact ⟨⟨support_map_disjoint_of_disjoint f₁ hf₁ hdisj₁,
        support_map_disjoint_of_range_disjoint f₁ f₂ hdisj p₁ q₂⟩,
      ⟨(support_map_disjoint_of_range_disjoint f₁ f₂ hdisj q₁ p₂).symm,
        support_map_disjoint_of_disjoint f₂ hf₂ hdisj₂⟩⟩
  · rw [support_append_cons, support_append_cons, List.mem_append, List.mem_append]
    rcases hcov w with ⟨z₁, rfl⟩ | ⟨z₂, rfl⟩
    · rcases hcov₁ z₁ with hz₁ | hz₁
      · exact Or.inl (Or.inl (mem_support_map_of_mem f₁ hz₁))
      · exact Or.inr (Or.inl (mem_support_map_of_mem f₁ hz₁))
    · rcases hcov₂ z₂ with hz₂ | hz₂
      · exact Or.inl (Or.inr (mem_support_map_of_mem f₂ hz₂))
      · exact Or.inr (Or.inr (mem_support_map_of_mem f₂ hz₂))

/-- `HasP2C` wrapper for `isP2CPaths_cross_bridge`. -/
theorem hasP2C_cross_bridge {V V₁ V₂ : Type*}
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a' x b' : V₁} {a v b y : V₂}
    (hpq₁ : HasP2C G₁ u a' x b') (hpq₂ : HasP2C G₂ a v b y)
    (ha : G.Adj (f₁ a') (f₂ a)) (hb : G.Adj (f₁ b') (f₂ b)) :
    HasP2C G (f₁ u) (f₂ v) (f₁ x) (f₂ y) := by
  obtain ⟨p₁, q₁, hpq₁⟩ := hpq₁
  obtain ⟨p₂, q₂, hpq₂⟩ := hpq₂
  exact ⟨_, _, isP2CPaths_cross_bridge f₁ f₂ hf₁ hf₂ hdisj hcov hpq₁ hpq₂ ha hb⟩

/-- Splitting an edge `a ~ b` of a Hamiltonian walk `u ↝ x` in `G₁` and bridging `a, b` to a `P2C`
cover `a' ↝ v`, `b' ↝ y` of `G₂` produces `P2C` paths `f₁ u ↝ f₂ v` and `f₁ x ↝ f₂ y` in `G`. -/
theorem isP2CPaths_hamiltonian_splice_p2c {V V₁ V₂ : Type*} [DecidableEq V₁]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a b x : V₁} {hab : G₁.Adj a b} {p₁ : G₁.Walk u a} {p₂ : G₁.Walk b x}
    {a' v b' y : V₂} {q₁ : G₂.Walk a' v} {q₂ : G₂.Walk b' y}
    (hp : (p₁.append (SimpleGraph.Walk.cons hab p₂)).IsHamiltonian) (hq : IsP2CPaths q₁ q₂)
    (ha : G.Adj (f₁ a) (f₂ a')) (hb : G.Adj (f₁ b) (f₂ b')) :
    IsP2CPaths ((p₁.map f₁).append (SimpleGraph.Walk.cons ha (q₁.map f₂)))
      ((p₂.reverse.map f₁).append (SimpleGraph.Walk.cons hb (q₂.map f₂))) := by
  obtain ⟨hp₁, hp₂, hdisj₁₂⟩ := isPath_append_cons_iff.mp hp.isPath
  have hp₁₂ : IsP2CPaths p₁ p₂.reverse := by
    refine ⟨hp₁, hp₂.reverse, by simpa using hdisj₁₂, fun z₁ ↦ ?_⟩
    have hz₁ := hp.mem_support z₁
    rw [support_append_cons, List.mem_append] at hz₁
    simpa using hz₁
  exact isP2CPaths_cross_bridge f₁ f₂ hf₁ hf₂ hdisj hcov hp₁₂ hq ha hb

/-- `HasP2C` wrapper for `isP2CPaths_hamiltonian_splice_p2c`. -/
theorem hasP2C_hamiltonian_splice_p2c {V V₁ V₂ : Type*} [DecidableEq V₁]
    {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f₁ : G₁ →g G) (f₂ : G₂ →g G) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcov : ∀ w : V, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    {u a b x : V₁} {hab : G₁.Adj a b} {p₁ : G₁.Walk u a} {p₂ : G₁.Walk b x}
    {a' v b' y : V₂}
    (hp : (p₁.append (SimpleGraph.Walk.cons hab p₂)).IsHamiltonian) (hq : HasP2C G₂ a' v b' y)
    (ha : G.Adj (f₁ a) (f₂ a')) (hb : G.Adj (f₁ b) (f₂ b')) :
    HasP2C G (f₁ u) (f₂ v) (f₁ x) (f₂ y) := by
  obtain ⟨q₁, q₂, hq⟩ := hq
  exact ⟨_, _, isP2CPaths_hamiltonian_splice_p2c f₁ f₂ hf₁ hf₂ hdisj hcov hp hq ha hb⟩

/-- Two-element Hall distinct-representatives helper: if `1 ≤ S₁.card`, `1 ≤ S₂.card`, and
`2 ≤ (S₁ ∪ S₂).card`, there exist `x ∈ S₁` and `y ∈ S₂` with `x ≠ y`. -/
theorem exists_ne_mem_of_card {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (h₁ : 1 ≤ S₁.card) (h₂ : 1 ≤ S₂.card) (h₁₂ : 2 ≤ (S₁ ∪ S₂).card) :
    ∃ x ∈ S₁, ∃ y ∈ S₂, x ≠ y := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  by_cases hne : x₀ ≠ y₀
  · exact ⟨x₀, hx₀, y₀, hy₀, hne⟩
  · push Not at hne
    subst hne
    have hpos : 0 < ((S₁ ∪ S₂).erase x₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_union_left S₂ hx₀)]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hz_ne, hz_mem⟩ := Finset.mem_erase.mp hz
    rcases Finset.mem_union.mp hz_mem with hz₁ | hz₂
    · exact ⟨z, hz₁, x₀, hy₀, hz_ne⟩
    · exact ⟨x₀, hx₀, z, hz₂, hz_ne.symm⟩

end SplicingCombinators

/-! ### 4. Quasi-Johnson Graph $QJ(V, A)$ Carrier and Structural API -/

section QuasiJohnson

/-- Vertex type of the quasi-Johnson graph `quasiJohnsonGraph V A`: finite subsets of `V` whose
cardinality belongs to `A`. -/
abbrev QuasiJohnsonVertex (V : Type*) (A : Finset ℕ) : Type _ :=
  {s : Finset V // s.card ∈ A}

/-- `ConsecutiveIn A a b` holds when `a < b` are adjacent elements of `A` in the natural order
(both lie in `A` and no element of `A` lies strictly between `a` and `b`). -/
def ConsecutiveIn (A : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ c ∈ A, ¬ (a < c ∧ c < b)

/-- Definitional unfolding of `ConsecutiveIn`. -/
theorem consecutiveIn_def (A : Finset ℕ) (a b : ℕ) :
    ConsecutiveIn A a b = (a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ c ∈ A, ¬ (a < c ∧ c < b)) :=
  rfl

/-- Logical characterization of `ConsecutiveIn`. -/
@[simp, grind =]
theorem consecutiveIn_iff {A : Finset ℕ} {a b : ℕ} :
    ConsecutiveIn A a b ↔ a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ c ∈ A, ¬ (a < c ∧ c < b) :=
  Iff.rfl

/-- Decidability of `ConsecutiveIn A a b`. -/
instance instDecidableConsecutiveIn (A : Finset ℕ) (a b : ℕ) : Decidable (ConsecutiveIn A a b) := by
  unfold ConsecutiveIn
  infer_instance

/-- Under the increasing enumeration `A.orderEmbOfFin rfl : Fin A.card ↪o ℕ`, two elements of `A`
are consecutive if and only if their indices satisfy `i.val + 1 = j.val`. -/
theorem consecutiveIn_orderEmbOfFin_iff {A : Finset ℕ} (i j : Fin A.card) :
    ConsecutiveIn A (A.orderEmbOfFin rfl i) (A.orderEmbOfFin rfl j) ↔ i.val + 1 = j.val := by
  rw [consecutiveIn_iff, (A.orderEmbOfFin rfl).lt_iff_lt]
  refine ⟨fun ⟨_, _, hij, hmid⟩ ↦ ?_, fun hsucc ↦ ⟨Finset.orderEmbOfFin_mem A rfl i,
    Finset.orderEmbOfFin_mem A rfl j, ?_, fun c hc ⟨hac, hcb⟩ ↦ ?_⟩⟩
  · have hij_val : i.val < j.val := hij
    by_contra hne
    have hlt : i.val + 1 < j.val := by omega
    let k : Fin A.card := ⟨i.val + 1, lt_trans hlt j.isLt⟩
    have hik : i < k := Nat.lt_succ_self i.val
    have hkj : k < j := hlt
    exact hmid (A.orderEmbOfFin rfl k) (Finset.orderEmbOfFin_mem A rfl k)
      ⟨(A.orderEmbOfFin rfl).lt_iff_lt.mpr hik, (A.orderEmbOfFin rfl).lt_iff_lt.mpr hkj⟩
  · change i.val < j.val
    omega
  · obtain ⟨k, rfl⟩ : c ∈ Set.range (A.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    rw [(A.orderEmbOfFin rfl).lt_iff_lt] at hac hcb
    have hik : i.val < k.val := hac
    have hkj : k.val < j.val := hcb
    omega

/-- The **quasi-Johnson graph** $QJ(V, A)$ on `QuasiJohnsonVertex V A`: two subsets `u` and `v` are
adjacent if either they have the same cardinality `r` and share `r - 1` elements (intra-level
Johnson edge), or their cardinalities are consecutive in `A` and the smaller subset is contained in
the larger subset (inter-level inclusion edge). -/
def quasiJohnsonGraph (V : Type*) [DecidableEq V] (A : Finset ℕ) :
    SimpleGraph (QuasiJohnsonVertex V A) where
  Adj u v :=
    (u.1.card = v.1.card ∧ (u.1 ∩ v.1).card + 1 = u.1.card) ∨
      (u.1 ⊆ v.1 ∧ ConsecutiveIn A u.1.card v.1.card) ∨
      (v.1 ⊆ u.1 ∧ ConsecutiveIn A v.1.card u.1.card)
  symm.symm u v h := by
    rcases h with ⟨hc, hi⟩ | h | h
    · exact Or.inl ⟨hc.symm, by rwa [Finset.inter_comm, ← hc]⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨-, hi⟩ | ⟨-, hc⟩ | ⟨-, hc⟩
    · rw [Finset.inter_self] at hi; omega
    · exact Nat.lt_irrefl _ hc.2.2.1
    · exact Nat.lt_irrefl _ hc.2.2.1⟩

/-- Definitional unfolding of `quasiJohnsonGraph` adjacency. -/
theorem quasiJohnsonGraph_def (V : Type*) [DecidableEq V] (A : Finset ℕ) :
    (quasiJohnsonGraph V A).Adj = fun u v ↦
      (u.1.card = v.1.card ∧ (u.1 ∩ v.1).card + 1 = u.1.card) ∨
        (u.1 ⊆ v.1 ∧ ConsecutiveIn A u.1.card v.1.card) ∨
        (v.1 ⊆ u.1 ∧ ConsecutiveIn A v.1.card u.1.card) :=
  rfl

/-- Adjacency characterization in `quasiJohnsonGraph V A`. -/
@[simp, grind =]
theorem quasiJohnsonGraph_adj {V : Type*} [DecidableEq V] {A : Finset ℕ}
    (u v : QuasiJohnsonVertex V A) :
    (quasiJohnsonGraph V A).Adj u v ↔
      (u.1.card = v.1.card ∧ (u.1 ∩ v.1).card + 1 = u.1.card) ∨
        (u.1 ⊆ v.1 ∧ ConsecutiveIn A u.1.card v.1.card) ∨
        (v.1 ⊆ u.1 ∧ ConsecutiveIn A v.1.card u.1.card) :=
  Iff.rfl

/-- Decidable adjacency for `quasiJohnsonGraph V A`. -/
instance instDecidableRelQuasiJohnsonGraphAdj (V : Type*) [DecidableEq V] (A : Finset ℕ) :
    DecidableRel (quasiJohnsonGraph V A).Adj := fun u v ↦ by
  unfold quasiJohnsonGraph
  dsimp only
  infer_instance

/-- Vertices of equal cardinality in `quasiJohnsonGraph V A` are adjacent iff their intersection has
size `u.1.card - 1`. -/
theorem quasiJohnsonGraph_adj_of_card_eq {V : Type*} [DecidableEq V] {A : Finset ℕ}
    {u v : QuasiJohnsonVertex V A} (h : u.1.card = v.1.card) :
    (quasiJohnsonGraph V A).Adj u v ↔ (u.1 ∩ v.1).card + 1 = u.1.card := by
  rw [quasiJohnsonGraph_adj]
  refine ⟨fun hadj ↦ ?_, fun hi ↦ Or.inl ⟨h, hi⟩⟩
  rcases hadj with ⟨-, hi⟩ | ⟨-, hc⟩ | ⟨-, hc⟩
  · exact hi
  · exact absurd (h ▸ hc.2.2.1) (Nat.lt_irrefl _)
  · exact absurd (h ▸ hc.2.2.1) (Nat.lt_irrefl _)

/-- Vertices at consecutive cardinalities `ConsecutiveIn A u.1.card v.1.card` are adjacent in
`quasiJohnsonGraph V A` iff `u.1 ⊆ v.1`. -/
theorem quasiJohnsonGraph_adj_of_consecutiveIn {V : Type*} [DecidableEq V] {A : Finset ℕ}
    {u v : QuasiJohnsonVertex V A} (h : ConsecutiveIn A u.1.card v.1.card) :
    (quasiJohnsonGraph V A).Adj u v ↔ u.1 ⊆ v.1 := by
  rw [quasiJohnsonGraph_adj]
  refine ⟨fun hadj ↦ ?_, fun hsub ↦ Or.inr (Or.inl ⟨hsub, h⟩)⟩
  rcases hadj with ⟨heq, -⟩ | ⟨hsub, -⟩ | ⟨-, hc⟩
  · exact absurd (heq ▸ h.2.2.1) (Nat.lt_irrefl _)
  · exact hsub
  · exact absurd (lt_trans h.2.2.1 hc.2.2.1) (Nat.lt_irrefl _)

/-- Vertices whose cardinalities are neither equal nor consecutive in `A` are never adjacent in
`quasiJohnsonGraph V A`. -/
theorem not_quasiJohnsonGraph_adj_of_not_consecutive {V : Type*} [DecidableEq V] {A : Finset ℕ}
    {u v : QuasiJohnsonVertex V A} (hne : u.1.card ≠ v.1.card)
    (h₁ : ¬ ConsecutiveIn A u.1.card v.1.card) (h₂ : ¬ ConsecutiveIn A v.1.card u.1.card) :
    ¬ (quasiJohnsonGraph V A).Adj u v := by
  rw [quasiJohnsonGraph_adj]
  rintro (⟨heq, -⟩ | ⟨-, hc⟩ | ⟨-, hc⟩)
  · exact hne heq
  · exact h₁ hc
  · exact h₂ hc

/-- Level index `0, 1, ..., A.card - 1` of a vertex `u : QuasiJohnsonVertex V A` under the strictly
increasing enumeration of `A`. -/
def quasiJohnsonLevel {V : Type*} (A : Finset ℕ) (u : QuasiJohnsonVertex V A) : Fin A.card :=
  (A.orderIsoOfFin rfl).symm ⟨u.1.card, u.2⟩

/-- Evaluating `A.orderEmbOfFin rfl` at `quasiJohnsonLevel A u` recovers `u.1.card`. -/
@[simp, grind =]
theorem orderEmbOfFin_quasiJohnsonLevel {V : Type*} (A : Finset ℕ) (u : QuasiJohnsonVertex V A) :
    A.orderEmbOfFin rfl (quasiJohnsonLevel A u) = u.1.card := by
  rw [ ← Finset.coe_orderIsoOfFin_apply, quasiJohnsonLevel, OrderIso.apply_symm_apply]

/-- Two vertices lie in the same level iff they have equal subset cardinalities. -/
theorem quasiJohnsonLevel_eq_iff {V : Type*} {A : Finset ℕ} {u v : QuasiJohnsonVertex V A} :
    quasiJohnsonLevel A u = quasiJohnsonLevel A v ↔ u.1.card = v.1.card := by
  rw [← (A.orderEmbOfFin rfl).eq_iff_eq, orderEmbOfFin_quasiJohnsonLevel,
    orderEmbOfFin_quasiJohnsonLevel]

/-- Level index ordering agrees with subset cardinality ordering (`<`). -/
theorem quasiJohnsonLevel_lt_iff {V : Type*} {A : Finset ℕ} {u v : QuasiJohnsonVertex V A} :
    quasiJohnsonLevel A u < quasiJohnsonLevel A v ↔ u.1.card < v.1.card := by
  rw [← (A.orderEmbOfFin rfl).lt_iff_lt, orderEmbOfFin_quasiJohnsonLevel,
    orderEmbOfFin_quasiJohnsonLevel]

/-- Adjacency in `quasiJohnsonGraph V A` expressed via `quasiJohnsonLevel`. -/
theorem quasiJohnsonGraph_adj_iff_level {V : Type*} [DecidableEq V] {A : Finset ℕ}
    (u v : QuasiJohnsonVertex V A) :
    (quasiJohnsonGraph V A).Adj u v ↔
      (quasiJohnsonLevel A u = quasiJohnsonLevel A v ∧ (u.1 ∩ v.1).card + 1 = u.1.card) ∨
        (u.1 ⊆ v.1 ∧ (quasiJohnsonLevel A u).val + 1 = (quasiJohnsonLevel A v).val) ∨
        (v.1 ⊆ u.1 ∧ (quasiJohnsonLevel A v).val + 1 = (quasiJohnsonLevel A u).val) := by
  have hc₁ : ConsecutiveIn A u.1.card v.1.card ↔
      (quasiJohnsonLevel A u).val + 1 = (quasiJohnsonLevel A v).val := by
    conv_lhs =>
      rw [← orderEmbOfFin_quasiJohnsonLevel A u, ← orderEmbOfFin_quasiJohnsonLevel A v,
        consecutiveIn_orderEmbOfFin_iff]
  have hc₂ : ConsecutiveIn A v.1.card u.1.card ↔
      (quasiJohnsonLevel A v).val + 1 = (quasiJohnsonLevel A u).val := by
    conv_lhs =>
      rw [← orderEmbOfFin_quasiJohnsonLevel A v, ← orderEmbOfFin_quasiJohnsonLevel A u,
        consecutiveIn_orderEmbOfFin_iff]
  rw [quasiJohnsonGraph_adj, quasiJohnsonLevel_eq_iff, hc₁, hc₂]

/-- Induced subgraph embedding of a single level `SimpleGraph.johnsonGraph V a` into
`quasiJohnsonGraph V A` for `a ∈ A`. -/
def quasiJohnsonLevelEmb (V : Type*) [DecidableEq V] {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    SimpleGraph.johnsonGraph V a ↪g quasiJohnsonGraph V A where
  toFun s := ⟨s.1, s.2.symm ▸ ha⟩
  inj' _ _ h := Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' {s t} := by
    change (quasiJohnsonGraph V A).Adj ⟨s.1, _⟩ ⟨t.1, _⟩ ↔ (SimpleGraph.johnsonGraph V a).Adj s t
    rw [quasiJohnsonGraph_adj_of_card_eq (s.2.trans t.2.symm), SimpleGraph.johnsonGraph_adj]
    dsimp only
    rw [s.2]

@[simp, grind =]
theorem quasiJohnsonLevelEmb_apply_val (V : Type*) [DecidableEq V] {A : Finset ℕ} {a : ℕ}
    (ha : a ∈ A) (s : {s : Finset V // s.card = a}) :
    (quasiJohnsonLevelEmb V ha s).1 = s.1 :=
  rfl

/-- The range of `quasiJohnsonLevelEmb V ha` is `{u | u.1.card = a}`. -/
theorem range_quasiJohnsonLevelEmb (V : Type*) [DecidableEq V] {A : Finset ℕ} {a : ℕ}
    (ha : a ∈ A) :
    Set.range (quasiJohnsonLevelEmb V ha) = {u : QuasiJohnsonVertex V A | u.1.card = a} := by
  ext u
  exact ⟨by rintro ⟨s, rfl⟩; exact s.2, fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩⟩

/-- Canonical graph isomorphism `quasiJohnsonGraph V {a} ≃g SimpleGraph.johnsonGraph V a`. -/
def quasiJohnsonGraphSingletonIso (V : Type*) [DecidableEq V] (a : ℕ) :
    quasiJohnsonGraph V {a} ≃g SimpleGraph.johnsonGraph V a where
  toFun u := ⟨u.1, Finset.mem_singleton.mp u.2⟩
  invFun s := ⟨s.1, Finset.mem_singleton.mpr s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have hu : u.1.card = a := Finset.mem_singleton.mp u.2
    have hv : v.1.card = a := Finset.mem_singleton.mp v.2
    change (SimpleGraph.johnsonGraph V a).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ ↔
      (quasiJohnsonGraph V {a}).Adj u v
    rw [quasiJohnsonGraph_adj_of_card_eq (hu.trans hv.symm), SimpleGraph.johnsonGraph_adj, hu]

@[simp, grind =]
theorem quasiJohnsonGraphSingletonIso_apply_val (V : Type*) [DecidableEq V] (a : ℕ)
    (u : QuasiJohnsonVertex V {a}) :
    (quasiJohnsonGraphSingletonIso V a u).1 = u.1 :=
  rfl

@[simp, grind =]
theorem quasiJohnsonGraphSingletonIso_symm_apply_val (V : Type*) [DecidableEq V] (a : ℕ)
    (s : {s : Finset V // s.card = a}) :
    ((quasiJohnsonGraphSingletonIso V a).symm s).1 = s.1 :=
  rfl

/-- Induced subgraph embedding `quasiJohnsonGraph V B ↪g quasiJohnsonGraph V A` for any
order-convex subset `B ⊆ A` in `A`. -/
def quasiJohnsonGraphConvexEmb (V : Type*) [DecidableEq V] {A B : Finset ℕ} (hBA : B ⊆ A)
    (hconv : ∀ x ∈ B, ∀ y ∈ B, ∀ c ∈ A, x < c → c < y → c ∈ B) :
    quasiJohnsonGraph V B ↪g quasiJohnsonGraph V A where
  toFun u := ⟨u.1, hBA u.2⟩
  inj' _ _ h := Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' {u v} := by
    have hcons {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) : ConsecutiveIn A x y ↔ ConsecutiveIn B x y :=
      ⟨fun ⟨_, _, hxy, hm⟩ ↦ ⟨hx, hy, hxy, fun c hcB h ↦ hm c (hBA hcB) h⟩,
        fun ⟨_, _, hxy, hm⟩ ↦ ⟨hBA hx, hBA hy, hxy,
          fun c hcA ⟨hxc, hcy⟩ ↦ hm c (hconv x hx y hy c hcA hxc hcy) ⟨hxc, hcy⟩⟩⟩
    change (quasiJohnsonGraph V A).Adj ⟨u.1, hBA u.2⟩ ⟨v.1, hBA v.2⟩ ↔
      (quasiJohnsonGraph V B).Adj u v
    simp only [quasiJohnsonGraph_adj, hcons u.2 v.2, hcons v.2 u.2]

@[simp, grind =]
theorem quasiJohnsonGraphConvexEmb_apply_val (V : Type*) [DecidableEq V] {A B : Finset ℕ}
    (hBA : B ⊆ A) (hconv : ∀ x ∈ B, ∀ y ∈ B, ∀ c ∈ A, x < c → c < y → c ∈ B)
    (u : QuasiJohnsonVertex V B) :
    (quasiJohnsonGraphConvexEmb V hBA hconv u).1 = u.1 :=
  rfl

/-- The range of `quasiJohnsonGraphConvexEmb` consists of subsets whose cardinality lies in `B`. -/
theorem range_quasiJohnsonGraphConvexEmb (V : Type*) [DecidableEq V] {A B : Finset ℕ}
    (hBA : B ⊆ A) (hconv : ∀ x ∈ B, ∀ y ∈ B, ∀ c ∈ A, x < c → c < y → c ∈ B) :
    Set.range (quasiJohnsonGraphConvexEmb V hBA hconv) =
      {u : QuasiJohnsonVertex V A | u.1.card ∈ B} := by
  ext u
  exact ⟨by rintro ⟨s, rfl⟩; exact s.2, fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩⟩

/-- Lower-threshold induced embedding `quasiJohnsonGraph V (A.filter (· ≤ k)) ↪g
quasiJohnsonGraph V A`. -/
def quasiJohnsonGraphLeEmb (V : Type*) [DecidableEq V] (A : Finset ℕ) (k : ℕ) :
    quasiJohnsonGraph V (A.filter (· ≤ k)) ↪g quasiJohnsonGraph V A :=
  quasiJohnsonGraphConvexEmb V (Finset.filter_subset _ A) fun _ _ _ hy _ hcA _ hcy ↦
    Finset.mem_filter.mpr ⟨hcA, le_of_lt (lt_of_lt_of_le hcy (Finset.mem_filter.mp hy).2)⟩

/-- Upper-threshold induced embedding `quasiJohnsonGraph V (A.filter (k < ·)) ↪g
quasiJohnsonGraph V A`. -/
def quasiJohnsonGraphGtEmb (V : Type*) [DecidableEq V] (A : Finset ℕ) (k : ℕ) :
    quasiJohnsonGraph V (A.filter (k < ·)) ↪g quasiJohnsonGraph V A :=
  quasiJohnsonGraphConvexEmb V (Finset.filter_subset _ A) fun _ hx _ _ _ hcA hxc _ ↦
    Finset.mem_filter.mpr ⟨hcA, lt_trans (Finset.mem_filter.mp hx).2 hxc⟩

/-- Order-interval induced embedding `quasiJohnsonGraph V (A ∩ Finset.Icc lo hi) ↪g
quasiJohnsonGraph V A`. -/
def quasiJohnsonGraphIccEmb (V : Type*) [DecidableEq V] (A : Finset ℕ) (lo hi : ℕ) :
    quasiJohnsonGraph V (A ∩ Finset.Icc lo hi) ↪g quasiJohnsonGraph V A :=
  quasiJohnsonGraphConvexEmb V Finset.inter_subset_left fun _ hx _ hy _ hcA hxc hcy ↦ by
    have hx' := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    have hy' := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
    exact Finset.mem_inter.mpr ⟨hcA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

@[simp, grind =]
theorem quasiJohnsonGraphLeEmb_apply_val (V : Type*) [DecidableEq V] (A : Finset ℕ) (k : ℕ)
    (u : QuasiJohnsonVertex V (A.filter (· ≤ k))) :
    (quasiJohnsonGraphLeEmb V A k u).1 = u.1 :=
  rfl

@[simp, grind =]
theorem quasiJohnsonGraphGtEmb_apply_val (V : Type*) [DecidableEq V] (A : Finset ℕ) (k : ℕ)
    (u : QuasiJohnsonVertex V (A.filter (k < ·))) :
    (quasiJohnsonGraphGtEmb V A k u).1 = u.1 :=
  rfl

@[simp, grind =]
theorem quasiJohnsonGraphIccEmb_apply_val (V : Type*) [DecidableEq V] (A : Finset ℕ) (lo hi : ℕ)
    (u : QuasiJohnsonVertex V (A ∩ Finset.Icc lo hi)) :
    (quasiJohnsonGraphIccEmb V A lo hi u).1 = u.1 :=
  rfl

/-- The lower and upper threshold embeddings into `quasiJohnsonGraph V A` have disjoint ranges. -/
theorem disjoint_range_quasiJohnsonGraphLeEmb_gtEmb (V : Type*) [DecidableEq V] (A : Finset ℕ)
    (k : ℕ) :
    Disjoint (Set.range (quasiJohnsonGraphLeEmb V A k))
      (Set.range (quasiJohnsonGraphGtEmb V A k)) := by
  rw [quasiJohnsonGraphLeEmb, quasiJohnsonGraphGtEmb, range_quasiJohnsonGraphConvexEmb,
    range_quasiJohnsonGraphConvexEmb, Set.disjoint_left]
  intro u hu₁ hu₂
  have hle := (Finset.mem_filter.mp hu₁).2
  have hgt := (Finset.mem_filter.mp hu₂).2
  omega

/-- Every vertex of `quasiJohnsonGraph V A` lies in either the `≤ k` or `k <` threshold part. -/
theorem mem_range_quasiJohnsonGraphLeEmb_or_gtEmb (V : Type*) [DecidableEq V] (A : Finset ℕ)
    (k : ℕ) (w : QuasiJohnsonVertex V A) :
    w ∈ Set.range (quasiJohnsonGraphLeEmb V A k) ∨
      w ∈ Set.range (quasiJohnsonGraphGtEmb V A k) := by
  rw [quasiJohnsonGraphLeEmb, quasiJohnsonGraphGtEmb, range_quasiJohnsonGraphConvexEmb,
    range_quasiJohnsonGraphConvexEmb]
  rcases le_or_gt w.1.card k with hle | hgt
  · exact Or.inl (Finset.mem_filter.mpr ⟨w.2, hle⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨w.2, hgt⟩)

/-- The ranges of `quasiJohnsonGraphLeEmb` and `quasiJohnsonGraphGtEmb` partition `Set.univ`. -/
theorem range_quasiJohnsonGraphLeEmb_union_gtEmb (V : Type*) [DecidableEq V] (A : Finset ℕ)
    (k : ℕ) :
    Set.range (quasiJohnsonGraphLeEmb V A k) ∪ Set.range (quasiJohnsonGraphGtEmb V A k) =
      Set.univ :=
  Set.eq_univ_of_forall (mem_range_quasiJohnsonGraphLeEmb_or_gtEmb V A k)

/-- Complement isomorphism `quasiJohnsonGraph V A ≃g quasiJohnsonGraph V (A.image (card V - ·))`
when every `a ∈ A` satisfies `a ≤ Fintype.card V`. -/
def quasiJohnsonGraphComplIso {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ≤ Fintype.card V) :
    quasiJohnsonGraph V A ≃g quasiJohnsonGraph V (A.image (Fintype.card V - ·)) where
  toFun u := ⟨u.1ᶜ, Finset.mem_image.mpr ⟨u.1.card, u.2, (Finset.card_compl u.1).symm⟩⟩
  invFun w := ⟨w.1ᶜ, by
    obtain ⟨a, ha, hwa⟩ := Finset.mem_image.mp w.2
    have hale := hA a ha
    have hcard : (w.1ᶜ).card = a := by rw [Finset.card_compl, ← hwa]; omega
    exact hcard ▸ ha⟩
  left_inv u := Subtype.ext (compl_compl u.1)
  right_inv w := Subtype.ext (compl_compl w.1)
  map_rel_iff' {u v} := by
    have hu_le : u.1.card ≤ Fintype.card V := hA u.1.card u.2
    have hv_le : v.1.card ≤ Fintype.card V := hA v.1.card v.2
    have hcons {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
        ConsecutiveIn (A.image (Fintype.card V - ·)) (Fintype.card V - a) (Fintype.card V - b) ↔
          ConsecutiveIn A b a := by
      have ha_le := hA a ha
      have hb_le := hA b hb
      simp only [consecutiveIn_iff, Finset.mem_image]
      refine ⟨fun ⟨_, _, hlt, hm⟩ ↦ ⟨hb, ha, by omega, fun c hc ⟨hbc, hca⟩ ↦ ?_⟩,
        fun ⟨_, _, hlt, hm⟩ ↦ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by omega, ?_⟩⟩
      · have hc_le := hA c hc
        exact hm (Fintype.card V - c) ⟨c, hc, rfl⟩ ⟨by omega, by omega⟩
      · rintro _ ⟨c, hc, rfl⟩ ⟨h1, h2⟩
        have hc_le := hA c hc
        exact hm c hc ⟨by omega, by omega⟩
    have hsame : ((u.1ᶜ).card = (v.1ᶜ).card ∧ (u.1ᶜ ∩ v.1ᶜ).card + 1 = (u.1ᶜ).card) ↔
        (u.1.card = v.1.card ∧ (u.1 ∩ v.1).card + 1 = u.1.card) := by
      rw [Finset.card_compl, Finset.card_compl, ← Finset.compl_union, Finset.card_compl]
      have hui := Finset.card_union_add_card_inter u.1 v.1
      have huniv : (u.1 ∪ v.1).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    change (quasiJohnsonGraph V (A.image (Fintype.card V - ·))).Adj ⟨u.1ᶜ, _⟩ ⟨v.1ᶜ, _⟩ ↔
      (quasiJohnsonGraph V A).Adj u v
    rw [quasiJohnsonGraph_adj, quasiJohnsonGraph_adj]
    dsimp only
    rw [hsame, Finset.card_compl, Finset.card_compl, Finset.compl_subset_compl,
      Finset.compl_subset_compl, hcons u.2 v.2, hcons v.2 u.2]
    tauto

@[simp, grind =]
theorem quasiJohnsonGraphComplIso_apply_val {V : Type*} [Fintype V] [DecidableEq V] {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ≤ Fintype.card V) (u : QuasiJohnsonVertex V A) :
    (quasiJohnsonGraphComplIso hA u).1 = u.1ᶜ :=
  rfl

@[simp, grind =]
theorem quasiJohnsonGraphComplIso_symm_apply_val {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≤ Fintype.card V)
    (w : QuasiJohnsonVertex V (A.image (Fintype.card V - ·))) :
    ((quasiJohnsonGraphComplIso hA).symm w).1 = w.1ᶜ :=
  rfl

/-- Exact vertex count of `quasiJohnsonGraph V A`:
`Fintype.card (QuasiJohnsonVertex V A) = ∑ a ∈ A, (Fintype.card V).choose a`. -/
theorem card_quasiJohnsonVertex {V : Type*} [Fintype V] (A : Finset ℕ) :
    Fintype.card (QuasiJohnsonVertex V A) = ∑ a ∈ A, (Fintype.card V).choose a := by
  classical
  let e : QuasiJohnsonVertex V A ≃ Σ a : A, {s : Finset V // s.card = a.1} :=
    { toFun := fun u ↦ ⟨⟨u.1.card, u.2⟩, ⟨u.1, rfl⟩⟩
      invFun := fun ⟨a, s⟩ ↦ ⟨s.1, s.2.symm ▸ a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [SimpleGraph.card_finset_card_eq, Finset.univ_eq_attach]
  exact A.sum_attach fun a ↦ (Fintype.card V).choose a

end QuasiJohnson

end Papers.arxiv_2507_15463
