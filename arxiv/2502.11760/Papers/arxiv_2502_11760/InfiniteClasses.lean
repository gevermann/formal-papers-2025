module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2502_11760.BasicResults

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Infinite Classes of AR-Graphs

Formalizes all six infinite families of AR-graphs constructed in Section 3 of Manattu and
Lakshmanan S (`arXiv:2502.11760`) on canonical `SimpleGraph` carriers:

1. Finite graphs of maximum degree at most `2`, specialized to paths (`SimpleGraph.pathGraph n`)
   and cycles (`SimpleGraph.cycleGraph n`).
2. Attaching a path of arbitrary length `k` to a vertex of a cycle `cycleGraph n` (`3 ≤ n`), via
   the canonical path-attachment operation `attachPath`.
3. Attaching a path of arbitrary length `k` to a pendant vertex (or vertex of degree at most `1`)
   in any AR-graph.
4. Attaching a path of length `k ≥ 2` to a degree-`2` vertex in any AR-graph.
5. Attaching a path of positive length `L i ≥ 1` to every vertex `i` of a cycle `cycleGraph n`
   (`3 ≤ n`), formalizing both the consecutive-odd construction for `m ≥ 4n - 1` and the
   corona-extension labeling for `m ≤ 4n - 2` (valid for all `m ≥ 2n`).
6. The Cartesian product `cycleGraph n □ (⊤ : SimpleGraph (Fin 2))` ($C_n \square K_2$) for
   all `3 ≤ n`.

## Main declarations

- `Papers.arxiv_2502_11760.isARGraph_of_forall_degree_le_two`,
  `Papers.arxiv_2502_11760.isARGraph_pathGraph`,
  `Papers.arxiv_2502_11760.isARGraph_cycleGraph`: Bounded-degree-`2`, path, and cycle families.
- `Papers.arxiv_2502_11760.attachPath`: Canonical graph operation attaching a path of `k` edges
  to a specified vertex `v₀` of `G` on `V ⊕ Fin k`.
- `Papers.arxiv_2502_11760.isARGraph_of_unique_degree_three`,
  `Papers.arxiv_2502_11760.isARGraph_attachPath_cycleGraph`: Attaching a path to a cycle.
- `Papers.arxiv_2502_11760.isARGraph_attachPath_pendant`,
  `Papers.arxiv_2502_11760.isARGraph_attachPath_of_degree_le_one`: Attaching a path to a
  pendant vertex of an AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_attachPath_degree_two`: Attaching a path of length `≥ 2`
  to a degree-`2` vertex of an AR-graph.
- `Papers.arxiv_2502_11760.attachPathsToCycle`,
  `Papers.arxiv_2502_11760.isARGraph_attachPathsToCycle`: Attaching paths to every vertex of a
  cycle.
- `Papers.arxiv_2502_11760.isARGraph_cycleGraph_boxProd_completeGraph_two`,
  `Papers.arxiv_2502_11760.isARGraph_cycleGraph_boxProd_pathGraph_two`: The prism family
  $C_n \square K_2$.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:230-232`: Family (1) (`isARGraph_of_forall_degree_le_two`,
  `isARGraph_pathGraph`, `isARGraph_cycleGraph`).
- `An_Edge_Labeling_arxiv.tex:233-235`: Family (2) (`isARGraph_of_unique_degree_three`,
  `isARGraph_attachPath_cycleGraph`).
- `An_Edge_Labeling_arxiv.tex:236-238`: Family (3) (`isARGraph_attachPath_pendant`,
  `isARGraph_attachPath_of_degree_le_one`).
- `An_Edge_Labeling_arxiv.tex:239-241`: Family (4) (`isARGraph_attachPath_degree_two`).
- `An_Edge_Labeling_arxiv.tex:242-253`: Family (5) (`attachPathsToCycle`,
  `isARGraph_attachPathsToCycle_of_four_mul_sub_one_le`,
  `isARGraph_attachPathsToCycle_corona_ext`, `isARGraph_attachPathsToCycle`).
- `An_Edge_Labeling_arxiv.tex:255-262`: Family (6)
  (`isARGraph_cycleGraph_boxProd_completeGraph_two`,
  `isARGraph_cycleGraph_boxProd_pathGraph_two`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Internal Labeling and Incidence Helpers -/

private lemma isARGraph_of_edgeEquiv {V α : Type*} [Fintype α] {G : SimpleGraph V}
    [Fintype G.edgeSet] (ev : α ≃ G.edgeSet) (ℓ : α → ℕ) (hℓ_inj : Function.Injective ℓ)
    (hℓ_bnd : ∀ a : α, 1 ≤ ℓ a ∧ ℓ a ≤ Fintype.card α)
    (hvert : ∀ v : V, IsARVertex G (fun e ↦ ℓ (ev.symm e)) v) :
    IsARGraph G := by
  rw [isARGraph_def]
  have hcard : #G.edgeFinset = Fintype.card α := by
    rw [edgeFinset, Set.toFinset_card]; exact Fintype.card_congr ev.symm
  let f : G.EdgeLabeling ℕ := fun e ↦ ℓ (ev.symm e)
  refine ⟨f, isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr
    ⟨hℓ_inj.comp ev.symm.injective, hvert⟩, fun e ↦ ?_⟩⟩
  rw [hcard]; exact hℓ_bnd (ev.symm e)

private lemma incidentLabelFinset_eq_triple {V : Type*} {G : SimpleGraph V}
    (f : G.EdgeLabeling ℕ) {v w₁ w₂ w₃ : V} [Fintype (G.incidenceSet v)]
    (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (h₃ : G.Adj v w₃)
    (hadj : ∀ w, G.Adj v w → w = w₁ ∨ w = w₂ ∨ w = w₃) :
    incidentLabelFinset G f v =
      {f ⟨s(v, w₁), h₁⟩, f ⟨s(v, w₂), h₂⟩, f ⟨s(v, w₃), h₃⟩} := by
  ext c
  rw [mem_incidentLabelFinset_iff]
  simp only [mem_insert, mem_singleton]
  exact ⟨fun ⟨w, hw, hc⟩ ↦ (hadj w hw).elim (fun h ↦ by subst h; exact Or.inl hc.symm)
    (fun h ↦ h.elim (fun h ↦ by subst h; exact Or.inr (Or.inl hc.symm))
      (fun h ↦ by subst h; exact Or.inr (Or.inr hc.symm))),
    fun h ↦ h.elim (fun hc ↦ ⟨w₁, h₁, hc.symm⟩)
      (fun h ↦ h.elim (fun hc ↦ ⟨w₂, h₂, hc.symm⟩) (fun hc ↦ ⟨w₃, h₃, hc.symm⟩))⟩

private lemma splitLabeling_exists {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {m : ℕ} (hm : Fintype.card α = m) (A : Finset ℕ) (hA_sub : A ⊆ Icc 1 m)
    (hcard : Fintype.card {a : α // P a} = #A) :
    ∃ ℓ : α → ℕ, Function.Injective ℓ ∧ (∀ a, 1 ≤ ℓ a ∧ ℓ a ≤ m) ∧
      (∀ a, P a → ℓ a ∈ A) ∧ (∀ c ∈ A, ∃ a, P a ∧ ℓ a = c) := by
  let B : Finset ℕ := (Icc 1 m) \ A
  have hA_le : #A ≤ m := by
    have := card_le_card hA_sub; rw [Nat.card_Icc] at this; omega
  have hB_card : #B = Fintype.card {a : α // ¬ P a} := by
    rw [card_sdiff_of_subset hA_sub, Nat.card_Icc, Fintype.card_subtype_compl, hm, hcard]; omega
  let eA : {a : α // P a} ≃ A := Fintype.equivOfCardEq (by simp [hcard])
  let eB : {a : α // ¬ P a} ≃ B := Fintype.equivOfCardEq (by simp [hB_card])
  let ℓ : α → ℕ := fun a ↦ if h : P a then (eA ⟨a, h⟩).1 else (eB ⟨a, h⟩).1
  refine ⟨ℓ, fun a₁ a₂ heq ↦ ?_, fun a ↦ ?_, fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · dsimp only [ℓ] at heq; split_ifs at heq with h1 h2 h2
    · exact Subtype.mk.inj (eA.injective (Subtype.ext heq))
    · exact False.elim ((mem_sdiff.mp (eB ⟨a₂, h2⟩).2).2 (heq ▸ (eA ⟨a₁, h1⟩).2))
    · exact False.elim ((mem_sdiff.mp (eB ⟨a₁, h1⟩).2).2 (heq.symm ▸ (eA ⟨a₂, h2⟩).2))
    · exact Subtype.mk.inj (eB.injective (Subtype.ext heq))
  · dsimp only [ℓ]; split_ifs with h
    · exact mem_Icc.mp (hA_sub (eA ⟨a, h⟩).2)
    · exact mem_Icc.mp (mem_sdiff.mp (eB ⟨a, h⟩).2).1
  · simp only [ℓ, ha, ↓reduceDIte]; exact (eA ⟨a, ha⟩).2
  · obtain ⟨⟨a, ha⟩, heq⟩ := eA.surjective ⟨c, hc⟩
    exact ⟨a, ha, by simp only [ℓ, ha, ↓reduceDIte]; exact congrArg Subtype.val heq⟩

/-! ### Family (1): Bounded-Degree-Two Graphs, Paths, and Cycles -/

/-- Every finite simple graph in which every vertex has degree at most `2` is an AR-graph:
labeling the edges bijectively by `1, ..., #G.edgeFinset` makes every vertex an AR-vertex. -/
theorem isARGraph_of_forall_degree_le_two {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] (hdeg : ∀ v : V, G.degree v ≤ 2) :
    IsARGraph G := by
  let ev : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
  have hinj : Function.Injective (fun i : Fin (Fintype.card G.edgeSet) ↦ i.val + 1) :=
    fun i j h ↦ Fin.ext (by dsimp only at h; omega)
  refine isARGraph_of_edgeEquiv ev (fun i ↦ i.val + 1) hinj
    (fun i ↦ by simp only [Fintype.card_fin]; omega) (fun v ↦ ?_)
  exact isARVertex_of_degree_le_two (hinj.comp ev.symm.injective)
    (fun e ↦ Nat.succ_pos (ev.symm e).val) (hdeg v)

/-- Every vertex in `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← card_neighborSet_eq_degree]
  have hinj : Function.Injective
      (fun w : (pathGraph n).neighborSet v ↦ decide (v.val < w.1.val)) := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    rw [mem_neighborSet, pathGraph_adj] at hw₁ hw₂
    dsimp only at heq
    have hiff : v.val < w₁.val ↔ v.val < w₂.val := decide_eq_decide.mp heq
    apply Subtype.ext; dsimp only; exact Fin.ext (by omega)
  exact (Fintype.card_le_of_injective _ hinj).trans (by decide)

/-- Every vertex in `cycleGraph n` has degree at most `2`. -/
theorem degree_cycleGraph_le_two (n : ℕ) (v : Fin n) : (cycleGraph n).degree v ≤ 2 := by
  match n with
  | 0 => exact v.elim0
  | 1 => simp [cycleGraph_one_eq_bot]
  | _ + 2 => rw [cycleGraph_degree_two_le]; exact (card_insert_le _ _).trans (by simp)

/-- Every path graph `pathGraph n` is an AR-graph. -/
theorem isARGraph_pathGraph (n : ℕ) : IsARGraph (pathGraph n) :=
  isARGraph_of_forall_degree_le_two (pathGraph n) (degree_pathGraph_le_two n)

/-- Every cycle graph `cycleGraph n` is an AR-graph. -/
theorem isARGraph_cycleGraph (n : ℕ) : IsARGraph (cycleGraph n) :=
  isARGraph_of_forall_degree_le_two (cycleGraph n) (degree_cycleGraph_le_two n)

/-- For `3 ≤ n`, `cycleGraph n` is `2`-regular: every vertex has degree `2`. -/
theorem degree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  revert v; obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

/-- For `3 ≤ n`, `cycleGraph n` has exactly `n` edges. -/
theorem card_edgeFinset_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    #(cycleGraph n).edgeFinset = n := by
  have hsum := (cycleGraph n).sum_degrees_eq_twice_card_edges
  simp only [degree_cycleGraph_of_three_le hn, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-! ### Cycle Edge Parametrization for `3 ≤ n` -/

private def cycleNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split_ifs <;> omega⟩

private def cyclePrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split_ifs <;> omega⟩

private lemma cycleNext_cyclePrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycleNext hn (cyclePrev hn i) = i := by
  have := i.isLt; apply Fin.ext
  simp only [cycleNext, cyclePrev]
  split_ifs <;> simp_all <;> omega

private lemma cyclePrev_cycleNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclePrev hn (cycleNext hn i) = i := by
  have := i.isLt; apply Fin.ext
  simp only [cycleNext, cyclePrev]
  by_cases hi : i.val + 1 < n
  · simp [hi]
  · simp [hi]; omega

private lemma cycleGraph_adj_iff_next {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ v = cycleNext hn u ∨ u = cycleNext hn v := by
  revert u v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro u v
  have hnext : ∀ x : Fin (m + 3), cycleNext hn x = x + 1 := fun x ↦ by
    have hx := x.isLt
    apply Fin.ext
    simp only [cycleNext, Fin.val_add, Fin.val_one]
    split_ifs with h1
    · exact (Nat.mod_eq_of_lt h1).symm
    · have hx_eq : x.val + 1 = m + 3 := by omega
      rw [hx_eq, Nat.mod_self]
  rw [hnext u, hnext v, cycleGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 v)))
    (fun h ↦ Or.inl ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 u))),
    fun h ↦ h.elim (fun h ↦ Or.inr (by rw [h, add_sub_cancel_left]))
      (fun h ↦ Or.inl (by rw [h, add_sub_cancel_left]))⟩

private lemma cycleGraph_adj_cycleNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (cycleNext hn i) :=
  (cycleGraph_adj_iff_next hn).mpr (Or.inl rfl)

private lemma cycleGraph_adj_cyclePrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (cyclePrev hn i) :=
  (cycleGraph_adj_iff_next hn).mpr (Or.inr (cycleNext_cyclePrev hn i).symm)

private lemma cycleGraph_neighbors_iff {n : ℕ} (hn : 3 ≤ n) {i w : Fin n} :
    (cycleGraph n).Adj i w ↔ w = cyclePrev hn i ∨ w = cycleNext hn i := by
  rw [cycleGraph_adj_iff_next hn]
  exact ⟨fun h ↦ h.elim Or.inr (fun hi ↦ Or.inl (by rw [hi, cyclePrev_cycleNext])),
    fun h ↦ h.elim (fun hw ↦ Or.inr (by rw [hw, cycleNext_cyclePrev])) Or.inl⟩

private lemma cycleEdge_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (fun i : Fin n ↦ s(i, cycleNext hn i)) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨rfl, _⟩ | ⟨rfl, h2⟩
  · rfl
  · exfalso
    have := j.isLt
    have hval := congrArg Fin.val h2
    simp only [cycleNext] at hval; split_ifs at hval <;> omega

/-! ### Canonical Path-Attachment Operation `attachPath` -/

private def attachPathAdj {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) :
    V ⊕ Fin k → V ⊕ Fin k → Prop
  | Sum.inl u, Sum.inl w => G.Adj u w
  | Sum.inl u, Sum.inr i => u = v₀ ∧ i.val = 0
  | Sum.inr i, Sum.inl u => u = v₀ ∧ i.val = 0
  | Sum.inr i, Sum.inr j => (pathGraph k).Adj i j

/-- Canonical graph operation attaching a path of length `k` (`k` new edges and `k` new vertices
`Fin k`) to a specified vertex `v₀` of a simple graph `G` on vertex type `V ⊕ Fin k`. -/
def attachPath {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj := attachPathAdj G v₀ k
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact G.loopless.irrefl _ h
    · exact (pathGraph k).loopless.irrefl _ h⟩

@[simp]
theorem attachPath_adj_inl_inl {V : Type*} {G : SimpleGraph V} {v₀ u w : V} {k : ℕ} :
    (attachPath G v₀ k).Adj (Sum.inl u) (Sum.inl w) ↔ G.Adj u w := Iff.rfl

@[simp]
theorem attachPath_adj_inl_inr {V : Type*} {G : SimpleGraph V} {v₀ u : V} {k : ℕ} {i : Fin k} :
    (attachPath G v₀ k).Adj (Sum.inl u) (Sum.inr i) ↔ u = v₀ ∧ i.val = 0 := Iff.rfl

@[simp]
theorem attachPath_adj_inr_inl {V : Type*} {G : SimpleGraph V} {v₀ u : V} {k : ℕ} {i : Fin k} :
    (attachPath G v₀ k).Adj (Sum.inr i) (Sum.inl u) ↔ u = v₀ ∧ i.val = 0 := Iff.rfl

@[simp]
theorem attachPath_adj_inr_inr {V : Type*} {G : SimpleGraph V} {v₀ : V} {k : ℕ} {i j : Fin k} :
    (attachPath G v₀ k).Adj (Sum.inr i) (Sum.inr j) ↔ (pathGraph k).Adj i j := Iff.rfl

lemma attachPath_adj_def {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) (x y : V ⊕ Fin k) :
    (attachPath G v₀ k).Adj x y ↔
      match x, y with
      | Sum.inl u, Sum.inl w => G.Adj u w
      | Sum.inl u, Sum.inr i => u = v₀ ∧ i.val = 0
      | Sum.inr i, Sum.inl u => u = v₀ ∧ i.val = 0
      | Sum.inr i, Sum.inr j => (pathGraph k).Adj i j := by
  cases x <;> cases y <;> rfl

/-- Attaching a path of length `0` yields a graph canonically isomorphic to `G`. -/
def attachPathZeroIso {V : Type*} (G : SimpleGraph V) (v₀ : V) : attachPath G v₀ 0 ≃g G where
  toFun | Sum.inl u => u | Sum.inr i => i.elim0
  invFun := Sum.inl
  left_inv | Sum.inl _ => rfl | Sum.inr i => i.elim0
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl w => rfl
      | inr j => exact j.elim0
    | inr i => exact i.elim0

private def attachPathNewEdge {V : Type*} (v₀ : V) {k : ℕ} (j : Fin k) : Sym2 (V ⊕ Fin k) :=
  if j.val = 0 then s(Sum.inl v₀, Sum.inr j)
  else s(Sum.inr ⟨j.val - 1, by omega⟩, Sum.inr j)

private lemma attachPathNewEdge_mem {V : Type*} (G : SimpleGraph V) (v₀ : V) {k : ℕ}
    (j : Fin k) : attachPathNewEdge v₀ j ∈ (attachPath G v₀ k).edgeSet := by
  unfold attachPathNewEdge; split_ifs with hj
  · exact ⟨rfl, hj⟩
  · exact pathGraph_adj.mpr (Or.inl (by dsimp only; omega))

private def attachPathEdgeMap {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) :
    G.edgeSet ⊕ Fin k → (attachPath G v₀ k).edgeSet
  | Sum.inl e => ⟨Sym2.map Sum.inl e.1, by
      rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn; exact he⟩
  | Sum.inr j => ⟨attachPathNewEdge v₀ j, attachPathNewEdge_mem G v₀ j⟩

private lemma attachPathNewEdge_inr_mem {V : Type*} (v₀ : V) {k : ℕ} (j : Fin k) :
    Sum.inr j ∈ attachPathNewEdge v₀ j := by
  unfold attachPathNewEdge; split_ifs <;> exact Sym2.mem_mk_right _ _

private lemma attachPathEdgeMap_bijective {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) :
    Function.Bijective (attachPathEdgeMap G v₀ k) := by
  constructor
  · rintro (⟨e₁, he₁⟩ | j₁) (⟨e₂, he₂⟩ | j₂) hab
    · exact congrArg Sum.inl (Subtype.ext
        (Sym2.map.injective Sum.inl_injective (congrArg Subtype.val hab)))
    · exfalso
      induction e₁ using Sym2.inductionOn with | hf u w =>
        have hval : (s(Sum.inl u, Sum.inl w) : Sym2 (V ⊕ Fin k)) = attachPathNewEdge v₀ j₂ :=
          congrArg Subtype.val hab
        have hm := attachPathNewEdge_inr_mem v₀ j₂
        rw [← hval] at hm; simp at hm
    · exfalso
      induction e₂ using Sym2.inductionOn with | hf u w =>
        have hval : attachPathNewEdge v₀ j₁ = (s(Sum.inl u, Sum.inl w) : Sym2 (V ⊕ Fin k)) :=
          congrArg Subtype.val hab
        have hm := attachPathNewEdge_inr_mem v₀ j₁
        rw [hval] at hm; simp at hm
    · congr 1
      have hval := congrArg Subtype.val hab
      dsimp only [attachPathEdgeMap, attachPathNewEdge] at hval
      split_ifs at hval with h1 h2 h2
      · exact Fin.ext (h1.trans h2.symm)
      · exfalso; have hm : (Sum.inl v₀ : V ⊕ Fin k) ∈ _ := hval ▸ Sym2.mem_mk_left _ _
        simp at hm
      · exfalso; have hm : (Sum.inl v₀ : V ⊕ Fin k) ∈ _ := hval.symm ▸ Sym2.mem_mk_left _ _
        simp at hm
      · rcases Sym2.eq_iff.mp hval with ⟨_, hr⟩ | ⟨hl, hr⟩
        · exact Sum.inr.inj hr
        · exfalso
          have e1 := congrArg Fin.val (Sum.inr.inj hl)
          have e2 := congrArg Fin.val (Sum.inr.inj hr)
          dsimp only at e1 e2; omega
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases a with u | i <;> rcases b with w | j
      · exact ⟨Sum.inl ⟨s(u, w), he⟩, rfl⟩
      · obtain ⟨rfl, hj⟩ := he
        exact ⟨Sum.inr j, Subtype.ext (by simp [attachPathEdgeMap, attachPathNewEdge, hj])⟩
      · obtain ⟨rfl, hi⟩ := he
        exact ⟨Sum.inr i, Subtype.ext
          (by simp [attachPathEdgeMap, attachPathNewEdge, hi, Sym2.eq_swap])⟩
      · rcases pathGraph_adj.mp he with hij | hji
        · refine ⟨Sum.inr j, Subtype.ext ?_⟩
          have hj0 : j.val ≠ 0 := by omega
          have hi_eq : (⟨j.val - 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
          simp [attachPathEdgeMap, attachPathNewEdge, hj0, hi_eq]
        · refine ⟨Sum.inr i, Subtype.ext ?_⟩
          have hi0 : i.val ≠ 0 := by omega
          have hj_eq : (⟨i.val - 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          simp [attachPathEdgeMap, attachPathNewEdge, hi0, hj_eq, Sym2.eq_swap]

/-- Canonical bijection between `G.edgeSet ⊕ Fin k` and `(attachPath G v₀ k).edgeSet`. -/
noncomputable def attachPathEdgeEquiv {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) :
    G.edgeSet ⊕ Fin k ≃ (attachPath G v₀ k).edgeSet :=
  Equiv.ofBijective (attachPathEdgeMap G v₀ k) (attachPathEdgeMap_bijective G v₀ k)

noncomputable instance instFintypeAttachPathEdgeSet {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (v₀ : V) (k : ℕ) : Fintype (attachPath G v₀ k).edgeSet :=
  Fintype.ofEquiv (G.edgeSet ⊕ Fin k) (attachPathEdgeEquiv G v₀ k)

noncomputable instance instLocallyFiniteAttachPath {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) (k : ℕ) : (attachPath G v₀ k).LocallyFinite := by
  classical
  rintro (u | i)
  · refine Fintype.ofEquiv (G.neighborSet u ⊕ {j : Fin k // u = v₀ ∧ j.val = 0})
      { toFun := fun x ↦ match x with
          | Sum.inl ⟨w, hw⟩ => ⟨Sum.inl w, attachPath_adj_inl_inl.mpr hw⟩
          | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, attachPath_adj_inl_inr.mpr hj⟩
        invFun := fun x ↦ match x with
          | ⟨Sum.inl w, hw⟩ => Sum.inl ⟨w, attachPath_adj_inl_inl.mp hw⟩
          | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, attachPath_adj_inl_inr.mp hj⟩
        left_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl
        right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl }
  · refine Fintype.ofEquiv ({_u : Unit // i.val = 0} ⊕ (pathGraph k).neighborSet i)
      { toFun := fun x ↦ match x with
          | Sum.inl ⟨(), hi⟩ => ⟨Sum.inl v₀, attachPath_adj_inr_inl.mpr ⟨rfl, hi⟩⟩
          | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, attachPath_adj_inr_inr.mpr hj⟩
        invFun := fun x ↦ match x with
          | ⟨Sum.inl _, hu⟩ => Sum.inl ⟨(), (attachPath_adj_inr_inl.mp hu).2⟩
          | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, attachPath_adj_inr_inr.mp hj⟩
        left_inv := fun | Sum.inl ⟨(), _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl
        right_inv := fun
          | ⟨Sum.inl _, hu⟩ =>
              Subtype.ext (congrArg Sum.inl (attachPath_adj_inr_inl.mp hu).1.symm)
          | ⟨Sum.inr _, _⟩ => rfl }

/-- Attaching a path of length `k` increases the number of edges by `k`. -/
@[simp]
theorem card_edgeFinset_attachPath {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (v₀ : V) (k : ℕ) :
    #(attachPath G v₀ k).edgeFinset = #G.edgeFinset + k := by
  simp only [edgeFinset, Set.toFinset_card]
  rw [Fintype.card_congr (attachPathEdgeEquiv G v₀ k).symm, Fintype.card_sum, Fintype.card_fin]

/-- For `u ≠ v₀`, attaching a path at `v₀` preserves the degree of `Sum.inl u`. -/
theorem degree_attachPath_inl_of_ne {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ)
    {u : V} (hu : u ≠ v₀) [Fintype (G.neighborSet u)]
    [Fintype ((attachPath G v₀ k).neighborSet (Sum.inl u))] :
    (attachPath G v₀ k).degree (Sum.inl u) = G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun | ⟨Sum.inl x, hx⟩ => ⟨x, hx⟩ | ⟨Sum.inr _, hi⟩ => False.elim (hu hi.1)
      invFun := fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, hx⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hi⟩ => False.elim (hu hi.1)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Attaching a path of length `0` preserves the degree of `Sum.inl u` for every `u`. -/
theorem degree_attachPath_zero_inl {V : Type*} (G : SimpleGraph V) (v₀ u : V)
    [Fintype (G.neighborSet u)] [Fintype ((attachPath G v₀ 0).neighborSet (Sum.inl u))] :
    (attachPath G v₀ 0).degree (Sum.inl u) = G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun | ⟨Sum.inl x, hx⟩ => ⟨x, hx⟩ | ⟨Sum.inr i, _⟩ => i.elim0
      invFun := fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, hx⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr i, _⟩ => i.elim0
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- When `1 ≤ k`, attaching a path of length `k` at `v₀` increases the degree of `v₀` by `1`. -/
theorem degree_attachPath_inl_self {V : Type*} (G : SimpleGraph V) (v₀ : V) {k : ℕ}
    (hk : 1 ≤ k) [Fintype (G.neighborSet v₀)]
    [Fintype ((attachPath G v₀ k).neighborSet (Sum.inl v₀))] :
    (attachPath G v₀ k).degree (Sum.inl v₀) = G.degree v₀ + 1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let ev : G.neighborSet v₀ ⊕ Unit ≃ (attachPath G v₀ k).neighborSet (Sum.inl v₀) :=
    { toFun := fun
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr () => ⟨Sum.inr ⟨0, hk⟩, ⟨rfl, rfl⟩⟩
      invFun := fun | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩ | ⟨Sum.inr _, _⟩ => Sum.inr ()
      left_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr () => rfl
      right_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr i, hi⟩ => Subtype.ext (congrArg Sum.inr (Fin.ext hi.2.symm)) }
  rw [Fintype.card_congr ev.symm, Fintype.card_sum, Fintype.card_unit]

/-- Every new path vertex `Sum.inr i` (`i : Fin k`) in `attachPath G v₀ k` has degree at most
`2`. -/
theorem degree_attachPath_inr_le_two {V : Type*} (G : SimpleGraph V) (v₀ : V) {k : ℕ}
    (i : Fin k) [Fintype ((attachPath G v₀ k).neighborSet (Sum.inr i))] :
    (attachPath G v₀ k).degree (Sum.inr i) ≤ 2 := by
  rw [← card_neighborSet_eq_degree]
  let tag : (attachPath G v₀ k).neighborSet (Sum.inr i) → Bool := fun w ↦
    match w.1 with | Sum.inl _ => false | Sum.inr j => decide (i.val < j.val)
  have hinj : Function.Injective tag := by
    rintro ⟨u₁ | j₁, hw₁⟩ ⟨u₂ | j₂, hw₂⟩ heq
    · exact Subtype.ext (congrArg Sum.inl (hw₁.1.trans hw₂.1.symm))
    · exfalso
      have hi0 : i.val = 0 := hw₁.2
      have hij := pathGraph_adj.mp hw₂
      have hfalse : decide (i.val < j₂.val) = false := heq.symm
      rw [decide_eq_false_iff_not] at hfalse; omega
    · exfalso
      have hi0 : i.val = 0 := hw₂.2
      have hij := pathGraph_adj.mp hw₁
      have hfalse : decide (i.val < j₁.val) = false := heq
      rw [decide_eq_false_iff_not] at hfalse; omega
    · have h1 := pathGraph_adj.mp hw₁; have h2 := pathGraph_adj.mp hw₂
      dsimp only [tag] at heq
      have hiff : i.val < j₁.val ↔ i.val < j₂.val := decide_eq_decide.mp heq
      exact Subtype.ext (congrArg Sum.inr (Fin.ext (by omega)))
  exact (Fintype.card_le_of_injective tag hinj).trans (by decide)

private def attachPathSum {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (fG : G.EdgeLabeling ℕ) (fP : Fin k → ℕ) : G.edgeSet ⊕ Fin k → ℕ
  | Sum.inl e => fG e
  | Sum.inr j => fP j

private noncomputable def attachPathLabeling {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ)
    (fG : G.EdgeLabeling ℕ) (fP : Fin k → ℕ) : (attachPath G v₀ k).EdgeLabeling ℕ :=
  fun e ↦ attachPathSum fG fP ((attachPathEdgeEquiv G v₀ k).symm e)

private lemma incidentLabelFinset_attachPath_inl_of_ne {V : Type*} {G : SimpleGraph V}
    {v₀ : V} {k : ℕ} (fG : G.EdgeLabeling ℕ) (fP : Fin k → ℕ) {u : V} (hu : u ≠ v₀)
    [Fintype (G.incidenceSet u)]
    [Fintype ((attachPath G v₀ k).incidenceSet (Sum.inl u))] :
    incidentLabelFinset (attachPath G v₀ k) (attachPathLabeling G v₀ k fG fP) (Sum.inl u) =
      incidentLabelFinset G fG u := by
  ext c
  simp only [mem_incidentLabelFinset_iff]
  constructor
  · rintro ⟨y | i, hw, rfl⟩
    · refine ⟨y, hw, ?_⟩
      have heq : (⟨s(Sum.inl u, Sum.inl y), hw⟩ : (attachPath G v₀ k).edgeSet) =
          attachPathEdgeEquiv G v₀ k (Sum.inl ⟨s(u, y), hw⟩) := rfl
      simp [attachPathLabeling, attachPathSum, heq]
    · exact False.elim (hu hw.1)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sum.inl y, hy, ?_⟩
    have heq : (⟨s(Sum.inl u, Sum.inl y), hy⟩ : (attachPath G v₀ k).edgeSet) =
        attachPathEdgeEquiv G v₀ k (Sum.inl ⟨s(u, y), hy⟩) := rfl
    simp [attachPathLabeling, attachPathSum, heq]

private lemma incidentLabelFinset_attachPath_inl_self {V : Type*} {G : SimpleGraph V}
    {v₀ : V} {k : ℕ} (hk : 1 ≤ k) (fG : G.EdgeLabeling ℕ) (fP : Fin k → ℕ)
    [Fintype (G.incidenceSet v₀)]
    [Fintype ((attachPath G v₀ k).incidenceSet (Sum.inl v₀))] :
    incidentLabelFinset (attachPath G v₀ k) (attachPathLabeling G v₀ k fG fP) (Sum.inl v₀) =
      insert (fP ⟨0, hk⟩) (incidentLabelFinset G fG v₀) := by
  ext c
  simp only [mem_incidentLabelFinset_iff, mem_insert]
  constructor
  · rintro ⟨y | i, hw, rfl⟩
    · right; refine ⟨y, hw, ?_⟩
      have heq : (⟨s(Sum.inl v₀, Sum.inl y), hw⟩ : (attachPath G v₀ k).edgeSet) =
          attachPathEdgeEquiv G v₀ k (Sum.inl ⟨s(v₀, y), hw⟩) := rfl
      simp [attachPathLabeling, attachPathSum, heq]
    · left
      have hi : i = ⟨0, hk⟩ := Fin.ext hw.2; subst hi
      have heq : (⟨s(Sum.inl v₀, Sum.inr ⟨0, hk⟩), hw⟩ : (attachPath G v₀ k).edgeSet) =
          attachPathEdgeEquiv G v₀ k (Sum.inr ⟨0, hk⟩) :=
        Subtype.ext (by simp [attachPathEdgeEquiv, attachPathEdgeMap, attachPathNewEdge])
      simp [attachPathLabeling, attachPathSum, heq]
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · refine ⟨Sum.inr ⟨0, hk⟩, ⟨rfl, rfl⟩, ?_⟩
      have heq : (⟨s(Sum.inl v₀, Sum.inr ⟨0, hk⟩), ⟨rfl, rfl⟩⟩ :
          (attachPath G v₀ k).edgeSet) = attachPathEdgeEquiv G v₀ k (Sum.inr ⟨0, hk⟩) :=
        Subtype.ext (by simp [attachPathEdgeEquiv, attachPathEdgeMap, attachPathNewEdge])
      simp [attachPathLabeling, attachPathSum, heq]
    · refine ⟨Sum.inl y, hy, ?_⟩
      have heq : (⟨s(Sum.inl v₀, Sum.inl y), hy⟩ : (attachPath G v₀ k).edgeSet) =
          attachPathEdgeEquiv G v₀ k (Sum.inl ⟨s(v₀, y), hy⟩) := rfl
      simp [attachPathLabeling, attachPathSum, heq]

/-! ### Family (2): Attaching a Path to a Cycle -/

/-- Any finite graph with at least `4` edges in which a single vertex `v₀` has degree `3` and
all other vertices have degree at most `2` is an AR-graph: assign `{1, 2, 4}` to the three edges
incident on `v₀` and `{3, 5, ..., m}` to the remaining `m - 3` edges. -/
theorem isARGraph_of_unique_degree_three {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] (v₀ : V) (hm : 4 ≤ #G.edgeFinset)
    (hv₀ : G.degree v₀ = 3) (hother : ∀ w : V, w ≠ v₀ → G.degree w ≤ 2) :
    IsARGraph G := by
  classical
  let m := #G.edgeFinset
  have hm_card : Fintype.card G.edgeSet = m := by simp [m, edgeFinset, Set.toFinset_card]
  have hInc : Fintype.card {e : G.edgeSet // e.1 ∈ G.incidenceSet v₀} = 3 := by
    let eqv : {e : G.edgeSet // e.1 ∈ G.incidenceSet v₀} ≃ G.incidenceSet v₀ :=
      { toFun := fun ⟨⟨e, _⟩, he⟩ ↦ ⟨e, he⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨⟨e, G.incidenceSet_subset v₀ he⟩, he⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr eqv, G.card_incidenceSet_eq_degree, hv₀]
  let A : Finset ℕ := {1, 2, 4}
  have hA_sub : A ⊆ Icc 1 m := fun x hx ↦ by
    simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨f, hf_inj, hf_bnd, hf_mem, hf_surj⟩ :=
    splitLabeling_exists (fun e : G.edgeSet ↦ e.1 ∈ G.incidenceSet v₀) hm_card A hA_sub
      (hInc.trans (by decide : 3 = #A))
  let fL : G.EdgeLabeling ℕ := f
  rw [isARGraph_def]
  refine ⟨fL, isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr ⟨hf_inj, fun w ↦ ?_⟩, hf_bnd⟩⟩
  by_cases hw : w = v₀
  · subst w
    rw [isARVertex_iff_incidentLabelFinset hf_inj]
    have hset : incidentLabelFinset G fL v₀ = A := by
      ext c; simp only [incidentLabelFinset_def, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨e, he⟩, hc⟩ ↦ hc ▸ hf_mem ⟨e, G.incidenceSet_subset v₀ he⟩ he,
        fun hc ↦ let ⟨⟨e, _⟩, he, hfe⟩ := hf_surj c hc; ⟨⟨e, he⟩, hfe⟩⟩
    rw [hset]
    exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
  · exact isARVertex_of_degree_le_two hf_inj (fun e ↦ (hf_bnd e).1) (hother w hw)

/-- Attaching a path of any length `k` to a vertex `v₀` of `cycleGraph n` (`3 ≤ n`) yields an
AR-graph. -/
theorem isARGraph_attachPath_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v₀ : Fin n) (k : ℕ) :
    IsARGraph (attachPath (cycleGraph n) v₀ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact IsARGraph.of_iso (attachPathZeroIso (cycleGraph n) v₀).symm (isARGraph_cycleGraph n)
  · apply isARGraph_of_unique_degree_three (attachPath (cycleGraph n) v₀ k) (Sum.inl v₀)
    · rw [card_edgeFinset_attachPath, card_edgeFinset_cycleGraph_of_three_le hn]; omega
    · rw [degree_attachPath_inl_self _ _ hk, degree_cycleGraph_of_three_le hn]
    · rintro (u | i) hw
      · rw [degree_attachPath_inl_of_ne _ _ _ (fun h ↦ hw (congrArg Sum.inl h))]
        exact degree_cycleGraph_le_two n u
      · exact degree_attachPath_inr_le_two _ _ i

/-! ### Family (3): Attaching a Path to a Pendant Vertex of an AR-Graph -/

/-- Attaching a path of any length `k` to a vertex `v₀` of degree at most `1` in an AR-graph `G`
produces an AR-graph. -/
theorem isARGraph_attachPath_of_degree_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsARGraph G) {v₀ : V} (hdeg : G.degree v₀ ≤ 1) (k : ℕ) :
    IsARGraph (attachPath G v₀ k) := by
  classical
  obtain ⟨fG, hfG_wb⟩ := isARGraph_def.mp hG
  obtain ⟨hfG_ar, hfG_bnd⟩ := isARLabelingWithBound_def.mp hfG_wb
  obtain ⟨hfG_inj, hfG_vert⟩ := isARLabeling_def.mp hfG_ar
  let m := #G.edgeFinset
  have hm_eq : Fintype.card G.edgeSet = m := by simp [m, edgeFinset, Set.toFinset_card]
  let fP : Fin k → ℕ := fun j ↦ m + j.val + 1
  let ℓ : G.edgeSet ⊕ Fin k → ℕ := attachPathSum fG fP
  have hℓ_inj : Function.Injective ℓ := by
    rintro (e₁ | j₁) (e₂ | j₂) heq
    · exact congrArg Sum.inl (hfG_inj heq)
    · exfalso; have := (hfG_bnd e₁).2
      simp only [ℓ, attachPathSum, fP, m] at heq; omega
    · exfalso; have := (hfG_bnd e₂).2
      simp only [ℓ, attachPathSum, fP, m] at heq; omega
    · congr 1; apply Fin.ext
      simp only [ℓ, attachPathSum, fP, m] at heq; omega
  have hℓ_bnd : ∀ a : G.edgeSet ⊕ Fin k, 1 ≤ ℓ a ∧ ℓ a ≤ Fintype.card (G.edgeSet ⊕ Fin k) := by
    rintro (e | j)
    · have := hfG_bnd e
      simp only [Fintype.card_sum, hm_eq, Fintype.card_fin, ℓ, attachPathSum, m]; omega
    · have := j.isLt
      simp only [Fintype.card_sum, hm_eq, Fintype.card_fin, ℓ, attachPathSum, fP, m]; omega
  refine isARGraph_of_edgeEquiv (attachPathEdgeEquiv G v₀ k) ℓ hℓ_inj hℓ_bnd fun w ↦ ?_
  have hinj_f : Function.Injective (attachPathLabeling G v₀ k fG fP) :=
    hℓ_inj.comp (attachPathEdgeEquiv G v₀ k).symm.injective
  have hpos_f : ∀ e, 0 < attachPathLabeling G v₀ k fG fP e :=
    fun e ↦ (hℓ_bnd ((attachPathEdgeEquiv G v₀ k).symm e)).1
  change IsARVertex (attachPath G v₀ k) (attachPathLabeling G v₀ k fG fP) w
  rcases w with u | i
  · by_cases hu : u = v₀
    · subst u
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact isARVertex_of_degree_le_two hinj_f hpos_f
          (by rw [degree_attachPath_zero_inl]; omega)
      · exact isARVertex_of_degree_le_two hinj_f hpos_f
          (by rw [degree_attachPath_inl_self G v₀ hk]; omega)
    · rw [isARVertex_iff_incidentLabelFinset hinj_f,
        incidentLabelFinset_attachPath_inl_of_ne fG fP hu]
      exact (isARVertex_iff_incidentLabelFinset hfG_inj).mp (hfG_vert u)
  · exact isARVertex_of_degree_le_two hinj_f hpos_f (degree_attachPath_inr_le_two G v₀ i)

/-- Attaching a path of any length `k` to a pendant vertex (`G.degree v₀ = 1`) in an AR-graph `G`
produces an AR-graph. -/
theorem isARGraph_attachPath_pendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsARGraph G) {v₀ : V} (hpendant : G.degree v₀ = 1) (k : ℕ) :
    IsARGraph (attachPath G v₀ k) :=
  isARGraph_attachPath_of_degree_le_one hG hpendant.le k

/-! ### Family (4): Attaching a Path of Length at Least Two to a Degree-Two Vertex -/

/-- Attaching a path of length `k ≥ 2` to a degree-`2` vertex `v₀` in an AR-graph `G` produces an
AR-graph: the new edge incident on `v₀` receives `m + 1` if the sum `x + y` of the two existing
labels at `v₀` is distinct from `m + 1`, and receives `m + 2` otherwise. -/
theorem isARGraph_attachPath_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsARGraph G) {v₀ : V} (hdeg : G.degree v₀ = 2)
    {k : ℕ} (hk : 2 ≤ k) :
    IsARGraph (attachPath G v₀ k) := by
  classical
  obtain ⟨fG, hfG_wb⟩ := isARGraph_def.mp hG
  obtain ⟨hfG_ar, hfG_bnd⟩ := isARLabelingWithBound_def.mp hfG_wb
  obtain ⟨hfG_inj, hfG_vert⟩ := isARLabeling_def.mp hfG_ar
  let m := #G.edgeFinset
  have hm_eq : Fintype.card G.edgeSet = m := by simp [m, edgeFinset, Set.toFinset_card]
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    card_eq_two.mp ((card_incidentLabelFinset hfG_inj v₀).trans hdeg)
  let x := min a b
  let y := max a b
  have hxy_pair : ({a, b} : Finset ℕ) = {x, y} := by
    rcases le_total a b with h | h
    · simp [x, y, min_eq_left h, max_eq_right h]
    · simp [x, y, min_eq_right h, max_eq_left h, pair_comm]
  have hxy_lt : x < y := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · simp [x, y, min_eq_left h.le, max_eq_right h.le, h]
    · simp [x, y, min_eq_right h.le, max_eq_left h.le, h]
  have hx_mem : x ∈ incidentLabelFinset G fG v₀ := by rw [hab_eq, hxy_pair]; simp
  have hy_mem : y ∈ incidentLabelFinset G fG v₀ := by rw [hab_eq, hxy_pair]; simp
  have hx_pos : 0 < x := by
    obtain ⟨w, hw, hfw⟩ := mem_incidentLabelFinset_iff.mp hx_mem
    rw [← hfw]; exact (hfG_bnd ⟨s(v₀, w), hw⟩).1
  have hy_le : y ≤ m := by
    obtain ⟨w, hw, hfw⟩ := mem_incidentLabelFinset_iff.mp hy_mem
    rw [← hfw]; exact (hfG_bnd ⟨s(v₀, w), hw⟩).2
  let z₀ : ℕ := if x + y ≠ m + 1 then m + 1 else m + 2
  let z₁ : ℕ := if x + y ≠ m + 1 then m + 2 else m + 1
  let fP : Fin k → ℕ := fun j ↦
    if j.val = 0 then z₀ else if j.val = 1 then z₁ else m + j.val + 1
  let ℓ : G.edgeSet ⊕ Fin k → ℕ := attachPathSum fG fP
  have hℓ_inj : Function.Injective ℓ := by
    rintro (e₁ | j₁) (e₂ | j₂) heq
    · exact congrArg Sum.inl (hfG_inj heq)
    · exfalso; have := (hfG_bnd e₁).2
      simp only [ℓ, attachPathSum, fP, z₀, z₁, m] at heq; split_ifs at heq <;> omega
    · exfalso; have := (hfG_bnd e₂).2
      simp only [ℓ, attachPathSum, fP, z₀, z₁, m] at heq; split_ifs at heq <;> omega
    · congr 1; apply Fin.ext
      simp only [ℓ, attachPathSum, fP, z₀, z₁, m] at heq; split_ifs at heq <;> omega
  have hℓ_bnd : ∀ c : G.edgeSet ⊕ Fin k, 1 ≤ ℓ c ∧ ℓ c ≤ Fintype.card (G.edgeSet ⊕ Fin k) := by
    rintro (e | j)
    · have := hfG_bnd e
      simp only [Fintype.card_sum, hm_eq, Fintype.card_fin, ℓ, attachPathSum, m]; omega
    · have := j.isLt
      simp only [Fintype.card_sum, hm_eq, Fintype.card_fin, ℓ, attachPathSum, fP, z₀, z₁, m]
      split_ifs <;> omega
  refine isARGraph_of_edgeEquiv (attachPathEdgeEquiv G v₀ k) ℓ hℓ_inj hℓ_bnd fun w ↦ ?_
  have hinj_f : Function.Injective (attachPathLabeling G v₀ k fG fP) :=
    hℓ_inj.comp (attachPathEdgeEquiv G v₀ k).symm.injective
  have hpos_f : ∀ e, 0 < attachPathLabeling G v₀ k fG fP e :=
    fun e ↦ (hℓ_bnd ((attachPathEdgeEquiv G v₀ k).symm e)).1
  change IsARVertex (attachPath G v₀ k) (attachPathLabeling G v₀ k fG fP) w
  rcases w with u | i
  · by_cases hu : u = v₀
    · subst u
      rw [isARVertex_iff_incidentLabelFinset hinj_f,
        incidentLabelFinset_attachPath_inl_self (by omega : 1 ≤ k) fG fP, hab_eq, hxy_pair]
      have hset : (insert (fP ⟨0, by omega⟩) ({x, y} : Finset ℕ)) = {x, y, z₀} := by
        have hfP0 : fP ⟨0, by omega⟩ = z₀ := by simp [fP]
        rw [hfP0]; ext t; simp only [mem_insert, mem_singleton]; omega
      rw [hset]
      have hyz : y < z₀ := by dsimp only [z₀]; split_ifs <;> omega
      have hsum_ne : x + y ≠ z₀ := by dsimp only [z₀]; split_ifs <;> omega
      exact (distinctSubsetSums_triple_of_lt hx_pos hxy_lt hyz).mpr hsum_ne
    · rw [isARVertex_iff_incidentLabelFinset hinj_f,
        incidentLabelFinset_attachPath_inl_of_ne fG fP hu]
      exact (isARVertex_iff_incidentLabelFinset hfG_inj).mp (hfG_vert u)
  · exact isARVertex_of_degree_le_two hinj_f hpos_f (degree_attachPath_inr_le_two G v₀ i)

/-! ### Family (5): Attaching a Path to Every Vertex of a Cycle -/

private def attachPathsToCycleAdj (n : ℕ) (L : Fin n → ℕ) :
    Fin n ⊕ (Σ i : Fin n, Fin (L i)) → Fin n ⊕ (Σ i : Fin n, Fin (L i)) → Prop
  | Sum.inl i, Sum.inl j => (cycleGraph n).Adj i j
  | Sum.inl i, Sum.inr p => p.1 = i ∧ p.2.val = 0
  | Sum.inr p, Sum.inl i => p.1 = i ∧ p.2.val = 0
  | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)

/-- Canonical graph formed by taking `cycleGraph n` on `Fin n` and attaching a path of length
`L i` (`L i` new edges and `L i` new vertices) to every vertex `i : Fin n`. -/
def attachPathsToCycle (n : ℕ) (L : Fin n → ℕ) :
    SimpleGraph (Fin n ⊕ (Σ i : Fin n, Fin (L i))) where
  Adj := attachPathsToCycleAdj n L
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact (cycleGraph n).loopless.irrefl _ h
    · have := h.2; omega⟩

@[simp]
theorem attachPathsToCycle_adj_inl_inl {n : ℕ} {L : Fin n → ℕ} {i j : Fin n} :
    (attachPathsToCycle n L).Adj (Sum.inl i) (Sum.inl j) ↔ (cycleGraph n).Adj i j := Iff.rfl

@[simp]
theorem attachPathsToCycle_adj_inl_inr {n : ℕ} {L : Fin n → ℕ} {i : Fin n}
    {p : Σ i : Fin n, Fin (L i)} :
    (attachPathsToCycle n L).Adj (Sum.inl i) (Sum.inr p) ↔ p.1 = i ∧ p.2.val = 0 := Iff.rfl

@[simp]
theorem attachPathsToCycle_adj_inr_inl {n : ℕ} {L : Fin n → ℕ} {i : Fin n}
    {p : Σ i : Fin n, Fin (L i)} :
    (attachPathsToCycle n L).Adj (Sum.inr p) (Sum.inl i) ↔ p.1 = i ∧ p.2.val = 0 := Iff.rfl

@[simp]
theorem attachPathsToCycle_adj_inr_inr {n : ℕ} {L : Fin n → ℕ}
    {p q : Σ i : Fin n, Fin (L i)} :
    (attachPathsToCycle n L).Adj (Sum.inr p) (Sum.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := Iff.rfl

/-- Within the `i`-th attached ray, adjacency coincides with `(pathGraph (L i)).Adj`. -/
theorem attachPathsToCycle_adj_inr_same {n : ℕ} {L : Fin n → ℕ} {i : Fin n}
    {a b : Fin (L i)} :
    (attachPathsToCycle n L).Adj (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩) ↔
      (pathGraph (L i)).Adj a b := by simp [pathGraph_adj]

instance instDecidableRelAttachPathsToCycleAdj (n : ℕ) (L : Fin n → ℕ) :
    DecidableRel (attachPathsToCycle n L).Adj
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable ((cycleGraph n).Adj i j))
  | Sum.inl i, Sum.inr p => inferInstanceAs (Decidable (p.1 = i ∧ p.2.val = 0))
  | Sum.inr p, Sum.inl i => inferInstanceAs (Decidable (p.1 = i ∧ p.2.val = 0))
  | Sum.inr p, Sum.inr q =>
      inferInstanceAs (Decidable (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)))

private def attachPathsRayEdge {n : ℕ} {L : Fin n → ℕ} (p : Σ i : Fin n, Fin (L i)) :
    Sym2 (Fin n ⊕ (Σ i : Fin n, Fin (L i))) :=
  if p.2.val = 0 then s(Sum.inl p.1, Sum.inr p)
  else s(Sum.inr ⟨p.1, ⟨p.2.val - 1, by omega⟩⟩, Sum.inr p)

private lemma attachPathsRayEdge_mem {n : ℕ} (L : Fin n → ℕ) (p : Σ i : Fin n, Fin (L i)) :
    attachPathsRayEdge p ∈ (attachPathsToCycle n L).edgeSet := by
  unfold attachPathsRayEdge; split_ifs with hp
  · exact ⟨rfl, hp⟩
  · exact ⟨rfl, Or.inl (by dsimp only; omega)⟩

private def attachPathsEdgeMap {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ) :
    Fin n ⊕ (Σ i : Fin n, Fin (L i)) → (attachPathsToCycle n L).edgeSet
  | Sum.inl i => ⟨s(Sum.inl i, Sum.inl (cycleNext hn i)), cycleGraph_adj_cycleNext hn i⟩
  | Sum.inr p => ⟨attachPathsRayEdge p, attachPathsRayEdge_mem L p⟩

private lemma attachPathsRayEdge_inr_mem {n : ℕ} {L : Fin n → ℕ} (p : Σ i : Fin n, Fin (L i)) :
    Sum.inr p ∈ attachPathsRayEdge p := by
  unfold attachPathsRayEdge; split_ifs <;> exact Sym2.mem_mk_right _ _

private lemma attachPathsEdgeMap_bijective {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ) :
    Function.Bijective (attachPathsEdgeMap hn L) := by
  constructor
  · rintro (i₁ | p₁) (i₂ | p₂) hab
    · exact congrArg Sum.inl (cycleEdge_injective hn
        (Sym2.map.injective Sum.inl_injective (congrArg Subtype.val hab)))
    · exfalso
      have hval : (s(Sum.inl i₁, Sum.inl (cycleNext hn i₁)) : Sym2 _) = attachPathsRayEdge p₂ :=
        congrArg Subtype.val hab
      have hm := attachPathsRayEdge_inr_mem p₂
      rw [← hval] at hm; simp at hm
    · exfalso
      have hval : attachPathsRayEdge p₁ = (s(Sum.inl i₂, Sum.inl (cycleNext hn i₂)) : Sym2 _) :=
        congrArg Subtype.val hab
      have hm := attachPathsRayEdge_inr_mem p₁
      rw [hval] at hm; simp at hm
    · congr 1
      have hval := congrArg Subtype.val hab
      dsimp only [attachPathsEdgeMap, attachPathsRayEdge] at hval
      split_ifs at hval with h1 h2 h2
      · rcases Sym2.eq_iff.mp hval with ⟨_, hr⟩ | ⟨hl, _⟩
        · exact Sum.inr.inj hr
        · exact False.elim (by simp at hl)
      · exfalso; have hm : (Sum.inl p₁.1 : _) ∈ _ := hval ▸ Sym2.mem_mk_left _ _; simp at hm
      · exfalso; have hm : (Sum.inl p₂.1 : _) ∈ _ := hval.symm ▸ Sym2.mem_mk_left _ _; simp at hm
      · rcases Sym2.eq_iff.mp hval with ⟨_, hr⟩ | ⟨hl, hr⟩
        · exact Sum.inr.inj hr
        · exfalso
          rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
          have e1 := Sum.inr.inj hl; have e2 := Sum.inr.inj hr
          have hi : i₁ = i₂ := congrArg Sigma.fst e1; subst hi
          have v1 := congrArg (fun q : Σ i : Fin n, Fin (L i) ↦ q.2.val) e1
          have v2 := congrArg (fun q : Σ i : Fin n, Fin (L i) ↦ q.2.val) e2
          dsimp only at h1 h2 v1 v2; omega
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases a with i | ⟨i, a⟩ <;> rcases b with j | ⟨j, b⟩
      · rcases (cycleGraph_adj_iff_next hn).mp he with rfl | rfl
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inl j, Subtype.ext (by simp [attachPathsEdgeMap, Sym2.eq_swap])⟩
      · obtain ⟨h_ji, hb0⟩ := he
        dsimp only at h_ji hb0; subst h_ji
        exact ⟨Sum.inr ⟨j, b⟩, Subtype.ext
          (by simp [attachPathsEdgeMap, attachPathsRayEdge, hb0])⟩
      · obtain ⟨h_ij, ha0⟩ := he
        dsimp only at h_ij ha0; subst h_ij
        exact ⟨Sum.inr ⟨i, a⟩, Subtype.ext
          (by simp [attachPathsEdgeMap, attachPathsRayEdge, ha0, Sym2.eq_swap])⟩
      · obtain ⟨h_ij, hab⟩ := he
        dsimp only at h_ij hab; subst h_ij
        rcases hab with hab | hba
        · refine ⟨Sum.inr ⟨i, b⟩, Subtype.ext ?_⟩
          have hb0 : b.val ≠ 0 := by omega
          have ha_eq : (⟨b.val - 1, by omega⟩ : Fin (L i)) = a := Fin.ext (by dsimp only; omega)
          simp [attachPathsEdgeMap, attachPathsRayEdge, hb0, ha_eq]
        · refine ⟨Sum.inr ⟨i, a⟩, Subtype.ext ?_⟩
          have ha0 : a.val ≠ 0 := by omega
          have hb_eq : (⟨a.val - 1, by omega⟩ : Fin (L i)) = b := Fin.ext (by dsimp only; omega)
          simp [attachPathsEdgeMap, attachPathsRayEdge, ha0, hb_eq, Sym2.eq_swap]

/-- Canonical bijection between `Fin n ⊕ (Σ i : Fin n, Fin (L i))` and the edge set of
`attachPathsToCycle n L` for `3 ≤ n`. -/
noncomputable def attachPathsToCycleEdgeEquiv {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ) :
    Fin n ⊕ (Σ i : Fin n, Fin (L i)) ≃ (attachPathsToCycle n L).edgeSet :=
  Equiv.ofBijective (attachPathsEdgeMap hn L) (attachPathsEdgeMap_bijective hn L)

/-- For `3 ≤ n`, `attachPathsToCycle n L` has `n + ∑ i, L i` edges. -/
theorem card_edgeFinset_attachPathsToCycle {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ) :
    #(attachPathsToCycle n L).edgeFinset = n + ∑ i : Fin n, L i := by
  simp only [edgeFinset, Set.toFinset_card]
  rw [Fintype.card_congr (attachPathsToCycleEdgeEquiv hn L).symm,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp [Fintype.card_fin]

/-- Every path vertex `Sum.inr p` in `attachPathsToCycle n L` has degree at most `2`. -/
theorem degree_attachPathsToCycle_inr_le_two (n : ℕ) (L : Fin n → ℕ)
    (p : Σ i : Fin n, Fin (L i)) :
    (attachPathsToCycle n L).degree (Sum.inr p) ≤ 2 := by
  rw [← card_neighborSet_eq_degree]
  let tag : (attachPathsToCycle n L).neighborSet (Sum.inr p) → Bool := fun w ↦
    match w.1 with | Sum.inl _ => false | Sum.inr q => decide (p.2.val < q.2.val)
  have hinj : Function.Injective tag := by
    rintro ⟨i₁ | ⟨j₁, b₁⟩, hw₁⟩ ⟨i₂ | ⟨j₂, b₂⟩, hw₂⟩ heq
    · exact Subtype.ext (congrArg Sum.inl (hw₁.1.symm.trans hw₂.1))
    · exfalso
      have hp0 : p.2.val = 0 := hw₁.2
      have hfalse : decide (p.2.val < b₂.val) = false := heq.symm
      rw [decide_eq_false_iff_not] at hfalse; have := hw₂.2; dsimp only at this; omega
    · exfalso
      have hp0 : p.2.val = 0 := hw₂.2
      have hfalse : decide (p.2.val < b₁.val) = false := heq
      rw [decide_eq_false_iff_not] at hfalse; have := hw₁.2; dsimp only at this; omega
    · rcases p with ⟨i, a⟩
      obtain ⟨h_i1, h1⟩ := hw₁; obtain ⟨h_i2, h2⟩ := hw₂
      dsimp only at h_i1 h_i2 h1 h2; subst h_i1; subst h_i2
      dsimp only [tag] at heq
      have hiff : a.val < b₁.val ↔ a.val < b₂.val := decide_eq_decide.mp heq
      exact Subtype.ext (congrArg (Sum.inr ∘ Sigma.mk i) (Fin.ext (by omega)))
  exact (Fintype.card_le_of_injective tag hinj).trans (by decide)

private lemma attachPathsToCycle_inl_neighbors {n : ℕ} (hn : 3 ≤ n) {L : Fin n → ℕ}
    {i : Fin n} (hi : 1 ≤ L i) {w : Fin n ⊕ (Σ i : Fin n, Fin (L i))}
    (hw : (attachPathsToCycle n L).Adj (Sum.inl i) w) :
    w = Sum.inl (cyclePrev hn i) ∨ w = Sum.inl (cycleNext hn i) ∨
      w = Sum.inr ⟨i, ⟨0, hi⟩⟩ := by
  rcases w with j | ⟨j, b⟩
  · rcases (cycleGraph_neighbors_iff hn).mp hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · obtain ⟨h_ji, hb0⟩ := hw
    dsimp only at h_ji hb0; subst h_ji
    exact Or.inr (Or.inr (congrArg (Sum.inr ∘ Sigma.mk j) (Fin.ext hb0)))

/-- Every cycle vertex `Sum.inl i` in `attachPathsToCycle n L` (`3 ≤ n`, `1 ≤ L i`) has degree
`3`. -/
theorem degree_attachPathsToCycle_inl {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ) {i : Fin n}
    (hi : 1 ≤ L i) :
    (attachPathsToCycle n L).degree (Sum.inl i) = 3 := by
  have hne : cyclePrev hn i ≠ cycleNext hn i := fun h ↦ by
    have := i.isLt; have hv := congrArg Fin.val h
    simp only [cyclePrev, cycleNext] at hv; split_ifs at hv <;> omega
  have hsub : (attachPathsToCycle n L).neighborFinset (Sum.inl i) =
      {Sum.inl (cyclePrev hn i), Sum.inl (cycleNext hn i), Sum.inr ⟨i, ⟨0, hi⟩⟩} := by
    ext w; simp only [mem_neighborFinset, mem_insert, mem_singleton]
    exact ⟨attachPathsToCycle_inl_neighbors hn hi,
      fun h ↦ h.elim (fun h ↦ h ▸ cycleGraph_adj_cyclePrev hn i)
        (fun h ↦ h.elim (fun h ↦ h ▸ cycleGraph_adj_cycleNext hn i) (fun h ↦ h ▸ ⟨rfl, rfl⟩))⟩
  rw [degree, hsub, card_insert_of_notMem (by simp [hne]), card_insert_of_notMem (by simp),
    card_singleton]

/-- Consecutive-odd AR-labeling construction for `attachPathsToCycle n L` when
`4 * n - 1 ≤ #(attachPathsToCycle n L).edgeFinset`: the `2 * n` edges incident to the cycle are
assigned consecutive odd numbers `1, 3, ..., 4 * n - 1`, making every cycle vertex an AR-vertex
of three odd labels, while the remaining edges receive the remaining integers up to `m`. -/
theorem isARGraph_attachPathsToCycle_of_four_mul_sub_one_le {n : ℕ} (hn : 3 ≤ n)
    (L : Fin n → ℕ) (hL : ∀ i, 1 ≤ L i)
    (hm : 4 * n - 1 ≤ #(attachPathsToCycle n L).edgeFinset) :
    IsARGraph (attachPathsToCycle n L) := by
  classical
  let G := attachPathsToCycle n L
  let m := #G.edgeFinset
  have hm_ge : 4 * n - 1 ≤ m := hm
  let isCycleInc : Fin n ⊕ (Σ i : Fin n, Fin (L i)) → Prop
    | Sum.inl _ => True
    | Sum.inr p => p.2.val = 0
  have hCyc_card : Fintype.card {a // isCycleInc a} = 2 * n := by
    let eqv : Fin n ⊕ Fin n ≃ {a // isCycleInc a} :=
      { toFun := fun
          | Sum.inl i => ⟨Sum.inl i, trivial⟩
          | Sum.inr i => ⟨Sum.inr ⟨i, ⟨0, hL i⟩⟩, rfl⟩
        invFun := fun | ⟨Sum.inl i, _⟩ => Sum.inl i | ⟨Sum.inr p, _⟩ => Sum.inr p.1
        left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
        right_inv := fun
          | ⟨Sum.inl _, _⟩ => rfl
          | ⟨Sum.inr ⟨i, b⟩, hb⟩ => by
              dsimp only [isCycleInc] at hb
              exact Subtype.ext (congrArg (Sum.inr ∘ Sigma.mk i) (Fin.ext hb.symm)) }
    rw [Fintype.card_congr eqv.symm, Fintype.card_sum, Fintype.card_fin]; omega
  have htot : Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (L i))) = m := by
    simp only [m, G, edgeFinset, Set.toFinset_card]
    exact Fintype.card_congr (attachPathsToCycleEdgeEquiv hn L)
  let OddSet : Finset ℕ := (range (2 * n)).image (fun k ↦ 2 * k + 1)
  have hOdd_sub : OddSet ⊆ Icc 1 m := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hOdd_card : #OddSet = 2 * n := by
    rw [card_image_of_injective _ (fun a b h ↦ by omega), card_range]
  obtain ⟨ℓ, hℓ_inj, hℓ_bnd, hℓ_odd, _⟩ :=
    splitLabeling_exists isCycleInc htot OddSet hOdd_sub (hCyc_card.trans hOdd_card.symm)
  refine isARGraph_of_edgeEquiv (attachPathsToCycleEdgeEquiv hn L) ℓ hℓ_inj
    (fun a ↦ by rw [htot]; exact hℓ_bnd a) fun w ↦ ?_
  let fNew : G.EdgeLabeling ℕ := fun e ↦ ℓ ((attachPathsToCycleEdgeEquiv hn L).symm e)
  have hinj_f : Function.Injective fNew :=
    hℓ_inj.comp (attachPathsToCycleEdgeEquiv hn L).symm.injective
  have hpos_f : ∀ e, 0 < fNew e := fun e ↦ (hℓ_bnd ((attachPathsToCycleEdgeEquiv hn L).symm e)).1
  rcases w with i | p
  · refine isARVertex_of_degree_three_of_odd hinj_f
      (degree_attachPathsToCycle_inl hn L (hL i)) fun x hx ↦ ?_
    obtain ⟨u, hu, rfl⟩ := mem_incidentLabelFinset_iff.mp hx
    have hmem : fNew ⟨s(Sum.inl i, u), hu⟩ ∈ OddSet := by
      rcases attachPathsToCycle_inl_neighbors hn (hL i) hu with rfl | rfl | rfl
      · have heq : (⟨s(Sum.inl i, Sum.inl (cyclePrev hn i)), hu⟩ : G.edgeSet) =
            attachPathsToCycleEdgeEquiv hn L (Sum.inl (cyclePrev hn i)) :=
          Subtype.ext (by simp [attachPathsToCycleEdgeEquiv, attachPathsEdgeMap,
            cycleNext_cyclePrev, Sym2.eq_swap])
        change ℓ ((attachPathsToCycleEdgeEquiv hn L).symm _) ∈ OddSet
        rw [heq, Equiv.symm_apply_apply]; exact hℓ_odd _ trivial
      · have heq : (⟨s(Sum.inl i, Sum.inl (cycleNext hn i)), hu⟩ : G.edgeSet) =
            attachPathsToCycleEdgeEquiv hn L (Sum.inl i) := rfl
        change ℓ ((attachPathsToCycleEdgeEquiv hn L).symm _) ∈ OddSet
        rw [heq, Equiv.symm_apply_apply]; exact hℓ_odd _ trivial
      · have heq : (⟨s(Sum.inl i, Sum.inr ⟨i, ⟨0, hL i⟩⟩), hu⟩ : G.edgeSet) =
            attachPathsToCycleEdgeEquiv hn L (Sum.inr ⟨i, ⟨0, hL i⟩⟩) :=
          Subtype.ext (by simp [attachPathsToCycleEdgeEquiv, attachPathsEdgeMap,
            attachPathsRayEdge])
        change ℓ ((attachPathsToCycleEdgeEquiv hn L).symm _) ∈ OddSet
        rw [heq, Equiv.symm_apply_apply]; exact hℓ_odd _ rfl
    obtain ⟨k, _, hk_eq⟩ := mem_image.mp hmem
    exact ⟨k, hk_eq.symm⟩
  · exact isARVertex_of_degree_le_two hinj_f hpos_f (degree_attachPathsToCycle_inr_le_two n L p)

private def pendantBaseLabel (n : ℕ) (i : Fin n) : ℕ :=
  if i.val = 0 then 2 * n - 1 else if i.val = n - 1 then 2 * n else n + i.val

/-- Corona-extension AR-labeling for `attachPathsToCycle n L` (`3 ≤ n`, `∀ i, 1 ≤ L i`),
implementing the explicit `1..2n` labeling on the cycle and its incident pendant-base edges
together with `{2n + 1, ..., m}` on all remaining path edges. -/
theorem isARGraph_attachPathsToCycle_corona_ext {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ)
    (hL : ∀ i, 1 ≤ L i) :
    IsARGraph (attachPathsToCycle n L) := by
  classical
  let G := attachPathsToCycle n L
  let m := #G.edgeFinset
  have hm_eq : m = n + ∑ i : Fin n, L i := card_edgeFinset_attachPathsToCycle hn L
  have hsum_ge : n ≤ ∑ i : Fin n, L i := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, L i := sum_le_sum fun i _ ↦ hL i
  let PathRem := {p : Σ i : Fin n, Fin (L i) // p.2.val ≠ 0}
  have hRem_card : Fintype.card PathRem = m - 2 * n := by
    have hbase : Fintype.card {p : Σ i : Fin n, Fin (L i) // p.2.val = 0} = n := by
      let eqv : {p : Σ i : Fin n, Fin (L i) // p.2.val = 0} ≃ Fin n :=
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨⟨i, ⟨0, hL i⟩⟩, rfl⟩
          left_inv := fun ⟨⟨i, b⟩, hb⟩ ↦ by
            dsimp only at hb
            exact Subtype.ext (congrArg (Sigma.mk i) (Fin.ext hb.symm))
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr eqv).trans (Fintype.card_fin n)
    have hcomp := Fintype.card_subtype_compl (fun p : Σ i : Fin n, Fin (L i) ↦ p.2.val = 0)
    have hsig : Fintype.card (Σ i : Fin n, Fin (L i)) = ∑ i : Fin n, L i := by
      simp [Fintype.card_sigma, Fintype.card_fin]
    change Fintype.card PathRem = _ at hcomp; omega
  let eRem : PathRem ≃ Fin (m - 2 * n) := Fintype.equivFinOfCardEq hRem_card
  let ℓ : Fin n ⊕ (Σ i : Fin n, Fin (L i)) → ℕ
    | Sum.inl i => i.val + 1
    | Sum.inr p =>
        if hp : p.2.val = 0 then pendantBaseLabel n p.1 else 2 * n + (eRem ⟨p, hp⟩).val + 1
  have hpnd_inj : Function.Injective (pendantBaseLabel n) := fun i j hij ↦ by
    have := i.isLt; have := j.isLt
    apply Fin.ext; dsimp only [pendantBaseLabel] at hij; split_ifs at hij <;> omega
  have hpnd_bnd : ∀ i : Fin n, n + 1 ≤ pendantBaseLabel n i ∧ pendantBaseLabel n i ≤ 2 * n :=
    fun i ↦ by have := i.isLt; dsimp only [pendantBaseLabel]; split_ifs <;> omega
  have hℓ_inj : Function.Injective ℓ := by
    rintro (i₁ | p₁) (i₂ | p₂) heq
    · have := i₁.isLt; have := i₂.isLt
      congr 1; apply Fin.ext; dsimp only [ℓ] at heq; omega
    · exfalso; have := i₁.isLt; dsimp only [ℓ] at heq
      split_ifs at heq with hp2 <;> [have := (hpnd_bnd p₂.1).1; skip] <;> omega
    · exfalso; have := i₂.isLt; dsimp only [ℓ] at heq
      split_ifs at heq with hp1 <;> [have := (hpnd_bnd p₁.1).1; skip] <;> omega
    · congr 1; dsimp only [ℓ] at heq; split_ifs at heq with hp1 hp2 hp2
      · rcases p₁ with ⟨i₁, b₁⟩; rcases p₂ with ⟨i₂, b₂⟩
        have hi : i₁ = i₂ := hpnd_inj heq; subst hi
        exact congrArg (Sigma.mk i₁) (Fin.ext (hp1.trans hp2.symm))
      · exfalso; have := (hpnd_bnd p₁.1).2; omega
      · exfalso; have := (hpnd_bnd p₂.1).2; omega
      · exact Subtype.mk.inj (eRem.injective (Fin.ext (by omega)))
  have htot : Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (L i))) = m := by
    simp only [m, G, edgeFinset, Set.toFinset_card]
    exact Fintype.card_congr (attachPathsToCycleEdgeEquiv hn L)
  have hℓ_bnd : ∀ a, 1 ≤ ℓ a ∧ ℓ a ≤ Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (L i))) := by
    rw [htot]; rintro (i | p)
    · have := i.isLt; dsimp only [ℓ]; omega
    · dsimp only [ℓ]; split_ifs with hp
      · have := hpnd_bnd p.1; omega
      · have := (eRem ⟨p, hp⟩).isLt; omega
  refine isARGraph_of_edgeEquiv (attachPathsToCycleEdgeEquiv hn L) ℓ hℓ_inj hℓ_bnd fun w ↦ ?_
  let fNew : G.EdgeLabeling ℕ := fun e ↦ ℓ ((attachPathsToCycleEdgeEquiv hn L).symm e)
  have hinj_f : Function.Injective fNew :=
    hℓ_inj.comp (attachPathsToCycleEdgeEquiv hn L).symm.injective
  have hpos_f : ∀ e, 0 < fNew e := fun e ↦ (hℓ_bnd ((attachPathsToCycleEdgeEquiv hn L).symm e)).1
  rcases w with i | p
  · change IsARVertex G fNew (Sum.inl i)
    rw [isARVertex_iff_incidentLabelFinset hinj_f]
    have h1 : G.Adj (Sum.inl i) (Sum.inl (cyclePrev hn i)) := cycleGraph_adj_cyclePrev hn i
    have h2 : G.Adj (Sum.inl i) (Sum.inl (cycleNext hn i)) := cycleGraph_adj_cycleNext hn i
    have h3 : G.Adj (Sum.inl i) (Sum.inr ⟨i, ⟨0, hL i⟩⟩) := ⟨rfl, rfl⟩
    rw [incidentLabelFinset_eq_triple fNew h1 h2 h3
      (fun _ hw ↦ attachPathsToCycle_inl_neighbors hn (hL i) hw)]
    have he1 : fNew ⟨s(Sum.inl i, Sum.inl (cyclePrev hn i)), h1⟩ = (cyclePrev hn i).val + 1 := by
      have heq : (⟨s(Sum.inl i, Sum.inl (cyclePrev hn i)), h1⟩ : G.edgeSet) =
          attachPathsToCycleEdgeEquiv hn L (Sum.inl (cyclePrev hn i)) :=
        Subtype.ext (by simp [attachPathsToCycleEdgeEquiv, attachPathsEdgeMap,
          cycleNext_cyclePrev, Sym2.eq_swap])
      change ℓ ((attachPathsToCycleEdgeEquiv hn L).symm _) = _
      rw [heq, Equiv.symm_apply_apply]
    have he2 : fNew ⟨s(Sum.inl i, Sum.inl (cycleNext hn i)), h2⟩ = i.val + 1 := by
      have heq : (⟨s(Sum.inl i, Sum.inl (cycleNext hn i)), h2⟩ : G.edgeSet) =
          attachPathsToCycleEdgeEquiv hn L (Sum.inl i) := rfl
      change ℓ ((attachPathsToCycleEdgeEquiv hn L).symm _) = _
      rw [heq, Equiv.symm_apply_apply]
    have he3 : fNew ⟨s(Sum.inl i, Sum.inr ⟨i, ⟨0, hL i⟩⟩), h3⟩ = pendantBaseLabel n i := by
      have heq : (⟨s(Sum.inl i, Sum.inr ⟨i, ⟨0, hL i⟩⟩), h3⟩ : G.edgeSet) =
          attachPathsToCycleEdgeEquiv hn L (Sum.inr ⟨i, ⟨0, hL i⟩⟩) :=
        Subtype.ext (by simp [attachPathsToCycleEdgeEquiv, attachPathsEdgeMap,
          attachPathsRayEdge])
      change ℓ ((attachPathsToCycleEdgeEquiv hn L).symm _) = _
      rw [heq, Equiv.symm_apply_apply]; simp [ℓ]
    rw [he1, he2, he3]
    have hi_lt := i.isLt
    by_cases hi0 : i.val = 0
    · have hprev : (cyclePrev hn i).val + 1 = n := by simp [cyclePrev, hi0]; omega
      rw [hprev, show i.val + 1 = 1 by omega, show pendantBaseLabel n i = 2 * n - 1 by
        simp [pendantBaseLabel, hi0], show ({n, 1, 2 * n - 1} : Finset ℕ) = {1, n, 2 * n - 1} by
        ext t; simp only [mem_insert, mem_singleton]; omega]
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
    · rw [show (cyclePrev hn i).val + 1 = i.val by simp [cyclePrev, hi0]; omega]
      by_cases hilast : i.val = n - 1
      · rw [show pendantBaseLabel n i = 2 * n by simp [pendantBaseLabel, hilast]; omega]
        exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
      · rw [show pendantBaseLabel n i = n + i.val by simp [pendantBaseLabel, hi0, hilast]]
        exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
  · exact isARVertex_of_degree_le_two hinj_f hpos_f (degree_attachPathsToCycle_inr_le_two n L p)

/-- Attaching a path of positive length `L i ≥ 1` to every vertex `i` of `cycleGraph n` (`3 ≤ n`)
yields an AR-graph. -/
theorem isARGraph_attachPathsToCycle {n : ℕ} (hn : 3 ≤ n) (L : Fin n → ℕ) (hL : ∀ i, 1 ≤ L i) :
    IsARGraph (attachPathsToCycle n L) := by
  by_cases hm : 4 * n - 1 ≤ #(attachPathsToCycle n L).edgeFinset
  · exact isARGraph_attachPathsToCycle_of_four_mul_sub_one_le hn L hL hm
  · exact isARGraph_attachPathsToCycle_corona_ext hn L hL

/-! ### Family (6): Cartesian Product of Cycles with $K_2$ ($C_n \square K_2$) -/

/-- Scoped decidability instance for adjacency in a Cartesian product `G □ H`. -/
scoped instance instDecidableRelBoxProdAdj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1)
    boxProd_adj.symm

private def prismEdge {n : ℕ} (hn : 3 ≤ n) (t : Fin 3) (i : Fin n) : Sym2 (Fin n × Fin 2) :=
  if t.val = 0 then s((i, 0), (cycleNext hn i, 0))
  else if t.val = 1 then s((i, 1), (cycleNext hn i, 1))
  else s((i, 0), (i, 1))

private lemma prismEdge_mem {n : ℕ} (hn : 3 ≤ n) (t : Fin 3) (i : Fin n) :
    prismEdge hn t i ∈ (cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).edgeSet := by
  unfold prismEdge; split_ifs
  · exact boxProd_adj_left.mpr (cycleGraph_adj_cycleNext hn i)
  · exact boxProd_adj_left.mpr (cycleGraph_adj_cycleNext hn i)
  · exact boxProd_adj_right.mpr (by decide)

private def prismEdgeMap {n : ℕ} (hn : 3 ≤ n) :
    Fin 3 × Fin n → (cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).edgeSet :=
  fun ti ↦ ⟨prismEdge hn ti.1 ti.2, prismEdge_mem hn ti.1 ti.2⟩

private lemma prismEdgeMap_bijective {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (prismEdgeMap hn) := by
  constructor
  · rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ heq
    have hval := congrArg Subtype.val heq
    have hsnd := congrArg (Sym2.map Prod.snd) hval
    have ht : t₁ = t₂ := by
      fin_cases t₁ <;> fin_cases t₂ <;> simp [prismEdgeMap, prismEdge] at hsnd <;> rfl
    subst ht
    have hfst := congrArg (Sym2.map Prod.fst) hval
    refine Prod.ext rfl ?_
    fin_cases t₁
    · exact cycleEdge_injective hn (by simpa [prismEdgeMap, prismEdge] using hfst)
    · exact cycleEdge_injective hn (by simpa [prismEdgeMap, prismEdge] using hfst)
    · simpa [prismEdgeMap, prismEdge] using hfst
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      rcases x with ⟨u, a⟩; rcases y with ⟨v, b⟩
      rcases boxProd_adj.mp he with ⟨huv, hab⟩ | ⟨hab, huv⟩
      · dsimp only at huv hab; subst hab
        rcases (cycleGraph_adj_iff_next hn).mp huv with rfl | rfl
        · fin_cases a
          · exact ⟨(0, u), Subtype.ext (by simp [prismEdgeMap, prismEdge])⟩
          · exact ⟨(1, u), Subtype.ext (by simp [prismEdgeMap, prismEdge])⟩
        · fin_cases a
          · exact ⟨(0, v), Subtype.ext (by simp [prismEdgeMap, prismEdge, Sym2.eq_swap])⟩
          · exact ⟨(1, v), Subtype.ext (by simp [prismEdgeMap, prismEdge, Sym2.eq_swap])⟩
      · dsimp only at hab huv; subst huv
        fin_cases a <;> fin_cases b
        · exact False.elim (hab rfl)
        · exact ⟨(2, u), Subtype.ext (by simp [prismEdgeMap, prismEdge])⟩
        · exact ⟨(2, u), Subtype.ext (by simp [prismEdgeMap, prismEdge, Sym2.eq_swap])⟩
        · exact False.elim (hab rfl)

/-- Canonical bijection between `Fin 3 × Fin n` and the `3 * n` edges of
`cycleGraph n □ (⊤ : SimpleGraph (Fin 2))` for `3 ≤ n`. -/
noncomputable def prismEdgeEquiv {n : ℕ} (hn : 3 ≤ n) :
    Fin 3 × Fin n ≃ (cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).edgeSet :=
  Equiv.ofBijective (prismEdgeMap hn) (prismEdgeMap_bijective hn)

/-- For `3 ≤ n`, `cycleGraph n □ (⊤ : SimpleGraph (Fin 2))` has `3 * n` edges. -/
theorem card_edgeFinset_cycleGraph_boxProd_completeGraph_two {n : ℕ} (hn : 3 ≤ n) :
    #(cycleGraph n □ (⊤ : SimpleGraph (Fin 2))).edgeFinset = 3 * n := by
  simp only [edgeFinset, Set.toFinset_card]
  rw [Fintype.card_congr (prismEdgeEquiv hn).symm, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- For every `3 ≤ n`, the Cartesian product `cycleGraph n □ (⊤ : SimpleGraph (Fin 2))`
($C_n \square K_2$) is an AR-graph: the two copies of $C_n$ receive labels `1, ..., n` and
`n + 1, ..., 2n`, and the `n` rungs receive labels `2n + 1, ..., 3n`. -/
theorem isARGraph_cycleGraph_boxProd_completeGraph_two {n : ℕ} (hn : 3 ≤ n) :
    IsARGraph (cycleGraph n □ (⊤ : SimpleGraph (Fin 2))) := by
  let P := cycleGraph n □ (⊤ : SimpleGraph (Fin 2))
  let ℓ : Fin 3 × Fin n → ℕ := fun ti ↦ ti.1.val * n + ti.2.val + 1
  have hℓ_inj : Function.Injective ℓ := by
    rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ heq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    fin_cases t₁ <;> fin_cases t₂
    all_goals simp [ℓ] at heq; try omega
    all_goals exact Prod.ext rfl (Fin.ext (by omega))
  have hℓ_bnd : ∀ ti : Fin 3 × Fin n, 1 ≤ ℓ ti ∧ ℓ ti ≤ Fintype.card (Fin 3 × Fin n) := by
    rintro ⟨t, i⟩; have hi := i.isLt
    simp only [Fintype.card_prod, Fintype.card_fin, ℓ]
    fin_cases t <;> (dsimp only; omega)
  refine isARGraph_of_edgeEquiv (prismEdgeEquiv hn) ℓ hℓ_inj hℓ_bnd fun ⟨i, b⟩ ↦ ?_
  let fP : P.EdgeLabeling ℕ := fun e ↦ ℓ ((prismEdgeEquiv hn).symm e)
  have hinj_f : Function.Injective fP := hℓ_inj.comp (prismEdgeEquiv hn).symm.injective
  change IsARVertex P fP (i, b)
  rw [isARVertex_iff_incidentLabelFinset hinj_f]
  have h1 : P.Adj (i, b) (cyclePrev hn i, b) :=
    boxProd_adj_left.mpr (cycleGraph_adj_cyclePrev hn i)
  have h2 : P.Adj (i, b) (cycleNext hn i, b) :=
    boxProd_adj_left.mpr (cycleGraph_adj_cycleNext hn i)
  have h3 : P.Adj (i, b) (i, 1 - b) := boxProd_adj_right.mpr (by fin_cases b <;> decide)
  have hadj : ∀ w : Fin n × Fin 2, P.Adj (i, b) w →
      w = (cyclePrev hn i, b) ∨ w = (cycleNext hn i, b) ∨ w = (i, 1 - b) := by
    rintro ⟨u, c⟩ hw
    rcases boxProd_adj.mp hw with ⟨huc, hbc⟩ | ⟨hbc, hiu⟩
    · dsimp only at huc hbc; subst hbc
      rcases (cycleGraph_neighbors_iff hn).mp huc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · dsimp only at hbc hiu; subst hiu
      fin_cases b <;> fin_cases c
      · exact False.elim (hbc rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hbc rfl)
  rw [incidentLabelFinset_eq_triple fP h1 h2 h3 hadj]
  let b₃ : Fin 3 := ⟨b.val, by have := b.isLt; omega⟩
  have he1 :
      fP ⟨s((i, b), (cyclePrev hn i, b)), h1⟩ = b.val * n + (cyclePrev hn i).val + 1 := by
    have heq : (⟨s((i, b), (cyclePrev hn i, b)), h1⟩ : P.edgeSet) =
        prismEdgeEquiv hn (b₃, cyclePrev hn i) := by
      apply Subtype.ext
      fin_cases b <;> simp [b₃, prismEdgeEquiv, prismEdgeMap, prismEdge, cycleNext_cyclePrev,
        Sym2.eq_swap]
    change ℓ ((prismEdgeEquiv hn).symm _) = _
    rw [heq, Equiv.symm_apply_apply]
  have he2 : fP ⟨s((i, b), (cycleNext hn i, b)), h2⟩ = b.val * n + i.val + 1 := by
    have heq : (⟨s((i, b), (cycleNext hn i, b)), h2⟩ : P.edgeSet) =
        prismEdgeEquiv hn (b₃, i) := by
      apply Subtype.ext; fin_cases b <;> simp [b₃, prismEdgeEquiv, prismEdgeMap, prismEdge]
    change ℓ ((prismEdgeEquiv hn).symm _) = _
    rw [heq, Equiv.symm_apply_apply]
  have he3 : fP ⟨s((i, b), (i, 1 - b)), h3⟩ = 2 * n + i.val + 1 := by
    have heq : (⟨s((i, b), (i, 1 - b)), h3⟩ : P.edgeSet) = prismEdgeEquiv hn (2, i) := by
      apply Subtype.ext
      fin_cases b <;> simp [prismEdgeEquiv, prismEdgeMap, prismEdge, Sym2.eq_swap]
    change ℓ ((prismEdgeEquiv hn).symm _) = _
    rw [heq, Equiv.symm_apply_apply]; rfl
  rw [he1, he2, he3]
  have hi_lt := i.isLt
  fin_cases b
  · simp only [zero_mul, zero_add]
    by_cases hi0 : i.val = 0
    · rw [show (cyclePrev hn i).val + 1 = n by simp [cyclePrev, hi0]; omega,
        show i.val + 1 = 1 by omega, show 2 * n + i.val + 1 = 2 * n + 1 by omega,
        show ({n, 1, 2 * n + 1} : Finset ℕ) = {1, n, 2 * n + 1} by
          ext t; simp only [mem_insert, mem_singleton]; omega]
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
    · rw [show (cyclePrev hn i).val + 1 = i.val by simp [cyclePrev, hi0]; omega]
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
  · simp only [one_mul]
    by_cases hi0 : i.val = 0
    · rw [show n + (cyclePrev hn i).val + 1 = 2 * n by simp [cyclePrev, hi0]; omega,
        show n + i.val + 1 = n + 1 by omega, show 2 * n + i.val + 1 = 2 * n + 1 by omega,
        show ({2 * n, n + 1, 2 * n + 1} : Finset ℕ) = {n + 1, 2 * n, 2 * n + 1} by
          ext t; simp only [mem_insert, mem_singleton]; omega]
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)
    · rw [show n + (cyclePrev hn i).val + 1 = n + i.val by simp [cyclePrev, hi0]; omega]
      exact (distinctSubsetSums_triple_of_lt (by omega) (by omega) (by omega)).mpr (by omega)

/-- Equivalent prism-graph specialization on `cycleGraph n □ pathGraph 2` (`pathGraph 2 = ⊤`). -/
theorem isARGraph_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 3 ≤ n) :
    IsARGraph (cycleGraph n □ pathGraph 2) := by
  refine IsARGraph.of_iso
    { toEquiv := Equiv.refl (Fin n × Fin 2)
      map_rel_iff' := by simp [pathGraph_two_eq_top] }
    (isARGraph_cycleGraph_boxProd_completeGraph_two hn)

end Papers.arxiv_2502_11760
