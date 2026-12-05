module
/- Source paper attribution (adapted work):
   Adapted from: Rachel Galindo, Jessica McDonald, and Songling Shan,
   "Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree",
   arXiv:2508.02939v2 (2025-08-13), https://arxiv.org/abs/2508.02939.
   Copyright (c) 2025 Rachel Galindo, Jessica McDonald, and Songling Shan; retained under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Core Definitions: High Odd Holes and Benchmark Witness Graphs

This module defines high odd holes (`IsHighOddHole`, `HasHighOddHole`) and the clique-with-leaf
graph family (`cliqueWithLeaf`, `k4WithLeaf`) for Rachel Galindo, Jessica McDonald, and Songling
Shan, *Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree*
(`arXiv:2508.02939v2`, `2025-08-13`), together with basic API lemmas.

Every declaration is in `namespace Papers.«arxiv-2508.02939»` under standard Lean axioms.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2508_02939

private lemma degree_induce_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_le_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : H ↪g G) (v : W) : H.degree v ≤ G.degree (f v) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn f
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G (f v) (f w)).mpr
        (f.map_adj_iff.mpr ((mem_neighborFinset H v w).mp hw))))
    (fun _ _ _ _ h ↦ f.injective h)

private lemma degree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- A vertex subset `S : Set V` is a *high odd hole* in a finite simple graph `G` if `G.induce S`
is isomorphic to an odd cycle `cycleGraph n` with `n ≥ 5` and every vertex of `S` has degree at
least `G.maxDegree - 1` in `G`. -/
@[expose] def IsHighOddHole {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : Prop :=
  (∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (G.induce S ≃g cycleGraph n)) ∧
    ∀ v ∈ S, G.maxDegree - 1 ≤ G.degree v

/-- Definitional expansion of `IsHighOddHole`. -/
lemma isHighOddHole_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : IsHighOddHole G S =
      ((∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (G.induce S ≃g cycleGraph n)) ∧
        ∀ v ∈ S, G.maxDegree - 1 ≤ G.degree v) := rfl

/-- Logical characterization of `IsHighOddHole`. -/
@[simp, grind =]
theorem isHighOddHole_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} : IsHighOddHole G S ↔
      (∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (G.induce S ≃g cycleGraph n)) ∧
        ∀ v ∈ S, G.maxDegree - 1 ≤ G.degree v := Iff.rfl

/-- Graph isomorphisms preserve and reflect high odd holes under direct image. -/
theorem iso_isHighOddHole_image_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {S : Set V} :
    IsHighOddHole H (e '' S) ↔ IsHighOddHole G S := by
  rw [isHighOddHole_iff, isHighOddHole_iff, Set.forall_mem_image]
  let isoInd : G.induce S ≃g H.induce (e '' S) :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_adj_iff }
  refine and_congr (exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_) ?_
  · exact ⟨fun ⟨iso⟩ ↦ ⟨isoInd.trans iso⟩, fun ⟨iso⟩ ↦ ⟨isoInd.symm.trans iso⟩⟩
  · refine forall₂_congr fun v _ ↦ ?_
    rw [e.maxDegree_eq, e.degree_eq v]

/-- A finite simple graph `G` *has a high odd hole* if some odd cycle `cycleGraph n` with `n ≥ 5`
embeds into `G` as an induced subgraph whose vertices all have degree at least `G.maxDegree - 1`
in `G`. -/
@[expose] def HasHighOddHole {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧
    ∃ f : cycleGraph n ↪g G, ∀ i : Fin n, G.maxDegree - 1 ≤ G.degree (f i)

/-- Definitional expansion of `HasHighOddHole`. -/
lemma hasHighOddHole_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasHighOddHole G = ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧
      ∃ f : cycleGraph n ↪g G, ∀ i : Fin n, G.maxDegree - 1 ≤ G.degree (f i) := rfl

/-- Logical characterization of `HasHighOddHole`. -/
@[grind =]
theorem hasHighOddHole_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasHighOddHole G ↔ ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧
      ∃ f : cycleGraph n ↪g G, ∀ i : Fin n, G.maxDegree - 1 ≤ G.degree (f i) := Iff.rfl

/-- `HasHighOddHole G` holds if and only if `G` contains some subset `S : Set V` satisfying
`IsHighOddHole G S`. -/
theorem hasHighOddHole_iff_exists_isHighOddHole {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    HasHighOddHole G ↔ ∃ S : Set V, IsHighOddHole G S := by
  constructor
  · rintro ⟨n, hodd, hn, f, hdeg⟩
    refine ⟨Set.range f, ⟨n, hodd, hn, ⟨?_⟩⟩, ?_⟩
    · refine ⟨(Equiv.ofInjective f f.injective).symm, fun {x y} ↦ ?_⟩
      obtain ⟨i, rfl⟩ := (Equiv.ofInjective f f.injective).surjective x
      obtain ⟨j, rfl⟩ := (Equiv.ofInjective f f.injective).surjective y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact f.map_adj_iff.symm
    · rintro _ ⟨i, rfl⟩
      exact hdeg i
  · rintro ⟨S, ⟨n, hodd, hn, ⟨iso⟩⟩, hdeg⟩
    exact ⟨n, hodd, hn, (Embedding.induce S).comp iso.symm.toEmbedding,
      fun i ↦ hdeg (iso.symm i).1 (iso.symm i).2⟩

/-- Subtraction-free characterization of `HasHighOddHole`: every vertex on an induced odd
`n`-cycle with `n ≥ 5` has degree at least `2` in `G` (so `2 ≤ G.maxDegree`), and the degree
condition is equivalent to `G.maxDegree ≤ G.degree (f i) + 1`. -/
theorem hasHighOddHole_iff_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    HasHighOddHole G ↔
      ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧
        ∃ f : cycleGraph n ↪g G, ∀ i : Fin n, G.maxDegree ≤ G.degree (f i) + 1 := by
  rw [hasHighOddHole_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun hn ↦
    exists_congr fun f ↦ forall_congr' fun i ↦ ?_
  have h2 : 2 ≤ G.degree (f i) :=
    degree_cycleGraph_of_three_le (by omega) i ▸ degree_le_of_embedding f i
  have hmax : 2 ≤ G.maxDegree := h2.trans (G.degree_le_maxDegree (f i))
  omega

/-- Every high odd hole in `G` is in particular an odd hole in `G`. -/
theorem HasHighOddHole.hasOddHole {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : HasHighOddHole G) : G.HasOddHole := by
  rw [hasOddHole_iff]
  obtain ⟨n, hodd, hn, f, _⟩ := h
  exact ⟨n, hodd, hn, ⟨f⟩⟩

/-- Existence of a high odd hole is invariant under graph isomorphism. -/
theorem iso_hasHighOddHole_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    HasHighOddHole G ↔ HasHighOddHole H := by
  rw [hasHighOddHole_iff_exists_isHighOddHole, hasHighOddHole_iff_exists_isHighOddHole]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, (iso_isHighOddHole_image_iff e).mpr hS⟩,
    fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, (iso_isHighOddHole_image_iff e.symm).mpr hT⟩⟩

/-- The edgeless simple graph `⊥` contains no high odd hole. -/
@[simp]
theorem not_hasHighOddHole_bot {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    ¬ HasHighOddHole (⊥ : SimpleGraph V) :=
  fun h ↦ not_hasOddHole_bot h.hasOddHole

/-- The complete simple graph `⊤` contains no high odd hole. -/
@[simp]
theorem not_hasHighOddHole_top {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ¬ HasHighOddHole (⊤ : SimpleGraph V) :=
  fun h ↦ not_hasOddHole_top h.hasOddHole

/-- If an induced subgraph `G.induce S` contains an odd hole and every vertex in `S` has degree at
least `G.maxDegree - 1` in `G`, then `G` has a high odd hole. -/
theorem hasHighOddHole_of_forall_mem_induce {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V}
    (hodd : (G.induce S).HasOddHole) (hdeg : ∀ v ∈ S, G.maxDegree - 1 ≤ G.degree v) :
    HasHighOddHole G := by
  rw [hasOddHole_iff] at hodd
  obtain ⟨n, hn_odd, hn, ⟨f⟩⟩ := hodd
  exact ⟨n, hn_odd, hn, (Embedding.induce S).comp f, fun i ↦ hdeg (f i).1 (f i).2⟩

/-- If an induced subgraph `G.induce S` contains an odd hole and every vertex of `G.induce S`
already has degree at least `G.maxDegree - 1` inside `G.induce S`, then `G` has a high odd hole. -/
theorem hasHighOddHole_of_induce {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (hodd : (G.induce S).HasOddHole)
    (hdeg : ∀ v : S, G.maxDegree - 1 ≤ (G.induce S).degree v) :
    HasHighOddHole G :=
  hasHighOddHole_of_forall_mem_induce hodd fun v hv ↦
    (hdeg ⟨v, hv⟩).trans (degree_induce_le_degree ⟨v, hv⟩)

/-- The `(n + 1)`-vertex graph obtained from `K_n` on `{0, ..., n - 1}` by attaching the pendant
leaf `n` adjacent only to `0`. For every `n ≥ 2`, this connected graph satisfies `χ = Δ = n`,
contains an `n`-clique, and contains no high odd hole. -/
@[expose] def cliqueWithLeaf (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    u ≠ v ∧ ((u.val < n ∧ v.val < n) ∨ (u.val = 0 ∧ v.val = n) ∨ (u.val = n ∧ v.val = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Constructive decidability of adjacency in `cliqueWithLeaf n`. -/
instance instDecidableRelCliqueWithLeaf (n : ℕ) :
    DecidableRel (cliqueWithLeaf n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ ((u.val < n ∧ v.val < n) ∨ (u.val = 0 ∧ v.val = n) ∨ (u.val = n ∧ v.val = 0))))

/-- Adjacency characterization for `cliqueWithLeaf n`. -/
@[simp, grind =]
theorem cliqueWithLeaf_adj {n : ℕ} {u v : Fin (n + 1)} :
    (cliqueWithLeaf n).Adj u v ↔
      u ≠ v ∧ ((u.val < n ∧ v.val < n) ∨ (u.val = 0 ∧ v.val = n) ∨ (u.val = n ∧ v.val = 0)) :=
  Iff.rfl

/-- The `5`-vertex graph `k4WithLeaf` (`K₄` on `{0, 1, 2, 3}` with pendant leaf `4` attached to
`0`). -/
@[expose] def k4WithLeaf : SimpleGraph (Fin 5) :=
  cliqueWithLeaf 4

/-- Constructive decidability of adjacency in `k4WithLeaf`. -/
instance instDecidableRelK4WithLeaf : DecidableRel k4WithLeaf.Adj :=
  instDecidableRelCliqueWithLeaf 4

/-- Definitional equality `k4WithLeaf = cliqueWithLeaf 4`. -/
lemma k4WithLeaf_def : k4WithLeaf = cliqueWithLeaf 4 :=
  rfl

/-- Adjacency characterization for `k4WithLeaf`. -/
@[simp, grind =]
theorem k4WithLeaf_adj {u v : Fin 5} :
    k4WithLeaf.Adj u v ↔ (u ≠ v ∧ u ≠ 4 ∧ v ≠ 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) := by
  revert u v
  decide

end Papers.arxiv_2508_02939
