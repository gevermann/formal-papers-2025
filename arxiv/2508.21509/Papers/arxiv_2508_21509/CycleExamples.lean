module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2508_21509.CycleGraphs
import Papers.arxiv_2508_21509.CycleSpanning
import Papers.arxiv_2508_21509.ForbiddenWitnesses
import Papers.arxiv_2508_21509.GraphCombinatorics
import Papers.arxiv_2508_21509.TridiagonalPatterns

/-!
# Section 3 Cycle, Unicyclic, Multi-Cycle, and Tridiagonal Non-Vacuity Examples

Concrete paper examples from Section 3 of `arXiv:2508.21509` and joint intended-domain non-vacuity
witnesses invoking the main theorems of `TridiagonalPatterns`, `GraphCombinatorics`,
`CycleSpanning`, and `CycleGraphs`.

## Main declarations

* **Odd cycles (`nth0.11`, `xxth3`(i), `xeg1`)**: `patternCycle3OneNeg`, `patternCycle3AllPos`,
  `patternCycle3TwoNeg`, `not_requiresUniqueInertia_patternCycle3OneNeg`,
  `not_requiresUniqueInertia_patternCycle3OneNeg_of_oddNegEdges`,
  `requiresUniqueInertia_patternCycle3AllPos`, `cycleHasOddMaxSignedPath_patternCycle3TwoNeg`,
  `requiresUniqueInertia_patternCycle3TwoNeg`.
* **Even cycles (`xxth3`(ii)–(iii))**: `patternCycle4AllNeg`, `patternCycle4Alt`,
  `not_requiresUniqueInertia_patternCycle4AllNeg`, `not_requiresUniqueInertia_patternCycle4Alt`.
* **Unicyclic graphs (`l28` sharpness `fig11.1`, `xxth3.14`(i)–(iii))**:
  `patternUnicyclicOddLeaf`, `maxCompositeCycleLen_patternUnicyclicOddLeaf_ne_add`,
  `patternUnicyclic6OneNeg`, `maxCompositeCycleLen_patternUnicyclic6OneNeg`,
  `not_requiresUniqueInertia_patternUnicyclic6OneNeg_of_oddNegEdges`,
  `not_requiresUniqueInertia_patternUnicyclic6OneNeg_of_oddMaxPath`,
  `patternUnicyclic6AllNeg`, `not_requiresUniqueInertia_patternUnicyclic6AllNeg`.
* **Multi-cycle graphs (`nl111`, `xxth3.22`(i)–(iii), `xxfig1`)**: `patternTwoCycles8OddNeg`,
  `maxCompositeCycleLen_patternTwoCycles8OddNeg`,
  `not_requiresUniqueInertia_patternTwoCycles8OddNeg`, `patternTwoCycles8AllNeg`,
  `not_requiresUniqueInertia_patternTwoCycles8AllNeg`, `patternTwoCycles8OddPath`,
  `not_requiresUniqueInertia_patternTwoCycles8OddPath`, `patternTwoCycles9EvenDist`,
  `even_dist_pathAdjacent_patternTwoCycles9EvenDist`,
  `maxCompositeCycleLen_patternTwoCycles9EvenDist`.
* **Tridiagonal witnesses (`l3.1n`, `th2.51`, `nth3.4`, `nth8`/`nth3.18`)**:
  `patternTridiag5ZeroEig`, `not_requiresUniqueInertia_patternTridiag5ZeroEig`,
  `not_requiresUniqueInertia_patternTridiag5ZeroEig_of_two_oddMaxPaths`,
  `patternTridiag3AllPos`, `tridiagOddMaxPathCount_patternTridiag3AllPos_le_one`,
  `not_requiresUniqueInertia_patternP6_of_submatrix_P4`,
  `not_requiresUniqueInertia_patternP8Prime_of_submatrix_P6Prime`.

## Source correspondence

Examples `\label{xxeg1}` (L1078–1117), L1118–1157, `\label{xeg1}` (L1357–1395), L1407–1448,
`\label{xxeg3.9}` (L1450–1491), Fig. `\label{fig11.1}` (L1628–1652), `\label{xxeg12}`
(L1699–1746), L1748–1786, L1793–1796, Fig. `\label{xxfig1}` (L1858–1890), Fig. `\label{xnfig5.1}`
(L1986–2032), Fig. `\label{xnfig6.1}` (L2034–2079), and Fig. `\label{xnfig6.2}` (L2082–2128).

## Formalization Notes

In Example `\label{xxeg3.9}` (L1458–1463 vs. Fig. `\label{xnfig2}`, L1481–1484), the matrix has
alternating edge signs `(-, +, -, +)` around `1-2-3-4-1` whereas the figure labels them
`(+, -, +, -)` (a one-step cyclic shift of the same signed 4-cycle); we formalize the exact matrix
`patternCycle4Alt` from L1458–1462.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix SimpleGraph Polynomial

/-! ### 0. Shared Private Graph, Cycle, Bridge, Distance, and Composite-Cycle Helpers -/

section Helpers

variable {ι : Type*}

private lemma reflTransGen_symm {R : ι → ι → Prop} (hs : ∀ u v, R u v → R v u)
    {a b : ι} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hs _ _ hbc) ih

private lemma isIrreduciblePattern_of_chain {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) SignType} (hcs : IsCombinatoriallySymmetric P)
    (hstep : ∀ i : Fin (n - 1), P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0) :
    IsIrreduciblePattern P := by
  let R : Fin n → Fin n → Prop := fun u v ↦ u ≠ v ∧ P u v ≠ 0
  have hsymm : ∀ u v, R u v → R v u := fun u v ⟨hne, hp⟩ ↦
    ⟨hne.symm, (isCombinatoriallySymmetric_iff.1 hcs u v).1 hp⟩
  have hle : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a ≤ b →
      Relation.ReflTransGen R ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b; induction b with
    | zero =>
      intro ha hb hab
      have ha0 : a = 0 := by omega
      subst ha0; exact .refl
    | succ b ih =>
      intro ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact .refl
      · exact (ih ha (by omega) (by omega)).tail
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hstep ⟨b, by omega⟩⟩
  refine isIrreduciblePattern_iff.2 ⟨⟨⟨0, hn⟩⟩, fun i j ↦ ?_⟩
  rcases le_total i.1 j.1 with hij | hji
  · exact hle i.1 j.1 i.isLt j.isLt hij
  · exact reflTransGen_symm hsymm (hle j.1 i.1 j.isLt i.isLt hji)

private lemma isLeaf_iff_existsUnique_adj [Fintype ι] {G : SimpleGraph ι} {v : ι} :
    IsLeaf G v ↔ ∃! w, G.Adj v w := by
  classical rw [isLeaf_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]

private lemma noLeaf_of_witness [Fintype ι] {G : SimpleGraph ι} (w₁ w₂ : ι → ι)
    (h : ∀ v, G.Adj v (w₁ v) ∧ G.Adj v (w₂ v) ∧ w₁ v ≠ w₂ v) : ∀ v, ¬ IsLeaf G v := fun v hv ↦ by
  obtain ⟨w, -, huniq⟩ := isLeaf_iff_existsUnique_adj.1 hv
  exact (h v).2.2 ((huniq (w₁ v) (h v).1).trans (huniq (w₂ v) (h v).2.1).symm)

private def mkCycle3 {G : SimpleGraph ι} {a b c : ι}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : G.Walk a a :=
  .cons h1 (.cons h2 (.cons h3 .nil))

private lemma mkCycle3_isCycle {G : SimpleGraph ι} {a b c : ι}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : (mkCycle3 h1 h2 h3).IsCycle := by
  refine Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨?_, by simp [mkCycle3]⟩
  rw [Walk.isPath_def, Walk.support_dropLast (by simp [mkCycle3])]
  simp [mkCycle3, h1.ne, h2.ne, h3.ne']

private def mkCycle4 {G : SimpleGraph ι} {a b c d : ι}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : G.Walk a a :=
  .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))

private lemma mkCycle4_isCycle {G : SimpleGraph ι} {a b c d : ι}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : (mkCycle4 h1 h2 h3 h4).IsCycle := by
  refine Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨?_, by simp [mkCycle4]⟩
  rw [Walk.isPath_def, Walk.support_dropLast (by simp [mkCycle4])]
  simp [mkCycle4, h1.ne, h2.ne, h3.ne, h4.ne', hac, hbd]

private lemma filter_length_eq_map {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.filter fun x ↦ p (f x)).length = ((l.map f).filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.filter_cons]; split_ifs <;> simp [ih]

private lemma cycleNegEdgeCount_mkCycle3 {P : Matrix ι ι SignType} {a b c : ι}
    (h1 : (underlyingGraph P).Adj a b) (h2 : (underlyingGraph P).Adj b c)
    (h3 : (underlyingGraph P).Adj c a) :
    cycleNegEdgeCount P (mkCycle3 h1 h2 h3) =
      ([P a b * P b a, P b c * P c b, P c a * P a c].filter fun s ↦ decide (s = -1)).length := by
  rw [cycleNegEdgeCount_def]
  simpa [mkCycle3, edgeSign_def] using
    filter_length_eq_map (fun d : (underlyingGraph P).Dart ↦ edgeSign P d.toProd.1 d.toProd.2)
      (fun s ↦ decide (s = -1)) (mkCycle3 h1 h2 h3).darts

private lemma cycleNegEdgeCount_mkCycle4 {P : Matrix ι ι SignType} {a b c d : ι}
    (h1 : (underlyingGraph P).Adj a b) (h2 : (underlyingGraph P).Adj b c)
    (h3 : (underlyingGraph P).Adj c d) (h4 : (underlyingGraph P).Adj d a) :
    cycleNegEdgeCount P (mkCycle4 h1 h2 h3 h4) =
      ([P a b * P b a, P b c * P c b, P c d * P d c, P d a * P a d].filter
        fun s ↦ decide (s = -1)).length := by
  rw [cycleNegEdgeCount_def]
  simpa [mkCycle4, edgeSign_def] using
    filter_length_eq_map (fun d : (underlyingGraph P).Dart ↦ edgeSign P d.toProd.1 d.toProd.2)
      (fun s ↦ decide (s = -1)) (mkCycle4 h1 h2 h3 h4).darts

private lemma cycleAllNegEdges_mkCycle4 {P : Matrix ι ι SignType} {a b c d : ι}
    (h1 : (underlyingGraph P).Adj a b) (h2 : (underlyingGraph P).Adj b c)
    (h3 : (underlyingGraph P).Adj c d) (h4 : (underlyingGraph P).Adj d a)
    (s1 : P a b * P b a = -1) (s2 : P b c * P c b = -1)
    (s3 : P c d * P d c = -1) (s4 : P d a * P a d = -1) :
    CycleAllNegEdges P (mkCycle4 h1 h2 h3 h4) := by
  refine cycleAllNegEdges_iff.2 fun d hd ↦ ?_
  simp only [mkCycle4, Walk.darts_cons, Walk.darts_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> rw [edgeSign_def] <;> assumption

private lemma cycleHasOddMaxSignedPath_mkCycle3_at2 {P : Matrix ι ι SignType} {a b c : ι}
    (h1 : (underlyingGraph P).Adj a b) (h2 : (underlyingGraph P).Adj b c)
    (h3 : (underlyingGraph P).Adj c a)
    (h01 : P a b * P b a ≠ P c a * P a c) (h12 : P b c * P c b ≠ P c a * P a c) :
    CycleHasOddMaxSignedPath P (mkCycle3 h1 h2 h3) := by
  refine cycleHasOddMaxSignedPath_iff.2
    ⟨by simp [mkCycle3], 2, 1, P c a * P a c, le_rfl, by simp [mkCycle3], ⟨0, rfl⟩,
      fun j hj ↦ ?_, ?_, ?_⟩
  · obtain rfl : j = 0 := by omega
    simp only [cycleEdgeSignAt_def, edgeSign_def, mkCycle3, Walk.length_cons, Walk.length_nil,
      Walk.darts_cons, Walk.darts_nil, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_succ, List.getElem_cons_zero]
  · simpa only [cycleEdgeSignAt_def, edgeSign_def, mkCycle3, Walk.length_cons, Walk.length_nil,
      Walk.darts_cons, Walk.darts_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod,
      List.getElem_cons_succ, List.getElem_cons_zero] using h12
  · simpa only [cycleEdgeSignAt_def, edgeSign_def, mkCycle3, Walk.length_cons, Walk.length_nil,
      Walk.darts_cons, Walk.darts_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_zero] using h01

private lemma cycleHasOddMaxSignedPath_mkCycle4_at0 {P : Matrix ι ι SignType} {a b c d : ι}
    (h1 : (underlyingGraph P).Adj a b) (h2 : (underlyingGraph P).Adj b c)
    (h3 : (underlyingGraph P).Adj c d) (h4 : (underlyingGraph P).Adj d a)
    (h12 : P b c * P c b ≠ P a b * P b a) (h30 : P d a * P a d ≠ P a b * P b a) :
    CycleHasOddMaxSignedPath P (mkCycle4 h1 h2 h3 h4) := by
  refine cycleHasOddMaxSignedPath_iff.2
    ⟨by simp [mkCycle4], 0, 1, P a b * P b a, le_rfl, by simp [mkCycle4], ⟨0, rfl⟩,
      fun j hj ↦ ?_, ?_, ?_⟩
  · obtain rfl : j = 0 := by omega
    simp only [cycleEdgeSignAt_def, edgeSign_def, mkCycle4, Walk.length_cons, Walk.length_nil,
      Walk.darts_cons, Walk.darts_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_zero]
  · simpa only [cycleEdgeSignAt_def, edgeSign_def, mkCycle4, Walk.length_cons, Walk.length_nil,
      Walk.darts_cons, Walk.darts_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod,
      List.getElem_cons_succ, List.getElem_cons_zero] using h30
  · simpa only [cycleEdgeSignAt_def, edgeSign_def, mkCycle4, Walk.length_cons, Walk.length_nil,
      Walk.darts_cons, Walk.darts_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
      List.getElem_cons_succ, List.getElem_cons_zero] using h12

private lemma walk_edges_split {G : SimpleGraph ι} {x y : ι} (w : G.Walk x y) :
    ∀ {i : ℕ}, i < w.length →
      w.edges =
        (w.take i).edges ++ s(w.getVert i, w.getVert (i + 1)) :: (w.drop (i + 1)).edges := by
  induction w with
  | nil => intro i hi; simp at hi
  | @cons x u y h w' ih =>
    intro i hi; cases i with
    | zero => simp [Walk.take, Walk.drop]
    | succ k =>
      simpa [Walk.take, Walk.drop, Walk.getVert] using
        congrArg (s(x, u) :: ·) (ih (by simp at hi; omega))

private lemma exists_cross_edge_of_walk {G : SimpleGraph ι} (A : ι → Prop) {x y : ι}
    (w : G.Walk x y) (hx : A x) (hy : ¬ A y) :
    ∃ u v, s(u, v) ∈ w.edges ∧ A u ∧ ¬ A v := by
  induction w with
  | nil => exact absurd hx hy
  | @cons x z y h w' ih =>
    by_cases hz : A z
    · obtain ⟨u, v, he, hu, hv⟩ := ih hz hy; exact ⟨u, v, List.mem_cons_of_mem _ he, hu, hv⟩
    · exact ⟨x, z, List.mem_cons_self .., hx, hz⟩

private lemma not_mem_edges_of_bridge {G : SimpleGraph ι} (A : ι → Prop) {a b : ι}
    (ha : A a) (hb : ¬ A b) (hcut : ∀ u v, G.Adj u v → A u → ¬ A v → u = a ∧ v = b)
    {v : ι} {c : G.Walk v v} (hc : c.IsCycle) : s(a, b) ∉ c.edges := by
  intro hab
  obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists c).1 hab
  have hnd := hc.isTrail.edges_nodup
  rw [walk_edges_split c hi, heq, List.nodup_append] at hnd
  obtain ⟨-, hnd2, hdisj⟩ := hnd
  have hnot_q : s(a, b) ∉ ((c.drop (i + 1)).append (c.take i)).edges := by
    rw [Walk.edges_append, List.mem_append]
    exact fun h ↦ h.elim (List.nodup_cons.1 hnd2).1
      (fun ht ↦ hdisj _ ht _ (List.mem_cons_self ..) rfl)
  have hcontra : ∀ (w : G.Walk a b),
      (∀ e ∈ w.edges, e ∈ ((c.drop (i + 1)).append (c.take i)).edges) → False := fun w hsub ↦ by
    obtain ⟨u, u', hew, hu, hu'⟩ := exists_cross_edge_of_walk A w ha hb
    obtain ⟨rfl, rfl⟩ := hcut u u' (w.edges_subset_edgeSet hew) hu hu'
    exact hnot_q (hsub _ hew)
  rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcontra (((c.drop (i + 1)).append (c.take i)).reverse.copy h1 h2) fun e he ↦ by
      rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at he; exact he
  · exact hcontra (((c.drop (i + 1)).append (c.take i)).copy h2 h1) fun e he ↦ by
      rw [Walk.edges_copy] at he; exact he

private lemma walk_mem_iff_of_no_cross {G : SimpleGraph ι} (A : ι → Prop) {x y : ι}
    (w : G.Walk x y) (hno : ∀ u v, s(u, v) ∈ w.edges → (A u ↔ A v)) :
    ∀ z ∈ w.support, A z ↔ A x := by
  induction w with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
  | @cons x u y h w' ih =>
    intro z hz; rcases List.mem_cons.1 hz with rfl | hz'
    · exact Iff.rfl
    · exact (ih (fun a b hab ↦ hno a b (List.mem_cons_of_mem _ hab)) z hz').trans
        (hno x u (List.mem_cons_self ..)).symm

private lemma cycle_edgeSet_eq_of_subset_cycle {G : SimpleGraph ι} {u v : ι}
    {C : G.Walk u u} {c : G.Walk v v} (hC : C.IsCycle) (hc : c.IsCycle)
    (hsub : c.edgeSet ⊆ C.edgeSet) : c.edgeSet = C.edgeSet := by
  have hC3 := hC.three_le_length; have hc3 := hc.three_le_length
  have hCpos : 0 < C.length := by omega
  have hcpos : 0 < c.length := by omega
  have hgv_mod : ∀ {x : ι} (w : G.Walk x x) (k : ℕ), k < w.length →
      w.getVert ((k + 1) % w.length) = w.getVert (k + 1) := fun w k hk ↦
    (eq_or_lt_of_le (Nat.add_one_le_iff.2 hk)).elim
      (fun h ↦ by rw [h, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length])
      (fun h ↦ by rw [Nat.mod_eq_of_lt h])
  have hstep : ∀ i < C.length, s(C.getVert i, C.getVert (i + 1)) ∈ c.edgeSet →
      s(C.getVert ((i + 1) % C.length), C.getVert ((i + 1) % C.length + 1)) ∈ c.edgeSet := by
    intro i hi hmem
    let i' := (i + 1) % C.length; have hi' : i' < C.length := Nat.mod_lt _ hCpos
    obtain ⟨j₀, hj₀_eq, hj₀_le⟩ := Walk.mem_support_iff_exists_getVert.1
      (hgv_mod C i hi ▸ Walk.snd_mem_support_of_mem_edges c hmem)
    let j := if j₀ = c.length then 0 else j₀
    have hj : j < c.length := by dsimp [j]; split_ifs <;> omega
    have hgj : c.getVert j = C.getVert i' := by
      dsimp [j]; split_ifs with h
      · rw [← hj₀_eq, h, Walk.getVert_length, Walk.getVert_zero]
      · exact hj₀_eq
    let jp := (j + c.length - 1) % c.length; have hjp : jp < c.length := Nat.mod_lt _ hcpos
    have hjp_succ : c.getVert (jp + 1) = c.getVert j := by
      rw [← hgv_mod c jp hjp]; congr 1; dsimp [jp]
      rw [Nat.mod_add_mod, show j + c.length - 1 + 1 = j + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hd₁_mem : s(c.getVert j, c.getVert (j + 1)) ∈ c.edgeSet :=
      (Walk.mk_mem_edges_iff_exists c).2 ⟨j, hj, rfl⟩
    have hd₂_mem : s(c.getVert jp, c.getVert (jp + 1)) ∈ c.edgeSet :=
      (Walk.mk_mem_edges_iff_exists c).2 ⟨jp, hjp, rfl⟩
    have hd_ne : s(c.getVert j, c.getVert (j + 1)) ≠ s(c.getVert jp, c.getVert (jp + 1)) := by
      intro hEq; rw [hjp_succ] at hEq
      rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (c.adj_getVert_succ hj).ne' h2
      · have hmod := hc.getVert_injOn' (Nat.le_sub_one_of_lt (Nat.mod_lt (j + 1) hcpos))
          (Nat.le_sub_one_of_lt hjp) ((hgv_mod c j hj).trans h2)
        dsimp [jp] at hmod
        rcases eq_or_lt_of_le (Nat.add_one_le_iff.2 hj) with hjlast | hjlt
        · rw [hjlast, Nat.mod_self, show j + c.length - 1 = (c.length - 2) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt hjlt] at hmod
          rcases Nat.eq_zero_or_pos j with hj0 | hjpos
          · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [show j + c.length - 1 = (j - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hC_inc : ∀ e ∈ C.edgeSet, C.getVert i' ∈ e →
        e = s(C.getVert i, C.getVert (i + 1)) ∨ e = s(C.getVert i', C.getVert (i' + 1)) := by
      intro e he hinc; induction e with | h a b =>
        obtain ⟨m, hm, hm_eq⟩ := (Walk.mk_mem_edges_iff_exists C).1 he
        rw [← hm_eq] at hinc ⊢
        rcases Sym2.mem_iff.1 hinc with h1 | h2
        · exact Or.inr ((hC.getVert_injOn' (Nat.le_sub_one_of_lt hm)
            (Nat.le_sub_one_of_lt hi') h1.symm) ▸ rfl)
        · have hm1 := hC.getVert_injOn' (Nat.le_sub_one_of_lt (Nat.mod_lt _ hCpos))
            (Nat.le_sub_one_of_lt hi') ((hgv_mod C m hm).trans h2.symm)
          have hmi : m = i := by
            have hmod : m ≡ i [MOD C.length] := Nat.ModEq.add_right_cancel' 1 hm1
            rw [Nat.ModEq, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hi] at hmod
            exact hmod
          exact Or.inl (hmi ▸ rfl)
    rcases hC_inc _ (hsub hd₁_mem) (by simp [hgj]) with h1 | h1
    · rcases hC_inc _ (hsub hd₂_mem) (by simp [hjp_succ, hgj]) with h2 | h2
      · exact absurd (h1.trans h2.symm) hd_ne
      · exact h2 ▸ hd₂_mem
    · exact h1 ▸ hd₁_mem
  refine Set.Subset.antisymm hsub fun e he ↦ ?_
  induction e with | h a b =>
    obtain ⟨m, hm, hm_eq⟩ := (Walk.mk_mem_edges_iff_exists C).1 he; rw [← hm_eq]
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := (Walk.mk_mem_edges_iff_exists C).1
      (hsub ((Walk.mk_mem_edges_iff_exists c).2 ⟨0, hcpos, rfl⟩))
    have hwalk : ∀ t : ℕ,
        s(C.getVert ((i₀ + t) % C.length), C.getVert ((i₀ + t) % C.length + 1)) ∈ c.edgeSet := by
      intro t; induction t with
      | zero =>
        simpa [Nat.mod_eq_of_lt hi₀] using
          (hi₀_eq ▸ (Walk.mk_mem_edges_iff_exists c).2 ⟨0, hcpos, rfl⟩ :
            s(C.getVert i₀, C.getVert (i₀ + 1)) ∈ c.edgeSet)
      | succ t ih =>
        simpa [← add_assoc, Nat.mod_add_mod] using
          hstep ((i₀ + t) % C.length) (Nat.mod_lt _ hCpos) ih
    have hmod : (i₀ + (m + C.length - i₀)) % C.length = m := by
      rw [show i₀ + (m + C.length - i₀) = m + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm]
    simpa [hmod] using hwalk (m + C.length - i₀)

private lemma le_add_length_of_lip {G : SimpleGraph ι} (φ : ι → ℕ)
    (hlip : ∀ u v, G.Adj u v → φ v ≤ φ u + 1) {a b : ι} (p : G.Walk a b) :
    φ b ≤ φ a + p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p' ih => have := hlip x y h; simp only [Walk.length_cons]; omega

private lemma dist_ge_of_potential {G : SimpleGraph ι} (hconn : G.Connected) (φ : ι → ℕ)
    (hlip : ∀ u v, G.Adj u v → φ v ≤ φ u + 1) (a b : ι) : φ b ≤ φ a + G.dist a b := by
  obtain ⟨p, -, hp⟩ := hconn.exists_path_of_dist a b
  exact hp ▸ le_add_length_of_lip φ hlip p

private lemma distBetweenCycles_ge_of_potential {G : SimpleGraph ι} (hconn : G.Connected)
    {u₁ u₂ : ι} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂} (φ : ι → ℕ) (k : ℕ)
    (hlip : ∀ u v, G.Adj u v → φ v ≤ φ u + 1)
    (h1 : ∀ a ∈ c₁.support, φ a = 0) (h2 : ∀ b ∈ c₂.support, φ b = k) :
    k ≤ distBetweenCycles G c₁ c₂ := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_dist_eq_distBetweenCycles G c₁ c₂
  have hge := dist_ge_of_potential hconn φ hlip a b
  have := h1 a ha; have := h2 b hb; omega

private lemma distBetweenCycles_eq_of_edgeSet_eq {G : SimpleGraph ι}
    {u₁ u₂ v₁ v₂ : ι} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    {d₁ : G.Walk v₁ v₁} {d₂ : G.Walk v₂ v₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hd₁ : d₁.IsCycle) (hd₂ : d₂.IsCycle)
    (h₁ : c₁.edgeSet = d₁.edgeSet) (h₂ : c₂.edgeSet = d₂.edgeSet) :
    distBetweenCycles G c₁ c₂ = distBetweenCycles G d₁ d₂ := by
  classical
  have hs₁ := (support_and_length_eq_of_edgeSet_eq hc₁ hd₁ h₁).1
  have hs₂ := (support_and_length_eq_of_edgeSet_eq hc₂ hd₂ h₂).1
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, b, hb, hdb⟩ := exists_dist_eq_distBetweenCycles G d₁ d₂
    exact hdb ▸ distBetweenCycles_le_dist
      (List.mem_toFinset.1 (hs₁ ▸ List.mem_toFinset.2 ha))
      (List.mem_toFinset.1 (hs₂ ▸ List.mem_toFinset.2 hb))
  · obtain ⟨a, ha, b, hb, hdb⟩ := exists_dist_eq_distBetweenCycles G c₁ c₂
    exact hdb ▸ distBetweenCycles_le_dist
      (List.mem_toFinset.1 (hs₁.symm ▸ List.mem_toFinset.2 ha))
      (List.mem_toFinset.1 (hs₂.symm ▸ List.mem_toFinset.2 hb))

private lemma odd_distBetweenCycles_of_two_cycles {G : SimpleGraph ι} {u₁ u₂ : ι}
    {cL : G.Walk u₁ u₁} {cR : G.Walk u₂ u₂} (hcL : cL.IsCycle) (hcR : cR.IsCycle)
    (hclass : ∀ (v : ι) (c' : G.Walk v v), c'.IsCycle →
      c'.edgeSet = cL.edgeSet ∨ c'.edgeSet = cR.edgeSet)
    (hodd : Odd (distBetweenCycles G cL cR)) :
    ∀ (v₁ v₂ : ι) (c₁ : G.Walk v₁ v₁) (c₂ : G.Walk v₂ v₂),
      ArePathAdjacent G c₁ c₂ → Odd (distBetweenCycles G c₁ c₂) := by
  have hcomm : distBetweenCycles G cR cL = distBetweenCycles G cL cR :=
    le_antisymm
      (let ⟨a, ha, b, hb, hd⟩ := exists_dist_eq_distBetweenCycles G cL cR
       hd ▸ SimpleGraph.dist_comm (G := G) (u := b) (v := a) ▸ distBetweenCycles_le_dist hb ha)
      (let ⟨b, hb, a, ha, hd⟩ := exists_dist_eq_distBetweenCycles G cR cL
       hd ▸ SimpleGraph.dist_comm (G := G) (u := a) (v := b) ▸ distBetweenCycles_le_dist ha hb)
  intro v₁ v₂ c₁ c₂ hpa
  obtain ⟨hc₁, hc₂, hne, -⟩ := arePathAdjacent_iff.1 hpa
  rcases hclass v₁ c₁ hc₁ with h1 | h1 <;> rcases hclass v₂ c₂ hc₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rwa [distBetweenCycles_eq_of_edgeSet_eq hc₁ hc₂ hcL hcR h1 h2]
  · rwa [distBetweenCycles_eq_of_edgeSet_eq hc₁ hc₂ hcR hcL h1 h2, hcomm]
  · exact absurd (h1.trans h2.symm) hne

private lemma classify_two_cycles_of_bridge {G : SimpleGraph ι} (A : ι → Prop) (a b : ι)
    {u₁ u₂ : ι} {cL : G.Walk u₁ u₁} {cR : G.Walk u₂ u₂} (hcL : cL.IsCycle) (hcR : cR.IsCycle)
    (ha : A a) (hb : ¬ A b) (hcut : ∀ u v, G.Adj u v → A u → ¬ A v → u = a ∧ v = b)
    (hleft : ∀ u v, G.Adj u v → A u → A v → s(u, v) ∈ cL.edges)
    (hright : ∀ v (c' : G.Walk v v), c'.IsCycle → ¬ A v →
      ∀ u w, s(u, w) ∈ c'.edges → ¬ A u → ¬ A w → s(u, w) ∈ cR.edges) :
    ∀ (v : ι) (c' : G.Walk v v), c'.IsCycle →
      c'.edgeSet = cL.edgeSet ∨ c'.edgeSet = cR.edgeSet := by
  intro v c' hc'
  have hbr : s(a, b) ∉ c'.edges := not_mem_edges_of_bridge A ha hb hcut hc'
  have hstay := walk_mem_iff_of_no_cross A c' fun u w huw ↦
    ⟨fun hu ↦ by_contra fun hw ↦ by
      obtain ⟨rfl, rfl⟩ := hcut u w (c'.edges_subset_edgeSet huw) hu hw; exact hbr huw,
     fun hw ↦ by_contra fun hu ↦ by
      obtain ⟨rfl, rfl⟩ := hcut w u (c'.edges_subset_edgeSet huw).symm hw hu
      exact hbr (by simpa [Sym2.eq_swap] using huw)⟩
  by_cases hv : A v
  · refine Or.inl (cycle_edgeSet_eq_of_subset_cycle hcL hc' fun e he ↦ ?_)
    induction e with | h u w =>
      exact hleft u w (c'.edges_subset_edgeSet he)
        ((hstay u (Walk.fst_mem_support_of_mem_edges c' he)).2 hv)
        ((hstay w (Walk.snd_mem_support_of_mem_edges c' he)).2 hv)
  · refine Or.inr (cycle_edgeSet_eq_of_subset_cycle hcR hc' fun e he ↦ ?_)
    induction e with | h u w =>
      exact hright v c' hc' hv u w he
        (fun hu ↦ hv ((hstay u (Walk.fst_mem_support_of_mem_edges c' he)).1 hu))
        (fun hw ↦ hv ((hstay w (Walk.snd_mem_support_of_mem_edges c' he)).1 hw))

private lemma le_maxCompositeCycleLen_of_involution [Fintype ι]
    {P : Matrix ι ι SignType} (S : Finset ι) (f : ι → ι)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (harc : ∀ x ∈ S, P x (f x) ≠ 0) : S.card ≤ maxCompositeCycleLen P :=
  card_le_maxCompositeCycleLen
    (σ := (show Function.Involutive (fun x : S ↦ (⟨f x.1, hmem x.1 x.2⟩ : S)) from
      fun x ↦ Subtype.ext (hinv x.1 x.2)).toPerm _)
    (isCompositeCycle_iff.2 fun x ↦ harc x.1 x.2)

private lemma two_le_maxCompositeCycleLen_of_edge [Fintype ι] {P : Matrix ι ι SignType}
    {a b : ι} (hne : a ≠ b) (hab : P a b ≠ 0) (hba : P b a ≠ 0) :
    2 ≤ maxCompositeCycleLen P := by
  classical
  have hge := le_maxCompositeCycleLen_of_involution (P := P) ({a, b} : Finset ι)
    (fun x ↦ if x = a then b else a)
    (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                   rcases hx with rfl | rfl <;> simp [hne.symm])
    (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl <;> simp [hne.symm])
    (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl <;> simp [hne.symm, hab, hba])
  rwa [Finset.card_pair hne] at hge

private lemma compositeCycle_card_le_two_mul_bipartite [Fintype ι]
    {P : Matrix ι ι SignType} (color : ι → Bool)
    (hbip : ∀ i j, P i j ≠ 0 → color i ≠ color j)
    {S : Finset ι} {σ : Equiv.Perm S} (hσ : IsCompositeCycle P S σ) :
    S.card ≤ 2 * (Finset.univ.filter fun x : ι ↦ color x = true).card := by
  classical
  let ST := S.filter fun x ↦ color x = true; let SF := S.filter fun x ↦ color x = false
  have hsplit : S.card = ST.card + SF.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 ↦ by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; simp_all)]
    congr 1; ext x; simp only [ST, SF, Finset.mem_union, Finset.mem_filter]; cases color x <;> simp
  have hSF_le : SF.card ≤ ST.card :=
    Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ S then (σ ⟨x, hx⟩).1 else x)
      (fun x hx ↦ by
        obtain ⟨hxS, hxc⟩ := Finset.mem_filter.1 hx; simp only [hxS, ↓reduceDIte]
        refine Finset.mem_filter.2 ⟨(σ ⟨x, hxS⟩).2, ?_⟩
        have hne := hbip x (σ ⟨x, hxS⟩).1 (isCompositeCycle_iff.1 hσ ⟨x, hxS⟩)
        rw [hxc] at hne; cases hc : color (σ ⟨x, hxS⟩).1 <;> simp_all)
      (fun x hx y hy hxy ↦ by
        have hxS := (Finset.mem_filter.1 hx).1; have hyS := (Finset.mem_filter.1 hy).1
        simp only [hxS, hyS, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (σ.injective (Subtype.ext hxy)))
  have hST_le : ST.card ≤ (Finset.univ.filter fun x : ι ↦ color x = true).card :=
    Finset.card_le_card fun x hx ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ x, (Finset.mem_filter.1 hx).2⟩
  omega

private lemma isCycleGraph_of_K3 {P : Matrix (Fin 3) (Fin 3) SignType}
    (hadj : ∀ u v : Fin 3, (underlyingGraph P).Adj u v ↔ u ≠ v) :
    IsCycleGraph (underlyingGraph P) := by
  let c := mkCycle3 ((hadj 0 1).2 (by decide)) ((hadj 1 2).2 (by decide))
    ((hadj 2 0).2 (by decide))
  refine isCycleGraph_iff.2 ⟨0, c, mkCycle3_isCycle .., by simp [c, mkCycle3], fun v w ↦ ?_⟩
  rw [hadj v w]; simp only [c, mkCycle3, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false]; fin_cases v <;> fin_cases w <;> decide

private lemma cycle4_spec {P : Matrix (Fin 4) (Fin 4) SignType}
    (hadj : ∀ u v : Fin 4, (underlyingGraph P).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0)) :
    let c := mkCycle4 ((hadj 0 1).2 (by simp)) ((hadj 1 2).2 (by simp))
      ((hadj 2 3).2 (by simp)) ((hadj 3 0).2 (by simp))
    c.IsCycle ∧ c.length = Fintype.card (Fin 4) ∧
      ∀ v w, (underlyingGraph P).Adj v w ↔ s(v, w) ∈ c.edges := by
  intro c
  refine ⟨mkCycle4_isCycle _ _ _ _ (by decide) (by decide), by simp [c, mkCycle4], fun v w ↦ ?_⟩
  rw [hadj v w]; simp [c, mkCycle4]

end Helpers

/-! ### 1. Odd Cycle Graphs (Theorem `nth0.11` and Sharpness Example `xeg1`) -/

section OddCycleExamples

/-- The `3 × 3` zero-diagonal cycle sign pattern with one negative edge (`xxeg1`, L1078–1117). -/
def patternCycle3OneNeg : Matrix (Fin 3) (Fin 3) SignType := !![0, 1, 1; 1, 0, 1; -1, 1, 0]

/-- `patternCycle3OneNeg` has zero diagonal, is combinatorially symmetric, and has `C₃` graph. -/
theorem isCycleGraph_patternCycle3OneNeg :
    HasZeroDiag patternCycle3OneNeg ∧ IsCombinatoriallySymmetric patternCycle3OneNeg ∧
      IsCycleGraph (underlyingGraph patternCycle3OneNeg) :=
  ⟨hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide,
   isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
   isCycleGraph_of_K3 fun u v ↦ by
     simp only [underlyingGraph_adj_iff]; fin_cases u <;> fin_cases v <;> decide⟩

/-- `patternCycle3OneNeg` allows singularity (`det(canonicalRealization) = 0`). -/
theorem allowsSingularity_patternCycle3OneNeg : AllowsSingularity patternCycle3OneNeg := by
  refine allowsSingularity_iff.2 ⟨canonicalRealization patternCycle3OneNeg,
    canonicalRealization_mem patternCycle3OneNeg, ?_⟩
  rw [Matrix.det_fin_three]; simp [canonicalRealization_apply, patternCycle3OneNeg]

/-- By Theorem `nth0.11`(i), `patternCycle3OneNeg` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternCycle3OneNeg :
    ¬ RequiresUniqueInertia patternCycle3OneNeg :=
  oddCycleGraph_not_requiresUniqueInertia_of_allowsSingularity ⟨1, rfl⟩
    isCycleGraph_patternCycle3OneNeg.2.1 isCycleGraph_patternCycle3OneNeg.1
    isCycleGraph_patternCycle3OneNeg.2.2 allowsSingularity_patternCycle3OneNeg

/-- Alternatively, by Theorem `xxth3`(i) (odd number of negative edges), `patternCycle3OneNeg`
does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternCycle3OneNeg_of_oddNegEdges :
    ¬ RequiresUniqueInertia patternCycle3OneNeg := by
  let c := mkCycle3 ((underlyingGraph_adj_iff patternCycle3OneNeg 0 1).2 (by decide))
    ((underlyingGraph_adj_iff patternCycle3OneNeg 1 2).2 (by decide))
    ((underlyingGraph_adj_iff patternCycle3OneNeg 2 0).2 (by decide))
  refine cycleGraph_not_requiresUniqueInertia_of_oddNegEdges (c := c)
    isCycleGraph_patternCycle3OneNeg.2.1 (mkCycle3_isCycle ..) (by simp [c, mkCycle3]) ⟨0, ?_⟩
  rw [cycleNegEdgeCount_mkCycle3]; decide

/-- The `3 × 3` all-positive zero-diagonal cycle sign pattern (Example L1118–1157). -/
def patternCycle3AllPos : Matrix (Fin 3) (Fin 3) SignType := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- `patternCycle3AllPos` has zero diagonal, is combinatorially symmetric, and has `C₃` graph. -/
theorem isCycleGraph_patternCycle3AllPos :
    HasZeroDiag patternCycle3AllPos ∧ IsCombinatoriallySymmetric patternCycle3AllPos ∧
      IsCycleGraph (underlyingGraph patternCycle3AllPos) :=
  ⟨hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide,
   isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
   isCycleGraph_of_K3 fun u v ↦ by
     simp only [underlyingGraph_adj_iff]; fin_cases u <;> fin_cases v <;> decide⟩

/-- `patternCycle3AllPos` is sign nonsingular (every realization has positive determinant). -/
theorem isSignNonsingular_patternCycle3AllPos : IsSignNonsingular patternCycle3AllPos := by
  refine isSignNonsingular_iff.2 fun A hA ↦ ?_
  have h00 := (eq_zero_iff_of_mem_qualitativeClass hA 0 0).2 (by decide)
  have h11 := (eq_zero_iff_of_mem_qualitativeClass hA 1 1).2 (by decide)
  have h22 := (eq_zero_iff_of_mem_qualitativeClass hA 2 2).2 (by decide)
  have h01 := (pos_iff_of_mem_qualitativeClass hA 0 1).2 (by decide)
  have h02 := (pos_iff_of_mem_qualitativeClass hA 0 2).2 (by decide)
  have h10 := (pos_iff_of_mem_qualitativeClass hA 1 0).2 (by decide)
  have h12 := (pos_iff_of_mem_qualitativeClass hA 1 2).2 (by decide)
  have h20 := (pos_iff_of_mem_qualitativeClass hA 2 0).2 (by decide)
  have h21 := (pos_iff_of_mem_qualitativeClass hA 2 1).2 (by decide)
  rw [Matrix.det_fin_three, h00, h11, h22]
  have := mul_pos (mul_pos h01 h12) h20; have := mul_pos (mul_pos h02 h10) h21; linarith

/-- By Theorem `nth0.11`(ii), `patternCycle3AllPos` requires a unique inertia. -/
theorem requiresUniqueInertia_patternCycle3AllPos : RequiresUniqueInertia patternCycle3AllPos :=
  oddCycleGraph_requiresUniqueInertia_of_isSignNonsingular ⟨1, rfl⟩
    isCycleGraph_patternCycle3AllPos.2.1 isCycleGraph_patternCycle3AllPos.1
    isCycleGraph_patternCycle3AllPos.2.2 isSignNonsingular_patternCycle3AllPos

/-- The `3 × 3` zero-diagonal cycle sign pattern with two negative edges (`xeg1`, L1357–1395),
demonstrating that `Even n` in Theorem `xxth3`(iii) is sharp. -/
def patternCycle3TwoNeg : Matrix (Fin 3) (Fin 3) SignType := !![0, -1, 1; 1, 0, -1; 1, 1, 0]

/-- The Hamiltonian 3-cycle `0 - 1 - 2 - 0` in `underlyingGraph patternCycle3TwoNeg`. -/
def cycle3TwoNeg : (underlyingGraph patternCycle3TwoNeg).Walk 0 0 :=
  mkCycle3 ((underlyingGraph_adj_iff patternCycle3TwoNeg 0 1).2 (by decide))
    ((underlyingGraph_adj_iff patternCycle3TwoNeg 1 2).2 (by decide))
    ((underlyingGraph_adj_iff patternCycle3TwoNeg 2 0).2 (by decide))

/-- `cycle3TwoNeg` is a cycle containing a maximal signed path of odd length (`L = 1`). -/
theorem cycleHasOddMaxSignedPath_patternCycle3TwoNeg :
    cycle3TwoNeg.IsCycle ∧ CycleHasOddMaxSignedPath patternCycle3TwoNeg cycle3TwoNeg :=
  ⟨mkCycle3_isCycle .., cycleHasOddMaxSignedPath_mkCycle3_at2 _ _ _ (by decide) (by decide)⟩

/-- `patternCycle3TwoNeg` is sign nonsingular. -/
theorem isSignNonsingular_patternCycle3TwoNeg : IsSignNonsingular patternCycle3TwoNeg := by
  refine isSignNonsingular_iff.2 fun A hA ↦ ?_
  have h00 := (eq_zero_iff_of_mem_qualitativeClass hA 0 0).2 (by decide)
  have h11 := (eq_zero_iff_of_mem_qualitativeClass hA 1 1).2 (by decide)
  have h22 := (eq_zero_iff_of_mem_qualitativeClass hA 2 2).2 (by decide)
  have h01 := (neg_iff_of_mem_qualitativeClass hA 0 1).2 (by decide)
  have h02 := (pos_iff_of_mem_qualitativeClass hA 0 2).2 (by decide)
  have h10 := (pos_iff_of_mem_qualitativeClass hA 1 0).2 (by decide)
  have h12 := (neg_iff_of_mem_qualitativeClass hA 1 2).2 (by decide)
  have h20 := (pos_iff_of_mem_qualitativeClass hA 2 0).2 (by decide)
  have h21 := (pos_iff_of_mem_qualitativeClass hA 2 1).2 (by decide)
  rw [Matrix.det_fin_three, h00, h11, h22]
  have := mul_pos (mul_pos_of_neg_of_neg h01 h12) h20
  have := mul_pos (mul_pos h02 h10) h21; linarith

/-- By Theorem `nth0.11`(ii), `patternCycle3TwoNeg` requires a unique inertia despite having an
odd maximal signed path (certifying sharpness of `Even n` in Theorem `xxth3`(iii)). -/
theorem requiresUniqueInertia_patternCycle3TwoNeg : RequiresUniqueInertia patternCycle3TwoNeg :=
  oddCycleGraph_requiresUniqueInertia_of_isSignNonsingular ⟨1, rfl⟩
    (isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide)
    (isCycleGraph_of_K3 fun u v ↦ by
      simp only [underlyingGraph_adj_iff]; fin_cases u <;> fin_cases v <;> decide)
    isSignNonsingular_patternCycle3TwoNeg

end OddCycleExamples

/-! ### 2. Even Cycle Graphs (Theorem `xxth3` (ii) and (iii) Witnesses) -/

section EvenCycleExamples

/-- The `4 × 4` zero-diagonal 4-cycle sign pattern with all negative edges (Example L1407–1448). -/
def patternCycle4AllNeg : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, 1, 0, -1; -1, 0, 1, 0; 0, -1, 0, 1; 1, 0, -1, 0]

/-- By Theorem `xxth3`(ii), `patternCycle4AllNeg` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternCycle4AllNeg :
    ¬ RequiresUniqueInertia patternCycle4AllNeg := by
  have hadj : ∀ u v : Fin 4, (underlyingGraph patternCycle4AllNeg).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) := fun u v ↦ by
    simp only [underlyingGraph_adj_iff]; fin_cases u <;> fin_cases v <;> decide
  obtain ⟨hc, hlen, hedges⟩ := cycle4_spec hadj
  exact cycleGraph_not_requiresUniqueInertia_of_allNegEdges
    (isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide) hc hlen hedges
    (cycleAllNegEdges_mkCycle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide))

/-- The `4 × 4` zero-diagonal 4-cycle sign pattern with alternating edge signs
(`xxeg3.9`, L1450–1491). -/
def patternCycle4Alt : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, 1, 0, 1; -1, 0, 1, 0; 0, 1, 0, 1; 1, 0, -1, 0]

/-- By Theorem `xxth3`(iii), `patternCycle4Alt` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternCycle4Alt :
    ¬ RequiresUniqueInertia patternCycle4Alt := by
  have hadj : ∀ u v : Fin 4, (underlyingGraph patternCycle4Alt).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) := fun u v ↦ by
    simp only [underlyingGraph_adj_iff]; fin_cases u <;> fin_cases v <;> decide
  obtain ⟨hc, hlen, hedges⟩ := cycle4_spec hadj
  exact cycleGraph_not_requiresUniqueInertia_of_even_oddMaxPath
    (isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide) hc hlen hedges ⟨2, by simp [mkCycle4]⟩
    (cycleHasOddMaxSignedPath_mkCycle4_at0 _ _ _ _ (by decide) (by decide))

end EvenCycleExamples

/-! ### 3. Unicyclic Graphs (Lemma `l28` Sharpness & Theorem `xxth3.14` Witnesses) -/

section UnicyclicExamples

/-- The `6 × 6` unicyclic sign pattern of Fig. `fig11.1` (L1628–1652): triangle `0-1-2` with
length-3 tail `2-3-4-5`, so leaf `5` lies at odd distance `3` from the triangle. -/
def patternUnicyclicOddLeaf : Matrix (Fin 6) (Fin 6) SignType :=
  !![0, 1, 1, 0, 0, 0; 1, 0, 1, 0, 0, 0; 1, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0; 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 0]

/-- The triangle `0 - 1 - 2 - 0` in `underlyingGraph patternUnicyclicOddLeaf`. -/
def cycleUnicyclicOddLeaf : (underlyingGraph patternUnicyclicOddLeaf).Walk 0 0 :=
  mkCycle3 ((underlyingGraph_adj_iff patternUnicyclicOddLeaf 0 1).2 (by decide))
    ((underlyingGraph_adj_iff patternUnicyclicOddLeaf 1 2).2 (by decide))
    ((underlyingGraph_adj_iff patternUnicyclicOddLeaf 2 0).2 (by decide))

/-- `cycleUnicyclicOddLeaf` is the unique cycle in `underlyingGraph patternUnicyclicOddLeaf`. -/
theorem hasUniqueCycle_patternUnicyclicOddLeaf :
    HasUniqueCycle (underlyingGraph patternUnicyclicOddLeaf) cycleUnicyclicOddLeaf := by
  have hc3 : cycleUnicyclicOddLeaf.IsCycle := mkCycle3_isCycle ..
  refine hasUniqueCycle_iff.2 ⟨hc3, fun v c' hc' ↦ ?_⟩
  have hb23 : s((2 : Fin 6), 3) ∉ c'.edges :=
    not_mem_edges_of_bridge (fun x : Fin 6 ↦ x.1 ≤ 2) (by decide) (by decide)
      (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide) hc'
  have hb34 : s((3 : Fin 6), 4) ∉ c'.edges :=
    not_mem_edges_of_bridge (fun x : Fin 6 ↦ x.1 ≤ 3) (by decide) (by decide)
      (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide) hc'
  have hb45 : s((4 : Fin 6), 5) ∉ c'.edges :=
    not_mem_edges_of_bridge (fun x : Fin 6 ↦ x.1 ≤ 4) (by decide) (by decide)
      (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide) hc'
  have hedge_cases : ∀ a b : Fin 6, (underlyingGraph patternUnicyclicOddLeaf).Adj a b →
      s(a, b) = s(2, 3) ∨ s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 5) ∨
        s(a, b) ∈ cycleUnicyclicOddLeaf.edges := fun a ↦ by
    simp only [underlyingGraph_adj_iff, cycleUnicyclicOddLeaf, mkCycle3, Walk.edges_cons,
      Walk.edges_nil]; fin_cases a <;> decide
  refine cycle_edgeSet_eq_of_subset_cycle hc3 hc' fun e he ↦ ?_
  induction e with | h a b =>
    rcases hedge_cases a b (c'.edges_subset_edgeSet he) with h | h | h | h
    · exact absurd (h ▸ he) hb23
    · exact absurd (h ▸ he) hb34
    · exact absurd (h ▸ he) hb45
    · exact h

/-- Vertex `5` is a leaf of `underlyingGraph patternUnicyclicOddLeaf` at odd distance `3` from
`cycleUnicyclicOddLeaf`. -/
theorem leaf_and_dist_patternUnicyclicOddLeaf :
    IsLeaf (underlyingGraph patternUnicyclicOddLeaf) 5 ∧
      distToCycle (underlyingGraph patternUnicyclicOddLeaf) cycleUnicyclicOddLeaf 5 = 3 := by
  have hcs : IsCombinatoriallySymmetric patternUnicyclicOddLeaf :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  have hirr : IsIrreduciblePattern patternUnicyclicOddLeaf :=
    isIrreduciblePattern_of_chain (by decide) hcs (by decide)
  refine ⟨isLeaf_iff_existsUnique_adj.2 ⟨4, (underlyingGraph_adj_iff _ 5 4).2 (by decide),
    by simp only [underlyingGraph_adj_iff]; decide⟩, le_antisymm ?_ ?_⟩
  · let h52 : (underlyingGraph patternUnicyclicOddLeaf).Walk 5 2 :=
      .cons ((underlyingGraph_adj_iff _ 5 4).2 (by decide))
        (.cons ((underlyingGraph_adj_iff _ 4 3).2 (by decide))
          (.cons ((underlyingGraph_adj_iff _ 3 2).2 (by decide)) .nil))
    exact (distToCycle_le_of_mem_support (w := 2) (by simp [cycleUnicyclicOddLeaf, mkCycle3])).trans
      (by simpa [h52] using SimpleGraph.dist_le h52)
  · obtain ⟨w, hw, hdw⟩ := exists_mem_support_dist_eq_distToCycle
      (underlyingGraph patternUnicyclicOddLeaf) cycleUnicyclicOddLeaf 5
    rw [← hdw, SimpleGraph.dist_comm]
    let φ : Fin 6 → ℕ := fun x ↦ if x.1 ≤ 2 then 0 else x.1 - 2
    have hge := dist_ge_of_potential (hirr.connected_underlyingGraph hcs) φ
      (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide) w 5
    have hφw : φ w = 0 := by
      simp only [cycleUnicyclicOddLeaf, mkCycle3, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> decide
    have hφ5 : φ 5 = 3 := by decide
    omega

/-- `maxCompositeCycleLen patternUnicyclicOddLeaf = 6` (attained by `(0,1)(2,3)(4,5)`). -/
theorem maxCompositeCycleLen_patternUnicyclicOddLeaf :
    maxCompositeCycleLen patternUnicyclicOddLeaf = 6 := by
  refine le_antisymm
    (maxCompositeCycleLen_le_iff.2 fun S _ _ ↦ by simpa using Finset.card_le_univ S) ?_
  simpa using le_maxCompositeCycleLen_of_involution (P := patternUnicyclicOddLeaf) Finset.univ
    ![1, 0, 3, 2, 5, 4] (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ by revert x; decide) (fun x _ ↦ by revert x; decide)

/-- Outside `cycleUnicyclicOddLeaf`, the maximum composite cycle length of
`patternUnicyclicOddLeaf` is `2` (so `6 ≠ 3 + 2`, certifying sharpness of Lemma `l28`). -/
theorem maxCompositeCycleLen_outside_patternUnicyclicOddLeaf :
    maxCompositeCycleLen (patternUnicyclicOddLeaf.submatrix
      (Subtype.val : {x : Fin 6 // x ∉ cycleUnicyclicOddLeaf.support} → Fin 6)
      Subtype.val) = 2 := by
  let T := {x : Fin 6 // x ∉ cycleUnicyclicOddLeaf.support}
  let Pout : Matrix T T SignType := patternUnicyclicOddLeaf.submatrix Subtype.val Subtype.val
  change maxCompositeCycleLen Pout = 2
  have h3 : (3 : Fin 6) ∉ cycleUnicyclicOddLeaf.support := by simp [cycleUnicyclicOddLeaf, mkCycle3]
  have h4 : (4 : Fin 6) ∉ cycleUnicyclicOddLeaf.support := by simp [cycleUnicyclicOddLeaf, mkCycle3]
  refine le_antisymm (maxCompositeCycleLen_le_iff.2 fun S σ hσ ↦ ?_) ?_
  · let col : T → Bool := fun x ↦ x.1 == 4
    have hbip : ∀ i j : Fin 6, i ∉ cycleUnicyclicOddLeaf.support →
        j ∉ cycleUnicyclicOddLeaf.support → patternUnicyclicOddLeaf i j ≠ 0 →
        (i == 4) ≠ (j == 4) := fun i ↦ by
      simp only [cycleUnicyclicOddLeaf, mkCycle3, Walk.support_cons, Walk.support_nil]
      fin_cases i <;> decide
    have hle := compositeCycle_card_le_two_mul_bipartite (P := Pout) col
      (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ hbip i j hi hj hij) hσ
    have hcard : (Finset.univ.filter fun x : T ↦ col x = true).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({⟨4, h4⟩} : Finset T)) fun x hx ↦ ?_).trans (by simp)
      exact Finset.mem_singleton.2 (Subtype.ext (by simpa [col] using (Finset.mem_filter.1 hx).2))
    omega
  · exact two_le_maxCompositeCycleLen_of_edge (a := (⟨3, h3⟩ : T)) (b := (⟨4, h4⟩ : T))
      (fun h ↦ absurd (show (3 : Fin 6) = 4 from congrArg Subtype.val h) (by decide))
      (by simp only [Pout, Matrix.submatrix_apply]; decide)
      (by simp only [Pout, Matrix.submatrix_apply]; decide)

/-- Sharpness of Lemma `l28` (`fig11.1`): `maxCompositeCycleLen ≠ c.length + maxCompositeCycleLen`
outside the unique cycle when a leaf has odd distance to the cycle. -/
theorem maxCompositeCycleLen_patternUnicyclicOddLeaf_ne_add :
    maxCompositeCycleLen patternUnicyclicOddLeaf ≠
      cycleUnicyclicOddLeaf.length + maxCompositeCycleLen (patternUnicyclicOddLeaf.submatrix
        (Subtype.val : {x : Fin 6 // x ∉ cycleUnicyclicOddLeaf.support} → Fin 6) Subtype.val) := by
  rw [maxCompositeCycleLen_patternUnicyclicOddLeaf,
    maxCompositeCycleLen_outside_patternUnicyclicOddLeaf]
  simp [cycleUnicyclicOddLeaf, mkCycle3]

/-- The `6 × 6` unicyclic sign pattern of Example `xxeg12` (L1699–1746 & L1793–1796): 4-cycle
`0-1-2-3` with one negative edge `{0, 1}` and tail `3-4-5`. -/
def patternUnicyclic6OneNeg : Matrix (Fin 6) (Fin 6) SignType :=
  !![0, 1, 0, 1, 0, 0; -1, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 0;
     1, 0, 1, 0, 1, 0;  0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 0]

/-- The `6 × 6` unicyclic sign pattern of Example L1748–1786: all-negative 4-cycle `0-1-2-3` and
tail `3-4-5`. -/
def patternUnicyclic6AllNeg : Matrix (Fin 6) (Fin 6) SignType :=
  !![0, 1, 0, -1, 0, 0; -1, 0, 1, 0, 0, 0; 0, -1, 0, 1, 0, 0;
     1, 0, -1, 0, 1, 0;  0, 0, 0, 1, 0, 1; 0,  0, 0, 0, 1, 0]

private lemma unicyclic6_graph_spec {P : Matrix (Fin 6) (Fin 6) SignType}
    (hcs : IsCombinatoriallySymmetric P)
    (hadj : ∀ u v : Fin 6, (underlyingGraph P).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5)) :
    let c := mkCycle4 ((hadj 0 1).2 (by simp)) ((hadj 1 2).2 (by simp))
      ((hadj 2 3).2 (by simp)) ((hadj 3 0).2 (by simp))
    IsIrreduciblePattern P ∧ HasUniqueCycle (underlyingGraph P) c ∧
      (∀ v : Fin 6, IsLeaf (underlyingGraph P) v → Even (distToCycle (underlyingGraph P) c v)) := by
  intro c
  have hirr : IsIrreduciblePattern P :=
    isIrreduciblePattern_of_chain (by decide) hcs fun i ↦
      ((underlyingGraph_adj_iff P _ _).1 ((hadj _ _).2 (by revert i; decide))).2.1
  have hc4 : c.IsCycle := mkCycle4_isCycle _ _ _ _ (by decide) (by decide)
  have huniq : HasUniqueCycle (underlyingGraph P) c := by
    refine hasUniqueCycle_iff.2 ⟨hc4, fun v c' hc' ↦ ?_⟩
    have hb34 : s((3 : Fin 6), 4) ∉ c'.edges :=
      not_mem_edges_of_bridge (fun x : Fin 6 ↦ x.1 ≤ 3) (by decide) (by decide)
        (fun u w huv ↦ by rw [hadj] at huv; revert u w huv; decide) hc'
    have hb45 : s((4 : Fin 6), 5) ∉ c'.edges :=
      not_mem_edges_of_bridge (fun x : Fin 6 ↦ x.1 ≤ 4) (by decide) (by decide)
        (fun u w huv ↦ by rw [hadj] at huv; revert u w huv; decide) hc'
    refine cycle_edgeSet_eq_of_subset_cycle hc4 hc' fun e he ↦ ?_
    induction e with | h a b =>
      have hab := (hadj a b).1 (c'.edges_subset_edgeSet he)
      change s(a, b) ∈ c.edges
      simp only [c, mkCycle4, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rcases hab with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (h ▸ he) hb34
      · exact absurd (h ▸ he) hb45
  refine ⟨hirr, huniq, fun v hv ↦ ?_⟩
  have hv5 : v = 5 := by
    by_contra hne
    have hw : (underlyingGraph P).Adj v (![1, 0, 1, 2, 3, 4] v) ∧
        (underlyingGraph P).Adj v (![3, 2, 3, 4, 5, 4] v) ∧
        (![1, 0, 1, 2, 3, 4] v : Fin 6) ≠ ![3, 2, 3, 4, 5, 4] v := by
      rw [hadj, hadj]; clear hv; revert v hne; decide
    obtain ⟨w, -, huniq'⟩ := isLeaf_iff_existsUnique_adj.1 hv
    exact hw.2.2 ((huniq' _ hw.1).trans (huniq' _ hw.2.1).symm)
  subst hv5
  have hd2 : distToCycle (underlyingGraph P) c 5 = 2 := by
    refine le_antisymm ?_ ?_
    · let h53 : (underlyingGraph P).Walk 5 3 :=
        .cons ((hadj 5 4).2 (by simp [Sym2.eq_swap]))
          (.cons ((hadj 4 3).2 (by simp [Sym2.eq_swap])) .nil)
      exact (distToCycle_le_of_mem_support (w := 3) (by simp [c, mkCycle4])).trans
        (by simpa [h53] using SimpleGraph.dist_le h53)
    · obtain ⟨w, hw, hdw⟩ := exists_mem_support_dist_eq_distToCycle (underlyingGraph P) c 5
      rw [← hdw, SimpleGraph.dist_comm]
      let φ : Fin 6 → ℕ := fun x ↦ if x.1 ≤ 3 then 0 else x.1 - 3
      have hge := dist_ge_of_potential (hirr.connected_underlyingGraph hcs) φ
        (fun u x hux ↦ by rw [hadj] at hux; revert u x hux; decide) w 5
      have hφw : φ w = 0 := by
        simp only [c, mkCycle4, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
      have hφ5 : φ 5 = 2 := by decide
      omega
  rw [hd2]; exact ⟨1, rfl⟩

private lemma patternUnicyclic6OneNeg_adj (u v : Fin 6) :
    (underlyingGraph patternUnicyclic6OneNeg).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5) := by
  simp only [underlyingGraph_adj_iff]; revert v; fin_cases u <;> decide

/-- By Lemma `l28` (`maxCompositeCycleLen_unicyclic_eq_add`), `patternUnicyclic6OneNeg` has
maximum composite cycle length `4 + 2 = 6`. -/
theorem maxCompositeCycleLen_patternUnicyclic6OneNeg :
    maxCompositeCycleLen patternUnicyclic6OneNeg = 6 := by
  have hzd : HasZeroDiag patternUnicyclic6OneNeg := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternUnicyclic6OneNeg :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  obtain ⟨hirr, huniq, heven⟩ := unicyclic6_graph_spec hcs patternUnicyclic6OneNeg_adj
  rw [maxCompositeCycleLen_unicyclic_eq_add hirr hcs hzd huniq heven]
  set c := mkCycle4 ((patternUnicyclic6OneNeg_adj 0 1).2 (by simp))
    ((patternUnicyclic6OneNeg_adj 1 2).2 (by simp))
    ((patternUnicyclic6OneNeg_adj 2 3).2 (by simp))
    ((patternUnicyclic6OneNeg_adj 3 0).2 (by simp))
  let T := {x : Fin 6 // x ∉ c.support}
  let Pout : Matrix T T SignType := patternUnicyclic6OneNeg.submatrix Subtype.val Subtype.val
  have h4 : (4 : Fin 6) ∉ c.support := by simp [c, mkCycle4]
  have h5 : (5 : Fin 6) ∉ c.support := by simp [c, mkCycle4]
  have hout : maxCompositeCycleLen Pout = 2 := by
    have huniv : (Finset.univ : Finset T) = {⟨4, h4⟩, ⟨5, h5⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      simp only [c, mkCycle4, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      fin_cases x <;> simp_all
    have h45 : (⟨4, h4⟩ : T) ≠ ⟨5, h5⟩ :=
      fun h ↦ absurd (show (4 : Fin 6) = 5 from congrArg Subtype.val h) (by decide)
    exact le_antisymm
      (maxCompositeCycleLen_le_iff.2 fun S _ _ ↦ by
        calc S.card ≤ (Finset.univ : Finset T).card := Finset.card_le_univ S
          _ = 2 := by rw [huniv, Finset.card_pair h45])
      (two_le_maxCompositeCycleLen_of_edge h45
        (by simp only [Pout, Matrix.submatrix_apply]; decide)
        (by simp only [Pout, Matrix.submatrix_apply]; decide))
  rw [show c.length = 4 by simp [c, mkCycle4], hout]

/-- By Theorem `xxth3.14`(i) (odd number of negative edges on the unique cycle),
`patternUnicyclic6OneNeg` (`xxeg12`) does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternUnicyclic6OneNeg_of_oddNegEdges :
    ¬ RequiresUniqueInertia patternUnicyclic6OneNeg := by
  have hzd : HasZeroDiag patternUnicyclic6OneNeg := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternUnicyclic6OneNeg :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  obtain ⟨hirr, huniq, heven⟩ := unicyclic6_graph_spec hcs patternUnicyclic6OneNeg_adj
  refine unicyclic_not_requiresUniqueInertia_of_oddNegEdges hirr hcs hzd huniq heven ⟨0, ?_⟩
  rw [cycleNegEdgeCount_mkCycle4]; decide

/-- By Theorem `xxth3.14`(iii) (even unique cycle containing an odd maximal signed path),
`patternUnicyclic6OneNeg` (Example L1793–1796) does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternUnicyclic6OneNeg_of_oddMaxPath :
    ¬ RequiresUniqueInertia patternUnicyclic6OneNeg := by
  have hzd : HasZeroDiag patternUnicyclic6OneNeg := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternUnicyclic6OneNeg :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  obtain ⟨hirr, huniq, heven⟩ := unicyclic6_graph_spec hcs patternUnicyclic6OneNeg_adj
  exact unicyclic_not_requiresUniqueInertia_of_even_oddMaxPath hirr hcs hzd huniq heven
    ⟨2, by simp [mkCycle4]⟩
    (cycleHasOddMaxSignedPath_mkCycle4_at0 _ _ _ _ (by decide) (by decide))

/-- By Theorem `xxth3.14`(ii) (unique cycle has all negative edges), `patternUnicyclic6AllNeg`
(Example L1748–1786) does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternUnicyclic6AllNeg :
    ¬ RequiresUniqueInertia patternUnicyclic6AllNeg := by
  have hzd : HasZeroDiag patternUnicyclic6AllNeg := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternUnicyclic6AllNeg :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  obtain ⟨hirr, huniq, heven⟩ := unicyclic6_graph_spec hcs fun u ↦ by
    simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide
  exact unicyclic_not_requiresUniqueInertia_of_allNegEdges hirr hcs hzd huniq heven
    (cycleAllNegEdges_mkCycle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide))

end UnicyclicExamples

/-! ### 4. Multi-Cycle Graphs (Lemma `nl111`, Theorem `xxth3.22`, and `xxfig1` Sharpness) -/

section MultiCycleExamples

/-- The `8 × 8` two-triangle sign pattern of Fig. `xnfig5.1` (L1986–2032): triangles `0-1-2`
(with negative edge `{0, 1}`) and `5-6-7` joined by the length-3 path `2-3-4-5`. -/
def patternTwoCycles8OddNeg : Matrix (Fin 8) (Fin 8) SignType :=
  !![0,  1, 1,  0, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0;
     1,  1, 0,  1, 0, 0, 0, 0;  0, 0, 1, 0, 1, 0, 0, 0;
     0,  0, 0, -1, 0, 1, 0, 0;  0, 0, 0, 0, 1, 0, 1, 1;
     0,  0, 0,  0, 0, 1, 0, 1;  0, 0, 0, 0, 0, 1, 1, 0]

/-- `patternTwoCycles8OddNeg` satisfies all structural hypotheses of Lemma `nl111` and Theorem
`xxth3.22`: irreducible, combinatorially symmetric, zero-diagonal, leafless, with odd distance
`3` between its two path-adjacent triangles. -/
theorem structure_patternTwoCycles8OddNeg :
    IsIrreduciblePattern patternTwoCycles8OddNeg ∧
    IsCombinatoriallySymmetric patternTwoCycles8OddNeg ∧
    HasZeroDiag patternTwoCycles8OddNeg ∧
    (∀ v : Fin 8, ¬ IsLeaf (underlyingGraph patternTwoCycles8OddNeg) v) ∧
    (∀ (u₁ u₂ : Fin 8) (c₁ : (underlyingGraph patternTwoCycles8OddNeg).Walk u₁ u₁)
      (c₂ : (underlyingGraph patternTwoCycles8OddNeg).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph patternTwoCycles8OddNeg) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph patternTwoCycles8OddNeg) c₁ c₂)) := by
  have hzd : HasZeroDiag patternTwoCycles8OddNeg := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternTwoCycles8OddNeg :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  have hirr : IsIrreduciblePattern patternTwoCycles8OddNeg :=
    isIrreduciblePattern_of_chain (by decide) hcs (by decide)
  have hnoleaf : ∀ v : Fin 8, ¬ IsLeaf (underlyingGraph patternTwoCycles8OddNeg) v :=
    noLeaf_of_witness ![1, 0, 0, 2, 3, 4, 5, 5] ![2, 2, 1, 4, 5, 6, 7, 6]
      (by simp only [underlyingGraph_adj_iff]; decide)
  let cL : (underlyingGraph patternTwoCycles8OddNeg).Walk 0 0 :=
    mkCycle3 ((underlyingGraph_adj_iff _ 0 1).2 (by decide))
      ((underlyingGraph_adj_iff _ 1 2).2 (by decide))
      ((underlyingGraph_adj_iff _ 2 0).2 (by decide))
  let cR : (underlyingGraph patternTwoCycles8OddNeg).Walk 5 5 :=
    mkCycle3 ((underlyingGraph_adj_iff _ 5 6).2 (by decide))
      ((underlyingGraph_adj_iff _ 6 7).2 (by decide))
      ((underlyingGraph_adj_iff _ 7 5).2 (by decide))
  have hcL : cL.IsCycle := mkCycle3_isCycle ..
  have hcR : cR.IsCycle := mkCycle3_isCycle ..
  have hright_cases : ∀ u w : Fin 8, (underlyingGraph patternTwoCycles8OddNeg).Adj u w →
      ¬ u.1 ≤ 2 → ¬ w.1 ≤ 2 →
      s(u, w) = s(3, 4) ∨ s(u, w) = s(4, 5) ∨ s(u, w) ∈ cR.edges := fun u ↦ by
    simp only [underlyingGraph_adj_iff, cR, mkCycle3, Walk.edges_cons, Walk.edges_nil]
    fin_cases u <;> decide
  have hclass : ∀ (v : Fin 8) (c' : (underlyingGraph patternTwoCycles8OddNeg).Walk v v),
      c'.IsCycle → c'.edgeSet = cL.edgeSet ∨ c'.edgeSet = cR.edgeSet :=
    classify_two_cycles_of_bridge (fun x : Fin 8 ↦ x.1 ≤ 2) 2 3 hcL hcR (by decide) (by decide)
      (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide)
      (fun u ↦ by
        simp only [underlyingGraph_adj_iff, cL, mkCycle3, Walk.edges_cons, Walk.edges_nil]
        fin_cases u <;> decide)
      (fun v c' hc' _ u w huw hu hw ↦ by
        have hb34 : s((3 : Fin 8), 4) ∉ c'.edges :=
          not_mem_edges_of_bridge (fun x : Fin 8 ↦ x.1 ≤ 3) (by decide) (by decide)
            (fun a ↦ by simp only [underlyingGraph_adj_iff]; fin_cases a <;> decide) hc'
        have hb45 : s((4 : Fin 8), 5) ∉ c'.edges :=
          not_mem_edges_of_bridge (fun x : Fin 8 ↦ x.1 ≤ 4) (by decide) (by decide)
            (fun a ↦ by simp only [underlyingGraph_adj_iff]; fin_cases a <;> decide) hc'
        rcases hright_cases u w (c'.edges_subset_edgeSet huw) hu hw with h | h | h
        · exact absurd (h ▸ huw) hb34
        · exact absurd (h ▸ huw) hb45
        · exact h)
  have hdistLR : distBetweenCycles (underlyingGraph patternTwoCycles8OddNeg) cL cR = 3 := by
    refine le_antisymm ?_ (distBetweenCycles_ge_of_potential (hirr.connected_underlyingGraph hcs)
      (fun x : Fin 8 ↦ if x.1 ≤ 2 then 0 else if 5 ≤ x.1 then 3 else x.1 - 2) 3
      (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide)
      (fun a ha ↦ by
        simp only [cL, mkCycle3, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> decide)
      (fun b hb ↦ by
        simp only [cR, mkCycle3, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide))
    let p25 : (underlyingGraph patternTwoCycles8OddNeg).Walk 2 5 :=
      .cons ((underlyingGraph_adj_iff _ 2 3).2 (by decide))
        (.cons ((underlyingGraph_adj_iff _ 3 4).2 (by decide))
          (.cons ((underlyingGraph_adj_iff _ 4 5).2 (by decide)) .nil))
    exact (distBetweenCycles_le_dist (v := 2) (w := 5)
      (by simp [cL, mkCycle3]) (by simp [cR, mkCycle3])).trans
      (by simpa [p25] using SimpleGraph.dist_le p25)
  exact ⟨hirr, hcs, hzd, hnoleaf,
    odd_distBetweenCycles_of_two_cycles hcL hcR hclass (hdistLR ▸ ⟨1, rfl⟩)⟩

/-- By Lemma `nl111` (`maxCompositeCycleLen_eq_card_of_odd_pathAdjacent`),
`patternTwoCycles8OddNeg` has a spanning composite cycle (`maxCompositeCycleLen = 8`). -/
theorem maxCompositeCycleLen_patternTwoCycles8OddNeg :
    maxCompositeCycleLen patternTwoCycles8OddNeg = 8 := by
  obtain ⟨hirr, hcs, -, hnoleaf, hodd_dist⟩ := structure_patternTwoCycles8OddNeg
  have hcyc : ∃ (u : Fin 8) (c : (underlyingGraph patternTwoCycles8OddNeg).Walk u u), c.IsCycle :=
    ⟨0, mkCycle3 ((underlyingGraph_adj_iff _ 0 1).2 (by decide))
      ((underlyingGraph_adj_iff _ 1 2).2 (by decide))
      ((underlyingGraph_adj_iff _ 2 0).2 (by decide)), mkCycle3_isCycle ..⟩
  simpa using maxCompositeCycleLen_eq_card_of_odd_pathAdjacent hirr hcs hnoleaf hodd_dist hcyc

/-- By Theorem `xxth3.22`(i), `patternTwoCycles8OddNeg` (`xnfig5.1`) does not require a unique
inertia. -/
theorem not_requiresUniqueInertia_patternTwoCycles8OddNeg :
    ¬ RequiresUniqueInertia patternTwoCycles8OddNeg := by
  obtain ⟨hirr, hcs, -, hnoleaf, hodd_dist⟩ := structure_patternTwoCycles8OddNeg
  let c := mkCycle3 ((underlyingGraph_adj_iff patternTwoCycles8OddNeg 0 1).2 (by decide))
    ((underlyingGraph_adj_iff patternTwoCycles8OddNeg 1 2).2 (by decide))
    ((underlyingGraph_adj_iff patternTwoCycles8OddNeg 2 0).2 (by decide))
  refine multiCycle_not_requiresUniqueInertia_of_oddNegEdges hirr hcs hnoleaf hodd_dist
    (c := c) (mkCycle3_isCycle ..) ⟨0, ?_⟩
  rw [cycleNegEdgeCount_mkCycle3]; decide

/-- The `8 × 8` two-4-cycle sign pattern of Fig. `xnfig6.1` (L2034–2079): all-negative 4-cycle
`0-1-2-3` and all-positive 4-cycle `4-5-6-7` joined by bridge `{3, 4}`. -/
def patternTwoCycles8AllNeg : Matrix (Fin 8) (Fin 8) SignType :=
  !![0,  1,  0, -1, 0, 0, 0, 0; -1, 0,  1, 0, 0, 0, 0, 0;
     0, -1,  0,  1, 0, 0, 0, 0;  1, 0, -1, 0, 1, 0, 0, 0;
     0,  0,  0,  1, 0, 1, 0, 1;  0, 0,  0, 0, 1, 0, 1, 0;
     0,  0,  0,  0, 0, 1, 0, 1;  0, 0,  0, 0, 1, 0, 1, 0]

/-- The `8 × 8` two-4-cycle sign pattern of Fig. `xnfig6.2` (L2082–2128): 4-cycle `0-1-2-3` with
one negative edge `{0, 1}` (odd maximal path of length 1) and all-positive 4-cycle `4-5-6-7`
joined by bridge `{3, 4}`. -/
def patternTwoCycles8OddPath : Matrix (Fin 8) (Fin 8) SignType :=
  !![0, 1, 0, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 0, 0, 0, 0;  1, 0, 1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 1, 0, 1;  0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 1;  0, 0, 0, 0, 1, 0, 1, 0]

private lemma twoCycles8_C4_structure {P : Matrix (Fin 8) (Fin 8) SignType}
    (hcs : IsCombinatoriallySymmetric P)
    (hadj : ∀ u v : Fin 8, (underlyingGraph P).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) ∨
      s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(6, 7) ∨ s(u, v) = s(7, 4)) :
    let cL := mkCycle4 ((hadj 0 1).2 (by simp)) ((hadj 1 2).2 (by simp))
      ((hadj 2 3).2 (by simp)) ((hadj 3 0).2 (by simp))
    IsIrreduciblePattern P ∧ cL.IsCycle ∧
      (∀ v : Fin 8, ¬ IsLeaf (underlyingGraph P) v) ∧
      (∀ (v : Fin 8) (c' : (underlyingGraph P).Walk v v), c'.IsCycle → Even c'.length) ∧
      (∀ (u₁ u₂ : Fin 8) (c₁ : (underlyingGraph P).Walk u₁ u₁)
        (c₂ : (underlyingGraph P).Walk u₂ u₂),
        ArePathAdjacent (underlyingGraph P) c₁ c₂ →
        Odd (distBetweenCycles (underlyingGraph P) c₁ c₂)) := by
  intro cL
  have hirr : IsIrreduciblePattern P :=
    isIrreduciblePattern_of_chain (by decide) hcs fun i ↦
      ((underlyingGraph_adj_iff P _ _).1 ((hadj _ _).2 (by revert i; decide))).2.1
  let cR : (underlyingGraph P).Walk 4 4 := mkCycle4 ((hadj 4 5).2 (by simp))
    ((hadj 5 6).2 (by simp)) ((hadj 6 7).2 (by simp)) ((hadj 7 4).2 (by simp))
  have hcL : cL.IsCycle := mkCycle4_isCycle _ _ _ _ (by decide) (by decide)
  have hcR : cR.IsCycle := mkCycle4_isCycle _ _ _ _ (by decide) (by decide)
  have hnoleaf : ∀ v : Fin 8, ¬ IsLeaf (underlyingGraph P) v :=
    noLeaf_of_witness ![1, 0, 1, 0, 3, 4, 5, 4] ![3, 2, 3, 2, 5, 6, 7, 6] fun v ↦ by
      rw [hadj, hadj]; revert v; decide
  have hclass : ∀ (v : Fin 8) (c' : (underlyingGraph P).Walk v v),
      c'.IsCycle → c'.edgeSet = cL.edgeSet ∨ c'.edgeSet = cR.edgeSet :=
    classify_two_cycles_of_bridge (fun x : Fin 8 ↦ x.1 ≤ 3) 3 4 hcL hcR (by decide) (by decide)
      (fun u w huv ↦ by rw [hadj] at huv; revert u w huv; decide)
      (fun u w huv ↦ by
        rw [hadj] at huv
        simp only [cL, mkCycle4, Walk.edges_cons, Walk.edges_nil]; revert u w huv; decide)
      (fun _ c' _ _ u w huw ↦ by
        have hab := (hadj u w).1 (c'.edges_subset_edgeSet huw)
        clear huw; simp only [cR, mkCycle4, Walk.edges_cons, Walk.edges_nil]
        revert u w hab; decide)
  have hdistLR : distBetweenCycles (underlyingGraph P) cL cR = 1 := by
    refine le_antisymm ?_ (distBetweenCycles_ge_of_potential (hirr.connected_underlyingGraph hcs)
      (fun x : Fin 8 ↦ if x.1 ≤ 3 then 0 else 1) 1 (fun _ _ _ ↦ by split_ifs <;> omega)
      (fun a ha ↦ by
        simp only [cL, mkCycle4, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun b hb ↦ by
        simp only [cR, mkCycle4, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide))
    let p34 : (underlyingGraph P).Walk 3 4 := .cons ((hadj 3 4).2 (by simp)) .nil
    exact (distBetweenCycles_le_dist (v := 3) (w := 4)
      (by simp [cL, mkCycle4]) (by simp [cR, mkCycle4])).trans
      (by simpa [p34] using SimpleGraph.dist_le p34)
  refine ⟨hirr, hcL, hnoleaf, fun v c' hc' ↦ ?_,
    odd_distBetweenCycles_of_two_cycles hcL hcR hclass (hdistLR ▸ ⟨0, rfl⟩)⟩
  rcases hclass v c' hc' with h | h
  · rw [(support_and_length_eq_of_edgeSet_eq hc' hcL h).2]; exact ⟨2, by simp [cL, mkCycle4]⟩
  · rw [(support_and_length_eq_of_edgeSet_eq hc' hcR h).2]; exact ⟨2, by simp [cR, mkCycle4]⟩

/-- By Theorem `xxth3.22`(ii), `patternTwoCycles8AllNeg` (`xnfig6.1`) does not require a unique
inertia. -/
theorem not_requiresUniqueInertia_patternTwoCycles8AllNeg :
    ¬ RequiresUniqueInertia patternTwoCycles8AllNeg := by
  have hzd : HasZeroDiag patternTwoCycles8AllNeg := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternTwoCycles8AllNeg :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  obtain ⟨hirr, hcL, hnoleaf, heven_all, hodd_dist⟩ := twoCycles8_C4_structure hcs fun u ↦ by
    simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide
  exact multiCycle_not_requiresUniqueInertia_of_allNegEdges hirr hcs hzd hnoleaf hodd_dist
    hcL heven_all
    (cycleAllNegEdges_mkCycle4 _ _ _ _ (by decide) (by decide) (by decide) (by decide))

/-- By Theorem `xxth3.22`(iii), `patternTwoCycles8OddPath` (`xnfig6.2`) does not require a unique
inertia. -/
theorem not_requiresUniqueInertia_patternTwoCycles8OddPath :
    ¬ RequiresUniqueInertia patternTwoCycles8OddPath := by
  have hzd : HasZeroDiag patternTwoCycles8OddPath := hasZeroDiag_iff.2 (by decide)
  have hcs : IsCombinatoriallySymmetric patternTwoCycles8OddPath :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  obtain ⟨hirr, hcL, hnoleaf, heven_all, hodd_dist⟩ := twoCycles8_C4_structure hcs fun u ↦ by
    simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide
  exact multiCycle_not_requiresUniqueInertia_of_oddMaxPath hirr hcs hzd hnoleaf hodd_dist
    hcL heven_all (cycleHasOddMaxSignedPath_mkCycle4_at0 _ _ _ _ (by decide) (by decide))

/-- The `9 × 9` two-4-cycle sign pattern of Fig. `xxfig1` (L1858–1890): 4-cycles `0-1-2-3` and
`5-6-7-8` joined by the length-2 path `3-4-5` (even distance `2`, certifying sharpness of odd
path-adjacent distance in Lemma `nl111`). -/
def patternTwoCycles9EvenDist : Matrix (Fin 9) (Fin 9) SignType :=
  !![0, 1, 0, 1, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 1, 0, 1, 0]

/-- `patternTwoCycles9EvenDist` (`xxfig1`) is leafless, irreducible, and has two path-adjacent
4-cycles at even distance `2`. -/
theorem even_dist_pathAdjacent_patternTwoCycles9EvenDist :
    IsIrreduciblePattern patternTwoCycles9EvenDist ∧
    (∀ v : Fin 9, ¬ IsLeaf (underlyingGraph patternTwoCycles9EvenDist) v) ∧
    ∃ (u₁ u₂ : Fin 9) (c₁ : (underlyingGraph patternTwoCycles9EvenDist).Walk u₁ u₁)
      (c₂ : (underlyingGraph patternTwoCycles9EvenDist).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph patternTwoCycles9EvenDist) c₁ c₂ ∧
      distBetweenCycles (underlyingGraph patternTwoCycles9EvenDist) c₁ c₂ = 2 := by
  have hcs : IsCombinatoriallySymmetric patternTwoCycles9EvenDist :=
    isCombinatoriallySymmetric_iff.2 fun i ↦ by fin_cases i <;> decide
  have hirr : IsIrreduciblePattern patternTwoCycles9EvenDist :=
    isIrreduciblePattern_of_chain (by decide) hcs (by decide)
  have hnoleaf : ∀ v : Fin 9, ¬ IsLeaf (underlyingGraph patternTwoCycles9EvenDist) v :=
    noLeaf_of_witness ![1, 0, 1, 0, 3, 4, 5, 6, 5] ![3, 2, 3, 2, 5, 6, 7, 8, 7]
      (by simp only [underlyingGraph_adj_iff]; decide)
  let c₁ : (underlyingGraph patternTwoCycles9EvenDist).Walk 0 0 :=
    mkCycle4 ((underlyingGraph_adj_iff _ 0 1).2 (by decide))
      ((underlyingGraph_adj_iff _ 1 2).2 (by decide))
      ((underlyingGraph_adj_iff _ 2 3).2 (by decide))
      ((underlyingGraph_adj_iff _ 3 0).2 (by decide))
  let c₂ : (underlyingGraph patternTwoCycles9EvenDist).Walk 5 5 :=
    mkCycle4 ((underlyingGraph_adj_iff _ 5 6).2 (by decide))
      ((underlyingGraph_adj_iff _ 6 7).2 (by decide))
      ((underlyingGraph_adj_iff _ 7 8).2 (by decide))
      ((underlyingGraph_adj_iff _ 8 5).2 (by decide))
  have hnc4 : ¬ OnCycle (underlyingGraph patternTwoCycles9EvenDist) 4 := by
    rw [onCycle_iff]; rintro ⟨u, c', hc', h4⟩
    have hb34 : s((3 : Fin 9), 4) ∉ c'.edges :=
      not_mem_edges_of_bridge (fun x : Fin 9 ↦ x.1 ≤ 3) (by decide) (by decide)
        (fun a ↦ by simp only [underlyingGraph_adj_iff]; fin_cases a <;> decide) hc'
    have hb45 : s((4 : Fin 9), 5) ∉ c'.edges :=
      not_mem_edges_of_bridge (fun x : Fin 9 ↦ x.1 ≤ 4) (by decide) (by decide)
        (fun a ↦ by simp only [underlyingGraph_adj_iff]; fin_cases a <;> decide) hc'
    obtain ⟨j₀, hj₀_eq, hj₀_le⟩ := Walk.mem_support_iff_exists_getVert.1 h4
    let j := if j₀ = c'.length then 0 else j₀
    have hj : j < c'.length := by have := hc'.three_le_length; dsimp [j]; split_ifs <;> omega
    have hgj : c'.getVert j = 4 := by
      dsimp [j]; split_ifs with h
      · rw [← hj₀_eq, h, Walk.getVert_length, Walk.getVert_zero]
      · exact hj₀_eq
    have hemem : s((4 : Fin 9), c'.getVert (j + 1)) ∈ c'.edges :=
      hgj ▸ (Walk.mk_mem_edges_iff_exists c').2 ⟨j, hj, rfl⟩
    have h4nb : ∀ w : Fin 9, (underlyingGraph patternTwoCycles9EvenDist).Adj 4 w →
        s((4 : Fin 9), w) = s(3, 4) ∨ s((4 : Fin 9), w) = s(4, 5) := by
      simp only [underlyingGraph_adj_iff]; decide
    rcases h4nb _ (c'.edges_subset_edgeSet hemem) with h | h
    · exact hb34 (h ▸ hemem)
    · exact hb45 (h ▸ hemem)
  let p35 : (underlyingGraph patternTwoCycles9EvenDist).Walk 3 5 :=
    .cons ((underlyingGraph_adj_iff _ 3 4).2 (by decide))
      (.cons ((underlyingGraph_adj_iff _ 4 5).2 (by decide)) .nil)
  have hpa : ArePathAdjacent (underlyingGraph patternTwoCycles9EvenDist) c₁ c₂ := by
    refine arePathAdjacent_iff.2 ⟨mkCycle4_isCycle _ _ _ _ (by decide) (by decide),
      mkCycle4_isCycle _ _ _ _ (by decide) (by decide), ?_, 3, 5,
      by simp [c₁, mkCycle4], by simp [c₂, mkCycle4], p35,
      by rw [Walk.isPath_def]; simp [p35], fun v hv ↦ ?_⟩
    · intro hEq
      have h01 : s((0 : Fin 9), 1) ∈ c₂.edges := by
        change s((0 : Fin 9), 1) ∈ c₂.edgeSet; rw [← hEq]; simp [c₁, mkCycle4]
      simp [c₂, mkCycle4] at h01
    · simp only [p35, Walk.support_cons, Walk.support_nil, List.tail_cons] at hv
      exact (by simpa using hv : v = 4) ▸ hnc4
  have hdist : distBetweenCycles (underlyingGraph patternTwoCycles9EvenDist) c₁ c₂ = 2 :=
    le_antisymm
      ((distBetweenCycles_le_dist (v := 3) (w := 5)
        (by simp [c₁, mkCycle4]) (by simp [c₂, mkCycle4])).trans
        (by simpa [p35] using SimpleGraph.dist_le p35))
      (distBetweenCycles_ge_of_potential (hirr.connected_underlyingGraph hcs)
        (fun x : Fin 9 ↦ if x.1 ≤ 3 then 0 else if x.1 = 4 then 1 else 2) 2
        (fun u ↦ by simp only [underlyingGraph_adj_iff]; fin_cases u <;> decide)
        (fun a ha ↦ by
          simp only [c₁, mkCycle4, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
        (fun b hb ↦ by
          simp only [c₂, mkCycle4, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide))
  exact ⟨hirr, hnoleaf, 0, 5, c₁, c₂, hpa, hdist⟩

/-- Sharpness of Lemma `nl111` (`xxfig1`): `maxCompositeCycleLen patternTwoCycles9EvenDist = 8 < 9`,
so no spanning composite cycle exists when the path-adjacent cycle distance is even. -/
theorem maxCompositeCycleLen_patternTwoCycles9EvenDist :
    maxCompositeCycleLen patternTwoCycles9EvenDist = 8 := by
  refine le_antisymm (maxCompositeCycleLen_le_iff.2 fun S σ hσ ↦ ?_) ?_
  · let col : Fin 9 → Bool := fun x ↦ x.1 % 2 == 1
    have hle := compositeCycle_card_le_two_mul_bipartite (P := patternTwoCycles9EvenDist) col
      (fun i ↦ by fin_cases i <;> decide) hσ
    have hcard : (Finset.univ.filter fun x : Fin 9 ↦ col x = true).card = 4 := by decide
    omega
  · let S8 : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7, 8}
    have hge := le_maxCompositeCycleLen_of_involution (P := patternTwoCycles9EvenDist) S8
      ![1, 0, 3, 2, 4, 6, 5, 8, 7] (by decide) (by decide) (by decide)
    have hS8 : S8.card = 8 := by decide
    omega

end MultiCycleExamples

/-! ### 5. Non-Vacuity Witnesses for `TridiagonalPatterns` (`l3.1n`, `th2.51`, `nth3.4`, `nth8`) -/

section TridiagonalNonVacuity

private lemma isIrreducibleTridiagonal_mkTridiagPattern {n : ℕ}
    (up lo : Fin (n - 1) → SignType) (hup : ∀ i, up i ≠ 0) (hlo : ∀ i, lo i ≠ 0) :
    IsIrreducibleTridiagonal (mkTridiagPattern up lo) := by
  refine isIrreducibleTridiagonal_iff.2 ⟨isTridiagonal_mkTridiagPattern up lo, fun i hi ↦ ?_⟩
  simp only [mkTridiagPattern_apply, dite_true]
  exact ⟨hup ⟨i, by omega⟩, by split_ifs with h <;> [omega; exact hlo ⟨i, by omega⟩]⟩

private lemma tridiagEdgeSign_mkTridiagPattern {n : ℕ}
    (up lo : Fin (n - 1) → SignType) (i : Fin (n - 1)) :
    tridiagEdgeSign (mkTridiagPattern up lo) i = up i * lo i := by
  simp only [tridiagEdgeSign_def, edgeSign_def, mkTridiagPattern_apply, dite_true]
  split_ifs with h <;> [omega; rfl]

private lemma isSubmatrix_mkTridiagPattern_shift {k n l : ℕ} (hlk : l + k ≤ n)
    (up lo : Fin (n - 1) → SignType) (up' lo' : Fin (k - 1) → SignType)
    (hup : ∀ i : Fin (k - 1), up ⟨l + i.1, by omega⟩ = up' i)
    (hlo : ∀ i : Fin (k - 1), lo ⟨l + i.1, by omega⟩ = lo' i) :
    IsSubmatrix (mkTridiagPattern up' lo') (mkTridiagPattern up lo) := by
  let f : Fin k → Fin n := fun i ↦ ⟨l + i.1, by omega⟩
  refine isSubmatrix_iff.2 ⟨f, f,
    fun a b hab ↦ Fin.lt_def.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) l),
    fun a b hab ↦ Fin.lt_def.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) l), ?_⟩
  ext i j; simp only [Matrix.submatrix_apply, mkTridiagPattern_apply, f]
  by_cases h1 : (i : ℕ) + 1 = j
  · have h1' : l + (i : ℕ) + 1 = l + (j : ℕ) := by omega
    simp only [h1, h1', ↓reduceDIte]; exact hup ⟨i.1, by omega⟩
  · by_cases h2 : (j : ℕ) + 1 = i
    · have h1' : ¬ (l + (i : ℕ) + 1 = l + (j : ℕ)) := by omega
      have h2' : l + (j : ℕ) + 1 = l + (i : ℕ) := by omega
      simp only [h1, h2, h1', h2', ↓reduceDIte]; exact hlo ⟨j.1, by omega⟩
    · have h1' : ¬ (l + (i : ℕ) + 1 = l + (j : ℕ)) := by omega
      have h2' : ¬ (l + (j : ℕ) + 1 = l + (i : ℕ)) := by omega
      simp only [h1, h2, h1', h2', ↓reduceDIte]

/-- The `5 × 5` zero-diagonal irreducible tridiagonal sign pattern with edge signs `(+, +, -, +)`
witnessing Theorems `l3.1n` and `th2.51`. -/
def patternTridiag5ZeroEig : Matrix (Fin 5) (Fin 5) SignType :=
  mkTridiagPattern ![1, 1, -1, 1] ![1, 1, 1, 1]

/-- `patternTridiag5ZeroEig` is irreducible tridiagonal with zero diagonal. -/
theorem isIrreducibleTridiagonal_patternTridiag5ZeroEig :
    IsIrreducibleTridiagonal patternTridiag5ZeroEig ∧ HasZeroDiag patternTridiag5ZeroEig :=
  ⟨isIrreducibleTridiagonal_mkTridiagPattern _ _ (by decide) (by decide),
   hasZeroDiag_mkTridiagPattern _ _⟩

/-- `patternTridiag5ZeroEig` allows a repeated zero eigenvalue (characteristic polynomial
`X^3 (X - 1) (X + 1)` gives `eigZeroCount B = 3 ≥ 2`). -/
theorem allowsRepeatedZeroEig_patternTridiag5ZeroEig :
    AllowsRepeatedZeroEig patternTridiag5ZeroEig := by
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0; 1, 0, 1, 0, 0; 0, 1, 0, -2, 0; 0, 0, 1, 0, 1; 0, 0, 0, 1, 0]
  have hB : B ∈ qualitativeClass patternTridiag5ZeroEig :=
    mem_qualitativeClass_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B, patternTridiag5ZeroEig, mkTridiagPattern_apply]
  have hBtri : B.IsTridiagonal := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [B]
  have hBzd : ∀ i : Fin 5, B i i = 0 := fun i ↦ by fin_cases i <;> simp [B]
  let w : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 1 | 2 => -2 | 3 => 1 | _ => 0
  have hchar : B.charpoly = X ^ 5 - X ^ 3 := by
    rw [charpoly_eq_tridiagCharpolyRec hBtri hBzd w (fun k hk ↦ by
      have hk' : k < 4 := by omega
      interval_cases k <;> simp [B, w]),
      tridiagCharpolyRec_succ_succ w 3, tridiagCharpolyRec_succ_succ w 2,
      tridiagCharpolyRec_succ_succ w 1, tridiagCharpolyRec_succ_succ w 0,
      tridiagCharpolyRec_one, tridiagCharpolyRec_zero]
    simp only [w, map_one, map_neg, map_ofNat]; ring
  have hmap : B.charpoly.map (algebraMap ℝ ℂ) = (X - C (0 : ℂ)) ^ 3 * (X - C 1) * (X - C (-1)) := by
    rw [hchar]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_zero, sub_zero,
      map_one, map_neg]; ring
  have hcnt : 2 ≤ eigZeroCount B := by
    rw [eigZeroCount_def, complexEigs_def, hmap]
    have h1 : (X - C (0 : ℂ)) ^ 3 * (X - C 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero 0)) (Polynomial.X_sub_C_ne_zero 1)
    rw [Polynomial.roots_mul (mul_ne_zero h1 (Polynomial.X_sub_C_ne_zero (-1))),
      Polynomial.roots_mul h1, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; simp
  exact allowsRepeatedZeroEig_iff.2 ⟨B, hB, hcnt⟩

/-- By Theorem `l3.1n`, `patternTridiag5ZeroEig` does not require a unique inertia. -/
theorem not_requiresUniqueInertia_patternTridiag5ZeroEig :
    ¬ RequiresUniqueInertia patternTridiag5ZeroEig :=
  not_requiresUniqueInertia_of_tridiag_allowsRepeatedZeroEig
    isIrreducibleTridiagonal_patternTridiag5ZeroEig.1
    isIrreducibleTridiagonal_patternTridiag5ZeroEig.2
    allowsRepeatedZeroEig_patternTridiag5ZeroEig

/-- `patternTridiag5ZeroEig` also has two odd maximal signed paths (`[2, 2]` and `[3, 3]`),
providing a contrapositive witness for Theorem `th2.51`. -/
theorem not_requiresUniqueInertia_patternTridiag5ZeroEig_of_two_oddMaxPaths :
    ¬ RequiresUniqueInertia patternTridiag5ZeroEig := by
  classical
  let sgn : Fin 4 → SignType := ![1, 1, -1, 1]
  have hsign : ∀ i : Fin 4, tridiagEdgeSign patternTridiag5ZeroEig i = sgn i := fun i ↦ by
    rw [patternTridiag5ZeroEig, tridiagEdgeSign_mkTridiagPattern]; fin_cases i <;> decide
  have h2 : 2 ≤ tridiagOddMaxPathCount patternTridiag5ZeroEig := by
    rw [tridiagOddMaxPathCount_def]
    let p₁ : Fin 4 × Fin 4 := (2, 2); let p₂ : Fin 4 × Fin 4 := (3, 3)
    have hp₁ : IsTridiagMaxSignedPath patternTridiag5ZeroEig 2 2 :=
      isTridiagMaxSignedPath_iff.2 ⟨le_rfl, by decide,
        fun _ _ _ _ ↦ congrArg (tridiagEdgeSign _) (Fin.ext (by dsimp; omega)),
        fun _ ↦ by rw [hsign, hsign]; simp [sgn],
        fun _ ↦ by rw [hsign, hsign]; simp [sgn]⟩
    have hp₂ : IsTridiagMaxSignedPath patternTridiag5ZeroEig 3 3 :=
      isTridiagMaxSignedPath_iff.2 ⟨le_rfl, by decide,
        fun _ _ _ _ ↦ congrArg (tridiagEdgeSign _) (Fin.ext (by dsimp; omega)),
        fun _ ↦ by rw [hsign, hsign]; simp [sgn],
        fun h ↦ by omega⟩
    have hsub : ({p₁, p₂} : Finset (Fin 4 × Fin 4)) ⊆ Finset.univ.filter
        (fun p ↦ IsTridiagMaxSignedPath patternTridiag5ZeroEig p.1 p.2 ∧
          Odd (p.2.1 - p.1.1 + 1)) :=
      Finset.insert_subset_iff.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ p₁, hp₁, ⟨0, rfl⟩⟩,
         Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p₂, hp₂, ⟨0, rfl⟩⟩)⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair (by decide : p₁ ≠ p₂)] at hcard
  exact not_requiresUniqueInertia_of_tridiag_two_oddMaxPaths
    isIrreducibleTridiagonal_patternTridiag5ZeroEig.1
    isIrreducibleTridiagonal_patternTridiag5ZeroEig.2 h2

/-- The `3 × 3` all-positive zero-diagonal irreducible tridiagonal sign pattern, serving as a
positive non-vacuity witness for Theorem `th2.51` (`RequiresUniqueInertia` with inertia
`(1, 1, 1)`). -/
def patternTridiag3AllPos : Matrix (Fin 3) (Fin 3) SignType := mkTridiagPattern ![1, 1] ![1, 1]

/-- `patternTridiag3AllPos` is irreducible tridiagonal with zero diagonal. -/
theorem isIrreducibleTridiagonal_patternTridiag3AllPos :
    IsIrreducibleTridiagonal patternTridiag3AllPos ∧ HasZeroDiag patternTridiag3AllPos :=
  ⟨isIrreducibleTridiagonal_mkTridiagPattern _ _ (by decide) (by decide),
   hasZeroDiag_mkTridiagPattern _ _⟩

/-- Every realization of `patternTridiag3AllPos` has inertia `(1, 1, 1)`, so
`patternTridiag3AllPos` requires a unique inertia. -/
theorem requiresUniqueInertia_patternTridiag3AllPos :
    RequiresUniqueInertia patternTridiag3AllPos := by
  have hin : ∀ B ∈ qualitativeClass patternTridiag3AllPos, inertia B = (1, 1, 1) := by
    intro B hB
    have hBtri : B.IsTridiagonal := fun i j hij ↦ (eq_zero_iff_of_mem_qualitativeClass hB i j).2
      ((isIrreducibleTridiagonal_iff.1 isIrreducibleTridiagonal_patternTridiag3AllPos.1).1 i j hij)
    have hBzd : ∀ i : Fin 3, B i i = 0 := fun i ↦ (eq_zero_iff_of_mem_qualitativeClass hB i i).2
      (hasZeroDiag_iff.1 isIrreducibleTridiagonal_patternTridiag3AllPos.2 i)
    have hpos : ∀ i j : Fin 3, patternTridiag3AllPos i j = 1 → 0 < B i j :=
      fun i j h ↦ (pos_iff_of_mem_qualitativeClass hB i j).2 h
    have h01 := hpos 0 1 (by simp [patternTridiag3AllPos, mkTridiagPattern_apply])
    have h10 := hpos 1 0 (by simp [patternTridiag3AllPos, mkTridiagPattern_apply])
    have h12 := hpos 1 2 (by simp [patternTridiag3AllPos, mkTridiagPattern_apply])
    have h21 := hpos 2 1 (by simp [patternTridiag3AllPos, mkTridiagPattern_apply])
    let s : ℝ := B 0 1 * B 1 0 + B 1 2 * B 2 1
    have hs : 0 < s := add_pos (mul_pos h01 h10) (mul_pos h12 h21)
    let r : ℝ := Real.sqrt s; have hr : 0 < r := Real.sqrt_pos.2 hs
    let w : ℕ → ℝ := fun k ↦ match k with | 0 => B 0 1 * B 1 0 | 1 => B 1 2 * B 2 1 | _ => 0
    have hchar : B.charpoly = X ^ 3 - C s * X := by
      rw [charpoly_eq_tridiagCharpolyRec hBtri hBzd w (fun k hk ↦ by
        have hk' : k < 2 := by omega
        interval_cases k <;> rfl),
        tridiagCharpolyRec_succ_succ w 1, tridiagCharpolyRec_succ_succ w 0,
        tridiagCharpolyRec_one, tridiagCharpolyRec_zero]
      simp only [w, s, map_add]; ring
    have heigs : complexEigs B = (0 : ℂ) ::ₘ (r : ℂ) ::ₘ (-r : ℂ) ::ₘ 0 := by
      have hmap : B.charpoly.map (algebraMap ℝ ℂ) =
          (X - C (0 : ℂ)) * (X - C (r : ℂ)) * (X - C (-r : ℂ)) := by
        rw [hchar, ← Real.sq_sqrt hs.le]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, Complex.coe_algebraMap, map_zero, sub_zero, map_neg, map_pow, r]; ring
      have h12' : (X - C (0 : ℂ)) * (X - C (r : ℂ)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      rw [complexEigs_def, hmap,
        Polynomial.roots_mul (mul_ne_zero h12' (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul h12', Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C]; rfl
    have hnotneg : ¬ (0 < -r) := by linarith
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, heigs,
      Multiset.countP_cons, Multiset.countP_zero, Complex.zero_re, Complex.ofReal_re,
      Complex.neg_re, lt_self_iff_false, ↓reduceIte, hr, hnotneg, not_lt_of_gt hr, hr.ne',
      neg_eq_zero, neg_lt_zero, add_zero, zero_add]
  exact requiresUniqueInertia_iff.2 fun A hA B hB ↦ (hin A hA).trans (hin B hB).symm

/-- Applying Theorem `th2.51` directly to `patternTridiag3AllPos` certifies
`tridiagOddMaxPathCount patternTridiag3AllPos ≤ 1`. -/
theorem tridiagOddMaxPathCount_patternTridiag3AllPos_le_one :
    tridiagOddMaxPathCount patternTridiag3AllPos ≤ 1 :=
  tridiagOddMaxPathCount_le_one_of_requiresUniqueInertia
    isIrreducibleTridiagonal_patternTridiag3AllPos.1
    isIrreducibleTridiagonal_patternTridiag3AllPos.2
    requiresUniqueInertia_patternTridiag3AllPos

/-- `patternP4` occurs as the middle `4 × 4` principal submatrix of `patternP6`. -/
theorem isSubmatrix_patternP4_patternP6 : IsSubmatrix patternP4 patternP6 := by
  rw [patternP4_def, patternP6_def]
  exact isSubmatrix_mkTridiagPattern_shift (l := 1) (by omega) _ _ _ _ (by decide) (by decide)

/-- Applying Theorem `nth3.4` (`not_requiresUniqueInertia_of_submatrix_P4_or_P4Neg`) to
`patternP6` via `isSubmatrix_patternP4_patternP6`. -/
theorem not_requiresUniqueInertia_patternP6_of_submatrix_P4 :
    ¬ RequiresUniqueInertia patternP6 :=
  not_requiresUniqueInertia_of_submatrix_P4_or_P4Neg
    (patternP6_def ▸ isIrreducibleTridiagonal_mkTridiagPattern _ _ (by decide) (by decide))
    (patternP6_def ▸ hasZeroDiag_mkTridiagPattern _ _)
    (Or.inl isSubmatrix_patternP4_patternP6)

/-- `patternP6Prime` occurs as the middle `6 × 6` principal submatrix of `patternP8Prime`. -/
theorem isSubmatrix_patternP6Prime_patternP8Prime : IsSubmatrix patternP6Prime patternP8Prime := by
  rw [patternP6Prime_def, patternP8Prime_def]
  exact isSubmatrix_mkTridiagPattern_shift (l := 1) (by omega) _ _ _ _ (by decide) (by decide)

/-- Applying Theorem `nth8` / `nth3.18`
(`not_requiresUniqueInertia_of_submatrix_P6Prime_or_P6PrimeNeg`) to `patternP8Prime` via
`isSubmatrix_patternP6Prime_patternP8Prime`. -/
theorem not_requiresUniqueInertia_patternP8Prime_of_submatrix_P6Prime :
    ¬ RequiresUniqueInertia patternP8Prime :=
  not_requiresUniqueInertia_of_submatrix_P6Prime_or_P6PrimeNeg
    (patternP8Prime_def ▸ isIrreducibleTridiagonal_mkTridiagPattern _ _ (by decide) (by decide))
    (patternP8Prime_def ▸ hasZeroDiag_mkTridiagPattern _ _)
    (Or.inl isSubmatrix_patternP6Prime_patternP8Prime)

end TridiagonalNonVacuity

end Papers.arxiv_2508_21509
