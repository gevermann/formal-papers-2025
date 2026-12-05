module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Dominating $H$-Patterns

Formalizes the foundational definitions of the *Dominating $H$-Pattern* problem, closed
neighborhoods, adjacency-matrix row-OR domination checking, the selected pattern families
(matchings $M_k$, cycles $C_k$, paths $P_k$) with their automorphism symmetries, and partial
assignments for the Branch-and-Bound framework from
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`, Abstract,
Sections 1 and 2.1–2.3).

## Main definitions

- `IsDominatingPattern`, `IsDominatingPatternEmb`, `HasDominatingPattern`: induced $H$-patterns
  forming a dominating set in a host graph $G$ (`main.tex:170,186`).
- `closedNeighborSetOfSet`, `closedNeighborFinsetOfSet`, `closedAdjBool`: closed neighborhoods
  $N_G[P]$ and Boolean closed-adjacency-matrix domination checking (`main.tex:239,251,264,397`).
- `matchingPattern`, `cyclePattern`, `pathPattern`: the pattern families $M_k$, $C_k$, and $P_k$
  (`main.tex:212,402,434,455`).
- `PartialAssignment`: partial vertex assignments $\sigma : V(H) \rightharpoonup V(G)$ and their
  embeddings and extensions (`main.tex:283,362`).

## Main results

- `hasDominatingPattern_iff_exists_emb`: equivalence between induced-subgraph and embedding
  formulations of Dominating $H$-Pattern.
- `isDominatingSet_iff_closedAdjRowOr`: correctness of the closed-adjacency-matrix OR domination
  check (`main.tex:264,397`).
- `matchingPattern_vertexTransitive`, `cyclePattern_vertexTransitive`, `pathPatternRevIso`:
  automorphism symmetries of $M_k$, $C_k$, and $P_k$ (`main.tex:377,407,434`).
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section DominatingPattern

variable {V W : Type*}

/-- A subset `S ⊆ V` is a **dominating `H`-pattern** in `G` if `S` is a dominating set of `G`
and the induced subgraph `G[S]` is isomorphic to `H` (`main.tex:170,186`). -/
def IsDominatingPattern (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ Nonempty (G.induce S ≃g H)

/-- Characterization of `IsDominatingPattern`. -/
theorem isDominatingPattern_iff {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V} :
    IsDominatingPattern G H S ↔ G.IsDominatingSet S ∧ Nonempty (G.induce S ≃g H) := by
  rfl

/-- An induced graph embedding `σ : H ↪g G` is a **dominating `H`-pattern embedding** if its
range dominates `G` (`main.tex:186,283`). -/
def IsDominatingPatternEmb (G : SimpleGraph V) (H : SimpleGraph W) (σ : H ↪g G) : Prop :=
  G.IsDominatingSet (Set.range σ)

/-- Characterization of `IsDominatingPatternEmb`. -/
theorem isDominatingPatternEmb_iff {G : SimpleGraph V} {H : SimpleGraph W} {σ : H ↪g G} :
    IsDominatingPatternEmb G H σ ↔ G.IsDominatingSet (Set.range σ) := by
  rfl

/-- The **Dominating `H`-Pattern** decision predicate: `G` admits an induced copy of `H` that
dominates `G` (`main.tex:170,186`). -/
def HasDominatingPattern (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ S : Set V, IsDominatingPattern G H S

/-- Characterization of `HasDominatingPattern`. -/
theorem hasDominatingPattern_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    HasDominatingPattern G H ↔ ∃ S : Set V, IsDominatingPattern G H S := by
  rfl

/-- An embedding `σ : H ↪g G` induces a graph isomorphism `G.induce (Set.range σ) ≃g H`. -/
noncomputable def induceRangeIsoOfEmb {G : SimpleGraph V} {H : SimpleGraph W} (σ : H ↪g G) :
    G.induce (Set.range σ) ≃g H where
  toEquiv := (Equiv.ofInjective σ σ.injective).symm
  map_rel_iff' {a b} := by
    rcases a with ⟨va, ha⟩
    rcases b with ⟨vb, hb⟩
    have hfa : σ ((Equiv.ofInjective σ σ.injective).symm ⟨va, ha⟩) = va :=
      congrArg Subtype.val ((Equiv.ofInjective σ σ.injective).apply_symm_apply ⟨va, ha⟩)
    have hfb : σ ((Equiv.ofInjective σ σ.injective).symm ⟨vb, hb⟩) = vb :=
      congrArg Subtype.val ((Equiv.ofInjective σ σ.injective).apply_symm_apply ⟨vb, hb⟩)
    change H.Adj _ _ ↔ G.Adj va vb
    have h := σ.map_rel_iff
      (a := (Equiv.ofInjective σ σ.injective).symm ⟨va, ha⟩)
      (b := (Equiv.ofInjective σ σ.injective).symm ⟨vb, hb⟩)
    rw [hfa, hfb] at h
    exact h.symm

/-- An isomorphism `e : G.induce S ≃g H` yields an induced embedding `H ↪g G` with range `S`. -/
def embOfInduceIso {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (e : G.induce S ≃g H) : H ↪g G where
  toFun w := (e.symm w).1
  inj' w₁ w₂ h := e.symm.injective (Subtype.ext h)
  map_rel_iff' {w₁ w₂} := by
    change G.Adj (e.symm w₁).1 (e.symm w₂).1 ↔ H.Adj w₁ w₂
    simpa [SimpleGraph.induce_adj] using e.symm.map_rel_iff (a := w₁) (b := w₂)

/-- The range of `embOfInduceIso e` is `S`. -/
@[simp]
theorem range_embOfInduceIso {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (e : G.induce S ≃g H) : Set.range (embOfInduceIso e) = S := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact (e.symm w).2
  · intro hv
    refine ⟨e ⟨v, hv⟩, ?_⟩
    change (e.symm (e ⟨v, hv⟩)).1 = v
    simp

/-- A range `Set.range σ` is a dominating `H`-pattern iff `σ` is a dominating `H`-pattern
embedding. -/
theorem isDominatingPattern_range_iff {G : SimpleGraph V} {H : SimpleGraph W} (σ : H ↪g G) :
    IsDominatingPattern G H (Set.range σ) ↔ IsDominatingPatternEmb G H σ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨induceRangeIsoOfEmb σ⟩⟩⟩

/-- `G` has a dominating `H`-pattern iff there exists an induced embedding `σ : H ↪g G` whose
range dominates `G`. -/
theorem hasDominatingPattern_iff_exists_emb {G : SimpleGraph V} {H : SimpleGraph W} :
    HasDominatingPattern G H ↔ ∃ σ : H ↪g G, IsDominatingPatternEmb G H σ := by
  constructor
  · rintro ⟨S, hdom, ⟨e⟩⟩
    refine ⟨embOfInduceIso e, ?_⟩
    simpa [IsDominatingPatternEmb, range_embOfInduceIso] using hdom
  · rintro ⟨σ, hσ⟩
    exact ⟨Set.range σ, (isDominatingPattern_range_iff σ).2 hσ⟩

/-- Pre-composing a dominating `H`-pattern embedding with an automorphism of `H` preserves the
dominating-pattern property (`main.tex:379`). -/
theorem isDominatingPatternEmb_comp_aut_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : H ↪g G) (φ : H ≃g H) :
    IsDominatingPatternEmb G H (σ.comp φ.toEmbedding) ↔ IsDominatingPatternEmb G H σ := by
  have hrange : Set.range (σ.comp φ.toEmbedding) = Set.range σ := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨φ w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨φ.symm w, by simp⟩
  rw [IsDominatingPatternEmb, IsDominatingPatternEmb, hrange]

/-- Any finite dominating `H`-pattern has cardinality `|V(H)|`. -/
theorem IsDominatingPattern.card_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset V} (h : IsDominatingPattern G H (S : Set V)) : S.card = Fintype.card W := by
  obtain ⟨_, ⟨e⟩⟩ := h
  simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv

end DominatingPattern

section ClosedNeighborhoods

variable {V : Type*}

/-- Closed neighborhood `N_G[P] = ⋃ u ∈ P, N_G[u]` of a vertex set `P` (`main.tex:251`). -/
def closedNeighborSetOfSet (G : SimpleGraph V) (P : Set V) : Set V :=
  ⋃ u ∈ P, closedNeighborSetOf G u

/-- Membership in `N_G[P]`: `v ∈ N_G[P]` iff `v ∈ P` or `v` is adjacent to some `u ∈ P`. -/
theorem mem_closedNeighborSetOfSet_iff {G : SimpleGraph V} {P : Set V} {v : V} :
    v ∈ closedNeighborSetOfSet G P ↔ v ∈ P ∨ ∃ u ∈ P, G.Adj v u := by
  simp only [closedNeighborSetOfSet, Set.mem_iUnion, mem_closedNeighborSetOf, exists_prop]
  constructor
  · rintro ⟨u, hu, rfl | hadj⟩
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, hadj.symm⟩
  · rintro (hv | ⟨u, hu, hadj⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr hadj.symm⟩

/-- `S` dominates `G` iff `N_G[S] = Set.univ`. -/
theorem isDominatingSet_iff_closedNeighborSetOfSet_eq_univ {G : SimpleGraph V} {S : Set V} :
    G.IsDominatingSet S ↔ closedNeighborSetOfSet G S = Set.univ := by
  rw [SimpleGraph.isDominatingSet_iff, Set.eq_univ_iff_forall]
  simp only [mem_closedNeighborSetOfSet_iff]

/-- Monotonicity of `N_G[P]` with respect to `P`. -/
theorem closedNeighborSetOfSet_mono {G : SimpleGraph V} {P Q : Set V} (h : P ⊆ Q) :
    closedNeighborSetOfSet G P ⊆ closedNeighborSetOfSet G Q := by
  intro v hv
  rcases mem_closedNeighborSetOfSet_iff.1 hv with hvP | ⟨u, huP, hadj⟩
  · exact mem_closedNeighborSetOfSet_iff.2 (Or.inl (h hvP))
  · exact mem_closedNeighborSetOfSet_iff.2 (Or.inr ⟨u, h huP, hadj⟩)

/-- Every vertex of `P` belongs to `N_G[P]`. -/
theorem subset_closedNeighborSetOfSet (G : SimpleGraph V) (P : Set V) :
    P ⊆ closedNeighborSetOfSet G P :=
  fun _ hv ↦ mem_closedNeighborSetOfSet_iff.2 (Or.inl hv)

/-- Closed neighborhood finset `N_G[P]` of a finite vertex set `P` (`main.tex:251`). -/
def closedNeighborFinsetOfSet (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (P : Finset V) : Finset V :=
  P.biUnion (fun u ↦ closedNeighborFinsetOf G u)

/-- Membership in `closedNeighborFinsetOfSet G P`. -/
theorem mem_closedNeighborFinsetOfSet_iff [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset V} {v : V} :
    v ∈ closedNeighborFinsetOfSet G P ↔ v ∈ P ∨ ∃ u ∈ P, G.Adj v u := by
  simp only [closedNeighborFinsetOfSet, Finset.mem_biUnion, mem_closedNeighborFinsetOf]
  constructor
  · rintro ⟨u, hu, rfl | hadj⟩
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, hadj.symm⟩
  · rintro (hv | ⟨u, hu, hadj⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr hadj.symm⟩

/-- Coercion of `closedNeighborFinsetOfSet` to a set equals `closedNeighborSetOfSet`. -/
@[simp]
theorem coe_closedNeighborFinsetOfSet [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    (closedNeighborFinsetOfSet G P : Set V) = closedNeighborSetOfSet G (P : Set V) := by
  ext v
  simp only [Finset.mem_coe, mem_closedNeighborFinsetOfSet_iff, mem_closedNeighborSetOfSet_iff]

/-- Entry `(u, v)` of the Boolean closed-neighborhood adjacency matrix (`main.tex:264,397`). -/
def closedAdjBool (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (u v : V) : Bool :=
  decide (u = v ∨ G.Adj u v)

/-- `closedAdjBool G u v = true` iff `v ∈ N_G[u]`. -/
@[simp]
theorem closedAdjBool_eq_true_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} : closedAdjBool G u v = true ↔ u = v ∨ G.Adj u v := by
  simp [closedAdjBool]

/-- Bitwise OR of the rows `u ∈ S` of the closed-neighborhood adjacency matrix at column `v`
(`main.tex:264,397`). -/
def closedAdjRowOr [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : Bool :=
  S.fold (· || ·) false (fun u ↦ closedAdjBool G u v)

private lemma finset_fold_or_eq_true_iff {α : Type*} (S : Finset α) (f : α → Bool) :
    S.fold (· || ·) false f = true ↔ ∃ u ∈ S, f u = true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Bool.or_eq_true, ih]
    simp

/-- Correctness of the closed-adjacency-matrix row-OR domination check (`main.tex:264,397`):
a finite set `S` dominates `G` iff the bitwise OR of the closed-neighborhood rows indexed by `S`
has entry `true` in every column `v`. -/
theorem isDominatingSet_iff_closedAdjRowOr [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} :
    G.IsDominatingSet (S : Set V) ↔ ∀ v : V, closedAdjRowOr G S v = true := by
  rw [SimpleGraph.isDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [closedAdjRowOr, finset_fold_or_eq_true_iff]
  simp only [Finset.mem_coe, closedAdjBool_eq_true_iff]
  constructor
  · rintro (hv | ⟨u, hu, hadj⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr hadj.symm⟩
  · rintro ⟨u, hu, rfl | hadj⟩
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, hadj.symm⟩

end ClosedNeighborhoods

section PatternFamilies

/-- The `k`-matching pattern graph `M_k` on `Fin (2 * k)` consisting of `k` vertex-disjoint edges
`{2t, 2t + 1}` (`main.tex:212,402`). -/
def matchingPattern (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj i j := i.val / 2 = j.val / 2 ∧ i ≠ j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency characterization for `matchingPattern k`. -/
theorem matchingPattern_adj {k : ℕ} {i j : Fin (2 * k)} :
    (matchingPattern k).Adj i j ↔ i.val / 2 = j.val / 2 ∧ i ≠ j := by
  rfl

/-- Decidable adjacency for `matchingPattern k`. -/
instance instDecidableRelMatchingPatternAdj (k : ℕ) : DecidableRel (matchingPattern k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ matchingPattern_adj

/-- The unique partner of a vertex `i` in `matchingPattern k`. -/
def matchingPartner {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

/-- `matchingPartner` is an involution. -/
@[simp]
theorem matchingPartner_involutive {k : ℕ} (i : Fin (2 * k)) :
    matchingPartner (matchingPartner i) = i := by
  apply Fin.ext
  dsimp [matchingPartner]
  split_ifs <;> omega

/-- A vertex is never its own matching partner. -/
theorem matchingPartner_ne {k : ℕ} (i : Fin (2 * k)) : matchingPartner i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [matchingPartner] at hv
  split_ifs at hv <;> omega

/-- Adjacency in `matchingPattern k` is equality with `matchingPartner`. -/
theorem matchingPattern_adj_iff_eq_partner {k : ℕ} {i j : Fin (2 * k)} :
    (matchingPattern k).Adj i j ↔ j = matchingPartner i := by
  constructor
  · rintro ⟨hdiv, hne⟩
    apply Fin.ext
    dsimp [matchingPartner]
    have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    split_ifs <;> omega
  · rintro rfl
    refine ⟨?_, (matchingPartner_ne i).symm⟩
    dsimp [matchingPartner]
    split_ifs <;> omega

/-- Every vertex in `matchingPattern k` has neighbor finset `{matchingPartner i}`. -/
theorem matchingPattern_neighborFinset {k : ℕ} (i : Fin (2 * k)) :
    (matchingPattern k).neighborFinset i = {matchingPartner i} := by
  ext j
  simp [matchingPattern_adj_iff_eq_partner]

/-- `matchingPattern k` is 1-regular: every vertex has degree 1. -/
theorem matchingPattern_degree {k : ℕ} (i : Fin (2 * k)) :
    (matchingPattern k).degree i = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, matchingPattern_neighborFinset]
  simp

/-- `matchingPattern k` is vertex-transitive: all vertices lie in a single orbit of
`Aut(M_k)` (`main.tex:407`). -/
theorem matchingPattern_vertexTransitive (k : ℕ) (i j : Fin (2 * k)) :
    ∃ φ : matchingPattern k ≃g matchingPattern k, φ i = j := by
  let ei : Fin k := ⟨i.val / 2, by omega⟩
  let ej : Fin k := ⟨j.val / 2, by omega⟩
  let edgePerm : Equiv.Perm (Fin k) := Equiv.swap ei ej
  let flip : Bool := decide (i.val % 2 ≠ j.val % 2)
  let toF (x : Fin (2 * k)) : Fin (2 * k) :=
    let e := edgePerm ⟨x.val / 2, by omega⟩
    let b := if flip then 1 - x.val % 2 else x.val % 2
    ⟨2 * e.val + b, by dsimp [b]; split_ifs <;> omega⟩
  have hinv : Function.Involutive toF := by
    intro x
    apply Fin.ext
    dsimp [toF]
    have he1 : (2 * (edgePerm ⟨x.val / 2, by omega⟩).val +
        if flip then 1 - x.val % 2 else x.val % 2) / 2 =
        (edgePerm ⟨x.val / 2, by omega⟩).val := by
      cases flip <;> dsimp <;> omega
    have he2 : (⟨(2 * (edgePerm ⟨x.val / 2, by omega⟩).val +
        if flip then 1 - x.val % 2 else x.val % 2) / 2, by omega⟩ : Fin k) =
        edgePerm ⟨x.val / 2, by omega⟩ := Fin.ext he1
    rw [he2, Equiv.swap_apply_self]
    cases flip <;> dsimp <;> omega
  let e : Fin (2 * k) ≃ Fin (2 * k) := hinv.toPerm
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro a b
    change (toF a).val / 2 = (toF b).val / 2 ∧ toF a ≠ toF b ↔
      a.val / 2 = b.val / 2 ∧ a ≠ b
    have hdiv (x : Fin (2 * k)) : (toF x).val / 2 = (edgePerm ⟨x.val / 2, by omega⟩).val := by
      dsimp [toF]
      cases flip <;> dsimp <;> omega
    rw [hdiv a, hdiv b, hinv.injective.ne_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hfin : edgePerm ⟨a.val / 2, by omega⟩ = edgePerm ⟨b.val / 2, by omega⟩ := Fin.ext h1
      have hfin' := edgePerm.injective hfin
      exact ⟨congrArg Fin.val hfin', h2⟩
    · rintro ⟨h1, h2⟩
      have hfin : (⟨a.val / 2, by omega⟩ : Fin k) = ⟨b.val / 2, by omega⟩ := Fin.ext h1
      exact ⟨congrArg (fun t : Fin k ↦ (edgePerm t).val) hfin, h2⟩
  · apply Fin.ext
    change (toF i).val = j.val
    dsimp [toF, edgePerm, ei, ej, flip]
    rw [Equiv.swap_apply_left]
    dsimp
    split_ifs with hflip
    · simp only [decide_eq_true_eq] at hflip
      omega
    · simp only [decide_eq_true_eq, not_not] at hflip
      omega

/-- The `k`-cycle pattern graph `C_k` (`main.tex:212,434`), reusing Mathlib's `cycleGraph`. -/
public abbrev cyclePattern (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.cycleGraph k

/-- `cyclePattern k` is vertex-transitive: cyclic rotation maps any vertex `i` to any `j`
(`main.tex:434`). -/
theorem cyclePattern_vertexTransitive (k : ℕ) (i j : Fin k) :
    ∃ φ : cyclePattern k ≃g cyclePattern k, φ i = j := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    let d : Fin (m + 1) := j - i
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.addRight d
    refine ⟨⟨e, ?_⟩, ?_⟩
    · intro a b
      simp only [cyclePattern, SimpleGraph.cycleGraph_adj']
      change ((a + d) - (b + d)).val = 1 ∨ ((b + d) - (a + d)).val = 1 ↔
        (a - b).val = 1 ∨ (b - a).val = 1
      simp only [add_sub_add_right_eq_sub]
    · simp [e, d]

/-- The `k`-path pattern graph `P_k` (`main.tex:212,455`), reusing Mathlib's `pathGraph`. -/
public abbrev pathPattern (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.pathGraph k

/-- Reversal automorphism `i ↦ k - 1 - i` of the `k`-path `P_k` (`main.tex:377,455`). -/
def pathPatternRevIso (k : ℕ) : pathPattern k ≃g pathPattern k where
  toFun i := ⟨k - 1 - i.val, by omega⟩
  invFun i := ⟨k - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)
  map_rel_iff' {i j} := by
    simp only [pathPattern, SimpleGraph.pathGraph_adj]
    dsimp
    omega

/-- Evaluation of `pathPatternRevIso k`. -/
@[simp]
theorem pathPatternRevIso_apply (k : ℕ) (i : Fin k) :
    (pathPatternRevIso k i).val = k - 1 - i.val := by
  rfl

end PatternFamilies

section PartialAssignments

variable {W V : Type*}

/-- A **partial assignment** `σ : V(H) ⇀ V(G)` mapping pattern vertices either to a host vertex
`some v` or to unassigned `none` (`⊥` in `main.tex:283`). -/
public abbrev PartialAssignment (W V : Type*) : Type _ :=
  W → Option V

namespace PartialAssignment

/-- The empty partial assignment setting `σ(u) = ⊥` for all `u` (`main.tex:308`). -/
def empty : PartialAssignment W V :=
  fun _ ↦ none

/-- Evaluate `empty` at any vertex. -/
@[simp]
theorem empty_apply (u : W) : (empty : PartialAssignment W V) u = none := by
  rfl

/-- Update a partial assignment by setting `σ(u) ← v` (`main.tex:350`). -/
def assign [DecidableEq W] (σ : PartialAssignment W V) (u : W) (v : V) : PartialAssignment W V :=
  Function.update σ u (some v)

/-- Revert an assignment by setting `σ(u) ← ⊥` (`main.tex:356`). -/
def unassign [DecidableEq W] (σ : PartialAssignment W V) (u : W) : PartialAssignment W V :=
  Function.update σ u none

/-- Evaluating `assign` at the updated vertex. -/
@[simp]
theorem assign_self [DecidableEq W] (σ : PartialAssignment W V) (u : W) (v : V) :
    (σ.assign u v) u = some v := by
  simp [assign]

/-- Evaluating `assign` at a different vertex. -/
theorem assign_of_ne [DecidableEq W] (σ : PartialAssignment W V) {u u' : W} (h : u' ≠ u) (v : V) :
    (σ.assign u v) u' = σ u' := by
  simp [assign, h]

/-- Reverting `assign` on an initially unassigned vertex restores `σ` (`main.tex:356`). -/
theorem unassign_assign_of_none [DecidableEq W] {σ : PartialAssignment W V} {u : W} (v : V)
    (hu : σ u = none) : (σ.assign u v).unassign u = σ := by
  funext w
  by_cases h : w = u
  · subst h
    simp [unassign, hu]
  · simp [unassign, assign, h]

/-- Domain of assigned pattern vertices. -/
def dom (σ : PartialAssignment W V) : Set W :=
  {u | (σ u).isSome}

/-- Membership in `σ.dom`. -/
theorem mem_dom_iff {σ : PartialAssignment W V} {u : W} :
    u ∈ σ.dom ↔ ∃ v, σ u = some v := by
  simp [dom, Option.isSome_iff_exists]

/-- Image of assigned host vertices. -/
def img (σ : PartialAssignment W V) : Set V :=
  {v | ∃ u, σ u = some v}

/-- Membership in `σ.img`. -/
theorem mem_img_iff {σ : PartialAssignment W V} {v : V} :
    v ∈ σ.img ↔ ∃ u, σ u = some v :=
  Iff.rfl

/-- Finite domain of assigned pattern vertices. -/
def domFinset [Fintype W] (σ : PartialAssignment W V) : Finset W :=
  Finset.univ.filter fun u ↦ (σ u).isSome

/-- Membership in `σ.domFinset`. -/
@[simp]
theorem mem_domFinset_iff [Fintype W] {σ : PartialAssignment W V} {u : W} :
    u ∈ σ.domFinset ↔ (σ u).isSome := by
  simp [domFinset]

/-- Finite image of assigned host vertices. -/
def imgFinset [Fintype W] [DecidableEq V] (σ : PartialAssignment W V) : Finset V :=
  Finset.univ.biUnion fun u ↦ (σ u).toFinset

/-- Membership in `σ.imgFinset`. -/
@[simp]
theorem mem_imgFinset_iff [Fintype W] [DecidableEq V] {σ : PartialAssignment W V} {v : V} :
    v ∈ σ.imgFinset ↔ ∃ u, σ u = some v := by
  simp [imgFinset]

/-- Coercion of `σ.imgFinset` to a set equals `σ.img`. -/
@[simp]
theorem coe_imgFinset [Fintype W] [DecidableEq V] (σ : PartialAssignment W V) :
    (σ.imgFinset : Set V) = σ.img := by
  ext v
  simp [mem_img_iff]

/-- Assigning an unassigned vertex strictly increases the domain size by `1`. -/
theorem card_domFinset_assign [Fintype W] [DecidableEq W] {σ : PartialAssignment W V} {u : W}
    (v : V) (hu : σ u = none) : (σ.assign u v).domFinset.card = σ.domFinset.card + 1 := by
  have hinsert : (σ.assign u v).domFinset = insert u σ.domFinset := by
    ext w
    by_cases h : w = u
    · subst h
      simp [assign]
    · simp [assign, h]
  have hnotmem : u ∉ σ.domFinset := by simp [hu]
  rw [hinsert, Finset.card_insert_of_notMem hnotmem]

/-- A partial assignment is **complete** when every pattern vertex is assigned (`main.tex:339`). -/
def IsComplete (σ : PartialAssignment W V) : Prop :=
  ∀ u : W, (σ u).isSome

/-- Characterization of `IsComplete`. -/
theorem isComplete_iff {σ : PartialAssignment W V} :
    σ.IsComplete ↔ ∀ u : W, (σ u).isSome := by
  rfl

/-- Decidability of `IsComplete` for finite pattern vertex sets. -/
instance instDecidableIsComplete [Fintype W] (σ : PartialAssignment W V) :
    Decidable σ.IsComplete :=
  decidable_of_iff (∀ u : W, (σ u).isSome) isComplete_iff.symm

/-- `σ` is complete iff `σ.domFinset.card = Fintype.card W`. -/
theorem isComplete_iff_card_domFinset [Fintype W] {σ : PartialAssignment W V} :
    σ.IsComplete ↔ σ.domFinset.card = Fintype.card W := by
  rw [isComplete_iff]
  constructor
  · intro h
    have heq : σ.domFinset = Finset.univ := by
      ext u
      simp [h u]
    rw [heq, Finset.card_univ]
  · intro h u
    have heq : σ.domFinset = Finset.univ :=
      Finset.eq_univ_of_card σ.domFinset h
    have : u ∈ σ.domFinset := heq.symm ▸ Finset.mem_univ u
    exact mem_domFinset_iff.1 this

/-- `σ'` extends `σ` if every assignment in `σ` is preserved in `σ'`. -/
def Extends (σ σ' : PartialAssignment W V) : Prop :=
  ∀ u v, σ u = some v → σ' u = some v

/-- Characterization of `Extends`. -/
theorem extends_iff {σ σ' : PartialAssignment W V} :
    σ.Extends σ' ↔ ∀ u v, σ u = some v → σ' u = some v := by
  rfl

/-- `τ : H ↪g G` extends partial assignment `σ` if `τ` agrees with `σ` on all assigned vertices. -/
def ExtendsToEmb {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : PartialAssignment W V) (τ : H ↪g G) : Prop :=
  ∀ u v, σ u = some v → τ u = v

/-- Characterization of `ExtendsToEmb`. -/
theorem extendsToEmb_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : PartialAssignment W V} {τ : H ↪g G} :
    σ.ExtendsToEmb τ ↔ ∀ u v, σ u = some v → τ u = v := by
  rfl

/-- `empty` is extended by every embedding `τ : H ↪g G`. -/
theorem empty_extendsToEmb {G : SimpleGraph V} {H : SimpleGraph W} (τ : H ↪g G) :
    (empty : PartialAssignment W V).ExtendsToEmb τ :=
  fun _ _ h ↦ by simp [empty_apply] at h

/-- `σ.assign u v` is extended by `τ` iff `σ` is extended by `τ` and `τ u = v`
(when `σ u = none`). -/
theorem assign_extendsToEmb_iff [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : PartialAssignment W V} {u : W} {v : V} (hu : σ u = none) (τ : H ↪g G) :
    (σ.assign u v).ExtendsToEmb τ ↔ σ.ExtendsToEmb τ ∧ τ u = v := by
  constructor
  · intro h
    refine ⟨fun w x hwx ↦ ?_, h u v (by simp)⟩
    have hne : w ≠ u := by
      rintro rfl
      rw [hu] at hwx
      cases hwx
    exact h w x (by simp [assign, hne, hwx])
  · rintro ⟨hσ, huv⟩ w x hwx
    by_cases h : w = u
    · subst h
      simp only [assign_self, Option.some.injEq] at hwx
      exact hwx ▸ huv
    · rw [assign_of_ne σ h] at hwx
      exact hσ w x hwx

/-- `σ` is a **valid partial induced embedding** of `H` into `G` if `σ` is injective on its
assigned domain and preserves and reflects adjacency between assigned vertices. -/
def IsPartialEmbedding (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : PartialAssignment W V) : Prop :=
  (∀ u₁ u₂ v, σ u₁ = some v → σ u₂ = some v → u₁ = u₂) ∧
  (∀ u₁ u₂ v₁ v₂, σ u₁ = some v₁ → σ u₂ = some v₂ → (G.Adj v₁ v₂ ↔ H.Adj u₁ u₂))

/-- Characterization of `IsPartialEmbedding`. -/
theorem isPartialEmbedding_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : PartialAssignment W V} :
    σ.IsPartialEmbedding G H ↔
      (∀ u₁ u₂ v, σ u₁ = some v → σ u₂ = some v → u₁ = u₂) ∧
      (∀ u₁ u₂ v₁ v₂, σ u₁ = some v₁ → σ u₂ = some v₂ → (G.Adj v₁ v₂ ↔ H.Adj u₁ u₂)) := by
  rfl

/-- The empty partial assignment is a valid partial embedding. -/
theorem isPartialEmbedding_empty (G : SimpleGraph V) (H : SimpleGraph W) :
    (empty : PartialAssignment W V).IsPartialEmbedding G H :=
  ⟨fun _ _ _ h ↦ by simp [empty_apply] at h, fun _ _ _ _ h ↦ by simp [empty_apply] at h⟩

/-- Characterization of when assigning `σ(u) ← v` (with `σ u = none`) preserves
`IsPartialEmbedding`. -/
theorem isPartialEmbedding_assign_iff [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : PartialAssignment W V} (hσ : σ.IsPartialEmbedding G H) {u : W} (hu : σ u = none)
    (v : V) :
    (σ.assign u v).IsPartialEmbedding G H ↔
      v ∉ σ.img ∧ ∀ u' v', σ u' = some v' → (G.Adj v v' ↔ H.Adj u u') := by
  constructor
  · rintro ⟨hinj, hadj⟩
    refine ⟨?_, fun u' v' h' ↦ ?_⟩
    · rintro ⟨u', hu'⟩
      have hne : u' ≠ u := by
        rintro rfl
        rw [hu] at hu'
        cases hu'
      have heq := hinj u u' v (assign_self σ u v) (by rw [assign_of_ne σ hne]; exact hu')
      exact hne heq.symm
    · have hne : u' ≠ u := by
        rintro rfl
        rw [hu] at h'
        cases h'
      exact hadj u u' v v' (assign_self σ u v) (by rw [assign_of_ne σ hne]; exact h')
  · rintro ⟨hvimg, hvadj⟩
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ w h₁ h₂
      by_cases hu₁ : u₁ = u <;> by_cases hu₂ : u₂ = u
      · exact hu₁.trans hu₂.symm
      · subst hu₁
        simp only [assign_self, Option.some.injEq] at h₁
        rw [assign_of_ne σ hu₂] at h₂
        exact False.elim (hvimg ⟨u₂, h₁ ▸ h₂⟩)
      · subst hu₂
        simp only [assign_self, Option.some.injEq] at h₂
        rw [assign_of_ne σ hu₁] at h₁
        exact False.elim (hvimg ⟨u₁, h₂ ▸ h₁⟩)
      · rw [assign_of_ne σ hu₁] at h₁
        rw [assign_of_ne σ hu₂] at h₂
        exact hσ.1 u₁ u₂ w h₁ h₂
    · intro u₁ u₂ v₁ v₂ h₁ h₂
      by_cases hu₁ : u₁ = u <;> by_cases hu₂ : u₂ = u
      · subst hu₁; subst hu₂
        simp only [assign_self, Option.some.injEq] at h₁ h₂
        subst h₁; subst h₂
        simp
      · subst hu₁
        simp only [assign_self, Option.some.injEq] at h₁
        subst h₁
        rw [assign_of_ne σ hu₂] at h₂
        exact hvadj u₂ v₂ h₂
      · subst hu₂
        simp only [assign_self, Option.some.injEq] at h₂
        subst h₂
        rw [assign_of_ne σ hu₁] at h₁
        simpa [SimpleGraph.adj_comm] using hvadj u₁ v₁ h₁
      · rw [assign_of_ne σ hu₁] at h₁
        rw [assign_of_ne σ hu₂] at h₂
        exact hσ.2 u₁ u₂ v₁ v₂ h₁ h₂

/-- A complete valid partial embedding `σ` defines an induced embedding `H ↪g G`. -/
def toEmbedding {G : SimpleGraph V} {H : SimpleGraph W} {σ : PartialAssignment W V}
    (hcomp : σ.IsComplete) (hemb : σ.IsPartialEmbedding G H) : H ↪g G where
  toFun u := (σ u).get (hcomp u)
  inj' u₁ u₂ h := by
    dsimp at h
    have h₁ : σ u₁ = some ((σ u₁).get (hcomp u₁)) := (Option.some_get (hcomp u₁)).symm
    have h₂ : σ u₂ = some ((σ u₂).get (hcomp u₂)) := (Option.some_get (hcomp u₂)).symm
    exact hemb.1 u₁ u₂ _ h₁ (h ▸ h₂)
  map_rel_iff' {u₁ u₂} := by
    have h₁ : σ u₁ = some ((σ u₁).get (hcomp u₁)) := (Option.some_get (hcomp u₁)).symm
    have h₂ : σ u₂ = some ((σ u₂).get (hcomp u₂)) := (Option.some_get (hcomp u₂)).symm
    exact hemb.2 u₁ u₂ _ _ h₁ h₂

/-- The range of `toEmbedding` equals `σ.img`. -/
@[simp]
theorem range_toEmbedding {G : SimpleGraph V} {H : SimpleGraph W} {σ : PartialAssignment W V}
    (hcomp : σ.IsComplete) (hemb : σ.IsPartialEmbedding G H) :
    Set.range (σ.toEmbedding hcomp hemb) = σ.img := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, (Option.some_get (hcomp u)).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (σ u).get (hcomp u) = v
    simp [hu]

/-- For a valid partial embedding, `σ.imgFinset` has the same cardinality as `σ.domFinset`. -/
theorem card_imgFinset_eq_card_domFinset [Fintype W] [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph W} {σ : PartialAssignment W V} (hemb : σ.IsPartialEmbedding G H) :
    σ.imgFinset.card = σ.domFinset.card := by
  refine Finset.card_bij'
    (fun v hv ↦ Classical.choose (mem_imgFinset_iff.1 hv))
    (fun u hu ↦ (σ u).get (mem_domFinset_iff.1 hu))
    ?_ ?_ ?_ ?_
  · intro v hv
    have h := Classical.choose_spec (mem_imgFinset_iff.1 hv)
    exact mem_domFinset_iff.2 (by simp [h])
  · intro u hu
    exact mem_imgFinset_iff.2 ⟨u, (Option.some_get (mem_domFinset_iff.1 hu)).symm⟩
  · intro v hv
    have h := Classical.choose_spec (mem_imgFinset_iff.1 hv)
    simp [h]
  · intro u hu
    have hu' : σ u = some ((σ u).get (mem_domFinset_iff.1 hu)) :=
      (Option.some_get (mem_domFinset_iff.1 hu)).symm
    have hchoose := Classical.choose_spec (mem_imgFinset_iff.1 (mem_imgFinset_iff.2 ⟨u, hu'⟩))
    exact hemb.1 _ _ _ hchoose hu'

/-- `σ` is **extendable** to a dominating `H`-pattern in `G` if some dominating `H`-pattern
embedding `τ : H ↪g G` agrees with `σ` (`main.tex:362`). -/
def IsExtendable (G : SimpleGraph V) (H : SimpleGraph W) (σ : PartialAssignment W V) : Prop :=
  ∃ τ : H ↪g G, IsDominatingPatternEmb G H τ ∧ σ.ExtendsToEmb τ

/-- Characterization of `IsExtendable`. -/
theorem isExtendable_iff {G : SimpleGraph V} {H : SimpleGraph W} {σ : PartialAssignment W V} :
    σ.IsExtendable G H ↔ ∃ τ : H ↪g G, IsDominatingPatternEmb G H τ ∧ σ.ExtendsToEmb τ := by
  rfl

/-- Every extendable partial assignment is a valid partial embedding. -/
theorem IsExtendable.isPartialEmbedding {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : PartialAssignment W V} (h : σ.IsExtendable G H) : σ.IsPartialEmbedding G H := by
  obtain ⟨τ, -, hτ⟩ := h
  refine ⟨fun u₁ u₂ v h₁ h₂ ↦ τ.injective ((hτ u₁ v h₁).trans (hτ u₂ v h₂).symm),
    fun u₁ u₂ v₁ v₂ h₁ h₂ ↦ ?_⟩
  rw [← hτ u₁ v₁ h₁, ← hτ u₂ v₂ h₂]
  exact τ.map_rel_iff

/-- `empty` is extendable iff `HasDominatingPattern G H`. -/
theorem isExtendable_empty_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (empty : PartialAssignment W V).IsExtendable G H ↔ HasDominatingPattern G H := by
  rw [hasDominatingPattern_iff_exists_emb, IsExtendable]
  exact ⟨fun ⟨τ, hτ, _⟩ ↦ ⟨τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ, hτ, empty_extendsToEmb τ⟩⟩

end PartialAssignment

end PartialAssignments

end Papers.arxiv_2510_12232
