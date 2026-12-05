module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Bertram
   Ludäscher, Shawn Bowers, "Logica-TGD: Transforming Graph Databases Logically",
   arXiv:2503.00568, https://arxiv.org/abs/2503.00568. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.FixedPoints
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Graph Condensation and Taxonomic Tree Inference in Logica-TGD (§3.7, §3.8)

This module formalizes the remaining two graph-transformation programs from Section 3 of
*Logica-TGD: Transforming Graph Databases Logically* (`arXiv:2503.00568`):

1. **Graph condensation** (§3.7, `main.tex:606-625`): collapsing strongly connected components
   (SCCs) to their minimal node IDs via `CC(x) Min= x`, `CC(x) Min= y :- TC(x, y), TC(y, x)`, and
   `ECC(CC(x), CC(y)) distinct :- E(x, y), CC(x) != CC(y)` (Tarjan 1972).
2. **Taxonomic tree inference** (§3.8, `main.tex:675-691`): iteratively collecting ancestor edges
   above a seed set `ItemOfInterest` along `SuperTaxon`, together with root-counting termination
   analysis.

## Main definitions

* `Papers.arxiv_2503_00568.SameSCC` and `sccSetoid`: mutual reachability equivalence relation.
* `Papers.arxiv_2503_00568.compId`: Logica component ID `CC(x)` assigning each vertex the minimum
  node ID in its SCC.
* `Papers.arxiv_2503_00568.condensationDigraph` and `quotientCondensation`: Logica's condensed
  graph `ECC` and the canonical quotient condensation on `Quotient (sccSetoid G)`.
* `Papers.arxiv_2503_00568.taxonStep` and `taxonEdges`: monotone ancestor-edge inference operator
  and its `k`-step iterates (`main.tex:683-686`).
* `Papers.arxiv_2503_00568.taxonRoots` and `rootIncidentEdges`: distinct roots vs. root-incident
  edges (`main.tex:687`).

## Main results

* `Papers.arxiv_2503_00568.sameSCC_iff_eq_or_transGen` and `compId_eq_iff_sameSCC`: exact
  equivalence of `CC(x) = CC(y)` with strong connectivity.
* `Papers.arxiv_2503_00568.condensationDigraph_acyclic`: the condensed graph `ECC` is a DAG.
* `Papers.arxiv_2503_00568.reflTransGen_condensationDigraph_iff` and
  `transGen_condensationDigraph_iff`: condensation preserves reachability between components.
* `Papers.arxiv_2503_00568.sccQuotientEquivCompReps_adj_iff`: graph isomorphism between the
  canonical SCC quotient condensation and Logica's minimal-ID condensation.
* `Papers.arxiv_2503_00568.mem_taxonEdges_succ_iff` and `lfp_taxonStep_eq`: exact `k`-step and
  least-fixpoint characterizations of taxonomic ancestor inference.
* `Papers.arxiv_2503_00568.taxonRoots_eq_singleton_of_common_maximal_ancestor`: unique-root
  theorem for functional taxonomies with a common maximal ancestor.
* `Papers.arxiv_2503_00568.counterexample_rootIncidentEdges_card_two`: on a 2-species binary
  taxonomy sharing one root, `taxonRoots` has cardinality `1` whereas `rootIncidentEdges`
  (`NumRoots() += 1 :- E(x, y), ~E(z, x)`) has cardinality `2`.
-/

public section

namespace Papers.arxiv_2503_00568

section GraphCondensation

variable {V : Type*}

/-- Strong connectivity (mutual reachability) in a directed graph `G` (§3.7, `main.tex:608`). -/
def SameSCC (G : Digraph V) (x y : V) : Prop :=
  Relation.ReflTransGen G.Adj x y ∧ Relation.ReflTransGen G.Adj y x

/-- Exact match with Logica's two `CC` rules (`main.tex:619-620`): `SameSCC G x y` holds iff
`x = y` or both `TC(x, y)` and `TC(y, x)` hold. -/
theorem sameSCC_iff_eq_or_transGen (G : Digraph V) (x y : V) :
    SameSCC G x y ↔ x = y ∨ (Relation.TransGen G.Adj x y ∧ Relation.TransGen G.Adj y x) := by
  unfold SameSCC
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro ⟨rfl | hxy, h2⟩
    · exact Or.inl rfl
    · rcases h2 with rfl | hyx
      · exact Or.inl rfl
      · exact Or.inr ⟨hxy, hyx⟩
  · rintro (rfl | ⟨hxy, hyx⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr hxy, Or.inr hyx⟩

/-- Reflexivity of `SameSCC`. -/
theorem sameSCC_refl (G : Digraph V) (x : V) : SameSCC G x x :=
  ⟨.refl, .refl⟩

/-- Symmetry of `SameSCC`. -/
theorem sameSCC_symm {G : Digraph V} {x y : V} (h : SameSCC G x y) : SameSCC G y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SameSCC`. -/
theorem sameSCC_trans {G : Digraph V} {x y z : V} (h₁ : SameSCC G x y) (h₂ : SameSCC G y z) :
    SameSCC G x z :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Equivalence relation (`Setoid`) partitioning `V` into strongly connected components. -/
def sccSetoid (G : Digraph V) : Setoid V where
  r := SameSCC G
  iseqv := ⟨sameSCC_refl G, fun h => sameSCC_symm h, fun h₁ h₂ => sameSCC_trans h₁ h₂⟩

private noncomputable def sccFinset [Fintype V] (G : Digraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y =>
    y = x ∨ (Relation.TransGen G.Adj x y ∧ Relation.TransGen G.Adj y x)

private theorem mem_sccFinset_iff [Fintype V] (G : Digraph V) (x y : V) :
    y ∈ sccFinset G x ↔ SameSCC G x y := by
  classical
  unfold sccFinset
  rw [Finset.mem_filter, sameSCC_iff_eq_or_transGen]
  simp only [Finset.mem_univ, true_and, eq_comm]

private theorem sccFinset_nonempty [Fintype V] (G : Digraph V) (x : V) :
    (sccFinset G x).Nonempty :=
  ⟨x, (mem_sccFinset_iff G x x).2 (sameSCC_refl G x)⟩

/-- Component representative `CC(x)` (`main.tex:619-620`): the minimal node ID in the strongly
connected component of `x`. -/
noncomputable def compId [Fintype V] [LinearOrder V] (G : Digraph V) (x : V) : V :=
  (sccFinset G x).min' (sccFinset_nonempty G x)

/-- Every vertex is strongly connected to its component ID `compId G x`. -/
theorem sameSCC_compId [Fintype V] [LinearOrder V] (G : Digraph V) (x : V) :
    SameSCC G x (compId G x) :=
  (mem_sccFinset_iff G x (compId G x)).1 (Finset.min'_mem _ _)

/-- `compId G x` is the minimum node ID in `x`'s strongly connected component (`main.tex:617-620`).
-/
theorem compId_le_of_sameSCC [Fintype V] [LinearOrder V] {G : Digraph V} {x y : V}
    (h : SameSCC G x y) :
    compId G x ≤ y :=
  Finset.min'_le _ _ ((mem_sccFinset_iff G x y).2 h)

/-- Two vertices receive the same Logica component ID iff they lie in the same SCC. -/
theorem compId_eq_iff_sameSCC [Fintype V] [LinearOrder V] (G : Digraph V) (x y : V) :
    compId G x = compId G y ↔ SameSCC G x y := by
  constructor
  · intro heq
    have hx := sameSCC_compId G x
    have hy := sameSCC_compId G y
    rw [heq] at hx
    exact sameSCC_trans hx (sameSCC_symm hy)
  · intro hxy
    apply le_antisymm
    · exact compId_le_of_sameSCC (sameSCC_trans hxy (sameSCC_compId G y))
    · exact compId_le_of_sameSCC (sameSCC_trans (sameSCC_symm hxy) (sameSCC_compId G x))

/-- `compId G` is idempotent on vertices. -/
@[simp]
theorem compId_idempotent [Fintype V] [LinearOrder V] (G : Digraph V) (x : V) :
    compId G (compId G x) = compId G x :=
  (compId_eq_iff_sameSCC G (compId G x) x).2 (sameSCC_symm (sameSCC_compId G x))

/-- Logica's condensation graph `ECC` (`main.tex:622-623`):
`ECC(CC(x), CC(y)) distinct :- E(x, y), CC(x) != CC(y)`. -/
def condensationDigraph [Fintype V] [LinearOrder V] (G : Digraph V) : Digraph V where
  Adj c₁ c₂ := ∃ x y, G.Adj x y ∧ compId G x = c₁ ∧ compId G y = c₂ ∧ c₁ ≠ c₂

/-- Adjacency characterization of `condensationDigraph`. -/
theorem condensationDigraph_adj_iff [Fintype V] [LinearOrder V] (G : Digraph V) (c₁ c₂ : V) :
    (condensationDigraph G).Adj c₁ c₂ ↔
      ∃ x y, G.Adj x y ∧ compId G x = c₁ ∧ compId G y = c₂ ∧ c₁ ≠ c₂ := by
  rfl

private theorem reflTransGen_of_condensation_reflTransGen [Fintype V] [LinearOrder V]
    {G : Digraph V} {c₁ c₂ : V} (h : Relation.ReflTransGen (condensationDigraph G).Adj c₁ c₂) :
    c₁ = c₂ ∨ Relation.ReflTransGen G.Adj c₁ c₂ := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨x, y, hxy, hx, hy, _⟩
    have hbx : Relation.ReflTransGen G.Adj b x := by
      have hs := sameSCC_compId G x
      rw [hx] at hs
      exact hs.2
    have hyc : Relation.ReflTransGen G.Adj y c := by
      have hs := sameSCC_compId G y
      rw [hy] at hs
      exact hs.1
    have hbc_reach : Relation.ReflTransGen G.Adj b c :=
      (hbx.trans (.single hxy)).trans hyc
    rcases ih with rfl | hcb
    · exact Or.inr hbc_reach
    · exact Or.inr (hcb.trans hbc_reach)

/-- Reachability preservation (§3.7, `main.tex:608`, `670`): `compId G x` reaches `compId G y` in
`condensationDigraph G` iff `x` reaches `y` in `G`. -/
theorem reflTransGen_condensationDigraph_iff [Fintype V] [LinearOrder V] (G : Digraph V) (x y : V) :
    Relation.ReflTransGen (condensationDigraph G).Adj (compId G x) (compId G y) ↔
      Relation.ReflTransGen G.Adj x y := by
  constructor
  · intro h
    rcases reflTransGen_of_condensation_reflTransGen h with heq | hreach
    · exact ((compId_eq_iff_sameSCC G x y).1 heq).1
    · exact ((sameSCC_compId G x).1.trans hreach).trans (sameSCC_compId G y).2
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases heq : compId G b = compId G c
      · rwa [← heq]
      · exact ih.tail ⟨b, c, hbc, rfl, rfl, heq⟩

/-- Acyclicity of the condensation graph (Tarjan 1972, §3.7): `condensationDigraph G` is a DAG. -/
theorem condensationDigraph_acyclic [Fintype V] [LinearOrder V] (G : Digraph V) :
    Relation.Acyclic (condensationDigraph G).Adj := by
  refine ⟨fun c hc => ?_⟩
  cases hc with
  | single hcc =>
    rcases hcc with ⟨_, _, _, _, _, hne⟩
    exact hne rfl
  | @tail b _ hcb hbc =>
    rcases hbc with ⟨x, y, hxy, hx, hy, hne⟩
    have hreach_yx : Relation.ReflTransGen G.Adj y x := by
      have hcb_refl :
          Relation.ReflTransGen (condensationDigraph G).Adj (compId G y) (compId G x) := by
        rw [hx, hy]
        exact hcb.to_reflTransGen
      exact (reflTransGen_condensationDigraph_iff G y x).1 hcb_refl
    have hsame : SameSCC G x y := ⟨.single hxy, hreach_yx⟩
    have heq : compId G x = compId G y := (compId_eq_iff_sameSCC G x y).2 hsame
    exact hne (hx.symm.trans (heq.trans hy))

/-- Strict inter-SCC reachability preservation: for vertices in distinct SCCs, non-reflexive
reachability in `condensationDigraph G` coincides with non-reflexive reachability in `G`. -/
theorem transGen_condensationDigraph_iff [Fintype V] [LinearOrder V] (G : Digraph V) {x y : V}
    (hne : compId G x ≠ compId G y) :
    Relation.TransGen (condensationDigraph G).Adj (compId G x) (compId G y) ↔
      Relation.TransGen G.Adj x y := by
  have hxy_ne : x ≠ y := fun h => hne (congrArg (compId G) h)
  have h1 := reflTransGen_condensationDigraph_iff G x y
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen] at h1
  constructor
  · intro h
    rcases h1.1 (Or.inr h) with hxy | hpos
    · exact False.elim (hxy_ne hxy.symm)
    · exact hpos
  · intro h
    rcases h1.2 (Or.inr h) with heq | hpos
    · exact False.elim (hne heq.symm)
    · exact hpos

/-- Canonical quotient condensation graph on `Quotient (sccSetoid G)`. -/
def quotientCondensation (G : Digraph V) : Digraph (Quotient (sccSetoid G)) where
  Adj q₁ q₂ :=
    ∃ x y, G.Adj x y ∧
      Quotient.mk (sccSetoid G) x = q₁ ∧ Quotient.mk (sccSetoid G) y = q₂ ∧ q₁ ≠ q₂

/-- Canonical bijection between `Quotient (sccSetoid G)` and the image `Set.range (compId G)` of
Logica's minimal-ID representatives. -/
noncomputable def sccQuotientEquivCompReps [Fintype V] [LinearOrder V] (G : Digraph V) :
    Quotient (sccSetoid G) ≃ Set.range (compId G) where
  toFun := Quotient.lift (fun x => ⟨compId G x, x, rfl⟩) fun _ _ h =>
    Subtype.ext ((compId_eq_iff_sameSCC G _ _).2 h)
  invFun c := Quotient.mk (sccSetoid G) c.1
  left_inv q := by
    induction q using Quotient.ind with
    | _ x =>
      exact Quotient.sound (sameSCC_symm (sameSCC_compId G x))
  right_inv c := by
    rcases c with ⟨c, x, rfl⟩
    apply Subtype.ext
    exact compId_idempotent G x

/-- Graph isomorphism between `quotientCondensation G` and the induced condensation on
`Set.range (compId G)` (§3.7). -/
theorem sccQuotientEquivCompReps_adj_iff [Fintype V] [LinearOrder V] (G : Digraph V)
    (q₁ q₂ : Quotient (sccSetoid G)) :
    (condensationDigraph G).Adj
        (sccQuotientEquivCompReps G q₁).1 (sccQuotientEquivCompReps G q₂).1 ↔
      (quotientCondensation G).Adj q₁ q₂ := by
  induction q₁ using Quotient.ind with
  | _ u =>
    induction q₂ using Quotient.ind with
    | _ v =>
      change (condensationDigraph G).Adj (compId G u) (compId G v) ↔
        (quotientCondensation G).Adj (Quotient.mk (sccSetoid G) u) (Quotient.mk (sccSetoid G) v)
      constructor
      · rintro ⟨x, y, hxy, hx, hy, hne⟩
        refine ⟨x, y, hxy, Quotient.sound ((compId_eq_iff_sameSCC G x u).1 hx),
          Quotient.sound ((compId_eq_iff_sameSCC G y v).1 hy), ?_⟩
        intro hq
        exact hne ((compId_eq_iff_sameSCC G u v).2 (Quotient.exact hq))
      · rintro ⟨x, y, hxy, hx, hy, hne⟩
        have hxu : compId G x = compId G u := (compId_eq_iff_sameSCC G x u).2 (Quotient.exact hx)
        have hyv : compId G y = compId G v := (compId_eq_iff_sameSCC G y v).2 (Quotient.exact hy)
        refine ⟨x, y, hxy, hxu, hyv, ?_⟩
        intro heq
        exact hne (Quotient.sound ((compId_eq_iff_sameSCC G u v).1 heq))

end GraphCondensation

section TaxonomicTree

variable {V : Type*}

/-- One recursive round of Logica's taxonomic-tree program (§3.8, `main.tex:683-686`):
`E(x, item) distinct :- SuperTaxon(item, x), ItemOfInterest(item) | E(item)`.
Here `S.Adj child parent` represents `SuperTaxon(child, parent)` and `E` stores ancestor-to-child
edges `(parent, child)`. -/
def taxonStep (S : Digraph V) (items : Set V) : Set (V × V) →o Set (V × V) where
  toFun E := {e | S.Adj e.2 e.1 ∧ (e.2 ∈ items ∨ ∃ d, (e.2, d) ∈ E)}
  monotone' _ _ hE _ he := by
    refine ⟨he.1, ?_⟩
    rcases he.2 with h | ⟨d, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨d, hE hd⟩

/-- Membership characterization of `taxonStep`. -/
theorem mem_taxonStep_iff (S : Digraph V) (items : Set V) (E : Set (V × V)) (p c : V) :
    (p, c) ∈ taxonStep S items E ↔ S.Adj c p ∧ (c ∈ items ∨ ∃ d, (c, d) ∈ E) := by
  rfl

/-- Ancestor edges accumulated after `k` iterations of `taxonStep S items` from `⊥`. -/
def taxonEdges (S : Digraph V) (items : Set V) (k : ℕ) : Set (V × V) :=
  ((taxonStep S items)^[k]) ⊥

/-- Exact `(k + 1)`-step characterization of `taxonEdges` (§3.8): `(p, c)` has been added by round
`k + 1` iff `SuperTaxon(c, p)` holds and `c` is reachable upward from some item of interest in at
most `k` `SuperTaxon` steps. -/
theorem mem_taxonEdges_succ_iff (S : Digraph V) (items : Set V) (k : ℕ) (p c : V) :
    (p, c) ∈ taxonEdges S items (k + 1) ↔
      S.Adj c p ∧ ∃ s ∈ items, Relation.RelatesWithinSteps S.Adj s c k := by
  induction k generalizing p c with
  | zero =>
    change (p, c) ∈ taxonStep S items ⊥ ↔ _
    rw [mem_taxonStep_iff]
    simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, exists_false, or_false,
      Relation.RelatesWithinSteps.zero_iff]
    constructor
    · rintro ⟨hcp, hc⟩
      exact ⟨hcp, c, hc, rfl⟩
    · rintro ⟨hcp, s, hs, rfl⟩
      exact ⟨hcp, hs⟩
  | succ k ih =>
    have hstep_eq : taxonEdges S items (k + 2) = taxonStep S items (taxonEdges S items (k + 1)) :=
      Function.iterate_succ_apply' (taxonStep S items) (k + 1) ⊥
    rw [hstep_eq, mem_taxonStep_iff]
    constructor
    · rintro ⟨hcp, hc | ⟨d, hd⟩⟩
      · exact ⟨hcp, c, hc, 0, Nat.zero_le _, .refl c⟩
      · rw [ih] at hd
        rcases hd with ⟨hdc, s, hs, m, hm, hstep⟩
        exact ⟨hcp, s, hs, m + 1, Nat.succ_le_succ hm, .tail s d c m hstep hdc⟩
    · rintro ⟨hcp, s, hs, m, hm, hstep⟩
      refine ⟨hcp, ?_⟩
      cases m with
      | zero =>
        rw [Relation.RelatesInSteps.zero_iff] at hstep
        subst hstep
        exact Or.inl hs
      | succ n =>
        rw [Relation.RelatesInSteps.succ_iff] at hstep
        rcases hstep with ⟨d, hsd, hdc⟩
        refine Or.inr ⟨d, (ih c d).2 ⟨hdc, s, hs, n, Nat.le_of_succ_le_succ hm, hsd⟩⟩

/-- Least fixed point of `taxonStep S items` equals the full ancestor-edge subgraph above `items`.
-/
theorem lfp_taxonStep_eq (S : Digraph V) (items : Set V) :
    (taxonStep S items).lfp =
      {e | S.Adj e.2 e.1 ∧ ∃ s ∈ items, Relation.ReflTransGen S.Adj s e.2} := by
  apply le_antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro ⟨p, c⟩ ⟨hcp, hc | ⟨d, hdc, s, hs, hsd⟩⟩
    · exact ⟨hcp, c, hc, .refl⟩
    · exact ⟨hcp, s, hs, hsd.tail hdc⟩
  · rintro ⟨p, c⟩ ⟨hcp, s, hs, hreach⟩
    have hfix : taxonStep S items (taxonStep S items).lfp = (taxonStep S items).lfp :=
      (taxonStep S items).map_lfp
    have hmem_of : ∀ {x : V}, Relation.ReflTransGen S.Adj s x →
        ∀ {q : V}, S.Adj x q → (q, x) ∈ (taxonStep S items).lfp := by
      intro x hx
      induction hx with
      | refl =>
        intro q hsq
        rw [← hfix]
        exact ⟨hsq, Or.inl hs⟩
      | @tail a b _ hab ih =>
        intro q hbq
        rw [← hfix]
        exact ⟨hbq, Or.inr ⟨a, ih hab⟩⟩
    exact hmem_of hreach hcp

/-- Finite convergence of `taxonEdges` via `OrderHom.iterate_card_bot_eq_lfp`. -/
theorem iterate_card_taxonStep_eq [Fintype V] (S : Digraph V) (items : Set V) :
    taxonEdges S items (Fintype.card (V × V)) =
      {e | S.Adj e.2 e.1 ∧ ∃ s ∈ items, Relation.ReflTransGen S.Adj s e.2} := by
  unfold taxonEdges
  rw [OrderHom.iterate_card_bot_eq_lfp, lfp_taxonStep_eq]

/-- Set of distinct root vertices of an ancestor-edge relation `E` (sources of `E` with no
incoming edge in `E`). -/
def taxonRoots (E : Set (V × V)) : Set V :=
  {x | (∃ y, (x, y) ∈ E) ∧ ¬ ∃ z, (z, x) ∈ E}

/-- Set of root-incident edges `(x, y) ∈ E` with no incoming edge `(z, x) ∈ E`, matching the body
`E(x, y), ~E(z, x)` of `NumRoots() += 1 :- E(x, y), ~E(z, x)` (`main.tex:687`). -/
def rootIncidentEdges (E : Set (V × V)) : Set (V × V) :=
  {e ∈ E | ¬ ∃ z, (z, e.1) ∈ E}

private theorem reflTransGen_of_functional_of_normal {S : Digraph V}
    (hfunc : ∀ c p₁ p₂, S.Adj c p₁ → S.Adj c p₂ → p₁ = p₂)
    {r : V} (hr : Relation.Normal S.Adj r) {s x : V}
    (hsx : Relation.ReflTransGen S.Adj s x) (hsr : Relation.ReflTransGen S.Adj s r) :
    Relation.ReflTransGen S.Adj x r := by
  induction hsx using Relation.ReflTransGen.head_induction_on with
  | refl => exact hsr
  | @head a b hab hbx ih =>
    rcases Relation.ReflTransGen.cases_head hsr with rfl | ⟨b', hab', hb'r⟩
    · exact False.elim (hr ⟨b, hab⟩)
    · have hbb' : b' = b := hfunc a b' b hab' hab
      subst hbb'
      exact ih hb'r

/-- Unique-root theorem for functional taxonomies (§3.8): if `SuperTaxon` is functional (each
taxon has at most one direct parent), `r` is a maximal ancestor reachable from every item of
interest, and at least one item has a parent, then `taxonRoots (taxonStep S items).lfp = {r}` (so
the distinct-root count is `1`). -/
theorem taxonRoots_eq_singleton_of_common_maximal_ancestor {S : Digraph V}
    (hfunc : ∀ c p₁ p₂, S.Adj c p₁ → S.Adj c p₂ → p₁ = p₂)
    {items : Set V} {r : V} (hr : Relation.Normal S.Adj r)
    (hanc : ∀ s ∈ items, Relation.ReflTransGen S.Adj s r)
    (hstep : ∃ s ∈ items, ∃ p, S.Adj s p) :
    taxonRoots (taxonStep S items).lfp = {r} := by
  rw [lfp_taxonStep_eq]
  ext x
  simp only [taxonRoots, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, hyx, s, hs, hsy⟩, hno⟩
    have hsx : Relation.ReflTransGen S.Adj s x := hsy.tail hyx
    have hxr : Relation.ReflTransGen S.Adj x r :=
      reflTransGen_of_functional_of_normal hfunc hr hsx (hanc s hs)
    rcases Relation.ReflTransGen.cases_head hxr with rfl | ⟨z, hxz, _⟩
    · rfl
    · exact False.elim (hno ⟨z, hxz, s, hs, hsx⟩)
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rcases hstep with ⟨s, hs, p, hsp⟩
      have hsr : Relation.ReflTransGen S.Adj s x := hanc s hs
      rcases Relation.ReflTransGen.cases_tail hsr with rfl | ⟨c, hsc, hcr⟩
      · exact False.elim (hr ⟨p, hsp⟩)
      · exact ⟨c, hcr, s, hs, hsc⟩
    · rintro ⟨z, hrz, _⟩
      exact hr ⟨z, hrz⟩

end TaxonomicTree

section WitnessesAndCounterexample

/-- 5-vertex digraph with two nontrivial SCCs `{0, 1}` (`0 ↔ 1`) and `{2, 3, 4}` (`2 → 3 → 4 → 2`)
connected by the inter-component edge `1 → 4`. -/
def twoSCCGraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 1 ∧ v = 4)

private theorem twoSCCGraph_not_reach_2_to_01 :
    ∀ u : Fin 5, u = 2 ∨ u = 3 ∨ u = 4 →
      ∀ v : Fin 5, Relation.ReflTransGen twoSCCGraph.Adj u v → v = 2 ∨ v = 3 ∨ v = 4 := by
  intro u hu v h
  induction h with
  | refl => exact hu
  | @tail a b _ hab ih =>
    rcases ih with rfl | rfl | rfl
    all_goals
      rcases hab with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      all_goals try exact absurd h (by decide)
      decide

/-- Non-degenerate witness for §3.7 on `twoSCCGraph`: `compId` assigns `0` to `{0, 1}` and `2` to
`{2, 3, 4}`, and `condensationDigraph twoSCCGraph` is the acyclic 1-edge DAG `0 → 2`. -/
theorem witness_condensation_twoSCCGraph :
    compId twoSCCGraph 0 = 0 ∧
      compId twoSCCGraph 1 = 0 ∧
      compId twoSCCGraph 2 = 2 ∧
      compId twoSCCGraph 3 = 2 ∧
      compId twoSCCGraph 4 = 2 ∧
      (condensationDigraph twoSCCGraph).Adj 0 2 ∧
      Relation.Acyclic (condensationDigraph twoSCCGraph).Adj := by
  have h01 : SameSCC twoSCCGraph 0 1 :=
    ⟨.single (Or.inl ⟨rfl, rfl⟩), .single (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have h23 : SameSCC twoSCCGraph 2 3 :=
    ⟨.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      .tail (.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
  have h34 : SameSCC twoSCCGraph 3 4 :=
    ⟨.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      .tail (.single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have h24 : SameSCC twoSCCGraph 2 4 := sameSCC_trans h23 h34
  have hc0 : compId twoSCCGraph 0 = 0 :=
    le_antisymm (compId_le_of_sameSCC (sameSCC_refl twoSCCGraph 0)) (Fin.zero_le _)
  have hc1 : compId twoSCCGraph 1 = 0 :=
    ((compId_eq_iff_sameSCC twoSCCGraph 1 0).2 (sameSCC_symm h01)).trans hc0
  have hc2 : compId twoSCCGraph 2 = 2 := by
    apply le_antisymm (compId_le_of_sameSCC (sameSCC_refl twoSCCGraph 2))
    have hmem := twoSCCGraph_not_reach_2_to_01 2 (Or.inl rfl) (compId twoSCCGraph 2)
      (sameSCC_compId twoSCCGraph 2).1
    rcases hmem with h | h | h <;> rw [h] <;> decide
  have hc3 : compId twoSCCGraph 3 = 2 :=
    ((compId_eq_iff_sameSCC twoSCCGraph 3 2).2 (sameSCC_symm h23)).trans hc2
  have hc4 : compId twoSCCGraph 4 = 2 :=
    ((compId_eq_iff_sameSCC twoSCCGraph 4 2).2 (sameSCC_symm h24)).trans hc2
  refine ⟨hc0, hc1, hc2, hc3, hc4, ?_, condensationDigraph_acyclic twoSCCGraph⟩
  exact ⟨1, 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), hc1, hc4, by decide⟩

/-- 3-node binary taxonomy (`SuperTaxon(0, 2)` and `SuperTaxon(1, 2)`) where species `0` and `1`
share a single common ancestor `2`. -/
def binaryTaxonGraph : Digraph (Fin 3) where
  Adj c p := (c = 0 ∧ p = 2) ∨ (c = 1 ∧ p = 2)

/-- Formalization Note counterexample (`main.tex:687-689`): on the 2-species taxonomy `0 → 2 ← 1`
with `items = {0, 1}`, round `1` reaches the unique common ancestor `2` (`taxonRoots = {2}`,
cardinality `1`), whereas the literal rule `NumRoots() += 1 :- E(x, y), ~E(z, x)` sums over the
two root-incident edges `(2, 0)` and `(2, 1)` (`rootIncidentEdges.ncard = 2 ≠ 1`). -/
theorem counterexample_rootIncidentEdges_card_two :
    taxonEdges binaryTaxonGraph {0, 1} 1 = {(2, 0), (2, 1)} ∧
      taxonRoots (taxonEdges binaryTaxonGraph {0, 1} 1) = {2} ∧
      (taxonRoots (taxonEdges binaryTaxonGraph {0, 1} 1)).ncard = 1 ∧
      (rootIncidentEdges (taxonEdges binaryTaxonGraph {0, 1} 1)).ncard = 2 := by
  have hE : taxonEdges binaryTaxonGraph {0, 1} 1 = {(2, 0), (2, 1)} := by
    ext ⟨p, c⟩
    rw [mem_taxonEdges_succ_iff]
    simp only [Relation.RelatesWithinSteps.zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hcp, s, hs, rfl⟩
      rcases hcp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, 0, Or.inl rfl, rfl⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, 1, Or.inr rfl, rfl⟩
  have hroots : taxonRoots (taxonEdges binaryTaxonGraph {0, 1} 1) = {2} := by
    rw [hE]
    ext x
    simp only [taxonRoots, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨y, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩, _⟩ <;> rfl
    · rintro rfl
      refine ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨z, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact absurd h (by decide)
  have hinc : rootIncidentEdges (taxonEdges binaryTaxonGraph {0, 1} 1) = {(2, 0), (2, 1)} := by
    rw [hE]
    ext ⟨p, c⟩
    simp only [rootIncidentEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rintro ⟨z, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> exact absurd h2 (by decide)
  refine ⟨hE, hroots, ?_, ?_⟩
  · rw [hroots, Set.ncard_singleton]
  · rw [hinc, Set.ncard_pair]
    decide

/-- 4-node 2-level functional taxonomy (`0 → 2`, `1 → 2`, `2 → 3`) exercising recursive upward
chaining (`E(item)`) through intermediate ancestor `2` to unique maximal root `3`. -/
def twoLevelTaxonGraph : Digraph (Fin 4) where
  Adj c p := (c = 0 ∧ p = 2) ∨ (c = 1 ∧ p = 2) ∨ (c = 2 ∧ p = 3)

/-- Non-degenerate joint-hypothesis witness for `taxonRoots_eq_singleton_of_common_maximal_ancestor`
on the 2-level taxonomy `0 → 2 → 3`, `1 → 2 → 3` with `items = {0, 1}`. -/
theorem witness_taxonRoots_twoLevelTree :
    (∀ c p₁ p₂ : Fin 4, twoLevelTaxonGraph.Adj c p₁ → twoLevelTaxonGraph.Adj c p₂ → p₁ = p₂) ∧
      Relation.Normal twoLevelTaxonGraph.Adj 3 ∧
      (∀ s ∈ ({0, 1} : Set (Fin 4)), Relation.ReflTransGen twoLevelTaxonGraph.Adj s 3) ∧
      taxonRoots (taxonStep twoLevelTaxonGraph {0, 1}).lfp = {3} := by
  have hfunc : ∀ c p₁ p₂ : Fin 4,
      twoLevelTaxonGraph.Adj c p₁ → twoLevelTaxonGraph.Adj c p₂ → p₁ = p₂ := by
    intro c p₁ p₂ h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    all_goals first | rfl | exact absurd h (by decide)
  have hr : Relation.Normal twoLevelTaxonGraph.Adj 3 := by
    rintro ⟨p, hp⟩
    rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hanc : ∀ s ∈ ({0, 1} : Set (Fin 4)), Relation.ReflTransGen twoLevelTaxonGraph.Adj s 3 := by
    intro s hs
    rcases hs with rfl | rfl
    · exact .tail (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact .tail (.single (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hstep : ∃ s ∈ ({0, 1} : Set (Fin 4)), ∃ p, twoLevelTaxonGraph.Adj s p :=
    ⟨0, Or.inl rfl, 2, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨hfunc, hr, hanc,
    taxonRoots_eq_singleton_of_common_maximal_ancestor hfunc hr hanc hstep⟩

end WitnessesAndCounterexample

end Papers.arxiv_2503_00568
