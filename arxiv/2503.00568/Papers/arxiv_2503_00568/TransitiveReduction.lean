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
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.FixedPoints
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Transitive Closure and Transitive Reduction of DAGs (§3.5)

This module formalizes the transitive closure and transitive reduction Logica program from
Subsection 3.5 of *Logica-TGD: Transforming Graph Databases Logically* (`arXiv:2503.00568`,
`main.tex:532-548`):

```
TC(x, y) distinct :- E(x, y);
TC(x, y) distinct :- TC(x, z), TC(z, y);
TR(x, y) :- E(x, y), ~(E(x, z), TC(z, y));
```

and proves Aho–Garey–Ullman's theorem (`main.tex:535-536`) that for finite directed acyclic graphs
(DAGs), `TR` preserves reachability and coincides with the unique minimum equivalent subgraph
(having the strictly fewest edges among all graphs with the same reachability).

## Main definitions

* `Papers.arxiv_2503_00568.tcStep`: monotone transitive-closure operator from Rules 1–2
  (`main.tex:540-542`).
* `Papers.arxiv_2503_00568.transitiveReduction`: the transitive reduction digraph `TR` from
  Rule 3 (`main.tex:544`).
* `Papers.arxiv_2503_00568.edgeCount`: number of directed edges in a finite digraph.

## Main results

* `Papers.arxiv_2503_00568.lfp_tcStep_eq_transGen`: `(tcStep G).lfp` equals `Relation.TransGen`.
* `Papers.arxiv_2503_00568.iterate_card_tcStep_eq_transGen`: finite convergence of `tcStep` via
  `OrderHom.iterate_card_bot_eq_lfp`.
* `Papers.arxiv_2503_00568.transGen_transitiveReduction_eq` and
  `reflTransGen_transitiveReduction_eq`: on a finite DAG, `transitiveReduction G` preserves both
  non-reflexive and reflexive reachability.
* `Papers.arxiv_2503_00568.transitiveReduction_le_of_reflTransGen_eq`: on any DAG `G`, every
  digraph `H` with the same reachability (`Relation.ReflTransGen H.Adj = Relation.ReflTransGen
  G.Adj`) contains `transitiveReduction G` as a subgraph.
* `Papers.arxiv_2503_00568.edgeCount_transitiveReduction_le` and
  `eq_transitiveReduction_of_edgeCount_le`: uniqueness and minimum-edge-count optimality of the
  transitive reduction on finite DAGs (Aho–Garey–Ullman 1972).
-/

public section

namespace Papers.arxiv_2503_00568

section TransitiveClosure

variable {V : Type*}

/-- Monotone transitive-closure operator (`main.tex:540-542`):
`TC(x, y) :- E(x, y)` and `TC(x, y) :- TC(x, z), TC(z, y)`. -/
def tcStep (G : Digraph V) : Set (V × V) →o Set (V × V) where
  toFun R := {p | G.Adj p.1 p.2 ∨ ∃ z, (p.1, z) ∈ R ∧ (z, p.2) ∈ R}
  monotone' _ _ hR _ hp := by
    rcases hp with h | ⟨z, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hR h1, hR h2⟩

/-- Membership characterization for `tcStep`. -/
theorem mem_tcStep_iff (G : Digraph V) (R : Set (V × V)) (x y : V) :
    (x, y) ∈ tcStep G R ↔ G.Adj x y ∨ ∃ z, (x, z) ∈ R ∧ (z, y) ∈ R := by
  rfl

/-- Exact soundness and completeness of Rules 1–2 (`main.tex:540-542`): the least fixed point of
`tcStep G` is `Relation.TransGen G.Adj`. -/
theorem lfp_tcStep_eq_transGen (G : Digraph V) :
    (tcStep G).lfp = {p | Relation.TransGen G.Adj p.1 p.2} := by
  apply le_antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro ⟨x, y⟩ (hxy | ⟨z, hxz, hzy⟩)
    · exact .single hxy
    · exact hxz.trans hzy
  · rintro ⟨x, y⟩ (h : Relation.TransGen G.Adj x y)
    have hfix : tcStep G (tcStep G).lfp = (tcStep G).lfp := (tcStep G).map_lfp
    induction h with
    | single hxy =>
      rw [← hfix]
      exact Or.inl hxy
    | tail _ hyz ih =>
      rw [← hfix]
      exact Or.inr ⟨_, ih, by rw [← hfix]; exact Or.inl hyz⟩

/-- Finite convergence of Logica's transitive-closure rules via `OrderHom.iterate_card_bot_eq_lfp`.
-/
theorem iterate_card_tcStep_eq_transGen [Fintype V] (G : Digraph V) :
    ((tcStep G)^[Fintype.card (V × V)]) ⊥ = {p | Relation.TransGen G.Adj p.1 p.2} := by
  rw [OrderHom.iterate_card_bot_eq_lfp, lfp_tcStep_eq_transGen]

end TransitiveClosure

section TransitiveReduction

variable {V : Type*}

/-- Transitive reduction `TR(x, y) :- E(x, y), ~(E(x, z), TC(z, y))` (`main.tex:544`): retains
exactly those edges of `G` that cannot be bypassed by a path of length `≥ 2`. -/
def transitiveReduction (G : Digraph V) : Digraph V where
  Adj x y := G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ Relation.TransGen G.Adj z y

/-- Adjacency characterization of `transitiveReduction`. -/
theorem transitiveReduction_adj_iff (G : Digraph V) (x y : V) :
    (transitiveReduction G).Adj x y ↔
      G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ Relation.TransGen G.Adj z y := by
  rfl

/-- `transitiveReduction G` is a subgraph of `G` (`main.tex:536`, `544`). -/
theorem transitiveReduction_le (G : Digraph V) : transitiveReduction G ≤ G := by
  intro _ _ h
  exact h.1

/-- Acyclicity is inherited by `transitiveReduction G`. -/
theorem acyclic_transitiveReduction {G : Digraph V} (hacyc : Relation.Acyclic G.Adj) :
    Relation.Acyclic (transitiveReduction G).Adj := by
  have hmono : ∀ {a b : V},
      Relation.TransGen (transitiveReduction G).Adj a b → Relation.TransGen G.Adj a b := by
    intro a b h
    induction h with
    | single h => exact .single h.1
    | tail _ h ih => exact ih.tail h.1
  exact ⟨fun x hx => hacyc.irrefl x (hmono hx)⟩

/-- On a finite DAG, `transitiveReduction G` has the exact same transitive closure as `G`
(Aho–Garey–Ullman 1972, `main.tex:535-547`). -/
theorem transGen_transitiveReduction_eq [Finite V] {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) :
    Relation.TransGen (transitiveReduction G).Adj = Relation.TransGen G.Adj := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨f, _, hmono⟩ := Relation.Acyclic.exists_rank hacyc Finset.univ
    (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hrank_trans : ∀ {a b : V}, Relation.TransGen G.Adj a b → f a < f b := by
    intro a b hab
    induction hab with
    | single h => exact hmono _ _ h
    | tail _ hbc ih => exact ih.trans (hmono _ _ hbc)
  have hstrong : ∀ d : ℕ, ∀ x y : V,
      Relation.TransGen G.Adj x y → f y - f x ≤ d →
        Relation.TransGen (transitiveReduction G).Adj x y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy hle
      have hlt := hrank_trans hxy
      omega
    | succ d ih =>
      intro x y hxy hle
      cases hxy with
      | single h =>
        by_cases hred : ∃ z, G.Adj x z ∧ Relation.TransGen G.Adj z y
        · rcases hred with ⟨z, hxz, hzy⟩
          have h1 : f x < f z := hmono x z hxz
          have h2 : f z < f y := hrank_trans hzy
          exact (ih x z (.single hxz) (by omega)).trans (ih z y hzy (by omega))
        · exact .single ⟨h, hred⟩
      | tail hxw hwy =>
        have h1 : f x < f _ := hrank_trans hxw
        have h2 : f _ < f y := hmono _ y hwy
        exact (ih x _ hxw (by omega)).trans (ih _ y (.single hwy) (by omega))
  funext x y
  apply propext
  constructor
  · intro h
    induction h with
    | single hxy => exact .single hxy.1
    | tail _ hyz ih => exact ih.tail hyz.1
  · intro h
    exact hstrong (f y - f x) x y h le_rfl

/-- On a finite DAG, `transitiveReduction G` has the exact same reflexive-transitive reachability
as `G`. -/
theorem reflTransGen_transitiveReduction_eq [Finite V] {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) :
    Relation.ReflTransGen (transitiveReduction G).Adj = Relation.ReflTransGen G.Adj := by
  funext x y
  apply propext
  rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
    transGen_transitiveReduction_eq hacyc]

private theorem exists_first_ne_edge_of_reflTransGen {r : V → V → Prop} {x y : V}
    (hxy : Relation.ReflTransGen r x y) (hne : x ≠ y) :
    ∃ w : V, r x w ∧ w ≠ x ∧ Relation.ReflTransGen r w y := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hne rfl)
  | @head a b hab hby ih =>
    by_cases hba : b = a
    · subst hba
      exact ih hne
    · exact ⟨b, hab, hba, hby⟩

private theorem transGen_cases_head {r : V → V → Prop} {a b : V} (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact Or.inl h
  | head hac hcb _ => exact Or.inr ⟨_, hac, hcb⟩

/-- Essential-edge theorem (non-reflexive reachability): for ANY digraphs `G` and `H` with the same
transitive closure, every edge of `transitiveReduction G` must be present in `H`. -/
theorem transitiveReduction_le_of_transGen_eq {G H : Digraph V}
    (heq : Relation.TransGen H.Adj = Relation.TransGen G.Adj) :
    transitiveReduction G ≤ H := by
  intro x y htr
  have hHG : Relation.TransGen H.Adj x y := by
    rw [heq]
    exact .single htr.1
  rcases transGen_cases_head hHG with hxy | ⟨w, hxw, hwy⟩
  · exact hxy
  · have hGxw : Relation.TransGen G.Adj x w := by
      rw [← heq]
      exact .single hxw
    have hGwy : Relation.TransGen G.Adj w y := by
      rw [← heq]
      exact hwy
    rcases transGen_cases_head hGxw with hxz | ⟨z, hxz, hzw⟩
    · exact False.elim (htr.2 ⟨w, hxz, hGwy⟩)
    · exact False.elim (htr.2 ⟨z, hxz, hzw.trans hGwy⟩)

/-- Essential-edge theorem (reflexive-transitive reachability on DAGs, `main.tex:535-536`): if `G`
is acyclic and `H` is ANY digraph (even allowing self-loops) with the same reachability relation
`Relation.ReflTransGen H.Adj = Relation.ReflTransGen G.Adj`, then `transitiveReduction G ≤ H`. -/
theorem transitiveReduction_le_of_reflTransGen_eq {G H : Digraph V}
    (hacyc : Relation.Acyclic G.Adj)
    (heq : Relation.ReflTransGen H.Adj = Relation.ReflTransGen G.Adj) :
    transitiveReduction G ≤ H := by
  intro x y htr
  have hxy_ne : x ≠ y := by
    intro hxy
    subst hxy
    exact hacyc.irrefl x (.single htr.1)
  have hHreach : Relation.ReflTransGen H.Adj x y := by
    rw [heq]
    exact .single htr.1
  obtain ⟨w, hxw, hwx, hwy⟩ := exists_first_ne_edge_of_reflTransGen hHreach hxy_ne
  by_cases hwy_eq : w = y
  · rwa [hwy_eq] at hxw
  · have hGxw_refl : Relation.ReflTransGen G.Adj x w := by
      rw [← heq]
      exact .single hxw
    have hGxw : Relation.TransGen G.Adj x w := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hGxw_refl with h | h
      · exact False.elim (hwx h)
      · exact h
    have hGwy_refl : Relation.ReflTransGen G.Adj w y := by
      rwa [← heq]
    have hGwy : Relation.TransGen G.Adj w y := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hGwy_refl with h | h
      · exact False.elim (hwy_eq h.symm)
      · exact h
    rcases transGen_cases_head hGxw with hxz | ⟨z, hxz, hzw⟩
    · exact False.elim (htr.2 ⟨w, hxz, hGwy⟩)
    · exact False.elim (htr.2 ⟨z, hxz, hzw.trans hGwy⟩)

/-- Number of directed edges of a finite digraph. -/
noncomputable def edgeCount [Fintype V] (G : Digraph V) : ℕ := by
  classical exact (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card

/-- Computable cardinality formula for `edgeCount` when adjacency is decidable. -/
theorem edgeCount_eq_card_filter [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    edgeCount G = (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card := by
  classical
  unfold edgeCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Subgraph monotonicity for `edgeCount`. -/
theorem edgeCount_mono [Fintype V] {G H : Digraph V} (h : G ≤ H) :
    edgeCount G ≤ edgeCount H := by
  classical
  unfold edgeCount
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2⟩

/-- Equal edge count for a subgraph forces digraph equality. -/
theorem eq_of_le_of_edgeCount_le [Fintype V] {G H : Digraph V} (hle : G ≤ H)
    (hcard : edgeCount H ≤ edgeCount G) :
    G = H := by
  classical
  unfold edgeCount at hcard
  have hsub : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2) ⊆
      Finset.univ.filter fun p : V × V => H.Adj p.1 p.2 := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hle hp.2⟩
  have heq_finset := Finset.eq_of_subset_of_card_le hsub hcard
  ext x y
  have hmem := Finset.ext_iff.mp heq_finset (x, y)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- Minimum-edge-count optimality (Aho–Garey–Ullman 1972, `main.tex:535-536`): on a finite DAG `G`,
`transitiveReduction G` has at most as many edges as any digraph `H` with the same reachability. -/
theorem edgeCount_transitiveReduction_le [Fintype V] {G H : Digraph V}
    (hacyc : Relation.Acyclic G.Adj)
    (heq : Relation.ReflTransGen H.Adj = Relation.ReflTransGen G.Adj) :
    edgeCount (transitiveReduction G) ≤ edgeCount H :=
  edgeCount_mono (transitiveReduction_le_of_reflTransGen_eq hacyc heq)

/-- Uniqueness of the minimum equivalent graph / transitive reduction for finite DAGs
(Aho–Garey–Ullman 1972, `main.tex:535-536`): any digraph `H` with the same reachability as a finite
DAG `G` and no more edges than `transitiveReduction G` must equal `transitiveReduction G`. -/
theorem eq_transitiveReduction_of_edgeCount_le [Fintype V] {G H : Digraph V}
    (hacyc : Relation.Acyclic G.Adj)
    (heq : Relation.ReflTransGen H.Adj = Relation.ReflTransGen G.Adj)
    (hcard : edgeCount H ≤ edgeCount (transitiveReduction G)) :
    H = transitiveReduction G :=
  (eq_of_le_of_edgeCount_le (transitiveReduction_le_of_reflTransGen_eq hacyc heq) hcard).symm

end TransitiveReduction

section Witness

/-- 4-vertex DAG with both essential (`0 → 1`, `1 → 2`, `2 → 3`) and redundant shortcut (`0 → 2`,
`0 → 3`, `1 → 3`) edges. -/
def transitiveChainDag : Digraph (Fin 4) where
  Adj u v := u.val < v.val

/-- Non-degenerate witness for §3.5: `transitiveChainDag` is acyclic with 6 edges, and its
transitive reduction is the 3-edge Hamiltonian path `0 → 1 → 2 → 3`. -/
theorem witness_transitiveReduction_chainDag :
    Relation.Acyclic transitiveChainDag.Adj ∧
      (∀ u v : Fin 4, (transitiveReduction transitiveChainDag).Adj u v ↔ u.val + 1 = v.val) ∧
      edgeCount transitiveChainDag = 6 ∧
      edgeCount (transitiveReduction transitiveChainDag) = 3 := by
  have hacyc : Relation.Acyclic transitiveChainDag.Adj :=
    Relation.acyclic_of_rank (f := fun v : Fin 4 => v.val) (fun _ _ h => h)
  have htr : ∀ u v : Fin 4,
      (transitiveReduction transitiveChainDag).Adj u v ↔ u.val + 1 = v.val := by
    intro u v
    rw [transitiveReduction_adj_iff]
    constructor
    · rintro ⟨huv, hno⟩
      change u.val < v.val at huv
      by_contra hne
      have hmid_lt : u.val + 1 < 4 := by omega
      let z : Fin 4 := ⟨u.val + 1, hmid_lt⟩
      have huz : transitiveChainDag.Adj u z := Nat.lt_succ_self u.val
      have hzv : transitiveChainDag.Adj z v := by
        change u.val + 1 < v.val
        omega
      exact hno ⟨z, huz, .single hzv⟩
    · intro hsucc
      refine ⟨show u.val < v.val by omega, ?_⟩
      rintro ⟨z, huz, hzv⟩
      have h1 : u.val < z.val := huz
      have h2 : z.val < v.val := by
        clear hsucc h1 huz
        induction hzv with
        | single h => exact h
        | tail _ h ih => exact lt_trans ih h
      omega
  refine ⟨hacyc, htr, ?_, ?_⟩
  · classical
    unfold edgeCount
    have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        transitiveChainDag.Adj p.1 p.2) =
        Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1.val < p.2.val := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hfilt]
    decide
  · classical
    unfold edgeCount
    have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        (transitiveReduction transitiveChainDag).Adj p.1 p.2) =
        Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1.val + 1 = p.2.val := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htr p.1 p.2
    rw [hfilt]
    decide

end Witness

end Papers.arxiv_2503_00568
