module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Balcázar, "Tight Paths and Tight
   Pairs in Weighted Directed Graphs", arXiv:2506.09966, https://arxiv.org/abs/2506.09966.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2506_09966.Defs

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Acyclic Vertex-Weighted Graphs and Correspondence Tightening (Section 2)

This module formalizes Section 2 ("A case of acyclic vertex-weighted graphs") of José Luis
Balcázar, *Tight Paths and Tight Pairs in Weighted Directed Graphs* (`arXiv:2506.09966`),
including correspondence tightening (Subsection 2.1) and Algorithm 1 (Subsection 2.2).

## Main definitions

* `Papers.arxiv_2506_09966.tighten`, `tightenRight`, `tightenLeft`: two-sided and one-sided
  tightening operators $t(R)$, $t_r(R)$, $t_\ell(R)$ on correspondences over posets (`main.tex`
  L288–292, L369–385).
* `Papers.arxiv_2506_09966.IsTightRel`: tight relations $t(R) = R$ (`main.tex` L298–299).
* `Papers.arxiv_2506_09966.IsConvexRel`: convex relations with respect to a partial order
  (Definition 12, `main.tex` L422–429).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph`: acyclic vertex-weighted digraphs
  $G = (V, E, w)$ with $w(u) < w(v)$ for all $(u, v) \in E$ (`main.tex` L186–198).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.IsTightPair`: tight pairs as endpoints of tight
  paths (`main.tex` L200–205).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.reachOrder`: partial order $\le_E$ given by the
  reflexive-transitive closure of `G.Adj` (`main.tex` L340–342).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.cutoffRel`: the correspondence $R_{G,\gamma}$
  (Definition 9, `main.tex` L318–325).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.slattAlg`: Algorithm 1 (`\label{a:slatt}`,
  `main.tex` L646–670) computing tight pairs via three-phase correspondence tightening.

## Main results

* `Papers.arxiv_2506_09966.tighten_idempotent`: Proposition 8 (`\label{p:idempotent}`,
  `main.tex` L301–312), $t(t(R)) = t(R)$.
* `Papers.arxiv_2506_09966.tightenRight_union_tightenLeft_subset`,
  `tighten_subset_tightenRight_inter_tightenLeft`,
  `tightenLeft_eq_and_tightenRight_eq_of_tighten_eq`: Proposition 11 (`\label{p:lateralt}`,
  `main.tex` L391–417).
* `Papers.arxiv_2506_09966.IsConvexRel.tighten_eq_inter` and
  `IsConvexRel.tighten_eq_self_iff`: Proposition 13 (`\label{p:lateraltstrong}`,
  `main.tex` L433–469).
* `Papers.arxiv_2506_09966.IsConvexRel.tighten_eq_tightenRight_tightenLeft`: Theorem 14, part 1
  (`main.tex` L520–624), $t(R) = t_r(t_\ell(R))$ for convex $R$.
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.pathCost_eq_sub`: Lemma 6
  (`\label{l:acyclicpathsum}`, `main.tex` L207–229).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.tightPairs_eq_tighten_cutoffRel`: Theorem 10
  (`\label{t:tistight}`, `main.tex` L331–351).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.tightPairs_eq_tightenRight_tightenLeft`:
  Theorem 14, part 2 (`main.tex` L523–525).
* `Papers.arxiv_2506_09966.VertexWeightedDigraph.slattAlg_correct`: correctness of Algorithm 1
  (`\label{a:slatt}`, `main.tex` L646–670) for any vertex traversal order.
-/

public section

namespace Papers.arxiv_2506_09966

open Relation TauCeti

/-! ### Correspondence tightening on posets -/

section Correspondence

variable {A B : Type*}

/-- The *tightening* $t(R)$ of a binary relation (correspondence) $R \subseteq A \times B$
between partially ordered sets (`main.tex` L288–292). -/
def tighten [PartialOrder A] [PartialOrder B] (R : Set (A × B)) : Set (A × B) :=
  { p | p ∈ R ∧ ∀ a' b', a' ≤ p.1 → p.2 ≤ b' → (a', b') ∈ R → a' = p.1 ∧ b' = p.2 }

/-- Membership characterization for `tighten`. -/
theorem mem_tighten_iff [PartialOrder A] [PartialOrder B] {R : Set (A × B)} {a : A} {b : B} :
    (a, b) ∈ tighten R ↔
      (a, b) ∈ R ∧ ∀ a' b', a' ≤ a → b ≤ b' → (a', b') ∈ R → a' = a ∧ b' = b :=
  Iff.rfl

/-- A correspondence $R$ is *tight* if $t(R) = R$ (`main.tex` L298–299). -/
def IsTightRel [PartialOrder A] [PartialOrder B] (R : Set (A × B)) : Prop :=
  tighten R = R

/-- The tightening of $R$ is always a subset of $R$ (`main.tex` L297). -/
theorem tighten_subset [PartialOrder A] [PartialOrder B] (R : Set (A × B)) :
    tighten R ⊆ R :=
  fun _ hp ↦ hp.1

/-- **Proposition 8 (`p:idempotent`, `main.tex` L301–312)**: Tightening is idempotent:
$t(t(R)) = t(R)$. -/
theorem tighten_idempotent [PartialOrder A] [PartialOrder B] (R : Set (A × B)) :
    tighten (tighten R) = tighten R := by
  apply Set.Subset.antisymm (tighten_subset (tighten R))
  intro ⟨a, b⟩ hab
  refine ⟨hab, fun a' b' ha' hb' hmem ↦ hab.2 a' b' ha' hb' hmem.1⟩

/-- The tightening of any correspondence `R` is tight (`main.tex` L298–304). -/
theorem isTightRel_tighten [PartialOrder A] [PartialOrder B] (R : Set (A × B)) :
    IsTightRel (tighten R) :=
  tighten_idempotent R

/-- The *$r$-tightening* $t_r(R)$ keeping pairs $(a, b) \in R$ with $b$ maximal for fixed $a$
(`main.tex` L369–375). -/
def tightenRight [PartialOrder B] (R : Set (A × B)) : Set (A × B) :=
  { p | p ∈ R ∧ ∀ b', p.2 ≤ b' → (p.1, b') ∈ R → b' = p.2 }

/-- Membership characterization for `tightenRight`. -/
theorem mem_tightenRight_iff [PartialOrder B] {R : Set (A × B)} {a : A} {b : B} :
    (a, b) ∈ tightenRight R ↔ (a, b) ∈ R ∧ ∀ b', b ≤ b' → (a, b') ∈ R → b' = b :=
  Iff.rfl

/-- The *$\ell$-tightening* $t_\ell(R)$ keeping pairs $(a, b) \in R$ with $a$ minimal for fixed $b$
(`main.tex` L379–385). -/
def tightenLeft [PartialOrder A] (R : Set (A × B)) : Set (A × B) :=
  { p | p ∈ R ∧ ∀ a', a' ≤ p.1 → (a', p.2) ∈ R → a' = p.1 }

/-- Membership characterization for `tightenLeft`. -/
theorem mem_tightenLeft_iff [PartialOrder A] {R : Set (A × B)} {a : A} {b : B} :
    (a, b) ∈ tightenLeft R ↔ (a, b) ∈ R ∧ ∀ a', a' ≤ a → (a', b) ∈ R → a' = a :=
  Iff.rfl

/-- $t_r(R) \subseteq R$. -/
theorem tightenRight_subset [PartialOrder B] (R : Set (A × B)) :
    tightenRight R ⊆ R :=
  fun _ hp ↦ hp.1

/-- $t_\ell(R) \subseteq R$. -/
theorem tightenLeft_subset [PartialOrder A] (R : Set (A × B)) :
    tightenLeft R ⊆ R :=
  fun _ hp ↦ hp.1

/-- **Proposition 11, part 1 (`p:lateralt`, `main.tex` L395)**:
$t_r(R) \cup t_\ell(R) \subseteq R$. -/
theorem tightenRight_union_tightenLeft_subset [PartialOrder A] [PartialOrder B] (R : Set (A × B)) :
    tightenRight R ∪ tightenLeft R ⊆ R :=
  Set.union_subset (tightenRight_subset R) (tightenLeft_subset R)

/-- **Proposition 11, part 2 (`p:lateralt`, `main.tex` L397)**:
$t(R) \subseteq t_r(R) \cap t_\ell(R)$. -/
theorem tighten_subset_tightenRight_inter_tightenLeft [PartialOrder A] [PartialOrder B]
    (R : Set (A × B)) :
    tighten R ⊆ tightenRight R ∩ tightenLeft R := by
  rintro ⟨a, b⟩ ⟨hab, hmax⟩
  exact ⟨⟨hab, fun b' hb' hmem ↦ (hmax a b' le_rfl hb' hmem).2⟩,
    ⟨hab, fun a' ha' hmem ↦ (hmax a' b ha' le_rfl hmem).1⟩⟩

/-- **Proposition 11, part 3 (`p:lateralt`, `main.tex` L399)**:
If $t(R) = R$, then $t_\ell(R) = R = t_r(R)$. -/
theorem tightenLeft_eq_and_tightenRight_eq_of_tighten_eq [PartialOrder A] [PartialOrder B]
    {R : Set (A × B)} (hR : tighten R = R) :
    tightenLeft R = R ∧ tightenRight R = R := by
  have hsub := tighten_subset_tightenRight_inter_tightenLeft R
  rw [hR] at hsub
  exact ⟨Set.Subset.antisymm (tightenLeft_subset R) (hsub.trans Set.inter_subset_right),
    Set.Subset.antisymm (tightenRight_subset R) (hsub.trans Set.inter_subset_left)⟩

/-- **Definition 12 (`d:convex`, `main.tex` L422–429)**: A relation $R \subseteq A \times A$ on a
poset $(A, \le)$ is *convex* if $(a, b) \in R \implies a \le b$ and whenever $a \le b \le c$ and
$(a, c) \in R$, both $(a, b) \in R$ and $(b, c) \in R$. -/
def IsConvexRel [PartialOrder A] (R : Set (A × A)) : Prop :=
  (∀ ⦃a b⦄, (a, b) ∈ R → a ≤ b) ∧
    ∀ ⦃a b c⦄, a ≤ b → b ≤ c → (a, c) ∈ R → (a, b) ∈ R ∧ (b, c) ∈ R

/-- Characterization of `IsConvexRel`. -/
theorem isConvexRel_iff [PartialOrder A] {R : Set (A × A)} :
    IsConvexRel R ↔
      (∀ ⦃a b⦄, (a, b) ∈ R → a ≤ b) ∧
      ∀ ⦃a b c⦄, a ≤ b → b ≤ c → (a, c) ∈ R → (a, b) ∈ R ∧ (b, c) ∈ R :=
  Iff.rfl

namespace IsConvexRel

variable [PartialOrder A] {R : Set (A × A)}

/-- **Proposition 13, part 1 (`p:lateraltstrong`, `main.tex` L439)**: If $R$ is convex, then
$t(R) = t_r(R) \cap t_\ell(R)$. -/
theorem tighten_eq_inter (hR : IsConvexRel R) :
    tighten R = tightenRight R ∩ tightenLeft R := by
  apply Set.Subset.antisymm (tighten_subset_tightenRight_inter_tightenLeft R)
  rintro ⟨a, b⟩ ⟨⟨hab, hright⟩, ⟨_, hleft⟩⟩
  refine ⟨hab, fun a' b' ha' hb' hmem ↦ ?_⟩
  have hab_le : a ≤ b := hR.1 hab
  have ha'b : (a', b) ∈ R := (hR.2 (ha'.trans hab_le) hb' hmem).1
  have hab' : (a, b') ∈ R := (hR.2 ha' (hab_le.trans hb') hmem).2
  exact ⟨hleft a' ha' ha'b, hright b' hb' hab'⟩

/-- **Proposition 13, part 2 (`p:lateraltstrong`, `main.tex` L441)**: If $R$ is convex, then
$t(R) = R \iff t_\ell(R) = R \land t_r(R) = R$. -/
theorem tighten_eq_self_iff (hR : IsConvexRel R) :
    tighten R = R ↔ tightenLeft R = R ∧ tightenRight R = R := by
  refine ⟨tightenLeft_eq_and_tightenRight_eq_of_tighten_eq, ?_⟩
  rintro ⟨hl, hr⟩
  rw [hR.tighten_eq_inter, hl, hr, Set.inter_self]

/-- **Theorem 14, part 1 (`main.tex` L520–624)**: If $R \subseteq A \times A$ is convex with
respect to a partial order $(A, \le)$, then $t(R) = t_r(t_\ell(R))$. -/
theorem tighten_eq_tightenRight_tightenLeft (hR : IsConvexRel R) :
    tighten R = tightenRight (tightenLeft R) := by
  ext ⟨a, b⟩
  constructor
  · intro hab
    have hl : (a, b) ∈ tightenLeft R :=
      (tighten_subset_tightenRight_inter_tightenLeft R hab).2
    refine ⟨hl, fun b' hb' hmem ↦ (hab.2 a b' le_rfl hb' hmem.1).2⟩
  · rintro ⟨⟨hab, hleft⟩, hright⟩
    rw [hR.tighten_eq_inter]
    refine ⟨⟨hab, fun b' hb' hmem ↦ ?_⟩, ⟨hab, hleft⟩⟩
    by_cases hl' : (a, b') ∈ tightenLeft R
    · exact hright b' hb' hl'
    · exfalso
      simp only [tightenLeft, Set.mem_ofPred_eq, hmem, true_and, not_forall] at hl'
      obtain ⟨a', ha', ha'b', hne⟩ := hl'
      have hab_le : a ≤ b := hR.1 hab
      have ha'b : (a', b) ∈ R := (hR.2 (ha'.trans hab_le) hb' ha'b').1
      exact hne (hleft a' ha' ha'b)

end IsConvexRel

end Correspondence

/-! ### Acyclic vertex-weighted directed graphs -/

/-- A directed graph $G = (V, E, w)$ equipped with vertex weights $w : V \to \mathbb{R}$ that
strictly increase along every directed edge (`main.tex` L186–198). This condition implies
acyclicity and strictly positive edge-difference costs $d(u, v) = w(v) - w(u)$. -/
@[ext]
structure VertexWeightedDigraph (V : Type*) extends Digraph V where
  /-- Vertex weight function $w : V \to \mathbb{R}$. -/
  weight : V → ℝ
  /-- Every directed edge strictly increases vertex weight: $(u, v) \in E \implies w(u) < w(v)$. -/
  weight_strictMono : ∀ ⦃u v : V⦄, Adj u v → weight u < weight v

namespace VertexWeightedDigraph

variable {V : Type*} (G : VertexWeightedDigraph V)

/-- The edge-weighted directed graph associated to a vertex-weighted graph $G = (V, E, w)$ by
setting $d(u, v) = w(v) - w(u)$ (`main.tex` L191–198). -/
@[expose]
def toWeightedDigraph : WeightedDigraph V where
  Adj := G.Adj
  cost u v := G.weight v - G.weight u
  cost_pos _ _ h := sub_pos.mpr (G.weight_strictMono h)

@[simp]
theorem toWeightedDigraph_adj (u v : V) : G.toWeightedDigraph.Adj u v ↔ G.Adj u v :=
  Iff.rfl

@[simp]
theorem toWeightedDigraph_cost (u v : V) :
    G.toWeightedDigraph.cost u v = G.weight v - G.weight u :=
  rfl

/-- Vertex weight strictly increases along any nonempty directed path (`TransGen G.Adj`). -/
theorem weight_lt_of_transGen {u v : V} (h : TransGen G.Adj u v) :
    G.weight u < G.weight v := by
  induction h with
  | single huv => exact G.weight_strictMono huv
  | tail _ hxy ih => exact ih.trans (G.weight_strictMono hxy)

/-- Vertex weight is nondecreasing along any directed path (`ReflTransGen G.Adj`). -/
theorem weight_le_of_reflTransGen {u v : V} (h : ReflTransGen G.Adj u v) :
    G.weight u ≤ G.weight v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (G.weight_strictMono hxy).le

/-- Every strictly vertex-weighted digraph is acyclic (`main.tex` L189–190), in the sense of
`Relation.Acyclic`. -/
theorem acyclic : Relation.Acyclic G.Adj :=
  ⟨fun u hu ↦ lt_irrefl (G.weight u) (G.weight_lt_of_transGen hu)⟩

/-- **Lemma 6 (`l:acyclicpathsum`, `main.tex` L207–229)**: The cost of any path from `u` to `v`
in `G.toWeightedDigraph` depends only on its endpoints and equals $w(v) - w(u)$. -/
theorem pathCost_eq_sub {u v : V} (p : G.toWeightedDigraph.Walk u v) :
    G.toWeightedDigraph.pathCost p = G.weight v - G.weight u := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    rw [WeightedDigraph.pathCost_cons, ih, toWeightedDigraph_cost]
    ring

/-- A pair $(u, v)$ is a *tight pair* in $G$ for threshold $\gamma$ if it is the endpoint pair of
a tight path in $G$ (`main.tex` L200–205). -/
def IsTightPair (γ : ℝ) (u v : V) : Prop :=
  ∃ p : G.toWeightedDigraph.Walk u v, G.toWeightedDigraph.IsTightPath γ p

/-- Endpoint characterization of tight pairs (`main.tex` L200–205, L343–351). -/
theorem isTightPair_iff (γ : ℝ) (u v : V) :
    G.IsTightPair γ u v ↔
      ReflTransGen G.Adj u v ∧
      G.weight v - G.weight u ≤ γ ∧
      (∀ u₀, G.Adj u₀ u → γ < G.weight v - G.weight u₀) ∧
      (∀ v₁, G.Adj v v₁ → γ < G.weight v₁ - G.weight u) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hcost, hleft, hright⟩ := (G.toWeightedDigraph.isTightPath_iff γ p).mp hp
    have hreach : ReflTransGen G.Adj u v :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    rw [G.pathCost_eq_sub p] at hcost hleft hright
    refine ⟨hreach, hcost, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · have h := hleft u₀ hu₀
      rw [toWeightedDigraph_cost] at h
      linarith
    · have h := hright v₁ hv₁
      rw [toWeightedDigraph_cost] at h
      linarith
  · rintro ⟨hreach, hcost, hleft, hright⟩
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
    refine ⟨p, (G.toWeightedDigraph.isTightPath_iff γ p).mpr ⟨?_, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩⟩
    · rw [G.pathCost_eq_sub p]
      exact hcost
    · rw [G.pathCost_eq_sub p, toWeightedDigraph_cost]
      linarith [hleft u₀ hu₀]
    · rw [G.pathCost_eq_sub p, toWeightedDigraph_cost]
      linarith [hright v₁ hv₁]

/-- Because all paths from `u` to `v` have the same cost $w(v) - w(u)$, a path `p` from `u` to `v`
is tight if and only if `(u, v)` is a tight pair (`main.tex` L200–205). -/
theorem isTightPath_iff_isTightPair (γ : ℝ) {u v : V} (p : G.toWeightedDigraph.Walk u v) :
    G.toWeightedDigraph.IsTightPath γ p ↔ G.IsTightPair γ u v := by
  rw [G.isTightPair_iff, G.toWeightedDigraph.isTightPath_iff]
  have hreach : ReflTransGen G.Adj u v :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
  constructor
  · rintro ⟨hcost, hleft, hright⟩
    rw [G.pathCost_eq_sub p] at hcost hleft hright
    refine ⟨hreach, hcost, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · have h := hleft u₀ hu₀
      rw [toWeightedDigraph_cost] at h
      linarith
    · have h := hright v₁ hv₁
      rw [toWeightedDigraph_cost] at h
      linarith
  · rintro ⟨_, hcost, hleft, hright⟩
    refine ⟨by rw [G.pathCost_eq_sub p]; exact hcost, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · rw [G.pathCost_eq_sub p, toWeightedDigraph_cost]
      linarith [hleft u₀ hu₀]
    · rw [G.pathCost_eq_sub p, toWeightedDigraph_cost]
      linarith [hright v₁ hv₁]

/-- The partial order $\le_E$ on vertices induced by the reflexive-transitive closure $E^*$ of the
acyclic digraph $G$, with strict order $<_E$ given by `TransGen G.Adj` (`main.tex` L340–342,
L627–630). Defined as an `@[instance_reducible] def` rather than a global instance to avoid
diamonds on `V`. -/
@[instance_reducible]
def reachOrder : PartialOrder V where
  le := ReflTransGen G.Adj
  lt := TransGen G.Adj
  le_refl _ := ReflTransGen.refl
  le_trans _ _ _ := ReflTransGen.trans
  lt_iff_le_not_ge u v := by
    constructor
    · intro huv
      refine ⟨huv.to_reflTransGen, fun hvu ↦ ?_⟩
      linarith [G.weight_lt_of_transGen huv, G.weight_le_of_reflTransGen hvu]
    · rintro ⟨huv, hnot⟩
      rcases ReflTransGen.cases_head huv with rfl | ⟨w, huw, hwv⟩
      · exact absurd ReflTransGen.refl hnot
      · exact TransGen.head' huw hwv
  le_antisymm u v huv hvu := by
    rcases ReflTransGen.cases_head huv with rfl | ⟨w, huw, hwv⟩
    · rfl
    · exfalso
      have hlt : G.weight u < G.weight v := G.weight_lt_of_transGen (TransGen.head' huw hwv)
      have hle : G.weight v ≤ G.weight u := G.weight_le_of_reflTransGen hvu
      linarith

/-- **Definition 9 (`d:RGg`, `main.tex` L318–325)**: The correspondence
$R_{G,\gamma} \subseteq V \times V$ consisting of vertex pairs $(u, v)$ connected by a directed
path in $G$ with $w(v) - w(u) \le \gamma$. -/
def cutoffRel (γ : ℝ) : Set (V × V) :=
  { p | ReflTransGen G.Adj p.1 p.2 ∧ G.weight p.2 - G.weight p.1 ≤ γ }

/-- **Theorem 10 (`t:tistight`, `main.tex` L331–351)**: The tight pairs in $G$ coincide with
$t(R_{G,\gamma})$, where the partial order on both sides is `G.reachOrder` ($\le_E$). -/
theorem tightPairs_eq_tighten_cutoffRel (γ : ℝ) :
    { p : V × V | G.IsTightPair γ p.1 p.2 } =
      @tighten V V G.reachOrder G.reachOrder (G.cutoffRel γ) := by
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, G.isTightPair_iff]
  change (ReflTransGen G.Adj u v ∧ G.weight v - G.weight u ≤ γ ∧
      (∀ u₀, G.Adj u₀ u → γ < G.weight v - G.weight u₀) ∧
      (∀ v₁, G.Adj v v₁ → γ < G.weight v₁ - G.weight u)) ↔
    (ReflTransGen G.Adj u v ∧ G.weight v - G.weight u ≤ γ) ∧
      ∀ u' v', ReflTransGen G.Adj u' u → ReflTransGen G.Adj v v' →
        (ReflTransGen G.Adj u' v' ∧ G.weight v' - G.weight u' ≤ γ) → u' = u ∧ v' = v
  constructor
  · rintro ⟨huv, hcost, hleft, hright⟩
    refine ⟨⟨huv, hcost⟩, fun u' v' hu' hv' ⟨_, hcost'⟩ ↦ ?_⟩
    have hu_eq : u' = u := by
      by_contra hne
      obtain ⟨u₀, hu'u₀, hu₀u⟩ : ∃ u₀, ReflTransGen G.Adj u' u₀ ∧ G.Adj u₀ u := by
        rcases ReflTransGen.cases_tail hu' with rfl | ⟨u₀, hu'u₀, hu₀u⟩
        · exact absurd rfl hne
        · exact ⟨u₀, hu'u₀, hu₀u⟩
      have h1 : G.weight u' ≤ G.weight u₀ := G.weight_le_of_reflTransGen hu'u₀
      have h2 : G.weight v ≤ G.weight v' := G.weight_le_of_reflTransGen hv'
      linarith [hleft u₀ hu₀u]
    have hv_eq : v' = v := by
      by_contra hne
      obtain ⟨v₁, hvv₁, hv₁v'⟩ : ∃ v₁, G.Adj v v₁ ∧ ReflTransGen G.Adj v₁ v' := by
        rcases ReflTransGen.cases_head hv' with rfl | ⟨v₁, hvv₁, hv₁v'⟩
        · exact absurd rfl hne
        · exact ⟨v₁, hvv₁, hv₁v'⟩
      have h1 : G.weight u' ≤ G.weight u := G.weight_le_of_reflTransGen hu'
      have h2 : G.weight v₁ ≤ G.weight v' := G.weight_le_of_reflTransGen hv₁v'
      linarith [hright v₁ hvv₁]
    exact ⟨hu_eq, hv_eq⟩
  · rintro ⟨⟨huv, hcost⟩, htight⟩
    refine ⟨huv, hcost, fun u₀ hu₀ ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · by_contra hle
      push Not at hle
      have hreach : ReflTransGen G.Adj u₀ v := ReflTransGen.head hu₀ huv
      have heq := (htight u₀ v (ReflTransGen.single hu₀) ReflTransGen.refl ⟨hreach, hle⟩).1
      subst heq
      exact lt_irrefl (G.weight u₀) (G.weight_strictMono hu₀)
    · by_contra hle
      push Not at hle
      have hreach : ReflTransGen G.Adj u v₁ := ReflTransGen.tail huv hv₁
      have heq := (htight u v₁ ReflTransGen.refl (ReflTransGen.single hv₁) ⟨hreach, hle⟩).2
      subst heq
      exact lt_irrefl (G.weight v₁) (G.weight_strictMono hv₁)

/-- The relation $R_{G,\gamma}$ is convex with respect to $\le_E$ (`main.tex` L491–496). -/
theorem isConvexRel_cutoffRel (γ : ℝ) :
    @IsConvexRel V G.reachOrder (G.cutoffRel γ) := by
  refine ⟨fun _ _ h ↦ h.1, fun a b c hab hbc ⟨_, hcost⟩ ↦ ?_⟩
  have hwa : G.weight a ≤ G.weight b := G.weight_le_of_reflTransGen hab
  have hwb : G.weight b ≤ G.weight c := G.weight_le_of_reflTransGen hbc
  exact ⟨⟨hab, by linarith⟩, ⟨hbc, by linarith⟩⟩

/-- **Theorem 14, part 2 (`main.tex` L523–525)**: For a vertex-weighted acyclic graph $G$ and
threshold $\gamma$, $t_r(t_\ell(R_{G,\gamma}))$ is the set of tight pairs of $G$ at threshold
$\gamma$. -/
theorem tightPairs_eq_tightenRight_tightenLeft (γ : ℝ) :
    { p : V × V | G.IsTightPair γ p.1 p.2 } =
      @tightenRight V V G.reachOrder
        (@tightenLeft V V G.reachOrder (G.cutoffRel γ)) := by
  rw [G.tightPairs_eq_tighten_cutoffRel γ]
  exact @IsConvexRel.tighten_eq_tightenRight_tightenLeft V G.reachOrder
    (G.cutoffRel γ) (G.isConvexRel_cutoffRel γ)

/-! ### Algorithm 1 (`a:slatt`, `main.tex` L646–670) -/

section SlattAlgorithm

/-- Phase 1 of Algorithm 1 (`main.tex` L650–654): for each vertex `v`, filter its predecessor list
to those `u` with `w(v) - w(u) ≤ γ`. -/
noncomputable def slattPhase1 (γ : ℝ) (preds : V → Finset V) (v : V) : Finset V := by
  classical
  exact (preds v).filter fun u ↦ G.weight v - G.weight u ≤ γ

/-- Phase 2 of Algorithm 1 (`main.tex` L655–659): for each vertex `v`, keep only the minimal
elements of `R v` according to `≤_E` (tested via `preds`). -/
def slattPhase2 [DecidableEq V] (preds : V → Finset V) (R : V → Finset V) (v : V) : Finset V :=
  (R v).filter fun u ↦ ∀ u' ∈ R v, u' ∈ preds u → u' = u

/-- One outer-loop iteration of Phase 3 of Algorithm 1 (`main.tex` L660–663): for a vertex `v`,
remove all elements of `R v` from `R u` for every strict predecessor `u <_E v`. -/
def slattPhase3Step [DecidableEq V] (preds : V → Finset V) (R : V → Finset V) (v : V) :
    V → Finset V :=
  fun u ↦ if u ∈ preds v ∧ u ≠ v then R u \ R v else R u

/-- Phase 3 of Algorithm 1 (`main.tex` L660–664): apply `slattPhase3Step` over all vertices in
`order`. -/
def slattPhase3 [DecidableEq V] (preds : V → Finset V) (order : List V) (R : V → Finset V) :
    V → Finset V :=
  order.foldl (slattPhase3Step preds) R

/-- **Algorithm 1 (`a:slatt`, `main.tex` L646–670)**: Compute all tight pairs in `G` at threshold
`γ` from predecessor lists `preds` (representing $E^*$) and a vertex traversal `order`. -/
noncomputable def slattAlg [Fintype V] [DecidableEq V] (γ : ℝ) (preds : V → Finset V)
    (order : List V) : Finset (V × V) :=
  let R₁ := G.slattPhase1 γ preds
  let R₂ := slattPhase2 preds R₁
  let R₃ := slattPhase3 preds order R₂
  Finset.univ.biUnion fun v ↦ (R₃ v).image fun u ↦ (u, v)

private theorem slattPhase3Step_subset [DecidableEq V] (preds : V → Finset V) (R : V → Finset V)
    (v u : V) :
    slattPhase3Step preds R v u ⊆ R u := by
  unfold slattPhase3Step
  split_ifs
  · exact Finset.sdiff_subset
  · exact Finset.Subset.rfl

private theorem slattPhase3_subset [DecidableEq V] (preds : V → Finset V) (l : List V)
    (R : V → Finset V) (u : V) :
    slattPhase3 preds l R u ⊆ R u := by
  induction l generalizing R with
  | nil => exact Finset.Subset.rfl
  | cons v vs ih =>
    exact (ih (slattPhase3Step preds R v)).trans (slattPhase3Step_subset preds R v u)

private theorem mem_slattPhase3_of_maximal [DecidableEq V] (preds : V → Finset V) (l : List V)
    (R : V → Finset V) {x u : V} (hxu : x ∈ R u)
    (hmax : ∀ v ∈ l, u ∈ preds v → u ≠ v → x ∉ R v) :
    x ∈ slattPhase3 preds l R u := by
  induction l generalizing R with
  | nil => exact hxu
  | cons v vs ih =>
    apply ih
    · unfold slattPhase3Step
      split_ifs with hcond
      · exact Finset.mem_sdiff.mpr ⟨hxu, hmax v (List.mem_cons_self ..) hcond.1 hcond.2⟩
      · exact hxu
    · intro w hw huw hne hxw
      exact hmax w (List.mem_cons_of_mem _ hw) huw hne
        (slattPhase3Step_subset preds R v w hxw)

/-- Phase 1 of Algorithm 1 computes $R_{G,\gamma}$ (`main.tex` L654). -/
theorem slattPhase1_spec (γ : ℝ) {preds : V → Finset V}
    (hpreds : ∀ u v, u ∈ preds v ↔ ReflTransGen G.Adj u v) (u v : V) :
    u ∈ G.slattPhase1 γ preds v ↔ (u, v) ∈ G.cutoffRel γ := by
  classical
  simp only [slattPhase1, Finset.mem_filter, hpreds, cutoffRel, Set.mem_ofPred_eq]

/-- Phase 2 of Algorithm 1 computes $t_\ell(R_{G,\gamma})$ (`main.tex` L659). -/
theorem slattPhase2_spec [DecidableEq V] (γ : ℝ) {preds : V → Finset V}
    (hpreds : ∀ u v, u ∈ preds v ↔ ReflTransGen G.Adj u v) (u v : V) :
    u ∈ slattPhase2 preds (G.slattPhase1 γ preds) v ↔
      (u, v) ∈ @tightenLeft V V G.reachOrder (G.cutoffRel γ) := by
  simp only [slattPhase2, Finset.mem_filter, G.slattPhase1_spec γ hpreds, hpreds]
  change (u, v) ∈ G.cutoffRel γ ∧
      (∀ u', (u', v) ∈ G.cutoffRel γ → ReflTransGen G.Adj u' u → u' = u) ↔
    (u, v) ∈ G.cutoffRel γ ∧
      (∀ u', ReflTransGen G.Adj u' u → (u', v) ∈ G.cutoffRel γ → u' = u)
  constructor
  · rintro ⟨h, hmin⟩
    exact ⟨h, fun u' hle hmem ↦ hmin u' hmem hle⟩
  · rintro ⟨h, hmin⟩
    exact ⟨h, fun u' hmem hle ↦ hmin u' hle hmem⟩

/-- Phase 3 of Algorithm 1 computes $t_r(t_\ell(R_{G,\gamma}))$ regardless of vertex traversal
order (`main.tex` L664). -/
theorem slattPhase3_spec [Finite V] [DecidableEq V] (γ : ℝ) {preds : V → Finset V}
    (hpreds : ∀ u v, u ∈ preds v ↔ ReflTransGen G.Adj u v) {order : List V}
    (horder : ∀ v : V, v ∈ order) (x u : V) :
    x ∈ slattPhase3 preds order (slattPhase2 preds (G.slattPhase1 γ preds)) u ↔
      (x, u) ∈ @tightenRight V V G.reachOrder
        (@tightenLeft V V G.reachOrder (G.cutoffRel γ)) := by
  have : Fintype V := Fintype.ofFinite V
  set R₂ := slattPhase2 preds (G.slattPhase1 γ preds)
  have hR₂ : ∀ a b, a ∈ R₂ b ↔ (a, b) ∈ @tightenLeft V V G.reachOrder (G.cutoffRel γ) :=
    G.slattPhase2_spec γ hpreds
  constructor
  · intro hx
    have hx₂ : x ∈ R₂ u := slattPhase3_subset preds order R₂ u hx
    refine ⟨(hR₂ x u).mp hx₂, fun v huv hv₂ ↦ ?_⟩
    by_contra hne
    have hne' : u ≠ v := Ne.symm hne
    -- Pick a maximal `w` above `u` under `G.weight` that still has `x ∈ R₂ w`.
    let above : Finset V := Finset.univ.filter fun w ↦
      u ∈ preds w ∧ u ≠ w ∧ x ∈ R₂ w
    have habove_ne : above.Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpreds u v).mpr huv, hne', (hR₂ x v).mpr hv₂⟩⟩
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image above G.weight habove_ne
    obtain ⟨_, huw_p, hunew, hxw⟩ := Finset.mem_filter.mp hw_mem
    have huw : ReflTransGen G.Adj u w := (hpreds u w).mp huw_p
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (horder w)
    -- `x` survives in `R w` through `l₁` because no strict successor of `w` contains `x` in `R₂`.
    have hxw_l₁ : x ∈ slattPhase3 preds l₁ R₂ w := by
      apply mem_slattPhase3_of_maximal preds l₁ R₂ hxw
      intro z _ hwz hwnez hxz
      have hwz' : ReflTransGen G.Adj w z := (hpreds w z).mp hwz
      have huz' : ReflTransGen G.Adj u z := ReflTransGen.trans huw hwz'
      have hlt_wz : G.weight w < G.weight z := by
        rcases ReflTransGen.cases_head hwz' with rfl | ⟨y, hwy, hyz⟩
        · exact absurd rfl hwnez
        · exact G.weight_lt_of_transGen (TransGen.head' hwy hyz)
      have hle_uw : G.weight u ≤ G.weight w := G.weight_le_of_reflTransGen huw
      have hunez : u ≠ z := fun h ↦ by subst h; linarith
      have hz_above : z ∈ above :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpreds u z).mpr huz', hunez, hxz⟩
      linarith [hw_max z hz_above]
    -- At step `w`, `x` is removed from `R u`, and monotonicity keeps `x` out through `l₂`.
    have hx_not_step : x ∉ slattPhase3Step preds (slattPhase3 preds l₁ R₂) w u := by
      unfold slattPhase3Step
      split_ifs with hcond
      · rw [Finset.mem_sdiff]
        exact fun h ↦ h.2 hxw_l₁
      · exact absurd ⟨huw_p, hunew⟩ hcond
    have hx_after : x ∈ slattPhase3 preds (l₁ ++ w :: l₂) R₂ u := hl ▸ hx
    rw [slattPhase3, List.foldl_append, List.foldl_cons] at hx_after
    exact hx_not_step (slattPhase3_subset preds l₂ _ u hx_after)
  · rintro ⟨hx₂, hright⟩
    apply mem_slattPhase3_of_maximal preds order R₂ ((hR₂ x u).mpr hx₂)
    intro v _ huv hunew hxv
    have hv_eq : v = u := hright v ((hpreds u v).mp huv) ((hR₂ x v).mp hxv)
    exact hunew hv_eq.symm

/-- **Correctness of Algorithm 1 (`a:slatt`, `main.tex` L646–670)**: Given exact predecessor lists
representing $E^*$ and any list `order` covering all vertices, Algorithm 1 outputs exactly the
tight pairs of `G` at threshold `γ`. -/
theorem slattAlg_correct [Fintype V] [DecidableEq V] (γ : ℝ) {preds : V → Finset V}
    (hpreds : ∀ u v, u ∈ preds v ↔ ReflTransGen G.Adj u v) {order : List V}
    (horder : ∀ v : V, v ∈ order) (u v : V) :
    (u, v) ∈ G.slattAlg γ preds order ↔ G.IsTightPair γ u v := by
  have hmem : (u, v) ∈ G.slattAlg γ preds order ↔
      u ∈ slattPhase3 preds order (slattPhase2 preds (G.slattPhase1 γ preds)) v := by
    simp only [slattAlg, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨v', u', hu', rfl, rfl⟩
      exact hu'
    · intro hu
      exact ⟨v, u, hu, rfl, rfl⟩
  rw [hmem, G.slattPhase3_spec γ hpreds horder u v]
  have h := congrFun (congrArg Membership.mem (G.tightPairs_eq_tightenRight_tightenLeft γ)) (u, v)
  simpa only [Set.mem_ofPred_eq, eq_iff_iff] using h.symm

end SlattAlgorithm

end VertexWeightedDigraph

end Papers.arxiv_2506_09966
