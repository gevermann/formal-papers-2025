module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on $l$-Nearly Independent Vertex Sets

This module formalizes the foundational definitions, isomorphism invariance, and disjoint-union
identities for $l$-nearly independent vertex sets of finite simple graphs from Dossou-Olory and
Andriantiana, *On the average size of $1$-nearly independent vertex sets in graphs*
(`arXiv:2510.23670`).

## Main declarations

- `isNearlyIndepSet`, `nearlyIndepSets`: predicate and `Finset` of vertex subsets inducing
  exactly $l$ edges.
- `sigma`, `sigmaCard`, `sizeSum`, `avgSize`, `nearlyIndepPoly`: count $\sigma_l(G)$,
  size-stratified count $\sigma_l(G, k)$, total cardinality $S_l(G)$, average size $av_l(G)$,
  and generating polynomial $I_l(G; x)$.
- `sigma_iso`, `sigmaCard_iso`, `sizeSum_iso`, `avgSize_iso`: graph isomorphism invariance.
- `sigmaCard_one_sum`, `sigma_one_sum`: disjoint-union count decompositions.
- `nearlyIndepPoly_one_sum`, `sizeSum_one_sum`: disjoint-union polynomial and size-sum
  identities.
- `sigma_zero_sum`, `avgSize_zero_sum`: disjoint-union count and additivity of $av_0$.

## Source correspondence

- Section 2 (`\label{Sect:Prelim}`): definitions of $\mathcal{S}_l(G)$, $\sigma_l(G)$,
  $\sigma_l(G, k)$, $S_l(G)$, $av_l(G)$, $I_l(G; x)$; `\label{Lem:1}`, `\label{G1UnionG2}`,
  and `\label{0G1UnionG2}`.
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph Polynomial

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A finite vertex subset $S \subseteq V$ is an $l$-nearly independent vertex set of $G$ if
the subgraph induced by $S$ in $G$ contains exactly $l$ edges. -/
noncomputable def isNearlyIndepSet (l : ℕ) (S : Finset V) : Prop :=
  by classical exact (G.induce (S : Set V)).edgeFinset.card = l

theorem isNearlyIndepSet_def (l : ℕ) (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    isNearlyIndepSet G l S ↔ (G.induce (S : Set V)).edgeFinset.card = l := by
  classical
  unfold isNearlyIndepSet
  congr!

@[simp]
theorem isNearlyIndepSet_zero_iff (S : Finset V) :
    isNearlyIndepSet G 0 S ↔ G.IsIndepSet (S : Set V) := by
  classical
  rw [isNearlyIndepSet_def, Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty,
    SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv huv hadj
    have hadj' : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [h] at hadj'
    exact hadj'
  · intro h
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    intro hadj
    by_cases huv : u = v
    · subst huv; exact G.ne_of_adj hadj rfl
    · exact h hu hv huv hadj

@[simp]
theorem isNearlyIndepSet_empty_iff (l : ℕ) :
    isNearlyIndepSet G l ∅ ↔ l = 0 := by
  classical
  rw [isNearlyIndepSet_def]
  have hemp : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
    rw [SimpleGraph.edgeFinset_eq_empty]
    ext ⟨_, hx⟩
    simp at hx
  rw [hemp, Finset.card_empty, eq_comm]

/-- The finite set $\mathcal{S}_l(G)$ of all $l$-nearly independent vertex subsets of $G$. -/
noncomputable def nearlyIndepSets [Fintype V] (l : ℕ) : Finset (Finset V) :=
  by classical exact Finset.univ.filter (fun S ↦ isNearlyIndepSet G l S)

@[simp]
theorem mem_nearlyIndepSets [Fintype V] {l : ℕ} {S : Finset V} :
    S ∈ nearlyIndepSets G l ↔ isNearlyIndepSet G l S := by
  classical
  unfold nearlyIndepSets
  simp

/-- The total number $\sigma_l(G) = |\mathcal{S}_l(G)|$ of $l$-nearly independent vertex sets
of $G$. -/
noncomputable def sigma [Fintype V] (l : ℕ) : ℕ :=
  (nearlyIndepSets G l).card

theorem sigma_def [Fintype V] (l : ℕ) :
    sigma G l = (nearlyIndepSets G l).card := by
  rfl

/-- The number $\sigma_l(G, k)$ of $l$-nearly independent vertex sets of $G$ having
cardinality $k$. -/
noncomputable def sigmaCard [Fintype V] (l k : ℕ) : ℕ :=
  ((nearlyIndepSets G l).filter (fun S ↦ S.card = k)).card

theorem sigmaCard_def [Fintype V] (l k : ℕ) :
    sigmaCard G l k = ((nearlyIndepSets G l).filter (fun S ↦ S.card = k)).card := by
  rfl

/-- The sum $S_l(G) = \sum_{S \in \mathcal{S}_l(G)} |S|$ of cardinalities of all $l$-nearly
independent vertex sets of $G$. -/
noncomputable def sizeSum [Fintype V] (l : ℕ) : ℕ :=
  ∑ S ∈ nearlyIndepSets G l, S.card

theorem sizeSum_def [Fintype V] (l : ℕ) :
    sizeSum G l = ∑ S ∈ nearlyIndepSets G l, S.card := by
  rfl

/-- The average size $av_l(G) = S_l(G) / \sigma_l(G)$ of an $l$-nearly independent vertex set
of $G$ (equal to $0$ when $\mathcal{S}_l(G) = \emptyset$). -/
noncomputable def avgSize [Fintype V] (l : ℕ) : ℚ :=
  (sizeSum G l : ℚ) / (sigma G l : ℚ)

theorem avgSize_def [Fintype V] (l : ℕ) :
    avgSize G l = (sizeSum G l : ℚ) / (sigma G l : ℚ) := by
  rfl

/-- The $l$-nearly independent vertex polynomial
$I_l(G; x) = \sum_{k \ge 0} \sigma_l(G, k) x^k$ of $G$. -/
noncomputable def nearlyIndepPoly [Fintype V] (l : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (Fintype.card V + 1), Polynomial.monomial k (sigmaCard G l k : ℚ)

theorem nearlyIndepPoly_def [Fintype V] (l : ℕ) :
    nearlyIndepPoly G l =
      ∑ k ∈ Finset.range (Fintype.card V + 1), Polynomial.monomial k (sigmaCard G l k : ℚ) := by
  rfl

end Definitions

section BasicProperties

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every $l$-nearly independent vertex set has cardinality at most $|V|$. -/
theorem sigmaCard_eq_zero_of_card_lt {l m : ℕ} (hm : Fintype.card V < m) :
    sigmaCard G l m = 0 := by
  rw [sigmaCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hcard
  have hle := Finset.card_le_univ S
  omega

/-- The $m$-th coefficient of the $l$-nearly independent vertex polynomial is $\sigma_l(G, m)$. -/
@[simp]
theorem coeff_nearlyIndepPoly (l m : ℕ) :
    (nearlyIndepPoly G l).coeff m = (sigmaCard G l m : ℚ) := by
  have hlcoeff : (nearlyIndepPoly G l).coeff m = Polynomial.lcoeff ℚ m (nearlyIndepPoly G l) := rfl
  rw [hlcoeff, nearlyIndepPoly_def, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hm
  · rfl
  · rw [sigmaCard_eq_zero_of_card_lt G (show Fintype.card V < m by omega)]
    simp

/-- The total count $\sigma_l(G)$ equals the sum of size-stratified counts $\sigma_l(G, k)$. -/
theorem sigma_eq_sum_sigmaCard (l : ℕ) :
    sigma G l = ∑ k ∈ Finset.range (Fintype.card V + 1), sigmaCard G l k := by
  classical
  have hpart : nearlyIndepSets G l =
      (Finset.range (Fintype.card V + 1)).biUnion
        (fun k ↦ (nearlyIndepSets G l).filter (fun S ↦ S.card = k)) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S), h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  rw [sigma_def, hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ (sigmaCard_def G l k).symm
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hSi hSj ↦
      hij ((Finset.mem_filter.mp hSi).2.symm.trans (Finset.mem_filter.mp hSj).2)

/-- The total cardinality sum $S_l(G)$ equals $\sum_{k=0}^{|V|} k \cdot \sigma_l(G, k)$. -/
theorem sizeSum_eq_sum_mul_sigmaCard (l : ℕ) :
    sizeSum G l = ∑ k ∈ Finset.range (Fintype.card V + 1), k * sigmaCard G l k := by
  classical
  have hpart : nearlyIndepSets G l =
      (Finset.range (Fintype.card V + 1)).biUnion
        (fun k ↦ (nearlyIndepSets G l).filter (fun S ↦ S.card = k)) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S), h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  rw [sizeSum_def, hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun S hS ↦ (Finset.mem_filter.mp hS).2), Finset.sum_const,
      smul_eq_mul, Nat.mul_comm, sigmaCard_def]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hSi hSj ↦
      hij ((Finset.mem_filter.mp hSi).2.symm.trans (Finset.mem_filter.mp hSj).2)

@[simp]
theorem eval_one_nearlyIndepPoly (l : ℕ) :
    (nearlyIndepPoly G l).eval 1 = (sigma G l : ℚ) := by
  have heval : (nearlyIndepPoly G l).eval 1 = Polynomial.evalRingHom 1 (nearlyIndepPoly G l) := rfl
  rw [heval, nearlyIndepPoly_def, map_sum, sigma_eq_sum_sigmaCard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.evalRingHom]

@[simp]
theorem eval_one_derivative_nearlyIndepPoly (l : ℕ) :
    (Polynomial.derivative (nearlyIndepPoly G l)).eval 1 = (sizeSum G l : ℚ) := by
  have heval : (Polynomial.derivative (nearlyIndepPoly G l)).eval 1 =
      Polynomial.evalRingHom 1 (Polynomial.derivative (nearlyIndepPoly G l)) := rfl
  rw [heval, nearlyIndepPoly_def, map_sum, map_sum, sizeSum_eq_sum_mul_sigmaCard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_monomial]
  simp [Polynomial.evalRingHom, mul_comm]

/-- The empty set is the unique independent vertex set of cardinality $0$. -/
@[simp]
theorem sigmaCard_zero_zero : sigmaCard G 0 0 = 1 := by
  have h : (nearlyIndepSets G 0).filter (fun S ↦ S.card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff,
      Finset.card_eq_zero, Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl
    simp [SimpleGraph.isIndepSet_iff]
  rw [sigmaCard_def, h, Finset.card_singleton]

/-- No $l$-nearly independent vertex set has cardinality $0$ when $l > 0$. -/
theorem sigmaCard_pos_zero {l : ℕ} (hl : 0 < l) : sigmaCard G l 0 = 0 := by
  rw [sigmaCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS h0
  rw [Finset.card_eq_zero] at h0
  subst h0
  rw [mem_nearlyIndepSets, isNearlyIndepSet_empty_iff] at hS
  omega

/-- Every $1$-nearly independent vertex set has cardinality at least $2$. -/
theorem sigmaCard_one_of_lt_two {k : ℕ} (hk : k < 2) : sigmaCard G 1 k = 0 := by
  classical
  rw [sigmaCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hcard
  rw [mem_nearlyIndepSets, isNearlyIndepSet_def] at hS
  have hle : (G.induce (S : Set V)).edgeFinset.card ≤ S.card.choose 2 := by
    calc (G.induce (S : Set V)).edgeFinset.card
        ≤ (⊤ : SimpleGraph (S : Set V)).edgeFinset.card :=
          Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
      _ = (Fintype.card (S : Set V)).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
      _ = S.card.choose 2 := by simp
  have hltS : S.card < 2 := by omega
  have hch : S.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt hltS
  omega

/-- Every finite simple graph has at least one independent vertex set (namely $\emptyset$). -/
theorem sigma_zero_pos : 0 < sigma G 0 := by
  rw [sigma_def, Finset.card_pos]
  exact ⟨∅, by simp⟩

/-- The number of independent vertex sets of a finite simple graph is nonzero. -/
theorem sigma_zero_ne_zero : sigma G 0 ≠ 0 :=
  (sigma_zero_pos G).ne'

/-- The average size $av_l(G)$ is always nonnegative. -/
theorem avgSize_nonneg (l : ℕ) : 0 ≤ avgSize G l := by
  rw [avgSize_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A finite simple graph has a $1$-nearly independent vertex set iff it is not edgeless. -/
theorem sigma_one_pos_iff : 0 < sigma G 1 ↔ G ≠ ⊥ := by
  classical
  rw [sigma_def, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩ hbot
    rw [mem_nearlyIndepSets, isNearlyIndepSet_def] at hS
    subst hbot
    rw [Finset.card_eq_one] at hS
    rcases hS with ⟨e, he⟩
    have hmem : e ∈ ((⊥ : SimpleGraph V).induce (S : Set V)).edgeFinset := by
      have he' : ((⊥ : SimpleGraph V).induce (S : Set V)).edgeFinset = {e} := by
        convert he
      rw [he']
      exact Finset.mem_singleton_self e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hmem
      exact hmem
  · intro hne
    have hedge : G.edgeFinset.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, SimpleGraph.edgeFinset_eq_empty]
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have huv : u ≠ v := G.ne_of_adj he
      let S : Finset V := insert u {v}
      refine ⟨S, ?_⟩
      rw [mem_nearlyIndepSets, isNearlyIndepSet_def]
      have hcard : S.card = 2 := Finset.card_pair huv
      have huS : u ∈ S := Finset.mem_insert_self u {v}
      have hvS : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hle : (G.induce (S : Set V)).edgeFinset.card ≤ 1 := by
        calc (G.induce (S : Set V)).edgeFinset.card
            ≤ (⊤ : SimpleGraph (S : Set V)).edgeFinset.card :=
              Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
          _ = (Fintype.card (S : Set V)).choose 2 :=
              SimpleGraph.card_edgeFinset_top_eq_card_choose_two
          _ = 1 := by simp [hcard]
      have hpos : 0 < (G.induce (S : Set V)).edgeFinset.card := by
        rw [Finset.card_pos]
        refine ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact he
      omega

/-- An edgeless graph has $\sigma_1(G) = 0$. -/
theorem sigma_one_eq_zero_of_eq_bot (h : G = ⊥) : sigma G 1 = 0 := by
  by_contra hne
  exact (sigma_one_pos_iff G).mp (Nat.pos_of_ne_zero hne) h

/-- An edgeless graph has $S_1(G) = 0$. -/
theorem sizeSum_one_eq_zero_of_eq_bot (h : G = ⊥) : sizeSum G 1 = 0 := by
  have hemp : nearlyIndepSets G 1 = ∅ :=
    Finset.card_eq_zero.mp (sigma_one_eq_zero_of_eq_bot G h)
  simp [sizeSum_def, hemp]

/-- An edgeless graph has $av_1(G) = 0$. -/
theorem avgSize_one_eq_zero_of_eq_bot (h : G = ⊥) : avgSize G 1 = 0 := by
  simp [avgSize_def, sizeSum_one_eq_zero_of_eq_bot G h, sigma_one_eq_zero_of_eq_bot G h]

/-- A finite simple graph satisfies $av_1(G) = 0$ if and only if it is edgeless. -/
theorem avgSize_one_eq_zero_iff : avgSize G 1 = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < sigma G 1 := (sigma_one_pos_iff G).mpr hne
    have hspos : 0 < sizeSum G 1 := by
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
      have hScard : 0 < S.card := by
        by_contra hc
        simp only [not_lt, nonpos_iff_eq_zero, Finset.card_eq_zero] at hc
        subst hc
        rw [mem_nearlyIndepSets, isNearlyIndepSet_empty_iff] at hS
        omega
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨S, hS, hScard⟩
    have hq : (0 : ℚ) < avgSize G 1 := by
      rw [avgSize_def]
      exact div_pos (Nat.cast_pos.mpr hspos) (Nat.cast_pos.mpr hpos)
    linarith
  · exact avgSize_one_eq_zero_of_eq_bot G

end BasicProperties

section Isomorphism

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma card_edgeFinset_iso {A B : Type*} [Fintype A] [Fintype B]
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : G₁.edgeFinset.card = G₂.edgeFinset.card := by
  classical
  rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
  exact Fintype.card_congr e.mapEdgeSet

/-- Graph isomorphisms preserve $l$-nearly independent vertex sets. -/
theorem isNearlyIndepSet_map_iso_iff (e : G ≃g H) (l : ℕ) (S : Finset V) :
    isNearlyIndepSet H l (S.map e.toEquiv.toEmbedding) ↔ isNearlyIndepSet G l S := by
  classical
  rw [isNearlyIndepSet_def, isNearlyIndepSet_def]
  have himg : ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (S : Set V) := by
    ext x
    simp
  have hbij : Set.BijOn e (S : Set V) ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    rw [himg]
    exact e.injective.injOn.bijOn_image
  have hiso : (G.induce (S : Set V)) ≃g
      (H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)) :=
    e.induce hbij
  have hcard := card_edgeFinset_iso hiso
  omega

private lemma mem_map_symm_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Finset W) (x : W) :
    x ∈ (T.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding ↔ x ∈ T := by
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ⟨b, hb, hab⟩, hax⟩
    have hbx : b = x := by
      calc b = e (e.symm b) := (e.toEquiv.apply_symm_apply b).symm
        _ = e a := congrArg e hab
        _ = x := hax
    rwa [← hbx]
  · intro hx
    exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.toEquiv.apply_symm_apply x⟩

variable [Fintype V] [Fintype W]

/-- Isomorphic finite simple graphs have the same $\sigma_l$. -/
theorem sigma_iso (e : G ≃g H) (l : ℕ) : sigma G l = sigma H l := by
  rw [sigma_def, sigma_def]
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_nearlyIndepSets] at hS ⊢
    exact (isNearlyIndepSet_map_iso_iff e l S).mpr hS
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro T hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_nearlyIndepSets] at hT ⊢
      exact (isNearlyIndepSet_map_iso_iff e.symm l T).mpr hT
    · ext x
      exact mem_map_symm_iso e T x

/-- Isomorphic finite simple graphs have the same $\sigma_l(\cdot, k)$. -/
theorem sigmaCard_iso (e : G ≃g H) (l k : ℕ) : sigmaCard G l k = sigmaCard H l k := by
  rw [sigmaCard_def, sigmaCard_def]
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hS ⊢
    exact ⟨(isNearlyIndepSet_map_iso_iff e l S).mpr hS.1, by simp [hS.2]⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro T hT
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_nearlyIndepSets]
      exact ⟨(isNearlyIndepSet_map_iso_iff e.symm l T).mpr hT.1, by simp [hT.2]⟩
    · ext x
      exact mem_map_symm_iso e T x

/-- Isomorphic finite simple graphs have the same $S_l$. -/
theorem sizeSum_iso (e : G ≃g H) (l : ℕ) : sizeSum G l = sizeSum H l := by
  rw [sizeSum_def, sizeSum_def]
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_nearlyIndepSets] at hS ⊢
    exact (isNearlyIndepSet_map_iso_iff e l S).mpr hS
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro T hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_nearlyIndepSets] at hT ⊢
      exact (isNearlyIndepSet_map_iso_iff e.symm l T).mpr hT
    · ext x
      exact mem_map_symm_iso e T x
  · intro S _
    simp

/-- Isomorphic finite simple graphs have the same average size $av_l$. -/
theorem avgSize_iso (e : G ≃g H) (l : ℕ) : avgSize G l = avgSize H l := by
  simp [avgSize_def, sizeSum_iso e l, sigma_iso e l]

/-- Isomorphic finite simple graphs have the same $l$-nearly independent vertex polynomial. -/
theorem nearlyIndepPoly_iso (e : G ≃g H) (l : ℕ) :
    nearlyIndepPoly G l = nearlyIndepPoly H l := by
  ext m
  simp [sigmaCard_iso e l m]

end Isomorphism

section DisjointUnion

private noncomputable def splitSumFinset {V₁ V₂ : Type*} (S : Finset (V₁ ⊕ V₂)) :
    Finset V₁ × Finset V₂ :=
  (S.preimage Sum.inl Sum.inl_injective.injOn, S.preimage Sum.inr Sum.inr_injective.injOn)

private def joinSumFinset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (p : Finset V₁ × Finset V₂) : Finset (V₁ ⊕ V₂) :=
  p.1.map Function.Embedding.inl ∪ p.2.map Function.Embedding.inr

private lemma split_joinSumFinset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (p : Finset V₁ × Finset V₂) :
    splitSumFinset (joinSumFinset p) = p := by
  ext x <;> simp [splitSumFinset, joinSumFinset]

private lemma join_splitSumFinset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S : Finset (V₁ ⊕ V₂)) :
    joinSumFinset (splitSumFinset S) = S := by
  ext x
  cases x <;> simp [splitSumFinset, joinSumFinset]

private lemma card_joinSumFinset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (p : Finset V₁ × Finset V₂) :
    (joinSumFinset p).card = p.1.card + p.2.card := by
  rw [joinSumFinset, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, h⟩
    cases h

private lemma edgeCard_induce_joinSumFinset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (p : Finset V₁ × Finset V₂) :
    by
      classical
      exact ((G₁ ⊕g G₂).induce (joinSumFinset p : Set (V₁ ⊕ V₂))).edgeFinset.card =
        (G₁.induce (p.1 : Set V₁)).edgeFinset.card +
          (G₂.induce (p.2 : Set V₂)).edgeFinset.card := by
  classical
  let eVert : ((p.1 : Set V₁) ⊕ (p.2 : Set V₂)) ≃
      ((joinSumFinset p : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) :=
    { toFun := fun
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, by simp [joinSumFinset, Finset.mem_coe.mp hx]⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, by simp [joinSumFinset, Finset.mem_coe.mp hy]⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl x, hz => Sum.inl ⟨x, by simpa [joinSumFinset] using hz⟩
        | Sum.inr y, hz => Sum.inr ⟨y, by simpa [joinSumFinset] using hz⟩
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl }
  have hiso : ((G₁.induce (p.1 : Set V₁)) ⊕g (G₂.induce (p.2 : Set V₂))) ≃g
      ((G₁ ⊕g G₂).induce (joinSumFinset p : Set (V₁ ⊕ V₂))) :=
    { toEquiv := eVert
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [eVert] }
  have hcard := card_edgeFinset_iso hiso
  rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet] at hcard
  rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
  have hsum : Fintype.card ((G₁.induce (p.1 : Set V₁)) ⊕g (G₂.induce (p.2 : Set V₂))).edgeSet =
      Fintype.card (G₁.induce (p.1 : Set V₁)).edgeSet +
        Fintype.card (G₂.induce (p.2 : Set V₂)).edgeSet := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr SimpleGraph.edgeSetSumEquiv
  omega

private lemma isNearlyIndepSet_joinSumFinset_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (l : ℕ) (p : Finset V₁ × Finset V₂) :
    isNearlyIndepSet (G₁ ⊕g G₂) l (joinSumFinset p) ↔
      ∃ l₁ l₂, l₁ + l₂ = l ∧ isNearlyIndepSet G₁ l₁ p.1 ∧ isNearlyIndepSet G₂ l₂ p.2 := by
  classical
  have hedge := edgeCard_induce_joinSumFinset G₁ G₂ p
  rw [isNearlyIndepSet_def]
  constructor
  · intro h
    refine ⟨(G₁.induce (p.1 : Set V₁)).edgeFinset.card,
      (G₂.induce (p.2 : Set V₂)).edgeFinset.card, ?_, ?_, ?_⟩
    · omega
    · rw [isNearlyIndepSet_def]
    · rw [isNearlyIndepSet_def]
  · rintro ⟨l₁, l₂, rfl, h1, h2⟩
    rw [isNearlyIndepSet_def] at h1 h2
    omega

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

/-- Disjoint-union decomposition for $\sigma_0(G_1 \cup G_2, k)$. -/
theorem sigmaCard_zero_sum (k : ℕ) :
    sigmaCard (G₁ ⊕g G₂) 0 k =
      ∑ l ∈ Finset.range (k + 1), sigmaCard G₁ 0 l * sigmaCard G₂ 0 (k - l) := by
  classical
  let P := Finset.range (k + 1)
  have hcard_sum :
      (∑ l ∈ P, sigmaCard G₁ 0 l * sigmaCard G₂ 0 (k - l)) =
        (P.biUnion fun l ↦
          ((nearlyIndepSets G₁ 0).filter (fun A ↦ A.card = l)) ×ˢ
            ((nearlyIndepSets G₂ 0).filter (fun B ↦ B.card = k - l))).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.card_product, sigmaCard_def, sigmaCard_def]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      exact hij (hp₁.1.2.symm.trans hp₂.1.2)
  rw [sigmaCard_def, hcard_sum]
  refine Finset.card_bij (fun S _ ↦ splitSumFinset S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hS
    have hjoin := join_splitSumFinset S
    have hS1 : isNearlyIndepSet (G₁ ⊕g G₂) 0 (joinSumFinset (splitSumFinset S)) := by
      rw [hjoin]
      exact hS.1
    obtain ⟨l₁, l₂, hl12, h1, h2⟩ := (isNearlyIndepSet_joinSumFinset_iff G₁ G₂ 0 _).mp hS1
    have hl1 : l₁ = 0 := by omega
    have hl2 : l₂ = 0 := by omega
    subst hl1 hl2
    have hcard : (splitSumFinset S).1.card + (splitSumFinset S).2.card = k := by
      rw [← card_joinSumFinset, hjoin]
      exact hS.2
    simp only [P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_filter, mem_nearlyIndepSets]
    exact ⟨(splitSumFinset S).1.card, by omega, ⟨h1, rfl⟩, ⟨h2, by omega⟩⟩
  · intro S₁ _ S₂ _ h
    rw [← join_splitSumFinset S₁, ← join_splitSumFinset S₂, h]
  · intro p hp
    simp only [P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_filter, mem_nearlyIndepSets] at hp
    rcases hp with ⟨l, hl, ⟨h1e, h1c⟩, ⟨h2e, h2c⟩⟩
    refine ⟨joinSumFinset p, ?_, split_joinSumFinset p⟩
    simp only [Finset.mem_filter, mem_nearlyIndepSets]
    refine ⟨(isNearlyIndepSet_joinSumFinset_iff G₁ G₂ 0 p).mpr ⟨0, 0, rfl, h1e, h2e⟩, ?_⟩
    rw [card_joinSumFinset]
    omega

/-- Multiplicativity of $\sigma_0$ under disjoint union. -/
theorem sigma_zero_sum :
    sigma (G₁ ⊕g G₂) 0 = sigma G₁ 0 * sigma G₂ 0 := by
  classical
  rw [sigma_def, sigma_def, sigma_def, ← Finset.card_product]
  refine Finset.card_bij (fun S _ ↦ splitSumFinset S) ?_ ?_ ?_
  · intro S hS
    rw [mem_nearlyIndepSets, ← join_splitSumFinset S,
      isNearlyIndepSet_joinSumFinset_iff] at hS
    rcases hS with ⟨l₁, l₂, hl, h1, h2⟩
    have hl1 : l₁ = 0 := by omega
    have hl2 : l₂ = 0 := by omega
    subst hl1 hl2
    simp only [Finset.mem_product, mem_nearlyIndepSets]
    exact ⟨h1, h2⟩
  · intro S₁ _ S₂ _ h
    rw [← join_splitSumFinset S₁, ← join_splitSumFinset S₂, h]
  · intro p hp
    simp only [Finset.mem_product, mem_nearlyIndepSets] at hp
    refine ⟨joinSumFinset p, ?_, split_joinSumFinset p⟩
    rw [mem_nearlyIndepSets, isNearlyIndepSet_joinSumFinset_iff]
    exact ⟨0, 0, rfl, hp.1, hp.2⟩

/-- Disjoint-union decomposition for $S_0(G_1 \cup G_2)$. -/
theorem sizeSum_zero_sum :
    sizeSum (G₁ ⊕g G₂) 0 = sizeSum G₁ 0 * sigma G₂ 0 + sigma G₁ 0 * sizeSum G₂ 0 := by
  classical
  rw [sizeSum_def]
  have hbij :
      (∑ S ∈ nearlyIndepSets (G₁ ⊕g G₂) 0, S.card) =
        ∑ p ∈ (nearlyIndepSets G₁ 0) ×ˢ (nearlyIndepSets G₂ 0), (p.1.card + p.2.card) := by
    refine Finset.sum_bij (fun S _ ↦ splitSumFinset S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_nearlyIndepSets, ← join_splitSumFinset S,
        isNearlyIndepSet_joinSumFinset_iff] at hS
      rcases hS with ⟨l₁, l₂, hl, h1, h2⟩
      have hl1 : l₁ = 0 := by omega
      have hl2 : l₂ = 0 := by omega
      subst hl1 hl2
      simp only [Finset.mem_product, mem_nearlyIndepSets]
      exact ⟨h1, h2⟩
    · intro S₁ _ S₂ _ h
      rw [← join_splitSumFinset S₁, ← join_splitSumFinset S₂, h]
    · intro p hp
      simp only [Finset.mem_product, mem_nearlyIndepSets] at hp
      refine ⟨joinSumFinset p, ?_, split_joinSumFinset p⟩
      rw [mem_nearlyIndepSets, isNearlyIndepSet_joinSumFinset_iff]
      exact ⟨0, 0, rfl, hp.1, hp.2⟩
    · intro S _
      rw [← card_joinSumFinset, join_splitSumFinset]
  rw [hbij, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
  simp [sizeSum_def, sigma_def, Finset.sum_mul, Finset.mul_sum, mul_comm]

/-- Additivity of the average independent-set size $av_0$ under disjoint union. -/
theorem avgSize_zero_sum :
    avgSize (G₁ ⊕g G₂) 0 = avgSize G₁ 0 + avgSize G₂ 0 := by
  have h1 : (sigma G₁ 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (sigma_zero_ne_zero G₁)
  have h2 : (sigma G₂ 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (sigma_zero_ne_zero G₂)
  rw [avgSize_def, avgSize_def, avgSize_def, sigma_zero_sum, sizeSum_zero_sum]
  push_cast
  field_simp

/-- Disjoint-union decomposition for $\sigma_1(G_1 \cup G_2, k)$. -/
theorem sigmaCard_one_sum (k : ℕ) :
    sigmaCard (G₁ ⊕g G₂) 1 k =
      ∑ l ∈ Finset.Icc 2 k,
        (sigmaCard G₁ 1 l * sigmaCard G₂ 0 (k - l) +
          sigmaCard G₂ 1 l * sigmaCard G₁ 0 (k - l)) := by
  classical
  have hsum_range :
      (∑ l ∈ Finset.Icc 2 k,
        (sigmaCard G₁ 1 l * sigmaCard G₂ 0 (k - l) +
          sigmaCard G₂ 1 l * sigmaCard G₁ 0 (k - l))) =
      (∑ l ∈ Finset.range (k + 1), sigmaCard G₁ 1 l * sigmaCard G₂ 0 (k - l)) +
        (∑ l ∈ Finset.range (k + 1), sigmaCard G₂ 1 l * sigmaCard G₁ 0 (k - l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_subset ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact Finset.mem_range.mpr (by omega)
    · intro l hl hnot
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc] at hnot
      have hlt : l < 2 := by omega
      simp [sigmaCard_one_of_lt_two G₁ hlt, sigmaCard_one_of_lt_two G₂ hlt]
  rw [hsum_range, sigmaCard_def]
  let A := (Finset.range (k + 1)).biUnion fun l ↦
    ((nearlyIndepSets G₁ 1).filter (fun X ↦ X.card = l)) ×ˢ
      ((nearlyIndepSets G₂ 0).filter (fun Y ↦ Y.card = k - l))
  let B := (Finset.range (k + 1)).biUnion fun l ↦
    ((nearlyIndepSets G₁ 0).filter (fun X ↦ X.card = k - l)) ×ˢ
      ((nearlyIndepSets G₂ 1).filter (fun Y ↦ Y.card = l))
  have hA : A.card = ∑ l ∈ Finset.range (k + 1), sigmaCard G₁ 1 l * sigmaCard G₂ 0 (k - l) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.card_product, sigmaCard_def, sigmaCard_def]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      exact hij (hp₁.1.2.symm.trans hp₂.1.2)
  have hB : B.card = ∑ l ∈ Finset.range (k + 1), sigmaCard G₂ 1 l * sigmaCard G₁ 0 (k - l) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.card_product, Nat.mul_comm, sigmaCard_def, sigmaCard_def]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      exact hij (hp₁.2.2.symm.trans hp₂.2.2)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
      mem_nearlyIndepSets, isNearlyIndepSet_def] at hpA hpB
    rcases hpA with ⟨_, _, ⟨h1, _⟩, _⟩
    rcases hpB with ⟨_, _, ⟨h0, _⟩, _⟩
    omega
  rw [← hA, ← hB, ← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun S _ ↦ splitSumFinset S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hS
    have hjoin := join_splitSumFinset S
    have hS1 : isNearlyIndepSet (G₁ ⊕g G₂) 1 (joinSumFinset (splitSumFinset S)) := by
      rw [hjoin]
      exact hS.1
    obtain ⟨l₁, l₂, hl12, h1, h2⟩ := (isNearlyIndepSet_joinSumFinset_iff G₁ G₂ 1 _).mp hS1
    have hcard : (splitSumFinset S).1.card + (splitSumFinset S).2.card = k := by
      rw [← card_joinSumFinset, hjoin]
      exact hS.2
    rw [Finset.mem_union]
    by_cases hl1 : l₁ = 1
    · have hl2 : l₂ = 0 := by omega
      subst hl1 hl2
      left
      simp only [A, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
        Finset.mem_filter, mem_nearlyIndepSets]
      exact ⟨(splitSumFinset S).1.card, by omega, ⟨h1, rfl⟩, ⟨h2, by omega⟩⟩
    · have hl1' : l₁ = 0 := by omega
      have hl2 : l₂ = 1 := by omega
      subst hl1' hl2
      right
      simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
        Finset.mem_filter, mem_nearlyIndepSets]
      exact ⟨(splitSumFinset S).2.card, by omega, ⟨h1, by omega⟩, ⟨h2, rfl⟩⟩
  · intro S₁ _ S₂ _ h
    rw [← join_splitSumFinset S₁, ← join_splitSumFinset S₂, h]
  · intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hpA | hpB
    · simp only [A, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
        Finset.mem_filter, mem_nearlyIndepSets] at hpA
      rcases hpA with ⟨l, hl, ⟨h1e, h1c⟩, ⟨h2e, h2c⟩⟩
      refine ⟨joinSumFinset p, ?_, split_joinSumFinset p⟩
      simp only [Finset.mem_filter, mem_nearlyIndepSets]
      refine ⟨(isNearlyIndepSet_joinSumFinset_iff G₁ G₂ 1 p).mpr ⟨1, 0, rfl, h1e, h2e⟩, ?_⟩
      rw [card_joinSumFinset]
      omega
    · simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
        Finset.mem_filter, mem_nearlyIndepSets] at hpB
      rcases hpB with ⟨l, hl, ⟨h1e, h1c⟩, ⟨h2e, h2c⟩⟩
      refine ⟨joinSumFinset p, ?_, split_joinSumFinset p⟩
      simp only [Finset.mem_filter, mem_nearlyIndepSets]
      refine ⟨(isNearlyIndepSet_joinSumFinset_iff G₁ G₂ 1 p).mpr ⟨0, 1, rfl, h1e, h2e⟩, ?_⟩
      rw [card_joinSumFinset]
      omega

/-- Disjoint-union decomposition for $\sigma_1(G_1 \cup G_2)$. -/
theorem sigma_one_sum :
    sigma (G₁ ⊕g G₂) 1 = sigma G₁ 1 * sigma G₂ 0 + sigma G₂ 1 * sigma G₁ 0 := by
  classical
  rw [sigma_def, sigma_def, sigma_def, sigma_def, sigma_def,
    ← Finset.card_product, ← Finset.card_product]
  let A := (nearlyIndepSets G₁ 1) ×ˢ (nearlyIndepSets G₂ 0)
  let B := (nearlyIndepSets G₂ 1) ×ˢ (nearlyIndepSets G₁ 0)
  let B' := (nearlyIndepSets G₁ 0) ×ˢ (nearlyIndepSets G₂ 1)
  have hB' : B.card = B'.card := by
    rw [Finset.card_product, Finset.card_product, Nat.mul_comm]
  have hdisj : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B', Finset.mem_product, mem_nearlyIndepSets, isNearlyIndepSet_def] at hpA hpB
    omega
  rw [hB', ← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun S _ ↦ splitSumFinset S) ?_ ?_ ?_
  · intro S hS
    rw [mem_nearlyIndepSets, ← join_splitSumFinset S,
      isNearlyIndepSet_joinSumFinset_iff] at hS
    rcases hS with ⟨l₁, l₂, hl, h1, h2⟩
    simp only [A, B', Finset.mem_union, Finset.mem_product, mem_nearlyIndepSets]
    by_cases hl1 : l₁ = 1
    · have hl2 : l₂ = 0 := by omega
      subst hl1 hl2
      exact Or.inl ⟨h1, h2⟩
    · have hl1' : l₁ = 0 := by omega
      have hl2 : l₂ = 1 := by omega
      subst hl1' hl2
      exact Or.inr ⟨h1, h2⟩
  · intro S₁ _ S₂ _ h
    rw [← join_splitSumFinset S₁, ← join_splitSumFinset S₂, h]
  · intro p hp
    simp only [A, B', Finset.mem_union, Finset.mem_product, mem_nearlyIndepSets] at hp
    refine ⟨joinSumFinset p, ?_, split_joinSumFinset p⟩
    rw [mem_nearlyIndepSets, isNearlyIndepSet_joinSumFinset_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, 0, rfl, h1, h2⟩
    · exact ⟨0, 1, rfl, h1, h2⟩

/-- Polynomial identity
$I_1(G_1 \cup G_2; x) = I_1(G_1; x) I_0(G_2; x) + I_1(G_2; x) I_0(G_1; x)$. -/
theorem nearlyIndepPoly_one_sum :
    nearlyIndepPoly (G₁ ⊕g G₂) 1 =
      nearlyIndepPoly G₁ 1 * nearlyIndepPoly G₂ 0 +
        nearlyIndepPoly G₂ 1 * nearlyIndepPoly G₁ 0 := by
  ext k
  simp only [coeff_add, Polynomial.coeff_mul, coeff_nearlyIndepPoly, sigmaCard_one_sum,
    Nat.cast_sum, Nat.cast_add, Nat.cast_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    (sigmaCard G₁ 1 a : ℚ) * (sigmaCard G₂ 0 b : ℚ)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    (sigmaCard G₂ 1 a : ℚ) * (sigmaCard G₁ 0 b : ℚ)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_subset ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact Finset.mem_range.mpr (by omega)
  · intro l hl hnot
    rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc] at hnot
    have hlt : l < 2 := by omega
    simp [sigmaCard_one_of_lt_two G₁ hlt, sigmaCard_one_of_lt_two G₂ hlt]

/-- Disjoint-union decomposition for $S_1(G_1 \cup G_2)$. -/
theorem sizeSum_one_sum :
    sizeSum (G₁ ⊕g G₂) 1 =
      sizeSum G₁ 1 * sigma G₂ 0 + sigma G₁ 1 * sizeSum G₂ 0 +
        sizeSum G₂ 1 * sigma G₁ 0 + sigma G₂ 1 * sizeSum G₁ 0 := by
  have hderiv := congrArg (fun p : ℚ[X] ↦ (Polynomial.derivative p).eval 1)
    (nearlyIndepPoly_one_sum G₁ G₂)
  simp only [eval_one_derivative_nearlyIndepPoly, derivative_add, derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul, eval_one_nearlyIndepPoly] at hderiv
  rw [← add_assoc] at hderiv
  exact_mod_cast hderiv

end DisjointUnion

end Papers.arxiv_2510_23670
