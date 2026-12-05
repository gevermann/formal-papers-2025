module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Sparse Bounded Hop-Spanners (`arXiv:2504.05861`)

This module defines the shared graph-theoretic and geometric carriers for the formalization of
Sujoy Bhore, Timothy M. Chan, Zhengcheng Huang, Shakhar Smorodinsky, and Csaba D. Toth,
*"Sparse Bounded Hop-Spanners for Geometric Intersection Graphs"* (`arXiv:2504.05861`).

## Main definitions

* `IsHopSpanner`: multiplicative `t`-hop spanner of a simple graph, directly instantiating
  `SimpleGraph.IsMultSpanner`.
* `intersectionGraph`, `bipartiteGraph`, `bipartiteWithClique`, `bipartiteIntersectionGraph`,
  `incidenceGraph`: intersection and bipartite incidence graph constructions.
* `IsK22Free`: $K_{2,2}$-freeness ($4$-cycle avoidance).
* `HasBoundedDescriptionComplexity`: semi-algebraic sets in $\mathbb{R}^D$ defined by at most `s`
  polynomials of total degree at most `Δ`.
* `Halfspace`, `AxisAlignedBox`, `IsAxisAlignedHypercube`, `IsFatFamily`, `graphVCDim`:
  geometric object carriers and graph VC-dimension.
* Edge-count utilities: `edgeSet_ncard_eq_card_edgeFinset`, `edgeSet_ncard_le_of_le`,
  `edgeSet_ncard_bot`.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 1. Hop-Spanners -/

section HopSpanners

variable {V : Type*}

/-- A spanning subgraph `H` of `G` is a **`t`-hop spanner** of `G` if `H` is a multiplicative
`t`-spanner of `G` (using `SimpleGraph.IsMultSpanner` from `PaperLib`). -/
@[expose] def IsHopSpanner (G : SimpleGraph V) (t : ℕ) (H : SimpleGraph V) : Prop :=
  G.IsMultSpanner (t : ℝ) H

lemma isHopSpanner_iff_isMultSpanner {G H : SimpleGraph V} {t : ℕ} :
    IsHopSpanner G t H ↔ G.IsMultSpanner (t : ℝ) H := Iff.rfl

lemma isHopSpanner_iff_walk {G H : SimpleGraph V} {t : ℕ} :
    IsHopSpanner G t H ↔
      H ≤ G ∧ ∀ u v : V, G.Adj u v → ∃ p : H.Walk u v, p.length ≤ t := by
  constructor
  · intro h
    refine ⟨h.1, fun u v huv ↦ ?_⟩
    have hreach : G.Reachable u v := huv.reachable
    obtain ⟨hrH, hdist⟩ := h.2 u v hreach
    have hGdist : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
    dsimp only at hdist
    rw [hGdist, Nat.cast_one, mul_one] at hdist
    have hHdist : H.dist u v ≤ t := by exact_mod_cast hdist
    obtain ⟨p, hp⟩ := hrH.exists_walk_length_eq_dist
    exact ⟨p, hp.le.trans hHdist⟩
  · rintro ⟨hHG, hadj⟩
    refine ⟨hHG, fun u v hreach ↦ ?_⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    suffices hwalk : ∃ q : H.Walk u v, q.length ≤ t * p.length by
      obtain ⟨q, hq⟩ := hwalk
      refine ⟨q.reachable, ?_⟩
      have h1 : H.dist u v ≤ q.length := H.dist_le q
      have h2 : H.dist u v ≤ t * G.dist u v := by
        rw [← hp]
        exact h1.trans hq
      dsimp only
      exact_mod_cast h2
    clear hp hreach
    induction p with
    | nil => exact ⟨.nil, by simp⟩
    | @cons a b c hab rest ih =>
      obtain ⟨q₁, hq₁⟩ := hadj a b hab
      obtain ⟨q₂, hq₂⟩ := ih
      refine ⟨q₁.append q₂, ?_⟩
      simp only [Walk.length_append, Walk.length_cons]
      linarith

lemma isHopSpanner_iff_dist {G H : SimpleGraph V} {t : ℕ} :
    IsHopSpanner G t H ↔
      H ≤ G ∧ ∀ u v : V, G.Adj u v → H.Reachable u v ∧ H.dist u v ≤ t := by
  rw [isHopSpanner_iff_walk]
  constructor
  · rintro ⟨hHG, h⟩
    refine ⟨hHG, fun u v huv ↦ ?_⟩
    obtain ⟨p, hp⟩ := h u v huv
    exact ⟨p.reachable, (H.dist_le p).trans hp⟩
  · rintro ⟨hHG, h⟩
    refine ⟨hHG, fun u v huv ↦ ?_⟩
    obtain ⟨hr, hd⟩ := h u v huv
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact ⟨p, hp.le.trans hd⟩

lemma IsHopSpanner.le {G H : SimpleGraph V} {t : ℕ} (h : IsHopSpanner G t H) : H ≤ G :=
  h.1

lemma IsHopSpanner.mono_graph {G H H' : SimpleGraph V} {t : ℕ}
    (h : IsHopSpanner G t H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    IsHopSpanner G t H' :=
  SimpleGraph.IsMultSpanner.mono_graph h hHH' hH'G

lemma IsHopSpanner.mono_stretch {G H : SimpleGraph V} {t₁ t₂ : ℕ}
    (h : IsHopSpanner G t₁ H) (ht : t₁ ≤ t₂) :
    IsHopSpanner G t₂ H := by
  rw [isHopSpanner_iff_walk] at h ⊢
  refine ⟨h.1, fun u v huv ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.2 u v huv
  exact ⟨p, hp.trans ht⟩

lemma isHopSpanner_self (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    IsHopSpanner G t G := by
  rw [isHopSpanner_iff_walk]
  exact ⟨le_rfl, fun _ _ huv ↦ ⟨huv.toWalk, by simpa using ht⟩⟩

lemma isHopSpanner_bot (t : ℕ) : IsHopSpanner (⊥ : SimpleGraph V) t ⊥ := by
  rw [isHopSpanner_iff_walk]
  exact ⟨le_rfl, fun _ _ h ↦ h.elim⟩

lemma isHopSpanner_sup_of_le {G G₁ G₂ H₁ H₂ : SimpleGraph V} {t : ℕ}
    (hG : G ≤ G₁ ⊔ G₂) (hG₁ : G₁ ≤ G) (hG₂ : G₂ ≤ G)
    (h₁ : IsHopSpanner G₁ t H₁) (h₂ : IsHopSpanner G₂ t H₂) :
    IsHopSpanner G t (H₁ ⊔ H₂) := by
  rw [isHopSpanner_iff_walk] at h₁ h₂ ⊢
  refine ⟨sup_le (h₁.1.trans hG₁) (h₂.1.trans hG₂), fun u v huv ↦ ?_⟩
  rcases hG huv with h1 | h2
  · obtain ⟨p, hp⟩ := h₁.2 u v h1
    exact ⟨p.map (Hom.ofLE le_sup_left), by simpa using hp⟩
  · obtain ⟨p, hp⟩ := h₂.2 u v h2
    exact ⟨p.map (Hom.ofLE le_sup_right), by simpa using hp⟩

lemma isHopSpanner_biSup_of_le {ι : Type*} {s : Finset ι}
    {G : SimpleGraph V} {Gᵢ Hᵢ : ι → SimpleGraph V} {t : ℕ}
    (hcov : ∀ u v, G.Adj u v → ∃ i ∈ s, (Gᵢ i).Adj u v)
    (hle : ∀ i ∈ s, Gᵢ i ≤ G)
    (hspan : ∀ i ∈ s, IsHopSpanner (Gᵢ i) t (Hᵢ i)) :
    IsHopSpanner G t (⨆ i ∈ s, Hᵢ i) := by
  rw [isHopSpanner_iff_walk]
  refine ⟨iSup₂_le fun i hi ↦ (hspan i hi).le.trans (hle i hi), fun u v huv ↦ ?_⟩
  obtain ⟨i, hi, huvi⟩ := hcov u v huv
  obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp (hspan i hi)).2 u v huvi
  have hleH : Hᵢ i ≤ ⨆ j ∈ s, Hᵢ j := le_iSup₂ (f := fun j _ ↦ Hᵢ j) i hi
  exact ⟨p.map (Hom.ofLE hleH), by simpa using hp⟩

lemma edgeSet_ncard_eq_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]

lemma edgeSet_ncard_le_of_le [Finite V] {H G : SimpleGraph V} (h : H ≤ G) :
    H.edgeSet.ncard ≤ G.edgeSet.ncard :=
  Set.ncard_le_ncard (edgeSet_mono h) (Set.toFinite _)

lemma edgeSet_ncard_sup_le (H₁ H₂ : SimpleGraph V) :
    (H₁ ⊔ H₂).edgeSet.ncard ≤ H₁.edgeSet.ncard + H₂.edgeSet.ncard := by
  rw [edgeSet_sup]
  exact Set.ncard_union_le H₁.edgeSet H₂.edgeSet

lemma edgeSet_ncard_biSup_le [Finite V] {ι : Type*} (s : Finset ι) (H : ι → SimpleGraph V) :
    (⨆ i ∈ s, H i).edgeSet.ncard ≤ ∑ i ∈ s, (H i).edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (⨆ i ∈ s, H i).edgeSet := Fintype.ofFinite _
  have : ∀ i, Fintype (H i).edgeSet := fun _ ↦ Fintype.ofFinite _
  simp_rw [edgeSet_ncard_eq_card_edgeFinset]
  exact SimpleGraph.card_edgeFinset_biSup_le s H

lemma edgeSet_ncard_bot : (⊥ : SimpleGraph V).edgeSet.ncard = 0 := by
  simp

/-- Transporting a `t`-hop spanner along a graph isomorphism. -/
lemma isHopSpanner_map_iso {W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {t : ℕ} (hH : IsHopSpanner G t H) :
    ∃ H' : SimpleGraph W, IsHopSpanner G' t H' ∧
      H'.edgeSet.ncard = H.edgeSet.ncard := by
  let H' : SimpleGraph W := H.map e.toEquiv.toEmbedding
  refine ⟨H', ?_, ?_⟩
  · rw [isHopSpanner_iff_walk] at hH ⊢
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · intro u v huv
      rcases huv with ⟨_, a, b, hab, rfl, rfl⟩
      exact e.map_rel_iff.mpr (hH.1 hab)
    · have hpre : G.Adj (e.symm u) (e.symm v) := by
        simpa using e.symm.map_rel_iff.mpr huv
      obtain ⟨p, hp⟩ := hH.2 _ _ hpre
      have heq1 : e (e.symm u) = u := e.apply_symm_apply u
      have heq2 : e (e.symm v) = v := e.apply_symm_apply v
      let f : H →g H' :=
        ⟨e.toEquiv, fun {a b} hab ↦
          ⟨e.toEquiv.injective.ne hab.ne, a, b, hab, rfl, rfl⟩⟩
      exact ⟨(p.map f).copy heq1 heq2, by simpa using hp⟩
  · have hbij : H'.edgeSet = Sym2.map e.toEquiv '' H.edgeSet := by
      ext x
      induction x using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, Set.mem_image]
        constructor
        · rintro ⟨_, a, b, hab, rfl, rfl⟩
          exact ⟨s(a, b), hab, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          induction y using Sym2.ind with
          | _ a b =>
            have hmap : Sym2.map e.toEquiv s(a, b) = s(e a, e b) := rfl
            rw [hmap, Sym2.eq_iff] at hyx
            rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨e.toEquiv.injective.ne hy.ne, a, b, hy, rfl, rfl⟩
            · exact ⟨e.toEquiv.injective.ne hy.symm.ne, b, a, hy.symm, rfl, rfl⟩
    rw [hbij, Set.ncard_image_of_injective _ (Sym2.map.injective e.toEquiv.injective)]

end HopSpanners

/-! ### 2. Intersection, Bipartite, and Incidence Graphs -/

section Graphs

variable {ι U V X : Type*}

/-- The **intersection graph** of a family of sets `F : ι → Set X`: distinct vertices `i ≠ j`
are adjacent iff `(F i ∩ F j).Nonempty`. -/
@[expose] def intersectionGraph (F : ι → Set X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (F i ∩ F j).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
lemma intersectionGraph_adj {F : ι → Set X} {i j : ι} :
    (intersectionGraph F).Adj i j ↔ i ≠ j ∧ (F i ∩ F j).Nonempty := Iff.rfl

/-- The **bipartite graph** on `U ⊕ V` determined by a relation `R : U → V → Prop`. -/
@[expose] def bipartiteGraph (R : U → V → Prop) : SimpleGraph (U ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr v => R u v
    | Sum.inr v, Sum.inl u => R u v
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

@[simp]
lemma bipartiteGraph_adj_inl_inr {R : U → V → Prop} {u : U} {v : V} :
    (bipartiteGraph R).Adj (Sum.inl u) (Sum.inr v) ↔ R u v := Iff.rfl

@[simp]
lemma bipartiteGraph_adj_inr_inl {R : U → V → Prop} {v : V} {u : U} :
    (bipartiteGraph R).Adj (Sum.inr v) (Sum.inl u) ↔ R u v := Iff.rfl

@[simp]
lemma bipartiteGraph_adj_inl_inl {R : U → V → Prop} {u₁ u₂ : U} :
    ¬ (bipartiteGraph R).Adj (Sum.inl u₁) (Sum.inl u₂) := id

@[simp]
lemma bipartiteGraph_adj_inr_inr {R : U → V → Prop} {v₁ v₂ : V} :
    ¬ (bipartiteGraph R).Adj (Sum.inr v₁) (Sum.inr v₂) := id

/-- The union of `bipartiteGraph R` and a clique on the left side `U` (`G⁺` in Section 3.1). -/
@[expose] def bipartiteWithClique (R : U → V → Prop) : SimpleGraph (U ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u₁, Sum.inl u₂ => u₁ ≠ u₂
    | Sum.inl u, Sum.inr v => R u v
    | Sum.inr v, Sum.inl u => R u v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | v) (u' | v') h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | v) h
    · exact h rfl
    · exact h⟩

@[simp]
lemma bipartiteWithClique_adj_inl_inl {R : U → V → Prop} {u₁ u₂ : U} :
    (bipartiteWithClique R).Adj (Sum.inl u₁) (Sum.inl u₂) ↔ u₁ ≠ u₂ := Iff.rfl

@[simp]
lemma bipartiteWithClique_adj_inl_inr {R : U → V → Prop} {u : U} {v : V} :
    (bipartiteWithClique R).Adj (Sum.inl u) (Sum.inr v) ↔ R u v := Iff.rfl

@[simp]
lemma bipartiteWithClique_adj_inr_inl {R : U → V → Prop} {v : V} {u : U} :
    (bipartiteWithClique R).Adj (Sum.inr v) (Sum.inl u) ↔ R u v := Iff.rfl

@[simp]
lemma bipartiteWithClique_adj_inr_inr {R : U → V → Prop} {v₁ v₂ : V} :
    ¬ (bipartiteWithClique R).Adj (Sum.inr v₁) (Sum.inr v₂) := id

/-- The **bipartite intersection graph** between two families `F : U → Set X` and
`G : V → Set X`. -/
@[expose] def bipartiteIntersectionGraph (F : U → Set X) (G : V → Set X) :
    SimpleGraph (U ⊕ V) :=
  bipartiteGraph fun u v ↦ (F u ∩ G v).Nonempty

lemma bipartiteIntersectionGraph_eq_bipartiteGraph (F : U → Set X) (G : V → Set X) :
    bipartiteIntersectionGraph F G = bipartiteGraph fun u v ↦ (F u ∩ G v).Nonempty := rfl

/-- The **point-set incidence graph** between `pts : U → X` and `sets : V → Set X`. -/
@[expose] def incidenceGraph (pts : U → X) (sets : V → Set X) :
    SimpleGraph (U ⊕ V) :=
  bipartiteGraph fun u v ↦ pts u ∈ sets v

lemma incidenceGraph_eq_bipartiteGraph (pts : U → X) (sets : V → Set X) :
    incidenceGraph pts sets = bipartiteGraph fun u v ↦ pts u ∈ sets v := rfl

/-- A simple graph is **`K_{2,2}`-free** (avoids 4-cycles) if no two distinct vertices share
two distinct common neighbors. -/
@[expose] def IsK22Free (G : SimpleGraph V) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
    G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → ¬ G.Adj u₂ v₂

lemma isK22Free_bipartiteGraph_iff {R : U → V → Prop} :
    IsK22Free (bipartiteGraph R) ↔
      ∀ u₁ u₂ : U, ∀ v₁ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
        R u₁ v₁ → R u₁ v₂ → R u₂ v₁ → ¬ R u₂ v₂ := by
  constructor
  · intro h u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
    exact h (Sum.inl u₁) (Sum.inl u₂) (Sum.inr v₁) (Sum.inr v₂)
      (by simpa using hu) (by simpa using hv) h11 h12 h21 h22
  · intro h x₁ x₂ y₁ y₂ hx hy h11 h12 h21 h22
    rcases x₁ with u₁ | v₁ <;> rcases x₂ with u₂ | v₂ <;>
      rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
    all_goals try exact h11
    all_goals try exact h12
    all_goals try exact h21
    · exact h u₁ u₂ b₁ b₂ (fun heq ↦ hx (congrArg Sum.inl heq))
        (fun heq ↦ hy (congrArg Sum.inr heq)) h11 h12 h21 h22
    · exact h a₁ a₂ v₁ v₂ (fun heq ↦ hy (congrArg Sum.inl heq))
        (fun heq ↦ hx (congrArg Sum.inr heq)) h11 h21 h12 h22

/-- Projecting a `t`-hop spanner of a symmetric bipartite doubling `bipartiteGraph R` back onto
a `t`-hop spanner of `G` with at most as many edges. -/
theorem exists_hopSpanner_of_bipartite_double [Finite V] (G : SimpleGraph V)
    {R : V → V → Prop} (hRG : ∀ u v, u ≠ v → (R u v ↔ G.Adj u v))
    {t : ℕ} {H : SimpleGraph (V ⊕ V)} (hH : IsHopSpanner (bipartiteGraph R) t H) :
    ∃ H' : SimpleGraph V, IsHopSpanner G t H' ∧ H'.edgeSet.ncard ≤ H.edgeSet.ncard := by
  let H' : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ (H.Adj (Sum.inl u) (Sum.inr v) ∨ H.Adj (Sum.inr u) (Sum.inl v))
      symm := ⟨by
        intro u v ⟨hne, h⟩
        refine ⟨hne.symm, h.elim (fun h1 ↦ Or.inr h1.symm) (fun h2 ↦ Or.inl h2.symm)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  refine ⟨H', ?_, ?_⟩
  · rw [isHopSpanner_iff_walk] at hH ⊢
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · intro u v ⟨hne, h⟩
      rcases h with h1 | h2
      · exact (hRG u v hne).mp (hH.1 h1)
      · exact ((hRG v u hne.symm).mp (hH.1 h2)).symm
    · have hRuv : (bipartiteGraph R).Adj (Sum.inl u) (Sum.inr v) :=
        (hRG u v huv.ne).mpr huv
      obtain ⟨p, hp⟩ := hH.2 (Sum.inl u) (Sum.inr v) hRuv
      have hproj : ∀ {x y : V ⊕ V} (q : H.Walk x y),
          ∃ r : H'.Walk (Sum.elim id id x) (Sum.elim id id y), r.length ≤ q.length := by
        intro x y q
        induction q with
        | nil => exact ⟨.nil, le_rfl⟩
        | @cons a b c hab rest ih =>
          obtain ⟨r, hr⟩ := ih
          have hstep : Sum.elim id id a = Sum.elim id id b ∨
              H'.Adj (Sum.elim id id a) (Sum.elim id id b) := by
            rcases a with a | a <;> rcases b with b | b
            · exfalso
              exact bipartiteGraph_adj_inl_inl (hH.1 hab)
            · by_cases heq : a = b
              · exact Or.inl heq
              · exact Or.inr ⟨heq, Or.inl hab⟩
            · by_cases heq : a = b
              · exact Or.inl heq
              · exact Or.inr ⟨heq, Or.inr hab⟩
            · exfalso
              exact bipartiteGraph_adj_inr_inr (hH.1 hab)
          rcases hstep with heq | hadj
          · exact ⟨r.copy heq.symm rfl, by simpa using Nat.le_succ_of_le hr⟩
          · exact ⟨Walk.cons hadj r, Nat.succ_le_succ hr⟩
      obtain ⟨r, hr⟩ := hproj p
      exact ⟨r, hr.trans hp⟩
  · have hsub : H'.edgeSet ⊆ (Sym2.map (Sum.elim id id)) '' H.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, Set.mem_image] at he ⊢
        rcases he with ⟨_, h1 | h2⟩
        · exact ⟨s(Sum.inl u, Sum.inr v), h1, rfl⟩
        · exact ⟨s(Sum.inr u, Sum.inl v), h2, rfl⟩
    exact (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans
      (Set.ncard_image_le (Set.toFinite _))

/-- A biclique on `U ⊕ V` admits a 3-hop spanner with at most `|U| + |V|` edges (two stars). -/
theorem exists_threeHopSpanner_biclique [Fintype U] [Fintype V] :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner (bipartiteGraph fun (_ : U) (_ : V) ↦ True) 3 H ∧
      H.edgeSet.ncard ≤ Fintype.card U + Fintype.card V := by
  classical
  by_cases hU : Nonempty U
  · by_cases hV : Nonempty V
    · obtain ⟨u₀⟩ := hU
      obtain ⟨v₀⟩ := hV
      let H : SimpleGraph (U ⊕ V) :=
        bipartiteGraph fun u v ↦ u = u₀ ∨ v = v₀
      refine ⟨H, ?_, ?_⟩
      · rw [isHopSpanner_iff_walk]
        refine ⟨?_, fun x y hxy ↦ ?_⟩
        · rintro (u | v) (u' | v') h <;> first | exact h.elim | trivial
        · rcases x with u | v <;> rcases y with u' | v'
          · exact hxy.elim
          · refine ⟨Walk.cons (show H.Adj (Sum.inl u) (Sum.inr v₀) from Or.inr rfl)
              (Walk.cons (show H.Adj (Sum.inr v₀) (Sum.inl u₀) from Or.inl rfl)
                (Walk.cons (show H.Adj (Sum.inl u₀) (Sum.inr v') from Or.inl rfl) .nil)),
              by simp⟩
          · refine ⟨Walk.cons (show H.Adj (Sum.inr v) (Sum.inl u₀) from Or.inl rfl)
              (Walk.cons (show H.Adj (Sum.inl u₀) (Sum.inr v₀) from Or.inl rfl)
                (Walk.cons (show H.Adj (Sum.inr v₀) (Sum.inl u') from Or.inr rfl) .nil)),
              by simp⟩
          · exact hxy.elim
      · have hsub : H.edgeSet ⊆
            ((Finset.univ : Finset U).image (fun u ↦ s(Sum.inl u, Sum.inr v₀)) ∪
             (Finset.univ : Finset V).image (fun v ↦ s(Sum.inl u₀, Sum.inr v)) :
               Finset (Sym2 (U ⊕ V))) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
              Finset.mem_univ, true_and] at he ⊢
            rcases x with u | v <;> rcases y with u' | v'
            · exact he.elim
            · rcases he with rfl | rfl
              · exact Or.inr ⟨v', rfl⟩
              · exact Or.inl ⟨u, rfl⟩
            · rcases he with rfl | rfl
              · exact Or.inr ⟨v, Sym2.eq_swap⟩
              · exact Or.inl ⟨u', Sym2.eq_swap⟩
            · exact he.elim
        calc H.edgeSet.ncard
            ≤ (((Finset.univ : Finset U).image (fun u ↦ s(Sum.inl u, Sum.inr v₀)) ∪
                (Finset.univ : Finset V).image (fun v ↦ s(Sum.inl u₀, Sum.inr v)) :
                  Finset (Sym2 (U ⊕ V))) : Set (Sym2 (U ⊕ V))).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = ((Finset.univ : Finset U).image (fun u ↦ s(Sum.inl u, Sum.inr v₀)) ∪
                (Finset.univ : Finset V).image (fun v ↦ s(Sum.inl u₀, Sum.inr v))).card :=
              Set.ncard_coe_finset _
          _ ≤ ((Finset.univ : Finset U).image _).card +
                ((Finset.univ : Finset V).image _).card := Finset.card_union_le _ _
          _ ≤ Fintype.card U + Fintype.card V :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
    · refine ⟨⊥, ?_, by simp⟩
      rw [isHopSpanner_iff_walk]
      refine ⟨bot_le, fun x y hxy ↦ ?_⟩
      rcases x with _ | v <;> rcases y with _ | v'
      · exact hxy.elim
      · exact (hV ⟨v'⟩).elim
      · exact (hV ⟨v⟩).elim
      · exact (hV ⟨v⟩).elim
  · refine ⟨⊥, ?_, by simp⟩
    rw [isHopSpanner_iff_walk]
    refine ⟨bot_le, fun x y hxy ↦ ?_⟩
    rcases x with u | _ <;> rcases y with u' | _
    · exact (hU ⟨u⟩).elim
    · exact (hU ⟨u⟩).elim
    · exact (hU ⟨u'⟩).elim
    · exact hxy.elim

/-- The biclique on `U ⊕ V` together with a clique on `U` admits a 2-hop spanner with at most
`|U| + |V|` edges (a single star centered at a vertex of `U`). -/
theorem exists_twoHopSpanner_biclique_plus_clique [Fintype U] [Fintype V] :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner (bipartiteWithClique fun (_ : U) (_ : V) ↦ True) 2 H ∧
      H.edgeSet.ncard ≤ Fintype.card U + Fintype.card V := by
  classical
  by_cases hU : Nonempty U
  · obtain ⟨u₀⟩ := hU
    let H : SimpleGraph (U ⊕ V) :=
      { Adj := fun x y ↦ x ≠ y ∧ (x = Sum.inl u₀ ∨ y = Sum.inl u₀)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    refine ⟨H, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨?_, fun x y hxy ↦ ?_⟩
      · rintro (u | v) (u' | v') ⟨hne, h⟩
        · exact fun heq ↦ hne (congrArg Sum.inl heq)
        · trivial
        · trivial
        · rcases h with h1 | h2
          · cases h1
          · cases h2
      · by_cases hx : x = Sum.inl u₀
        · subst hx
          exact ⟨Walk.cons ⟨hxy.ne, Or.inl rfl⟩ .nil, by simp⟩
        · by_cases hy : y = Sum.inl u₀
          · subst hy
            exact ⟨Walk.cons ⟨hxy.ne, Or.inr rfl⟩ .nil, by simp⟩
          · exact ⟨Walk.cons ⟨hx, Or.inr rfl⟩
              (Walk.cons ⟨Ne.symm hy, Or.inl rfl⟩ .nil), by simp⟩
    · have hsub : H.edgeSet ⊆
          ((Finset.univ : Finset (U ⊕ V)).image (fun z ↦ s(Sum.inl u₀, z)) :
            Finset (Sym2 (U ⊕ V))) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
            true_and] at he ⊢
          rcases he.2 with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Sym2.eq_swap⟩
      calc H.edgeSet.ncard
          ≤ (((Finset.univ : Finset (U ⊕ V)).image (fun z ↦ s(Sum.inl u₀, z)) :
              Finset (Sym2 (U ⊕ V))) : Set (Sym2 (U ⊕ V))).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = ((Finset.univ : Finset (U ⊕ V)).image (fun z ↦ s(Sum.inl u₀, z))).card :=
            Set.ncard_coe_finset _
        _ ≤ Fintype.card (U ⊕ V) := Finset.card_image_le
        _ = Fintype.card U + Fintype.card V := Fintype.card_sum
  · refine ⟨⊥, ?_, by simp⟩
    rw [isHopSpanner_iff_walk]
    refine ⟨bot_le, fun x y hxy ↦ ?_⟩
    rcases x with u | _ <;> rcases y with u' | _
    · exact (hU ⟨u⟩).elim
    · exact (hU ⟨u⟩).elim
    · exact (hU ⟨u'⟩).elim
    · exact hxy.elim

/-- A clique on `U` inside `U ⊕ V` admits a 2-hop spanner with at most `|U|` edges (a star). -/
theorem exists_twoHopSpanner_clique_left [Fintype U] :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner (bipartiteWithClique fun (_ : U) (_ : V) ↦ False) 2 H ∧
      H.edgeSet.ncard ≤ Fintype.card U := by
  classical
  by_cases hU : Nonempty U
  · obtain ⟨u₀⟩ := hU
    let H : SimpleGraph (U ⊕ V) :=
      { Adj := fun x y ↦ match x, y with
          | Sum.inl u₁, Sum.inl u₂ => u₁ ≠ u₂ ∧ (u₁ = u₀ ∨ u₂ = u₀)
          | _, _ => False
        symm := ⟨by
          rintro (u₁ | v₁) (u₂ | v₂) h
          · exact ⟨h.1.symm, h.2.symm⟩
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨by
          rintro (u | v) h
          · exact h.1 rfl
          · exact h⟩ }
    refine ⟨H, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨?_, fun x y hxy ↦ ?_⟩
      · rintro (u₁ | v₁) (u₂ | v₂) h
        · exact h.1
        · exact h
        · exact h
        · exact h
      · rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
        · by_cases h1 : u₁ = u₀
          · exact ⟨Walk.cons (show H.Adj (Sum.inl u₁) (Sum.inl u₂) from ⟨hxy, Or.inl h1⟩) .nil,
              by simp⟩
          · by_cases h2 : u₂ = u₀
            · exact ⟨Walk.cons (show H.Adj (Sum.inl u₁) (Sum.inl u₂) from ⟨hxy, Or.inr h2⟩) .nil,
                by simp⟩
            · exact ⟨Walk.cons (show H.Adj (Sum.inl u₁) (Sum.inl u₀) from ⟨h1, Or.inr rfl⟩)
                (Walk.cons (show H.Adj (Sum.inl u₀) (Sum.inl u₂) from ⟨Ne.symm h2, Or.inl rfl⟩)
                  .nil), by simp⟩
        · exact hxy.elim
        · exact hxy.elim
        · exact hxy.elim
    · have hsub : H.edgeSet ⊆
          ((Finset.univ : Finset U).image (fun u ↦ s(Sum.inl u₀, Sum.inl u)) :
            Finset (Sym2 (U ⊕ V))) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
            true_and] at he ⊢
          rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
          · rcases he.2 with rfl | rfl
            · exact ⟨u₂, rfl⟩
            · exact ⟨u₁, Sym2.eq_swap⟩
          · exact he.elim
          · exact he.elim
          · exact he.elim
      calc H.edgeSet.ncard
          ≤ (((Finset.univ : Finset U).image (fun u ↦ s(Sum.inl u₀, Sum.inl u)) :
              Finset (Sym2 (U ⊕ V))) : Set (Sym2 (U ⊕ V))).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = ((Finset.univ : Finset U).image (fun u ↦ s(Sum.inl u₀, Sum.inl u))).card :=
            Set.ncard_coe_finset _
        _ ≤ Fintype.card U := Finset.card_image_le
  · refine ⟨⊥, ?_, by simp⟩
    rw [isHopSpanner_iff_walk]
    refine ⟨bot_le, fun x y hxy ↦ ?_⟩
    rcases x with u | _ <;> rcases y with u' | _
    · exact (hU ⟨u⟩).elim
    · exact (hU ⟨u⟩).elim
    · exact (hU ⟨u'⟩).elim
    · exact hxy.elim

end Graphs

/-! ### 3. Geometric Object Carriers and Graph VC-Dimension -/

section GeometricCarriers

/-- A subset `S ⊆ ℝ^D` has **semi-algebraic description complexity at most `(s, Δ)`** if it is a
Boolean combination of sign conditions of `s` polynomials of total degree at most `Δ`. -/
@[expose] def HasBoundedDescriptionComplexity {D : ℕ} (s Δ : ℕ) (S : Set (Fin D → ℝ)) : Prop :=
  ∃ (p : Fin s → MvPolynomial (Fin D) ℝ) (Ψ : (Fin s → SignType) → Prop),
    (∀ j : Fin s, (p j).totalDegree ≤ Δ) ∧
    S = {x : Fin D → ℝ | Ψ fun j ↦ SignType.sign (MvPolynomial.eval x (p j))}

lemma HasBoundedDescriptionComplexity.isSemialgebraic {D s Δ : ℕ} {S : Set (Fin D → ℝ)}
    (h : HasBoundedDescriptionComplexity s Δ S) : TauCeti.IsSemialgebraic S := by
  obtain ⟨p, Ψ, _, rfl⟩ := h
  exact TauCeti.isSemialgebraic_setOf_sign_eval p Ψ

/-- A closed halfspace `{x ∈ ℝ^D | ∑ i, normal i * x i ≤ offset}` in `ℝ^D`. -/
@[ext]
structure Halfspace (D : ℕ) where
  /-- Outward normal vector of the bounding hyperplane. -/
  normal : Fin D → ℝ
  /-- Right-hand threshold constant. -/
  offset : ℝ
  /-- The normal vector is nonzero. -/
  normal_ne_zero : normal ≠ 0

/-- The point set of a closed halfspace in `Fin D → ℝ`. -/
@[expose] def Halfspace.toSet {D : ℕ} (h : Halfspace D) : Set (Fin D → ℝ) :=
  {x : Fin D → ℝ | ∑ i : Fin D, h.normal i * x i ≤ h.offset}

@[simp]
lemma Halfspace.mem_toSet {D : ℕ} (h : Halfspace D) (x : Fin D → ℝ) :
    x ∈ h.toSet ↔ ∑ i : Fin D, h.normal i * x i ≤ h.offset := Iff.rfl

/-- An axis-aligned closed box `∏ i, [lo i, hi i]` in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure AxisAlignedBox (d : ℕ) where
  /-- Coordinatewise lower endpoints. -/
  lo : Fin d → ℝ
  /-- Coordinatewise upper endpoints. -/
  hi : Fin d → ℝ
  /-- Each interval is nonempty (`lo i ≤ hi i`). -/
  le : ∀ i : Fin d, lo i ≤ hi i

/-- The point set of an axis-aligned closed box in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def AxisAlignedBox.toSet {d : ℕ} (b : AxisAlignedBox d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, b.lo i ≤ x i ∧ x i ≤ b.hi i}

@[simp]
lemma AxisAlignedBox.mem_toSet {d : ℕ} (b : AxisAlignedBox d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ b.toSet ↔ ∀ i : Fin d, b.lo i ≤ x i ∧ x i ≤ b.hi i := Iff.rfl

lemma AxisAlignedBox.nonempty_inter_iff {d : ℕ} (b₁ b₂ : AxisAlignedBox d) :
    (b₁.toSet ∩ b₂.toSet).Nonempty ↔
      ∀ i : Fin d, max (b₁.lo i) (b₂.lo i) ≤ min (b₁.hi i) (b₂.hi i) := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩ i
    exact max_le (le_min ((hx₁ i).1.trans (hx₁ i).2) ((hx₁ i).1.trans (hx₂ i).2))
      (le_min ((hx₂ i).1.trans (hx₁ i).2) ((hx₂ i).1.trans (hx₂ i).2))
  · intro h
    refine ⟨WithLp.toLp 2 (fun i ↦ max (b₁.lo i) (b₂.lo i)), ?_, ?_⟩
    · intro i
      exact ⟨le_max_left _ _, (h i).trans (min_le_left _ _)⟩
    · intro i
      exact ⟨le_max_right _ _, (h i).trans (min_le_right _ _)⟩

/-- An axis-aligned hypercube of positive side length `side` in `ℝ^d`. -/
@[expose] def IsAxisAlignedHypercube {d : ℕ} (b : AxisAlignedBox d) (side : ℝ) : Prop :=
  0 < side ∧ ∀ i : Fin d, b.hi i - b.lo i = side

/-- A closed Euclidean ball in `ℝ^d` specified by its center and nonnegative radius. -/
@[ext]
structure EuclideanBall (d : ℕ) where
  /-- Center of the ball. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- Radius of the ball. -/
  radius : ℝ
  /-- Nonnegativity of the radius. -/
  radius_nonneg : 0 ≤ radius

/-- The point set of a closed Euclidean ball. -/
@[expose] noncomputable def EuclideanBall.toSet {d : ℕ} (B : EuclideanBall d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall B.center B.radius

lemma EuclideanBall.toSet_eq_closedBall {d : ℕ} (B : EuclideanBall d) :
    B.toSet = Metric.closedBall B.center B.radius := rfl

lemma EuclideanBall.mem_toSet {d : ℕ} (B : EuclideanBall d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ B.toSet ↔ dist x B.center ≤ B.radius := Metric.mem_closedBall

/-- A geometric `d`-simplex in `ℝ^d`, represented as the convex hull of `d + 1` vertices. -/
@[expose] def geomSimplex {d : ℕ} (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range verts)

lemma geomSimplex_eq_convexHull {d : ℕ} (verts : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    geomSimplex verts = convexHull ℝ (Set.range verts) := rfl

/-- A family `ℱ` of bounded nonempty objects in `ℝ^d` is **`c`-fat** (Chan 2003, Section 3.2 of
`arXiv:2504.05861`) if for every axis-aligned hypercube `γ` of side length `ℓ > 0`, there exists a
hitting set `Q` of at most `c` points intersecting every object in `ℱ` that meets `γ` and has
diameter at least `ℓ`. -/
@[expose] def IsFatFamily {d : ℕ} (c : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ u ∈ ℱ, u.Nonempty ∧ Bornology.IsBounded u) ∧
  ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
    ∃ Q : Finset (EuclideanSpace ℝ (Fin d)), Q.card ≤ c ∧
      ∀ u ∈ ℱ,
        (u ∩ {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ a i + ℓ}).Nonempty →
        ℓ ≤ Metric.diam u →
        ∃ q ∈ Q, q ∈ u

/-- The **VC-dimension of a finite simple graph** `G`, defined as the VC-dimension (`Finset.vcDim`)
of the set system induced by the open neighborhoods of its vertices (Section 5 footnote). -/
noncomputable def graphVCDim {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.vcDim ((Finset.univ : Finset V).image fun v ↦ G.neighborFinset v)

lemma graphVCDim_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    graphVCDim G ≤ k ↔
      ∀ s : Finset V,
        (∀ t ⊆ s, ∃ v : V, ∀ x ∈ s, x ∈ t ↔ G.Adj v x) → s.card ≤ k := by
  classical
  unfold graphVCDim Finset.vcDim
  simp only [Finset.sup_le_iff, Finset.mem_shatterer]
  refine forall_congr' fun s ↦ imp_congr_left ?_
  constructor
  · intro hs t ht
    obtain ⟨N, hN, hNt⟩ := hs ht
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hN
    refine ⟨v, fun x hx ↦ ?_⟩
    rw [← hNt, Finset.mem_inter, and_iff_right hx, mem_neighborFinset]
  · intro hs t ht
    obtain ⟨v, hv⟩ := hs t ht
    refine ⟨G.neighborFinset v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hxs, hadj⟩
      exact (hv x hxs).mpr hadj
    · intro hxt
      exact ⟨ht hxt, (hv x (ht hxt)).mp hxt⟩

end GeometricCarriers

end Papers.arxiv_2504_05861
