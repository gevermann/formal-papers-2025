/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Minor-Universality, Box-Product Minor Monotonicity, and Combinatorial Embeddings

This module formalizes the graph-minor and combinatorial-embedding foundations from
`main.tex`:

1. **Minor-universality (`SimpleGraph.IsMinorUniversal`)**: a graph $G$ is $m$-minor-universal if
   every finite graph on `Fin n` without isolated vertices and with at most $m$ edges is a minor of
   $G$, together with the universe-polymorphic characterization over all finite vertex types,
   minor monotonicity, threshold monotonicity, and isomorphism invariance.
2. **Box-product minor monotonicity**: preservation of `SimpleGraph.IsMinor` under binary Cartesian
   box products `G □ H` (on the left, right, and simultaneously) and finite indexed box products
   `SimpleGraph.piBoxProd`.
3. **Combinatorial embeddings (`SimpleGraph.IsCombinatorialEmbedding`,
   `SimpleGraph.HasCombinatorialEmbeddingOn`, `SimpleGraph.HasCombinatorialEmbedding`)**:
   injective vertex maps equipped with unoriented walks ("roads") for edges such that roads of
   non-adjacent edges are vertex-disjoint and non-incident vertices avoid each road, together with
   symmetrization from arbitrary oriented walks
   (`SimpleGraph.IsCombinatorialEmbedding.of_unsymmetrized`).
4. **Minors versus combinatorial embeddings**: every graph minor admits a combinatorial embedding
   (`SimpleGraph.IsMinor.hasCombinatorialEmbedding`), while the converse fails as witnessed by the
   triangle $K_3$ in the four-vertex star graph $K_{1,3}$
   (`SimpleGraph.hasCombinatorialEmbedding_completeGraph_fin3_starGraph_fin4` and
   `SimpleGraph.not_isMinor_completeGraph_fin3_starGraph_fin4`).
5. **Simple subdivisions (`SimpleGraph.SimpleSubdivVert`, `SimpleGraph.simpleSubdivision`)**:
   subdividing every edge with two directed-pair vertices, exact vertex-count and degree formulas
   (including preservation of maximum degree at most $3$ and the $4|V|$ vertex bound), and the
   converse extraction of a minor model from a combinatorial embedding of the simple subdivision
   (`SimpleGraph.IsMinor.of_hasCombinatorialEmbedding_simpleSubdivision`).

## Main declarations

* `SimpleGraph.IsMinorUniversal`, `SimpleGraph.isMinorUniversal_def`,
  `SimpleGraph.isMinorUniversal_iff`, `SimpleGraph.isMinorUniversal_iff_forall_finite`,
  `SimpleGraph.IsMinorUniversal.of_isMinor`, `SimpleGraph.IsMinorUniversal.mono`,
  `SimpleGraph.Iso.isMinorUniversal_iff`.
* `SimpleGraph.IsMinor.boxProd_left`, `SimpleGraph.IsMinor.boxProd_right`,
  `SimpleGraph.IsMinor.boxProd`, `SimpleGraph.IsMinor.piBoxProd`.
* `SimpleGraph.IsCombinatorialEmbedding`, `SimpleGraph.isCombinatorialEmbedding_def`,
  `SimpleGraph.isCombinatorialEmbedding_iff`, `SimpleGraph.IsCombinatorialEmbedding.injective`,
  `SimpleGraph.IsCombinatorialEmbedding.road_symm`,
  `SimpleGraph.IsCombinatorialEmbedding.roads_disjoint`,
  `SimpleGraph.IsCombinatorialEmbedding.vertex_notMem_road`,
  `SimpleGraph.HasCombinatorialEmbeddingOn`, `SimpleGraph.hasCombinatorialEmbeddingOn_def`,
  `SimpleGraph.hasCombinatorialEmbeddingOn_iff`, `SimpleGraph.HasCombinatorialEmbedding`,
  `SimpleGraph.hasCombinatorialEmbedding_def`, `SimpleGraph.hasCombinatorialEmbedding_iff`,
  `SimpleGraph.IsCombinatorialEmbedding.of_unsymmetrized`.
* `SimpleGraph.IsMinor.hasCombinatorialEmbedding`,
  `SimpleGraph.hasCombinatorialEmbedding_completeGraph_fin3_starGraph_fin4`,
  `SimpleGraph.not_isMinor_completeGraph_fin3_starGraph`,
  `SimpleGraph.not_isMinor_completeGraph_fin3_starGraph_fin4`.
* `SimpleGraph.SimpleSubdivVert`, `SimpleGraph.simpleSubdivision`,
  `SimpleGraph.simpleSubdivision_def`, `SimpleGraph.simpleSubdivision_adj_inl_inl`,
  `SimpleGraph.simpleSubdivision_adj_inl_inr`, `SimpleGraph.simpleSubdivision_adj_inr_inl`,
  `SimpleGraph.simpleSubdivision_adj_inr_inr`,
  `SimpleGraph.instDecidableRelSimpleSubdivisionAdj`, `SimpleGraph.card_simpleSubdivVert`,
  `SimpleGraph.card_simpleSubdivVert_le`, `SimpleGraph.degree_simpleSubdivision_inl`,
  `SimpleGraph.degree_simpleSubdivision_inr`, `SimpleGraph.degree_simpleSubdivision_le_three`,
  `SimpleGraph.IsMinor.of_hasCombinatorialEmbedding_simpleSubdivision`.

## Source correspondence

Corresponds to `main.tex`:

* `\label{sec: Introduction}` — `SimpleGraph.IsMinorUniversal` and its basic invariance properties.
* `\label{sec: Combinatorial embedding}` — `SimpleGraph.IsCombinatorialEmbedding`,
  `SimpleGraph.HasCombinatorialEmbeddingOn`, `SimpleGraph.HasCombinatorialEmbedding`,
  `SimpleGraph.hasCombinatorialEmbedding_completeGraph_fin3_starGraph_fin4`,
  `SimpleGraph.not_isMinor_completeGraph_fin3_starGraph_fin4`,
  `SimpleGraph.SimpleSubdivVert`, and `SimpleGraph.simpleSubdivision`.
* `\label{lemma: minor => comb emb}` — `SimpleGraph.IsMinor.hasCombinatorialEmbedding`.
* `\label{lemma: comb emb of simple subdivision => minor}` —
  `SimpleGraph.IsMinor.of_hasCombinatorialEmbedding_simpleSubdivision`.
* `\label{sec: Lower bound - minors in the hypercube}` — `SimpleGraph.IsMinor.boxProd_left`,
  `SimpleGraph.IsMinor.boxProd_right`, `SimpleGraph.IsMinor.boxProd`, and
  `SimpleGraph.IsMinor.piBoxProd`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13730

open _root_.SimpleGraph

namespace SimpleGraph

universe u

section MinorUniversal

variable {V W : Type*}

/-- A simple graph $G$ on $V$ is *$m$-minor-universal* (`SimpleGraph.IsMinorUniversal G m`) if
every simple graph $H$ on `Fin n` with no isolated vertices and at most $m$ edges is a minor of
$G$. -/
def IsMinorUniversal (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) → (H.edgeSet.ncard : ℝ) ≤ m → H.IsMinor G

/-- Definitional expansion of `SimpleGraph.IsMinorUniversal`. -/
lemma isMinorUniversal_def (G : SimpleGraph V) (m : ℝ) :
    IsMinorUniversal G m =
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) → (H.edgeSet.ncard : ℝ) ≤ m → H.IsMinor G := rfl

@[simp, grind =]
lemma isMinorUniversal_iff (G : SimpleGraph V) (m : ℝ) :
    IsMinorUniversal G m ↔
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) → (H.edgeSet.ncard : ℝ) ≤ m → H.IsMinor G := Iff.rfl

private lemma Iso.ncard_edgeSet_eq {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) : H₁.edgeSet.ncard = H₂.edgeSet.ncard := by
  have hbij : Set.BijOn (Sym2.map e) H₁.edgeSet H₂.edgeSet := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      induction x with | h a b =>
        simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr (H₁.mem_edgeSet.mp hx)
    · intro x _ y _ hxy
      exact Sym2.map.injective e.injective hxy
    · intro y hy
      induction y with | h a b =>
        refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
        exact H₁.mem_edgeSet.mpr (e.symm.map_rel_iff.mpr (H₂.mem_edgeSet.mp hy))
  exact hbij.ncard_eq

/-- A simple graph $G$ is $m$-minor-universal if and only if every simple graph $H$ on an arbitrary
finite vertex type `W : Type u` without isolated vertices and with at most $m$ edges is a minor of
$G$. -/
theorem isMinorUniversal_iff_forall_finite (G : SimpleGraph V) (m : ℝ) :
    IsMinorUniversal G m ↔
      ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
        (∀ v : W, ∃ w : W, H.Adj v w) → (H.edgeSet.ncard : ℝ) ≤ m → H.IsMinor G := by
  constructor
  · intro hG W _ H hiso hedge
    cases nonempty_fintype W
    let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let φ : H ≃g H.map e := _root_.SimpleGraph.Iso.map e H
    have hiso' : ∀ i : Fin (Fintype.card W), ∃ j : Fin (Fintype.card W), (H.map e).Adj i j := by
      intro i
      obtain ⟨w, hw⟩ := hiso (e.symm i)
      refine ⟨φ w, ?_⟩
      simpa [φ] using φ.map_rel_iff.mpr hw
    have hedge' : ((H.map e).edgeSet.ncard : ℝ) ≤ m := by
      rwa [← Iso.ncard_edgeSet_eq φ]
    exact φ.isMinor_congr_left.mpr (hG (Fintype.card W) (H.map e) hiso' hedge')
  · intro h n H hiso hedge
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ : H ≃g H.map e := _root_.SimpleGraph.Iso.map e H
    have hiso' : ∀ x : ULift.{u} (Fin n), ∃ y : ULift.{u} (Fin n), (H.map e).Adj x y := by
      intro x
      obtain ⟨w, hw⟩ := hiso (e.symm x)
      refine ⟨φ w, ?_⟩
      simpa [φ] using φ.map_rel_iff.mpr hw
    have hedge' : ((H.map e).edgeSet.ncard : ℝ) ≤ m := by
      rwa [← Iso.ncard_edgeSet_eq φ]
    exact φ.isMinor_congr_left.mpr (h (ULift.{u} (Fin n)) (H.map e) hiso' hedge')

/-- Minor monotonicity of minor-universality: if $G$ is $m$-minor-universal and $G$ is a minor of
$G'$, then $G'$ is $m$-minor-universal. -/
theorem IsMinorUniversal.of_isMinor {G : SimpleGraph V} {G' : SimpleGraph W} {m : ℝ}
    (hG : IsMinorUniversal G m) (hGG' : G.IsMinor G') : IsMinorUniversal G' m :=
  fun n H hiso hedge ↦ (hG n H hiso hedge).trans hGG'

/-- Threshold monotonicity of minor-universality: if $G$ is $m$-minor-universal and $m' \le m$,
then $G$ is $m'$-minor-universal. -/
theorem IsMinorUniversal.mono {G : SimpleGraph V} {m m' : ℝ}
    (hG : IsMinorUniversal G m) (hm : m' ≤ m) : IsMinorUniversal G m' :=
  fun n H hiso hedge ↦ hG n H hiso (hedge.trans hm)

/-- Graph isomorphism invariance of `SimpleGraph.IsMinorUniversal`. -/
theorem Iso.isMinorUniversal_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {m : ℝ} : IsMinorUniversal G₁ m ↔ IsMinorUniversal G₂ m :=
  ⟨fun h n H hiso hedge ↦ e.isMinor_congr_right.mp (h n H hiso hedge),
    fun h n H hiso hedge ↦ e.isMinor_congr_right.mpr (h n H hiso hedge)⟩

end MinorUniversal

section BoxProdMinor

variable {U V V₁ V₂ W W₁ W₂ : Type*}

/-- Left monotonicity of `SimpleGraph.IsMinor` under the Cartesian box product: if $H$ is a minor
of $G$, then $H \mathbin{\square} L$ is a minor of $G \mathbin{\square} L$. -/
theorem IsMinor.boxProd_left {H : SimpleGraph W} {G : SimpleGraph V} {L : SimpleGraph U}
    (h : H.IsMinor G) : (H □ L).IsMinor (G □ L) := by
  rw [isMinor_iff] at h ⊢
  obtain ⟨B, hB⟩ := h
  refine ⟨fun p ↦ B p.1 ×ˢ {p.2}, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p
    exact (hB.nonempty p.1).prod (Set.singleton_nonempty p.2)
  · intro p
    let e : B p.1 ≃ ↥(B p.1 ×ˢ {p.2}) :=
      { toFun := fun x ↦ ⟨(x.1, p.2), x.2, rfl⟩
        invFun := fun y ↦ ⟨y.1.1, y.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨a, b⟩, ha, hb⟩ ↦ by
          have hbp : b = p.2 := Set.mem_singleton_iff.mp hb
          subst hbp; rfl }
    let φ : G.induce (B p.1) ≃g (G □ L).induce (B p.1 ×ˢ {p.2}) :=
      { toEquiv := e
        map_rel_iff' := fun {x y} ↦ by
          simp only [induce_adj, Equiv.coe_fn_mk, e, boxProd_adj_left] }
    exact φ.connected_iff.mp (hB.connected p.1)
  · intro p q hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hy1' : y = p.2 := Set.mem_singleton_iff.mp hy1
    have hy2' : y = q.2 := Set.mem_singleton_iff.mp hy2
    have hpq2 : p.2 = q.2 := hy1'.symm.trans hy2'
    have hpq1 : p.1 ≠ q.1 := fun h1 ↦ hne (Prod.ext h1 hpq2)
    exact Set.disjoint_left.mp (hB.disjoint hpq1) hx1 hx2
  · intro p q hadj
    rcases boxProd_adj.mp hadj with ⟨hH, h2⟩ | ⟨hL, h1⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hH
      exact ⟨(x, p.2), ⟨hx, rfl⟩, (y, q.2), ⟨hy, rfl⟩, boxProd_adj.mpr (Or.inl ⟨hxy, h2⟩)⟩
    · obtain ⟨x, hx⟩ := hB.nonempty p.1
      exact ⟨(x, p.2), ⟨hx, rfl⟩, (x, q.2), ⟨h1 ▸ hx, rfl⟩, boxProd_adj.mpr (Or.inr ⟨hL, rfl⟩)⟩

/-- Right monotonicity of `SimpleGraph.IsMinor` under the Cartesian box product: if $H$ is a minor
of $G$, then $L \mathbin{\square} H$ is a minor of $L \mathbin{\square} G$. -/
theorem IsMinor.boxProd_right {H : SimpleGraph W} {G : SimpleGraph V} {L : SimpleGraph U}
    (h : H.IsMinor G) : (L □ H).IsMinor (L □ G) :=
  (boxProdComm L H).isMinor_congr_left.mpr
    ((boxProdComm L G).isMinor_congr_right.mpr (IsMinor.boxProd_left (L := L) h))

/-- Simultaneous monotonicity of `SimpleGraph.IsMinor` under the Cartesian box product: if $H_1$ is
a minor of $G_1$ and $H_2$ is a minor of $G_2$, then $H_1 \mathbin{\square} H_2$ is a minor of
$G_1 \mathbin{\square} G_2$. -/
theorem IsMinor.boxProd {H₁ : SimpleGraph W₁} {G₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph W₂} {G₂ : SimpleGraph V₂}
    (h₁ : H₁.IsMinor G₁) (h₂ : H₂.IsMinor G₂) : (H₁ □ H₂).IsMinor (G₁ □ G₂) :=
  (IsMinor.boxProd_left (L := H₂) h₁).trans (IsMinor.boxProd_right (L := G₁) h₂)

/-- Monotonicity of `SimpleGraph.IsMinor` under finite indexed Cartesian box products
`SimpleGraph.piBoxProd`: if $H_i$ is a minor of $G_i$ for every $i \in \iota$ with $\iota$ finite,
then $\square_{i \in \iota} H_i$ is a minor of $\square_{i \in \iota} G_i$. -/
theorem IsMinor.piBoxProd {ι : Type*} [Finite ι] {W V : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} {G : ∀ i, SimpleGraph (V i)}
    (h : ∀ i, (H i).IsMinor (G i)) : (piBoxProd H).IsMinor (piBoxProd G) := by
  classical
  have hB_ex : ∀ i, ∃ B : W i → Set (V i), IsMinorModel (H i) (G i) B :=
    fun i ↦ (isMinor_iff (H i) (G i)).mp (h i)
  let B : ∀ i, W i → Set (V i) := fun i ↦ (hB_ex i).choose
  have hB : ∀ i, IsMinorModel (H i) (G i) (B i) := fun i ↦ (hB_ex i).choose_spec
  let B' : (∀ i, W i) → Set (∀ i, V i) := fun w ↦ {x | ∀ i, x i ∈ B i (w i)}
  rw [isMinor_iff]
  refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w
    exact ⟨fun i ↦ ((hB i).nonempty (w i)).some, fun i ↦ ((hB i).nonempty (w i)).some_mem⟩
  · intro w
    let e : (∀ i, B i (w i)) ≃ B' w :=
      { toFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
        invFun := fun x i ↦ ⟨x.1 i, x.2 i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let φ : SimpleGraph.piBoxProd (fun i ↦ (G i).induce (B i (w i))) ≃g
        (SimpleGraph.piBoxProd G).induce (B' w) :=
      { toEquiv := e
        map_rel_iff' := fun {f g} ↦ by
          simp only [induce_adj, piBoxProd_adj, Equiv.coe_fn_mk, e]
          refine exists_congr fun i ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦
            imp_congr_right fun _ ↦ Subtype.ext_iff.symm }
    exact φ.connected_iff.mp (Connected.piBoxProd fun i ↦ (hB i).connected (w i))
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Set.disjoint_left.mp ((hB i).disjoint hi) (hx₁ i) (hx₂ i)
  · intro w₁ w₂ hadj
    obtain ⟨i, hadj_i, heq_other⟩ := piBoxProd_adj.mp hadj
    obtain ⟨a, ha, b, hb, hab⟩ := (hB i).exists_adj hadj_i
    let c : ∀ j, V j := fun j ↦ ((hB j).nonempty (w₁ j)).some
    have hc : ∀ j, c j ∈ B j (w₁ j) := fun j ↦ ((hB j).nonempty (w₁ j)).some_mem
    refine ⟨Function.update c i a, ?_, Function.update c i b, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simpa using ha
      · simpa [hji] using hc j
    · intro j
      by_cases hji : j = i
      · subst hji; simpa using hb
      · rw [Function.update_of_ne hji, ← heq_other j hji]
        exact hc j
    · rw [piBoxProd_adj]
      refine ⟨i, by simpa using hab, fun j hji ↦ ?_⟩
      simp [Function.update_of_ne hji]

end BoxProdMinor

section CombinatorialEmbedding

variable {V W : Type*}

/-- A *combinatorial embedding* of a simple graph $G$ on $V$ into a simple graph $Y$ on $W$
consists of an injective vertex map $f \colon V \to W$ together with a family of unoriented walks
("roads") `road` connecting $f(u)$ to $f(v)$ for each edge $u \sim_G v$, such that:
1. $f$ is injective;
2. reversing an edge reverses its road (`road h.symm = (road h).reverse`);
3. roads of non-adjacent edges are vertex-disjoint;
4. for every edge $u \sim_G v$ and every vertex $w \notin \{u, v\}$, $f(w)$ does not lie on the
   road of $uv$. -/
def IsCombinatorialEmbedding (G : SimpleGraph V) (Y : SimpleGraph W) (f : V → W)
    (road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)) : Prop :=
  Function.Injective f ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), road h.symm = (road h).reverse) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      ∀ y, y ∈ (road h₁).support → y ∉ (road h₂).support) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), w ≠ u → w ≠ v → f w ∉ (road h).support)

/-- Definitional expansion of `SimpleGraph.IsCombinatorialEmbedding`. -/
lemma isCombinatorialEmbedding_def (G : SimpleGraph V) (Y : SimpleGraph W) (f : V → W)
    (road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)) :
    IsCombinatorialEmbedding G Y f road =
      (Function.Injective f ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), road h.symm = (road h).reverse) ∧
        (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
          u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
          ∀ y, y ∈ (road h₁).support → y ∉ (road h₂).support) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), w ≠ u → w ≠ v → f w ∉ (road h).support)) := rfl

@[grind =]
lemma isCombinatorialEmbedding_iff (G : SimpleGraph V) (Y : SimpleGraph W) (f : V → W)
    (road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)) :
    IsCombinatorialEmbedding G Y f road ↔
      Function.Injective f ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), road h.symm = (road h).reverse) ∧
        (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
          u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
          ∀ y, y ∈ (road h₁).support → y ∉ (road h₂).support) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), w ≠ u → w ≠ v → f w ∉ (road h).support) := Iff.rfl

/-- The vertex map of a combinatorial embedding is injective. -/
theorem IsCombinatorialEmbedding.injective {G : SimpleGraph V} {Y : SimpleGraph W} {f : V → W}
    {road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)}
    (h : IsCombinatorialEmbedding G Y f road) : Function.Injective f :=
  h.1

/-- Reversing an edge in a combinatorial embedding reverses its road. -/
theorem IsCombinatorialEmbedding.road_symm {G : SimpleGraph V} {Y : SimpleGraph W} {f : V → W}
    {road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)}
    (h : IsCombinatorialEmbedding G Y f road) {u v : V} (huv : G.Adj u v) :
    road huv.symm = (road huv).reverse :=
  h.2.1 huv

/-- Roads of non-adjacent edges in a combinatorial embedding have disjoint supports. -/
theorem IsCombinatorialEmbedding.roads_disjoint {G : SimpleGraph V} {Y : SimpleGraph W} {f : V → W}
    {road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)}
    (h : IsCombinatorialEmbedding G Y f road)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (h11 : u₁ ≠ u₂) (h12 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h22 : v₁ ≠ v₂)
    {y : W} (hy : y ∈ (road h₁).support) : y ∉ (road h₂).support :=
  h.2.2.1 h₁ h₂ h11 h12 h21 h22 y hy

/-- Vertices not incident to an edge do not lie in the support of its road. -/
theorem IsCombinatorialEmbedding.vertex_notMem_road {G : SimpleGraph V} {Y : SimpleGraph W}
    {f : V → W} {road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v)}
    (h : IsCombinatorialEmbedding G Y f road)
    {u v : V} (huv : G.Adj u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    f w ∉ (road huv).support :=
  h.2.2.2 huv w hwu hwv

/-- A simple graph $G$ *has a combinatorial embedding into $Y$ extending $f$*
(`SimpleGraph.HasCombinatorialEmbeddingOn G Y f`) if there exists a road family `road` such that
`IsCombinatorialEmbedding G Y f road`. -/
def HasCombinatorialEmbeddingOn (G : SimpleGraph V) (Y : SimpleGraph W) (f : V → W) : Prop :=
  ∃ road, IsCombinatorialEmbedding G Y f road

/-- Definitional expansion of `SimpleGraph.HasCombinatorialEmbeddingOn`. -/
lemma hasCombinatorialEmbeddingOn_def (G : SimpleGraph V) (Y : SimpleGraph W) (f : V → W) :
    HasCombinatorialEmbeddingOn G Y f = ∃ road, IsCombinatorialEmbedding G Y f road := rfl

@[simp, grind =]
lemma hasCombinatorialEmbeddingOn_iff (G : SimpleGraph V) (Y : SimpleGraph W) (f : V → W) :
    HasCombinatorialEmbeddingOn G Y f ↔ ∃ road, IsCombinatorialEmbedding G Y f road := Iff.rfl

/-- A simple graph $G$ *has a combinatorial embedding into $Y$*
(`SimpleGraph.HasCombinatorialEmbedding G Y`) if there exists a vertex map $f \colon V \to W$
admitting a combinatorial embedding of $G$ into $Y$. -/
def HasCombinatorialEmbedding (G : SimpleGraph V) (Y : SimpleGraph W) : Prop :=
  ∃ f, HasCombinatorialEmbeddingOn G Y f

/-- Definitional expansion of `SimpleGraph.HasCombinatorialEmbedding`. -/
lemma hasCombinatorialEmbedding_def (G : SimpleGraph V) (Y : SimpleGraph W) :
    HasCombinatorialEmbedding G Y = ∃ f, HasCombinatorialEmbeddingOn G Y f := rfl

@[simp, grind =]
lemma hasCombinatorialEmbedding_iff (G : SimpleGraph V) (Y : SimpleGraph W) :
    HasCombinatorialEmbedding G Y ↔ ∃ f, HasCombinatorialEmbeddingOn G Y f := Iff.rfl

/-- Symmetrization of an oriented road family via `WellOrderingRel`: given an injective vertex map
$f \colon V \to W$ and arbitrary oriented edge walks `road₀` whose supports for non-adjacent edges
are disjoint and avoid images of non-incident vertices, there exists a symmetric combinatorial
embedding of $G$ into $Y$ on $f$. -/
theorem IsCombinatorialEmbedding.of_unsymmetrized {G : SimpleGraph V} {Y : SimpleGraph W}
    {f : V → W} (road₀ : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v))
    (hinj : Function.Injective f)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      ∀ y, y ∈ (road₀ h₁).support → y ∉ (road₀ h₂).support)
    (hisol : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), w ≠ u → w ≠ v → f w ∉ (road₀ h).support) :
    HasCombinatorialEmbeddingOn G Y f := by
  classical
  let road : ∀ ⦃u v : V⦄, G.Adj u v → Y.Walk (f u) (f v) := fun {u v} h ↦
    if WellOrderingRel u v then road₀ h else (road₀ h.symm).reverse
  have hmem : ∀ ⦃u v : V⦄ (h : G.Adj u v) {y : W},
      y ∈ (road h).support → y ∈ (road₀ h).support ∨ y ∈ (road₀ h.symm).support := by
    intro u v h y hy
    dsimp only [road] at hy
    split_ifs at hy with hlt
    · exact Or.inl hy
    · rw [Walk.support_reverse, List.mem_reverse] at hy
      exact Or.inr hy
  refine ⟨road, hinj, ?_, ?_, ?_⟩
  · intro u v h
    dsimp only [road]
    by_cases huv : WellOrderingRel u v
    · have hvu : ¬ WellOrderingRel v u := asymm huv
      simp [huv, hvu]
    · have hvu : WellOrderingRel v u := by
        rcases trichotomous_of WellOrderingRel u v with hlt | heq | hgt
        · exact False.elim (huv hlt)
        · exact False.elim (h.ne heq)
        · exact hgt
      simp [huv, hvu]
  · intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22 y hy₁ hy₂
    rcases hmem h₁ hy₁ with hy₁' | hy₁' <;> rcases hmem h₂ hy₂ with hy₂' | hy₂'
    · exact hdisj h₁ h₂ h11 h12 h21 h22 y hy₁' hy₂'
    · exact hdisj h₁ h₂.symm h12 h11 h22 h21 y hy₁' hy₂'
    · exact hdisj h₁.symm h₂ h21 h22 h11 h12 y hy₁' hy₂'
    · exact hdisj h₁.symm h₂.symm h22 h21 h12 h11 y hy₁' hy₂'
  · intro u v h w hwu hwv hw
    rcases hmem h hw with hw' | hw'
    · exact hisol h w hwu hwv hw'
    · exact hisol h.symm w hwv hwu hw'

/-- If $H$ is a minor of $G$, then there exists a combinatorial embedding of $H$ into $G$. -/
theorem IsMinor.hasCombinatorialEmbedding {H : SimpleGraph V} {G : SimpleGraph W}
    (h : H.IsMinor G) : HasCombinatorialEmbedding H G := by
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp h
  let f : V → W := fun v ↦ (hB.nonempty v).some
  have hf_mem : ∀ v : V, f v ∈ B v := fun v ↦ (hB.nonempty v).some_mem
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
  have hwalk : ∀ ⦃u v : V⦄, H.Adj u v →
      ∃ p : G.Walk (f u) (f v), ∀ z ∈ p.support, z ∈ B u ∨ z ∈ B v := by
    intro u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
    obtain ⟨p₁⟩ := (hB.connected u).preconnected ⟨f u, hf_mem u⟩ ⟨x, hx⟩
    obtain ⟨p₂⟩ := (hB.connected v).preconnected ⟨y, hy⟩ ⟨f v, hf_mem v⟩
    let q₁ : G.Walk (f u) x := (p₁.map (Embedding.induce (B u)).toHom).copy rfl rfl
    let q₂ : G.Walk y (f v) := (p₂.map (Embedding.induce (B v)).toHom).copy rfl rfl
    have hq₁ : q₁.support = p₁.support.map Subtype.val := by
      exact (Walk.support_copy _ rfl rfl).trans (Walk.support_map _ _)
    have hq₂ : q₂.support = p₂.support.map Subtype.val := by
      exact (Walk.support_copy _ rfl rfl).trans (Walk.support_map _ _)
    refine ⟨q₁.append (Walk.cons hxy q₂), fun z hz ↦ ?_⟩
    rcases (Walk.mem_support_append_iff q₁ (Walk.cons hxy q₂)).mp hz with hz₁ | hz₂
    · rw [hq₁] at hz₁
      rcases List.mem_map.mp hz₁ with ⟨⟨w, hw⟩, _, rfl⟩
      exact Or.inl hw
    · rcases List.mem_cons.mp hz₂ with rfl | hz₂'
      · exact Or.inl hx
      · rw [hq₂] at hz₂'
        rcases List.mem_map.mp hz₂' with ⟨⟨w, hw⟩, _, rfl⟩
        exact Or.inr hw
  let road₀ : ∀ ⦃u v : V⦄, H.Adj u v → G.Walk (f u) (f v) := fun {_ _} huv ↦ (hwalk huv).choose
  have hroad₀_sub : ∀ ⦃u v : V⦄ (huv : H.Adj u v) {z : W},
      z ∈ (road₀ huv).support → z ∈ B u ∨ z ∈ B v :=
    fun {_ _} huv _ hz ↦ (hwalk huv).choose_spec _ hz
  refine ⟨f, IsCombinatorialEmbedding.of_unsymmetrized road₀ hf_inj ?_ ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22 z hz₁ hz₂
    rcases hroad₀_sub h₁ hz₁ with hzu₁ | hzv₁ <;> rcases hroad₀_sub h₂ hz₂ with hzu₂ | hzv₂
    · exact Set.disjoint_left.mp (hB.disjoint h11) hzu₁ hzu₂
    · exact Set.disjoint_left.mp (hB.disjoint h12) hzu₁ hzv₂
    · exact Set.disjoint_left.mp (hB.disjoint h21) hzv₁ hzu₂
    · exact Set.disjoint_left.mp (hB.disjoint h22) hzv₁ hzv₂
  · intro u v huv w hwu hwv hw
    rcases hroad₀_sub huv hw with hwu' | hwv'
    · exact Set.disjoint_left.mp (hB.disjoint hwu) (hf_mem w) hwu'
    · exact Set.disjoint_left.mp (hB.disjoint hwv) (hf_mem w) hwv'

end CombinatorialEmbedding

section Counterexample

/-- Positive half of the triangle-versus-star separation: the complete graph $K_3$ on `Fin 3`
admits a combinatorial embedding into the four-vertex star graph `starGraph (0 : Fin 4)` ($K_{1,3}$)
by mapping the three triangle vertices to the three leaves and routing every edge through the
center `0`. -/
theorem hasCombinatorialEmbedding_completeGraph_fin3_starGraph_fin4 :
    HasCombinatorialEmbedding (⊤ : SimpleGraph (Fin 3)) (starGraph (0 : Fin 4)) := by
  let f : Fin 3 → Fin 4 := Fin.succ
  let road : ∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      (starGraph (0 : Fin 4)).Walk (f u) (f v) := fun {u v} _ ↦
    Walk.cons (starGraph_center_adj' (Fin.succ_ne_zero u).symm)
      (Walk.cons (starGraph_center_adj (Fin.succ_ne_zero v).symm) Walk.nil)
  refine ⟨f, road, Fin.succ_injective 3, ?_, ?_, ?_⟩
  · intro u v _
    rfl
  · intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22 _ _ _
    have hne1 : u₁ ≠ v₁ := h₁.ne
    have hne2 : u₂ ≠ v₂ := h₂.ne
    omega
  · intro u v _ w hwu hwv hmem
    simp only [road, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with h | h | h
    · exact hwu (Fin.succ_injective 3 h)
    · exact Fin.succ_ne_zero w h
    · exact hwv (Fin.succ_injective 3 h)

/-- The triangle $K_3$ is not a minor of any star graph `starGraph r`. -/
theorem not_isMinor_completeGraph_fin3_starGraph {V : Type*} (r : V) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsMinor (starGraph r) := by
  intro h
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h
  have hex : ∃ i j : Fin 3, i ≠ j ∧ r ∉ B i ∧ r ∉ B j := by
    classical
    by_cases h0 : r ∈ B 0
    · refine ⟨1, 2, by decide, ?_, ?_⟩
      · exact fun h1 ↦ Set.disjoint_left.mp (hB.disjoint (by decide : (0 : Fin 3) ≠ 1)) h0 h1
      · exact fun h2 ↦ Set.disjoint_left.mp (hB.disjoint (by decide : (0 : Fin 3) ≠ 2)) h0 h2
    · by_cases h1 : r ∈ B 1
      · refine ⟨0, 2, by decide, h0, ?_⟩
        exact fun h2 ↦ Set.disjoint_left.mp (hB.disjoint (by decide : (1 : Fin 3) ≠ 2)) h1 h2
      · exact ⟨0, 1, by decide, h0, h1⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hex
  obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj (show (⊤ : SimpleGraph (Fin 3)).Adj i j from hij)
  rcases (starGraph_adj.mp hadj).2 with rfl | rfl
  · exact hi hx
  · exact hj hy

/-- Negative half of the triangle-versus-star separation: the triangle $K_3$ on `Fin 3` is not a
minor of the four-vertex star graph `starGraph (0 : Fin 4)` ($K_{1,3}$). -/
theorem not_isMinor_completeGraph_fin3_starGraph_fin4 :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsMinor (starGraph (0 : Fin 4)) :=
  not_isMinor_completeGraph_fin3_starGraph (0 : Fin 4)

end Counterexample

section SimpleSubdivision

variable {V W : Type*}

/-- Vertex type of the simple subdivision of a simple graph $G$ on $V$: the disjoint union of the
original vertices $V$ and all directed edges $\{(v, u) \in V \times V \mid v \sim_G u\}$. -/
abbrev SimpleSubdivVert (G : SimpleGraph V) : Type _ :=
  V ⊕ {p : V × V // G.Adj p.1 p.2}

/-- The *simple subdivision* of a simple graph $G$ on $V$, obtained by subdividing every edge
$uv$ with two new vertices $(v, u)$ and $(u, v)$ connected as $v - (v, u) - (u, v) - u$. -/
def simpleSubdivision (G : SimpleGraph V) : SimpleGraph (SimpleSubdivVert G) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl v, Sum.inr p => v = p.1.1
    | Sum.inr p, Sum.inl v => v = p.1.1
    | Sum.inr p, Sum.inr q => p.1.1 = q.1.2 ∧ p.1.2 = q.1.1
  symm.symm
    | Sum.inl _, Sum.inl _, h => h
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h
    | Sum.inr _, Sum.inr _, ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩
  loopless.irrefl
    | Sum.inl _, h => h
    | Sum.inr p, ⟨h1, _⟩ => p.2.ne h1

/-- Definitional expansion of `SimpleGraph.simpleSubdivision`. -/
lemma simpleSubdivision_def (G : SimpleGraph V) :
    simpleSubdivision G =
      { Adj := fun x y ↦
          match x, y with
          | Sum.inl _, Sum.inl _ => False
          | Sum.inl v, Sum.inr p => v = p.1.1
          | Sum.inr p, Sum.inl v => v = p.1.1
          | Sum.inr p, Sum.inr q => p.1.1 = q.1.2 ∧ p.1.2 = q.1.1
        symm.symm := fun x y ↦ by
          cases x <;> cases y
          · exact id
          · exact id
          · exact id
          · exact fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩
        loopless.irrefl := fun x ↦ by
          cases x with
          | inl _ => exact id
          | inr p => exact fun ⟨h1, _⟩ ↦ p.2.ne h1 } := by
  ext x y
  cases x <;> cases y <;> rfl

@[simp, grind =]
lemma simpleSubdivision_adj_inl_inl {G : SimpleGraph V} {v w : V} :
    (simpleSubdivision G).Adj (Sum.inl v) (Sum.inl w) ↔ False := Iff.rfl

@[simp, grind =]
lemma simpleSubdivision_adj_inl_inr {G : SimpleGraph V} {v : V}
    {p : {p : V × V // G.Adj p.1 p.2}} :
    (simpleSubdivision G).Adj (Sum.inl v) (Sum.inr p) ↔ v = p.1.1 := Iff.rfl

@[simp, grind =]
lemma simpleSubdivision_adj_inr_inl {G : SimpleGraph V}
    {p : {p : V × V // G.Adj p.1 p.2}} {v : V} :
    (simpleSubdivision G).Adj (Sum.inr p) (Sum.inl v) ↔ v = p.1.1 := Iff.rfl

@[simp, grind =]
lemma simpleSubdivision_adj_inr_inr {G : SimpleGraph V}
    {p q : {p : V × V // G.Adj p.1 p.2}} :
    (simpleSubdivision G).Adj (Sum.inr p) (Sum.inr q) ↔ p.1.1 = q.1.2 ∧ p.1.2 = q.1.1 := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.simpleSubdivision` whenever `V` has decidable equality. -/
instance instDecidableRelSimpleSubdivisionAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (simpleSubdivision G).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl v, Sum.inr p => inferInstanceAs (Decidable (v = p.1.1))
  | Sum.inr p, Sum.inl v => inferInstanceAs (Decidable (v = p.1.1))
  | Sum.inr p, Sum.inr q => inferInstanceAs (Decidable (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1))

/-- Exact vertex count of the simple subdivision of a finite graph $G$:
$|V(G')| = |V(G)| + \sum_{v \in V} \deg_G(v)$. -/
theorem card_simpleSubdivVert [Fintype V] (G : SimpleGraph V)
    [Fintype (SimpleSubdivVert G)] [∀ v, Fintype (G.neighborSet v)] :
    Fintype.card (SimpleSubdivVert G) = Fintype.card V + ∑ v : V, G.degree v := by
  classical
  let e : SimpleSubdivVert G ≃ V ⊕ Σ v : V, G.neighborSet v :=
    Equiv.sumCongr (Equiv.refl V)
      { toFun := fun ⟨⟨v, u⟩, huv⟩ ↦ ⟨v, ⟨u, huv⟩⟩
        invFun := fun ⟨v, ⟨u, huv⟩⟩ ↦ ⟨(v, u), huv⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma]
  simp only [card_neighborSet_eq_degree]

/-- If every vertex of a finite graph $G$ has degree at most $3$, then its simple subdivision has
at most $4 |V(G)|$ vertices. -/
theorem card_simpleSubdivVert_le [Fintype V] {G : SimpleGraph V}
    [Fintype (SimpleSubdivVert G)] [∀ v, Fintype (G.neighborSet v)]
    (hdeg : ∀ v : V, G.degree v ≤ 3) :
    Fintype.card (SimpleSubdivVert G) ≤ 4 * Fintype.card V := by
  rw [card_simpleSubdivVert]
  have hsum : ∑ v : V, G.degree v ≤ ∑ _v : V, 3 :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- Every original vertex `Sum.inl v` in `simpleSubdivision G` has the same degree as `v` in `G`. -/
theorem degree_simpleSubdivision_inl {G : SimpleGraph V} (v : V)
    [Fintype (G.neighborSet v)] [Fintype ((simpleSubdivision G).neighborSet (Sum.inl v))] :
    (simpleSubdivision G).degree (Sum.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl _, hx => False.elim hx
        | Sum.inr p, hx => ⟨p.1.2, by
            have hv : v = p.1.1 := simpleSubdivision_adj_inl_inr.mp hx
            exact hv ▸ p.2⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨Sum.inr ⟨(v, u), hu⟩, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => exact False.elim hx
        | inr p =>
          apply Subtype.ext
          have hv : v = p.1.1 := simpleSubdivision_adj_inl_inr.mp hx
          rcases p with ⟨⟨a, b⟩, hab⟩
          dsimp only at hv
          subst hv
          rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Every subdivision vertex `Sum.inr p` in `simpleSubdivision G` has degree `2`. -/
theorem degree_simpleSubdivision_inr {G : SimpleGraph V} (p : {p : V × V // G.Adj p.1 p.2})
    [Fintype ((simpleSubdivision G).neighborSet (Sum.inr p))] :
    (simpleSubdivision G).degree (Sum.inr p) = 2 := by
  rw [← card_neighborSet_eq_degree]
  let a : (simpleSubdivision G).neighborSet (Sum.inr p) := ⟨Sum.inl p.1.1, rfl⟩
  let b : (simpleSubdivision G).neighborSet (Sum.inr p) :=
    ⟨Sum.inr ⟨(p.1.2, p.1.1), p.2.symm⟩, ⟨rfl, rfl⟩⟩
  refine (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl _, _ => false
        | Sum.inr _, _ => true
      invFun := fun t ↦ if t then b else a
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl v =>
          apply Subtype.ext
          have hv : v = p.1.1 := simpleSubdivision_adj_inr_inl.mp hx
          simp [a, hv]
        | inr q =>
          apply Subtype.ext
          rcases simpleSubdivision_adj_inr_inr.mp hx with ⟨h1, h2⟩
          rcases p with ⟨⟨u, v⟩, huv⟩
          rcases q with ⟨⟨u', v'⟩, hu'v'⟩
          dsimp only at h1 h2
          subst h1; subst h2
          rfl
      right_inv := fun t ↦ by cases t <;> rfl }).trans Fintype.card_bool

/-- If every vertex of $G$ has degree at most $3$, then every vertex of `simpleSubdivision G` also
has degree at most $3$. -/
theorem degree_simpleSubdivision_le_three {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] [∀ x, Fintype ((simpleSubdivision G).neighborSet x)]
    (hdeg : ∀ v : V, G.degree v ≤ 3) (x : SimpleSubdivVert G) :
    (simpleSubdivision G).degree x ≤ 3 := by
  cases x with
  | inl v =>
    rw [degree_simpleSubdivision_inl]
    exact hdeg v
  | inr p =>
    rw [degree_simpleSubdivision_inr]
    decide

private lemma reachable_induce_of_mem_support {G : SimpleGraph W} {A : Set W}
    {a b : W} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ A)
    {z : W} (hz : z ∈ p.support) :
    (G.induce A).Reachable ⟨a, hp a p.start_mem_support⟩ ⟨z, hp z hz⟩ := by
  induction p with
  | @nil u =>
    have hzu : z = u := Walk.mem_support_nil_iff.mp hz
    subst hzu
    exact .refl _
  | @cons u v w huv q ih =>
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact .refl _
    · have hq : ∀ t ∈ q.support, t ∈ A := fun t ht ↦ hp t (List.mem_cons_of_mem _ ht)
      have hadj : (G.induce A).Adj ⟨u, hp u (List.mem_cons_self)⟩
          ⟨v, hq v q.start_mem_support⟩ := huv
      exact hadj.reachable.trans (ih hq hzq)

private lemma walk_disjoint_or_exists_last_exit {G : SimpleGraph W} {A : Set W}
    {a b : W} (p : G.Walk a b) (hb : b ∉ A) :
    (∀ w ∈ p.support, w ∉ A) ∨
      ∃ (x y : W) (_ : G.Adj x y) (q : G.Walk y b),
        x ∈ A ∧ x ∈ p.support ∧ (∀ w ∈ q.support, w ∈ p.support) ∧
          (∀ w ∈ q.support, w ∉ A) := by
  classical
  induction p with
  | nil =>
    left
    intro w hw
    rw [Walk.mem_support_nil_iff.mp hw]
    exact hb
  | @cons u v c huv p' ih =>
    rcases ih hb with hp' | ⟨x, y, hxy, q, hxA, hxp', hqp', hqA⟩
    · by_cases hu : u ∈ A
      · exact Or.inr ⟨u, v, huv, p', hu, List.mem_cons_self,
          fun w hw ↦ List.mem_cons_of_mem _ hw, hp'⟩
      · left
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hu
        · exact hp' w hw'
    · exact Or.inr ⟨x, y, hxy, q, hxA, List.mem_cons_of_mem _ hxp',
        fun w hw ↦ List.mem_cons_of_mem _ (hqp' w hw), hqA⟩

private lemma exists_last_exit_walk {G : SimpleGraph W} {A : Set W}
    {a b : W} (p : G.Walk a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ (x y : W) (_ : G.Adj x y) (q : G.Walk y b),
      x ∈ A ∧ x ∈ p.support ∧ (∀ w ∈ q.support, w ∈ p.support) ∧
        (∀ w ∈ q.support, w ∉ A) := by
  rcases walk_disjoint_or_exists_last_exit p hb with hdisj | hex
  · exact False.elim (hdisj a p.start_mem_support ha)
  · exact hex

/-- If the simple subdivision of $H$ admits a combinatorial embedding into $G$, then $H$ is a
minor of $G$. -/
theorem IsMinor.of_hasCombinatorialEmbedding_simpleSubdivision
    {H : SimpleGraph V} {G : SimpleGraph W}
    (h : HasCombinatorialEmbedding (simpleSubdivision H) G) : H.IsMinor G := by
  classical
  obtain ⟨f, road, hce⟩ := h
  let spokeAdj : ∀ {v u : V} (hvu : H.Adj v u),
      (simpleSubdivision H).Adj (Sum.inl v) (Sum.inr ⟨(v, u), hvu⟩) :=
    fun _ ↦ rfl
  let midAdj : ∀ {u v : V} (huv : H.Adj u v),
      (simpleSubdivision H).Adj (Sum.inr ⟨(u, v), huv⟩) (Sum.inr ⟨(v, u), huv.symm⟩) :=
    fun _ ↦ ⟨rfl, rfl⟩
  let spokeRoad : ∀ {v u : V} (hvu : H.Adj v u),
      G.Walk (f (Sum.inl v)) (f (Sum.inr ⟨(v, u), hvu⟩)) :=
    fun hvu ↦ road (spokeAdj hvu)
  let midRoad : ∀ {u v : V} (huv : H.Adj u v),
      G.Walk (f (Sum.inr ⟨(u, v), huv⟩)) (f (Sum.inr ⟨(v, u), huv.symm⟩)) :=
    fun huv ↦ road (midAdj huv)
  -- Star sets `S v`, always containing `f (Sum.inl v)` (even if `v` is isolated in `H`).
  let S : V → Set W := fun v ↦
    {f (Sum.inl v)} ∪ ⋃ (u : V) (hvu : H.Adj v u), {y : W | y ∈ (spokeRoad hvu).support}
  have hS_center : ∀ v : V, f (Sum.inl v) ∈ S v := fun v ↦ Or.inl rfl
  have hS_spoke : ∀ {v u : V} (hvu : H.Adj v u), f (Sum.inr ⟨(v, u), hvu⟩) ∈ S v := fun hvu ↦
    Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hvu, (spokeRoad hvu).end_mem_support⟩⟩)
  have hS_disj : ∀ {u v : V}, u ≠ v → Disjoint (S u) (S v) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro y hyu hyv
    rcases hyu with rfl | hyu
    · rcases hyv with hfeq | hyv
      · exact huv (Sum.inl.inj (hce.injective hfeq))
      · rcases Set.mem_iUnion.mp hyv with ⟨w, hw⟩
        rcases Set.mem_iUnion.mp hw with ⟨hvw, hy⟩
        exact hce.vertex_notMem_road (spokeAdj hvw)
          (fun heq ↦ huv (Sum.inl.inj heq)) (by simp) hy
    · rcases Set.mem_iUnion.mp hyu with ⟨w, hw⟩
      rcases Set.mem_iUnion.mp hw with ⟨huw, hyu'⟩
      rcases hyv with hfeq | hyv
      · exact hce.vertex_notMem_road (spokeAdj huw)
          (fun heq ↦ huv (Sum.inl.inj heq).symm) (by simp) (hfeq ▸ hyu')
      · rcases Set.mem_iUnion.mp hyv with ⟨w', hw'⟩
        rcases Set.mem_iUnion.mp hw' with ⟨hvw', hyv'⟩
        refine hce.roads_disjoint (spokeAdj huw) (spokeAdj hvw')
          (fun heq ↦ huv (Sum.inl.inj heq)) (by simp) (by simp) ?_ hyu' hyv'
        intro heq
        have hpair := congrArg (fun p : {p : V × V // H.Adj p.1 p.2} ↦ p.1.1) (Sum.inr.inj heq)
        exact huv hpair
  have hS_mid_disj : ∀ {u v w : V} (hvw : H.Adj v w), u ≠ v → u ≠ w →
      ∀ y ∈ S u, y ∉ (midRoad hvw).support := by
    intro u v w hvw huv huw y hyu hymid
    rcases hyu with rfl | hyu
    · exact hce.vertex_notMem_road (midAdj hvw) (by simp) (by simp) hymid
    · rcases Set.mem_iUnion.mp hyu with ⟨z, hz⟩
      rcases Set.mem_iUnion.mp hz with ⟨huz, hy⟩
      refine hce.roads_disjoint (spokeAdj huz) (midAdj hvw)
        (by simp) (by simp) ?_ ?_ hy hymid
      · intro heq
        exact huv (congrArg (fun p : {p : V × V // H.Adj p.1 p.2} ↦ p.1.1) (Sum.inr.inj heq))
      · intro heq
        exact huw (congrArg (fun p : {p : V × V // H.Adj p.1 p.2} ↦ p.1.1) (Sum.inr.inj heq))
  have hmid_disj : ∀ {u₁ v₁ u₂ v₂ : V} (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ y ∈ (midRoad h₁).support, y ∉ (midRoad h₂).support := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hy₁ hy₂
    have hpair_ne : ∀ {a b c d : V} (hab : H.Adj a b) (hcd : H.Adj c d),
        s(a, b) ≠ s(c, d) →
        (Sum.inr ⟨(a, b), hab⟩ : SimpleSubdivVert H) ≠ Sum.inr ⟨(c, d), hcd⟩ := by
      intro a b c d hab hcd hs heq
      have h1 := congrArg (fun p : {p : V × V // H.Adj p.1 p.2} ↦ p.1.1) (Sum.inr.inj heq)
      have h2 := congrArg (fun p : {p : V × V // H.Adj p.1 p.2} ↦ p.1.2) (Sum.inr.inj heq)
      exact hs (by subst h1; subst h2; rfl)
    refine hce.roads_disjoint (midAdj h₁) (midAdj h₂)
      (hpair_ne h₁ h₂ hne)
      (hpair_ne h₁ h₂.symm (fun heq ↦ hne (heq.trans Sym2.eq_swap)))
      (hpair_ne h₁.symm h₂ (fun heq ↦ hne (Sym2.eq_swap.trans heq)))
      (hpair_ne h₁.symm h₂.symm (fun heq ↦ hne ((Sym2.eq_swap.trans heq).trans Sym2.eq_swap)))
      hy₁ hy₂
  have hS_reach : ∀ {v : V} {y : W} (hy : y ∈ S v),
      (G.induce (S v)).Reachable ⟨f (Sum.inl v), hS_center v⟩ ⟨y, hy⟩ := by
    intro v y hy
    rcases hy with rfl | hy
    · exact .refl _
    · rcases Set.mem_iUnion.mp hy with ⟨u, hu⟩
      rcases Set.mem_iUnion.mp hu with ⟨hvu, hys⟩
      have hsub : ∀ z ∈ (spokeRoad hvu).support, z ∈ S v := fun z hz ↦
        Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hvu, hz⟩⟩)
      exact reachable_induce_of_mem_support (spokeRoad hvu) hsub hys
  -- For each adjacent pair `(u, v)`, extract the last exit from `S u` along `midRoad huv`.
  have hbridge : ∀ {u v : V} (huv : H.Adj u v),
      ∃ (x y : W) (_ : G.Adj x y) (q : G.Walk y (f (Sum.inr ⟨(v, u), huv.symm⟩))),
        x ∈ S u ∧ x ∈ (midRoad huv).support ∧
          (∀ z ∈ q.support, z ∈ (midRoad huv).support) ∧
          (∀ z ∈ q.support, z ∉ S u) := by
    intro u v huv
    have ha : f (Sum.inr ⟨(u, v), huv⟩) ∈ S u := hS_spoke huv
    have hb : f (Sum.inr ⟨(v, u), huv.symm⟩) ∉ S u :=
      Set.disjoint_right.mp (hS_disj huv.ne) (hS_spoke huv.symm)
    exact exists_last_exit_walk (midRoad huv) ha hb
  -- Assign the bridge tail `R v u` to the larger endpoint under `WellOrderingRel`.
  let bridgeNext : ∀ {u v : V}, H.Adj u v → W := fun huv ↦ (hbridge huv).choose_spec.choose
  let bridgeWalk : ∀ {u v : V} (huv : H.Adj u v),
      G.Walk (bridgeNext huv) (f (Sum.inr ⟨(v, u), huv.symm⟩)) :=
    fun huv ↦ (hbridge huv).choose_spec.choose_spec.choose_spec.choose
  let R : ∀ (v u : V), H.Adj v u → Set W := fun v u hvu ↦
    if WellOrderingRel u v then {z : W | z ∈ (bridgeWalk hvu.symm).support} else ∅
  let B : V → Set W := fun v ↦ S v ∪ ⋃ (u : V) (hvu : H.Adj v u), R v u hvu
  have hS_sub_B : ∀ v : V, S v ⊆ B v := fun _ ↦ Set.subset_union_left
  have hR_sub_B : ∀ {v u : V} (hvu : H.Adj v u), R v u hvu ⊆ B v := fun {v u} hvu z hz ↦
    Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hvu, hz⟩⟩)
  have hR_props : ∀ {v u : V} (hvu : H.Adj v u) {z : W}, z ∈ R v u hvu →
      WellOrderingRel u v ∧ z ∈ (midRoad hvu.symm).support ∧ z ∉ S u := by
    intro v u hvu z hz
    dsimp only [R] at hz
    split_ifs at hz with hlt
    · have hspec := (hbridge hvu.symm).choose_spec.choose_spec.choose_spec.choose_spec
      exact ⟨hlt, hspec.2.2.1 z hz, hspec.2.2.2 z hz⟩
    · exact False.elim hz
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff H G B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v
    exact ⟨f (Sum.inl v), hS_sub_B v (hS_center v)⟩
  · intro v
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨f (Sum.inl v), hS_sub_B v (hS_center v)⟩⟩⟩
    have hto_center : ∀ c : B v,
        (G.induce (B v)).Reachable ⟨f (Sum.inl v), hS_sub_B v (hS_center v)⟩ c := by
      rintro ⟨z, hz⟩
      rcases hz with hzS | hzR
      · exact (hS_reach hzS).map (G.induceHomOfLE (hS_sub_B v)).toHom
      · rcases Set.mem_iUnion.mp hzR with ⟨u, hu⟩
        rcases Set.mem_iUnion.mp hu with ⟨hvu, hzR'⟩
        have hlt : WellOrderingRel u v := (hR_props hvu hzR').1
        have hzq : z ∈ (bridgeWalk hvu.symm).support := by
          dsimp only [R] at hzR'
          simpa [hlt] using hzR'
        have hq_sub : ∀ t ∈ (bridgeWalk hvu.symm).reverse.support, t ∈ B v := by
          intro t ht
          rw [Walk.support_reverse, List.mem_reverse] at ht
          refine hR_sub_B hvu ?_
          dsimp only [R]
          simpa [hlt] using ht
        have hz_qrev : z ∈ (bridgeWalk hvu.symm).reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact hzq
        have hreach_end : (G.induce (B v)).Reachable
            ⟨f (Sum.inr ⟨(v, u), hvu⟩), hS_sub_B v (hS_spoke hvu)⟩ ⟨z, hq_sub z hz_qrev⟩ :=
          reachable_induce_of_mem_support (bridgeWalk hvu.symm).reverse hq_sub hz_qrev
        have hreach_center : (G.induce (B v)).Reachable
            ⟨f (Sum.inl v), hS_sub_B v (hS_center v)⟩
            ⟨f (Sum.inr ⟨(v, u), hvu⟩), hS_sub_B v (hS_spoke hvu)⟩ :=
          (hS_reach (hS_spoke hvu)).map (G.induceHomOfLE (hS_sub_B v)).toHom
        exact hreach_center.trans hreach_end
    exact (hto_center a).symm.trans (hto_center b)
  · intro u v huv
    rw [Set.disjoint_left]
    intro z hzu hzv
    have hSR_disj : ∀ {a b w : V} (hbw : H.Adj b w), a ≠ b →
        z ∈ S a → z ∈ R b w hbw → False := by
      intro a b w hbw hab hza hzb
      obtain ⟨_, hmid, hnotSw⟩ := hR_props hbw hzb
      by_cases haw : a = w
      · subst haw; exact hnotSw hza
      · exact hS_mid_disj hbw.symm haw hab z hza hmid
    rcases hzu with hzuS | hzuR
    · rcases hzv with hzvS | hzvR
      · exact Set.disjoint_left.mp (hS_disj huv) hzuS hzvS
      · rcases Set.mem_iUnion.mp hzvR with ⟨w, hw⟩
        rcases Set.mem_iUnion.mp hw with ⟨hvw, hzR⟩
        exact hSR_disj hvw huv hzuS hzR
    · rcases Set.mem_iUnion.mp hzuR with ⟨w₁, hw₁⟩
      rcases Set.mem_iUnion.mp hw₁ with ⟨huw₁, hzR₁⟩
      rcases hzv with hzvS | hzvR
      · exact hSR_disj huw₁ huv.symm hzvS hzR₁
      · rcases Set.mem_iUnion.mp hzvR with ⟨w₂, hw₂⟩
        rcases Set.mem_iUnion.mp hw₂ with ⟨hvw₂, hzR₂⟩
        obtain ⟨hlt₁, hmid₁, _⟩ := hR_props huw₁ hzR₁
        obtain ⟨hlt₂, hmid₂, _⟩ := hR_props hvw₂ hzR₂
        by_cases hedge : s(w₁, u) = s(w₂, v)
        · rcases Sym2.eq_iff.mp hedge with ⟨_, heq⟩ | ⟨rfl, rfl⟩
          · exact huv heq
          · exact asymm hlt₁ hlt₂
        · exact hmid_disj huw₁.symm hvw₂.symm hedge z hmid₁ hmid₂
  · intro u v huv
    have hstep : ∀ {a b : V} (hab : H.Adj a b), WellOrderingRel a b →
        ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y := by
      intro a b hab hlt
      let x := (hbridge hab).choose
      have hxy : G.Adj x (bridgeNext hab) := (hbridge hab).choose_spec.choose_spec.choose
      have hspec := (hbridge hab).choose_spec.choose_spec.choose_spec.choose_spec
      refine ⟨x, hS_sub_B a hspec.1, bridgeNext hab, hR_sub_B hab.symm ?_, hxy⟩
      dsimp only [R]
      simp only [hlt, ↓reduceIte]
      exact (bridgeWalk hab).start_mem_support
    rcases trichotomous_of WellOrderingRel u v with hlt | heq | hgt
    · exact hstep huv hlt
    · exact False.elim (huv.ne heq)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hstep huv.symm hgt
      exact ⟨y, hy, x, hx, hxy.symm⟩

end SimpleSubdivision

end SimpleGraph

end Papers.arxiv_2501_13730
