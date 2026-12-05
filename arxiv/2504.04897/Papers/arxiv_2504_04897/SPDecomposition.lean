module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04897.MelonGraph
public import Papers.arxiv_2504_04897.SeriesParallel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# SP-Decomposition Trees and Alternation Characterization of Melon Graphs

This module formalizes **Lemma `lem:alt`** from Section 4 of Calamoneri–Corò–Paesani
(`arXiv:2504.04897`), characterizing $k$-melon graphs via the alternation parameter $\alpha(T)$ of
binary SP-decomposition trees:

* `TwoTermMultiGraph`: two-terminal loopless multigraphs (`mult : V → V → ℕ`, distinct terminals
  `source ≠ sink`), supporting series composition (`seriesMulti`), parallel composition
  (`parallelMulti`), underlying simple graph (`toSimpleGraph`), and terminal-preserving isomorphism
  (`≃tm`).
* `SPTree`: binary series-parallel decomposition trees (`leaf | series | parallel`), with semantics
  `SPTree.toMultiGraph` and maximum root-to-leaf S/P alternation count `SPTree.alt`.
* `melonMultiGraph`: canonical $k$-melon multigraph on `MelonVert len` (whose underlying simple
  graph is `melonGraph len`).
* `fatPathMultiGraph`: canonical path with possibly multiple edges (`Fin (m + 1)` with positive edge
  multiplicities `mults : Fin m → ℕ`).
* `melon_exists_spTree_alt_le_one`: every $k$-melon ($k \ge 1$) admits an SP-decomposition tree
  with `T.alt ≤ 1` (and `T.alt = 0` when $k = 1$).
* `melon_spTree_alt_le_one`: *every* SP-decomposition tree `T` representing a $k$-melon satisfies
  `T.alt ≤ 1` (and `T.alt = 0` when $k = 1$).
* `spTree_alt_le_one_melon_or_fatPath`: conversely, every SP-decomposition tree `T` with
  `T.alt ≤ 1` represents either a $k$-melon multigraph or a path with possibly multiple edges.
-/

namespace Papers.arxiv_2504_04897

public section

universe u v w

/-! ## Two-Terminal Multigraphs -/

/-- A loopless two-terminal multigraph on vertex type `V`, specified by symmetric edge
multiplicities `mult : V → V → ℕ` and distinct terminals `source ≠ sink`. -/
structure TwoTermMultiGraph (V : Type u) where
  /-- Number of parallel edges between `u` and `v`. -/
  mult : V → V → ℕ
  /-- Edge multiplicity is symmetric. -/
  symm : ∀ u v, mult u v = mult v u
  /-- No self-loops. -/
  loopless : ∀ v, mult v v = 0
  /-- Distinguished source terminal. -/
  source : V
  /-- Distinguished sink terminal. -/
  sink : V
  /-- The source and sink terminals are distinct. -/
  source_ne_sink : source ≠ sink

/-- Underlying simple graph of a two-terminal multigraph (`Adj u v ↔ 0 < mult u v`). -/
@[expose] def TwoTermMultiGraph.toSimpleGraph {V : Type u} (G : TwoTermMultiGraph V) :
    SimpleGraph V where
  Adj u v := 0 < G.mult u v
  symm := ⟨fun u v h ↦ by rwa [G.symm]⟩
  loopless := ⟨fun v h ↦ by rw [G.loopless] at h; exact Nat.lt_irrefl 0 h⟩

/-- Total edge multiplicity incident to `v`. -/
@[expose] def TwoTermMultiGraph.degree {V : Type u} [Fintype V] (G : TwoTermMultiGraph V)
    (v : V) : ℕ :=
  ∑ w : V, G.mult v w

/-- Terminal-preserving isomorphism of two-terminal multigraphs. -/
structure TwoTermMultiGraph.Iso {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) where
  /-- Underlying vertex bijection. -/
  toEquiv : V₁ ≃ V₂
  /-- Preservation of edge multiplicities. -/
  map_mult : ∀ u v, G₂.mult (toEquiv u) (toEquiv v) = G₁.mult u v
  /-- Preservation of the source terminal. -/
  map_source : toEquiv G₁.source = G₂.source
  /-- Preservation of the sink terminal. -/
  map_sink : toEquiv G₁.sink = G₂.sink

/-- Infix notation for terminal-preserving two-terminal multigraph isomorphism. -/
scoped infixl:25 " ≃tm " => TwoTermMultiGraph.Iso

/-- Reflexivity of `≃tm`. -/
@[expose] def TwoTermMultiGraph.Iso.refl {V : Type u} (G : TwoTermMultiGraph V) : G ≃tm G where
  toEquiv := Equiv.refl V
  map_mult _ _ := rfl
  map_source := rfl
  map_sink := rfl

/-- Symmetry of `≃tm`. -/
@[expose] def TwoTermMultiGraph.Iso.symm {V₁ : Type u} {V₂ : Type v}
    {G₁ : TwoTermMultiGraph V₁} {G₂ : TwoTermMultiGraph V₂} (e : G₁ ≃tm G₂) : G₂ ≃tm G₁ where
  toEquiv := e.toEquiv.symm
  map_mult u v := by
    have h := e.map_mult (e.toEquiv.symm u) (e.toEquiv.symm v)
    simpa only [Equiv.apply_symm_apply] using h.symm
  map_source := by rw [← e.map_source, Equiv.symm_apply_apply]
  map_sink := by rw [← e.map_sink, Equiv.symm_apply_apply]

/-- Transitivity of `≃tm`. -/
@[expose] def TwoTermMultiGraph.Iso.trans {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    {G₁ : TwoTermMultiGraph V₁} {G₂ : TwoTermMultiGraph V₂} {G₃ : TwoTermMultiGraph V₃}
    (e₁ : G₁ ≃tm G₂) (e₂ : G₂ ≃tm G₃) : G₁ ≃tm G₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mult u v := by
    change G₃.mult (e₂.toEquiv (e₁.toEquiv u)) (e₂.toEquiv (e₁.toEquiv v)) = G₁.mult u v
    rw [e₂.map_mult, e₁.map_mult]
  map_source := by
    change e₂.toEquiv (e₁.toEquiv G₁.source) = G₃.source
    rw [e₁.map_source, e₂.map_source]
  map_sink := by
    change e₂.toEquiv (e₁.toEquiv G₁.sink) = G₃.sink
    rw [e₁.map_sink, e₂.map_sink]

/-- Every two-terminal multigraph isomorphism induces a simple-graph isomorphism on the underlying
simple graphs. -/
@[expose] def TwoTermMultiGraph.Iso.toSimpleGraphIso {V₁ : Type u} {V₂ : Type v}
    {G₁ : TwoTermMultiGraph V₁} {G₂ : TwoTermMultiGraph V₂} (e : G₁ ≃tm G₂) :
    G₁.toSimpleGraph ≃g G₂.toSimpleGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change 0 < G₂.mult (e.toEquiv u) (e.toEquiv v) ↔ 0 < G₁.mult u v
    rw [e.map_mult]

/-- Degree formula for a two-terminal multigraph. -/
theorem TwoTermMultiGraph.degree_eq {V : Type*} [Fintype V]
    (G : TwoTermMultiGraph V) (v : V) :
    G.degree v = ∑ w : V, G.mult v w := rfl

/-- Terminal-preserving isomorphisms preserve vertex degrees. -/
theorem TwoTermMultiGraph.Iso.map_degree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : TwoTermMultiGraph V₁} {G₂ : TwoTermMultiGraph V₂} (e : G₁ ≃tm G₂) (v : V₁) :
    G₂.degree (e.toEquiv v) = G₁.degree v := by
  unfold TwoTermMultiGraph.degree
  rw [← Equiv.sum_comp e.toEquiv]
  exact Finset.sum_congr rfl fun w _ ↦ e.map_mult v w

/-- Single-edge two-terminal multigraph `K₂` on `Bool` (`source = false`, `sink = true`). -/
@[expose] def edgeMultiGraph : TwoTermMultiGraph Bool where
  mult a b := if a ≠ b then 1 else 0
  symm a b := by cases a <;> cases b <;> rfl
  loopless a := by cases a <;> rfl
  source := false
  sink := true
  source_ne_sink := by decide

/-- Series composition of two-terminal multigraphs `G₁` and `G₂`: identifies `G₁.sink` with
`G₂.source`. -/
@[expose] noncomputable def seriesMulti {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    TwoTermMultiGraph (V₁ ⊕ {y : V₂ // y ≠ G₂.source}) := by
  classical
  exact
    { mult := fun a b ↦
        match a, b with
        | .inl x, .inl y => G₁.mult x y
        | .inr y, .inr w => G₂.mult y.1 w.1
        | .inl x, .inr y => if x = G₁.sink then G₂.mult G₂.source y.1 else 0
        | .inr y, .inl x => if x = G₁.sink then G₂.mult G₂.source y.1 else 0
      symm := fun a b ↦ by
        rcases a with x | y <;> rcases b with z | w
        · exact G₁.symm x z
        · rfl
        · rfl
        · exact G₂.symm y.1 w.1
      loopless := fun a ↦ by
        rcases a with x | y
        · exact G₁.loopless x
        · exact G₂.loopless y.1
      source := .inl G₁.source
      sink := .inr ⟨G₂.sink, G₂.source_ne_sink.symm⟩
      source_ne_sink := by intro h; cases h }

/-- Parallel composition of two-terminal multigraphs `G₁` and `G₂`: identifies `G₁.source` with
`G₂.source` and `G₁.sink` with `G₂.sink`, adding multiplicities on parallel terminal edges. -/
@[expose] noncomputable def parallelMulti {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    TwoTermMultiGraph (V₁ ⊕ {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}) := by
  classical
  exact
    { mult := fun a b ↦
        match a, b with
        | .inl x, .inl y =>
            G₁.mult x y +
              if (x = G₁.source ∧ y = G₁.sink) ∨ (x = G₁.sink ∧ y = G₁.source) then
                G₂.mult G₂.source G₂.sink
              else 0
        | .inr y, .inr w => G₂.mult y.1 w.1
        | .inl x, .inr y =>
            (if x = G₁.source then G₂.mult G₂.source y.1 else 0) +
              (if x = G₁.sink then G₂.mult G₂.sink y.1 else 0)
        | .inr y, .inl x =>
            (if x = G₁.source then G₂.mult G₂.source y.1 else 0) +
              (if x = G₁.sink then G₂.mult G₂.sink y.1 else 0)
      symm := fun a b ↦ by
        rcases a with x | y <;> rcases b with z | w
        · dsimp
          rw [G₁.symm x z]
          have hiff : ((x = G₁.source ∧ z = G₁.sink) ∨ (x = G₁.sink ∧ z = G₁.source)) ↔
              ((z = G₁.source ∧ x = G₁.sink) ∨ (z = G₁.sink ∧ x = G₁.source)) := by
            tauto
          simp only [hiff]
        · rfl
        · rfl
        · exact G₂.symm y.1 w.1
      loopless := fun a ↦ by
        rcases a with x | y
        · dsimp
          rw [G₁.loopless x, Nat.zero_add]
          split_ifs with h
          · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd (h1.symm.trans h2) G₁.source_ne_sink
            · exact absurd (h2.symm.trans h1) G₁.source_ne_sink
          · rfl
        · exact G₂.loopless y.1
      source := .inl G₁.source
      sink := .inl G₁.sink
      source_ne_sink := fun h ↦ G₁.source_ne_sink (Sum.inl.inj h) }

/-- Source terminal of `parallelMulti G₁ G₂`. -/
theorem parallelMulti_source {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    (parallelMulti G₁ G₂).source = .inl G₁.source := rfl

/-- Sink terminal of `parallelMulti G₁ G₂`. -/
theorem parallelMulti_sink {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    (parallelMulti G₁ G₂).sink = .inl G₁.sink := rfl

/-- Multiplicity between left-branch vertices in `parallelMulti G₁ G₂`. -/
theorem parallelMulti_mult_inl_inl {V₁ : Type u} {V₂ : Type v} [DecidableEq V₁]
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) (x z : V₁) :
    (parallelMulti G₁ G₂).mult (.inl x) (.inl z) =
      G₁.mult x z +
        if (x = G₁.source ∧ z = G₁.sink) ∨ (x = G₁.sink ∧ z = G₁.source) then
          G₂.mult G₂.source G₂.sink
        else 0 := by
  classical
  simp only [parallelMulti]
  split_ifs <;> simp_all

/-- Multiplicity between a left-branch vertex and an interior right-branch vertex in
`parallelMulti G₁ G₂`. -/
theorem parallelMulti_mult_inl_inr {V₁ : Type u} {V₂ : Type v} [DecidableEq V₁]
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    (x : V₁) (w : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}) :
    (parallelMulti G₁ G₂).mult (.inl x) (.inr w) =
      (if x = G₁.source then G₂.mult G₂.source w.1 else 0) +
        (if x = G₁.sink then G₂.mult G₂.sink w.1 else 0) := by
  classical
  simp only [parallelMulti]
  split_ifs <;> simp_all

/-- Multiplicity between an interior right-branch vertex and a left-branch vertex in
`parallelMulti G₁ G₂`. -/
theorem parallelMulti_mult_inr_inl {V₁ : Type u} {V₂ : Type v} [DecidableEq V₁]
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    (y : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}) (z : V₁) :
    (parallelMulti G₁ G₂).mult (.inr y) (.inl z) =
      (if z = G₁.source then G₂.mult G₂.source y.1 else 0) +
        (if z = G₁.sink then G₂.mult G₂.sink y.1 else 0) := by
  classical
  simp only [parallelMulti]
  split_ifs <;> simp_all

/-- Multiplicity between two interior right-branch vertices in `parallelMulti G₁ G₂`. -/
theorem parallelMulti_mult_inr_inr {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    (y w : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}) :
    (parallelMulti G₁ G₂).mult (.inr y) (.inr w) = G₂.mult y.1 w.1 := by
  classical
  simp [parallelMulti]

/-- Series composition respects `≃tm`. -/
noncomputable def seriesMulti_iso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : TwoTermMultiGraph V₁} {G₂ : TwoTermMultiGraph V₂}
    {H₁ : TwoTermMultiGraph W₁} {H₂ : TwoTermMultiGraph W₂}
    (e₁ : G₁ ≃tm H₁) (e₂ : G₂ ≃tm H₂) :
    seriesMulti G₁ G₂ ≃tm seriesMulti H₁ H₂ := by
  classical
  let subEq : {y : V₂ // y ≠ G₂.source} ≃ {y : W₂ // y ≠ H₂.source} :=
    { toFun := fun y ↦ ⟨e₂.toEquiv y.1,
        fun h ↦ y.2 (e₂.toEquiv.injective (h.trans e₂.map_source.symm))⟩
      invFun := fun y ↦ ⟨e₂.toEquiv.symm y.1, fun h ↦ by
        have h' := congrArg e₂.toEquiv h
        rw [Equiv.apply_symm_apply, e₂.map_source] at h'
        exact y.2 h'⟩
      left_inv := fun y ↦ Subtype.ext (e₂.toEquiv.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (e₂.toEquiv.apply_symm_apply y.1) }
  refine
    { toEquiv := Equiv.sumCongr e₁.toEquiv subEq
      map_mult := fun a b ↦ ?_
      map_source := by simp [seriesMulti, e₁.map_source]
      map_sink := by
        simp only [seriesMulti, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
        exact Subtype.ext e₂.map_sink }
  rcases a with x | y <;> rcases b with z | w <;> simp only [seriesMulti, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr]
  · exact e₁.map_mult x z
  · have hiff : e₁.toEquiv x = H₁.sink ↔ x = G₁.sink := by
      rw [← e₁.map_sink]; exact e₁.toEquiv.injective.eq_iff
    simp only [hiff, subEq, Equiv.coe_fn_mk]
    split_ifs
    · rw [← e₂.map_source, e₂.map_mult]
    · rfl
  · have hiff : e₁.toEquiv z = H₁.sink ↔ z = G₁.sink := by
      rw [← e₁.map_sink]; exact e₁.toEquiv.injective.eq_iff
    simp only [hiff, subEq, Equiv.coe_fn_mk]
    split_ifs
    · rw [← e₂.map_source, e₂.map_mult]
    · rfl
  · exact e₂.map_mult y.1 w.1

/-- Parallel composition respects `≃tm`. -/
noncomputable def parallelMulti_iso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : TwoTermMultiGraph V₁} {G₂ : TwoTermMultiGraph V₂}
    {H₁ : TwoTermMultiGraph W₁} {H₂ : TwoTermMultiGraph W₂}
    (e₁ : G₁ ≃tm H₁) (e₂ : G₂ ≃tm H₂) :
    parallelMulti G₁ G₂ ≃tm parallelMulti H₁ H₂ := by
  classical
  let subEq : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink} ≃
      {y : W₂ // y ≠ H₂.source ∧ y ≠ H₂.sink} :=
    { toFun := fun y ↦ ⟨e₂.toEquiv y.1,
        ⟨fun h ↦ y.2.1 (e₂.toEquiv.injective (h.trans e₂.map_source.symm)),
         fun h ↦ y.2.2 (e₂.toEquiv.injective (h.trans e₂.map_sink.symm))⟩⟩
      invFun := fun y ↦ ⟨e₂.toEquiv.symm y.1,
        ⟨fun h ↦ by
          have h' := congrArg e₂.toEquiv h
          rw [Equiv.apply_symm_apply, e₂.map_source] at h'
          exact y.2.1 h',
         fun h ↦ by
          have h' := congrArg e₂.toEquiv h
          rw [Equiv.apply_symm_apply, e₂.map_sink] at h'
          exact y.2.2 h'⟩⟩
      left_inv := fun y ↦ Subtype.ext (e₂.toEquiv.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (e₂.toEquiv.apply_symm_apply y.1) }
  refine
    { toEquiv := Equiv.sumCongr e₁.toEquiv subEq
      map_mult := fun a b ↦ ?_
      map_source := by simp [parallelMulti, e₁.map_source]
      map_sink := by simp [parallelMulti, e₁.map_sink] }
  rcases a with x | y <;> rcases b with z | w <;> simp only [parallelMulti, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr]
  · have hxs : e₁.toEquiv x = H₁.source ↔ x = G₁.source := by
      rw [← e₁.map_source]; exact e₁.toEquiv.injective.eq_iff
    have hxt : e₁.toEquiv x = H₁.sink ↔ x = G₁.sink := by
      rw [← e₁.map_sink]; exact e₁.toEquiv.injective.eq_iff
    have hzs : e₁.toEquiv z = H₁.source ↔ z = G₁.source := by
      rw [← e₁.map_source]; exact e₁.toEquiv.injective.eq_iff
    have hzt : e₁.toEquiv z = H₁.sink ↔ z = G₁.sink := by
      rw [← e₁.map_sink]; exact e₁.toEquiv.injective.eq_iff
    rw [e₁.map_mult]
    simp only [hxs, hxt, hzs, hzt]
    split_ifs
    · rw [← e₂.map_source, ← e₂.map_sink, e₂.map_mult]
    · rfl
  · have hxs : e₁.toEquiv x = H₁.source ↔ x = G₁.source := by
      rw [← e₁.map_source]; exact e₁.toEquiv.injective.eq_iff
    have hxt : e₁.toEquiv x = H₁.sink ↔ x = G₁.sink := by
      rw [← e₁.map_sink]; exact e₁.toEquiv.injective.eq_iff
    simp only [hxs, hxt, subEq, Equiv.coe_fn_mk]
    rw [← e₂.map_source, ← e₂.map_sink, e₂.map_mult, e₂.map_mult]
  · have hzs : e₁.toEquiv z = H₁.source ↔ z = G₁.source := by
      rw [← e₁.map_source]; exact e₁.toEquiv.injective.eq_iff
    have hzt : e₁.toEquiv z = H₁.sink ↔ z = G₁.sink := by
      rw [← e₁.map_sink]; exact e₁.toEquiv.injective.eq_iff
    simp only [hzs, hzt, subEq, Equiv.coe_fn_mk]
    rw [← e₂.map_source, ← e₂.map_sink, e₂.map_mult, e₂.map_mult]
  · exact e₂.map_mult y.1 w.1

private theorem seriesMulti_toSimpleGraph_eq {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    (seriesMulti G₁ G₂).toSimpleGraph =
      seriesCompose G₁.toSimpleGraph G₁.sink G₂.toSimpleGraph G₂.source := by
  classical
  ext a b
  rcases a with x | y <;> rcases b with z | w
  · rw [seriesCompose_adj_inl_inl]; rfl
  · rw [seriesCompose_adj_inl_inr]
    change (0 < if x = G₁.sink then G₂.mult G₂.source w.1 else 0) ↔
      x = G₁.sink ∧ 0 < G₂.mult G₂.source w.1
    split_ifs with hx <;> simp [hx]
  · rw [seriesCompose_adj_inr_inl]
    change (0 < if z = G₁.sink then G₂.mult G₂.source y.1 else 0) ↔
      z = G₁.sink ∧ 0 < G₂.mult G₂.source y.1
    split_ifs with hz <;> simp [hz]
  · rw [seriesCompose_adj_inr_inr]; rfl

private theorem parallelMulti_toSimpleGraph_eq {V₁ : Type u} {V₂ : Type v}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    (parallelMulti G₁ G₂).toSimpleGraph =
      parallelCompose G₁.toSimpleGraph G₁.source G₁.sink G₂.toSimpleGraph G₂.source G₂.sink := by
  classical
  ext a b
  rcases a with x | y <;> rcases b with z | w
  · rw [parallelCompose_adj_inl_inl]
    change (0 < G₁.mult x z +
        if (x = G₁.source ∧ z = G₁.sink) ∨ (x = G₁.sink ∧ z = G₁.source) then
          G₂.mult G₂.source G₂.sink else 0) ↔
      0 < G₁.mult x z ∨ (x ≠ z ∧ ((x = G₁.source ∧ z = G₁.sink) ∨ (x = G₁.sink ∧ z = G₁.source)) ∧
        0 < G₂.mult G₂.source G₂.sink)
    split_ifs with h
    · constructor
      · intro hpos
        rcases Nat.add_pos_iff_pos_or_pos.mp hpos with h1 | h2
        · exact Or.inl h1
        · refine Or.inr ⟨?_, h, h2⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact G₁.source_ne_sink
          · exact G₁.source_ne_sink.symm
      · rintro (h1 | ⟨_, _, h2⟩) <;> omega
    · simp [h]
  · rw [parallelCompose_adj_inl_inr]
    change (0 < (if x = G₁.source then G₂.mult G₂.source w.1 else 0) +
        (if x = G₁.sink then G₂.mult G₂.sink w.1 else 0)) ↔
      (x = G₁.source ∧ 0 < G₂.mult G₂.source w.1) ∨ (x = G₁.sink ∧ 0 < G₂.mult G₂.sink w.1)
    by_cases h1 : x = G₁.source
    · simp [h1, G₁.source_ne_sink]
    · by_cases h2 : x = G₁.sink
      · simp [h2, G₁.source_ne_sink.symm]
      · simp [h1, h2]
  · rw [parallelCompose_adj_inr_inl]
    change (0 < (if z = G₁.source then G₂.mult G₂.source y.1 else 0) +
        (if z = G₁.sink then G₂.mult G₂.sink y.1 else 0)) ↔
      (z = G₁.source ∧ 0 < G₂.mult y.1 G₂.source) ∨ (z = G₁.sink ∧ 0 < G₂.mult y.1 G₂.sink)
    rw [G₂.symm y.1 G₂.source, G₂.symm y.1 G₂.sink]
    by_cases h1 : z = G₁.source
    · simp [h1, G₁.source_ne_sink]
    · by_cases h2 : z = G₁.sink
      · simp [h2, G₁.source_ne_sink.symm]
      · simp [h1, h2]
  · rw [parallelCompose_adj_inr_inr]; rfl

/-! ## Binary SP-Decomposition Trees and Alternation Parameter `α` -/

/-- Binary SP-decomposition tree: leaves correspond to single edges, internal nodes to series or
parallel compositions. -/
inductive SPTree : Type
  | leaf : SPTree
  | series : SPTree → SPTree → SPTree
  | parallel : SPTree → SPTree → SPTree
  deriving DecidableEq

/-- Bundled semantics of an SP-decomposition tree `T` as a finite-type two-terminal multigraph. -/
@[expose] noncomputable def SPTree.eval : SPTree → Σ V : Type, TwoTermMultiGraph V
  | .leaf => ⟨Bool, edgeMultiGraph⟩
  | .series l r => ⟨_, seriesMulti l.eval.2 r.eval.2⟩
  | .parallel l r => ⟨_, parallelMulti l.eval.2 r.eval.2⟩

/-- Vertex type generated by an SP-decomposition tree `T`. -/
abbrev SPTree.Vert (T : SPTree) : Type := T.eval.1

/-- Two-terminal multigraph represented by an SP-decomposition tree `T`. -/
noncomputable abbrev SPTree.toMultiGraph (T : SPTree) : TwoTermMultiGraph T.Vert := T.eval.2

/-- Every SP-decomposition tree generates a finite vertex type. -/
noncomputable instance SPTree.fintypeVert : (T : SPTree) → Fintype T.Vert
  | .leaf => inferInstanceAs (Fintype Bool)
  | .series l r => by
      classical
      let _ := l.fintypeVert
      let _ := r.fintypeVert
      exact inferInstanceAs (Fintype (l.Vert ⊕ {y : r.Vert // y ≠ r.toMultiGraph.source}))
  | .parallel l r => by
      classical
      let _ := l.fintypeVert
      let _ := r.fintypeVert
      exact inferInstanceAs (Fintype
        (l.Vert ⊕ {y : r.Vert // y ≠ r.toMultiGraph.source ∧ y ≠ r.toMultiGraph.sink}))

/-- Maximum number of S/P alternations on any root-to-leaf path of `T`, given the parent node's
type (`none` at the root, `some false` for a series parent, `some true` for a parallel parent). -/
@[expose] def SPTree.altFrom : Option Bool → SPTree → ℕ
  | _, .leaf => 0
  | parent, .series l r =>
      (match parent with | some true => 1 | _ => 0) +
        max (l.altFrom (some false)) (r.altFrom (some false))
  | parent, .parallel l r =>
      (match parent with | some false => 1 | _ => 0) +
        max (l.altFrom (some true)) (r.altFrom (some true))

/-- Alternation parameter `α(T)` of an SP-decomposition tree `T`: maximum number of alternations
between series and parallel nodes along any root-to-leaf path. -/
@[expose] def SPTree.alt (T : SPTree) : ℕ := T.altFrom none

/-- Leaf equation for `SPTree.altFrom`. -/
theorem SPTree.altFrom_leaf (b : Option Bool) : SPTree.altFrom b .leaf = 0 := rfl

/-- Series-node equation for `SPTree.altFrom`. -/
theorem SPTree.altFrom_series (b : Option Bool) (l r : SPTree) :
    SPTree.altFrom b (.series l r) =
      (match b with | some true => 1 | _ => 0) +
        max (l.altFrom (some false)) (r.altFrom (some false)) := rfl

/-- Parallel-node equation for `SPTree.altFrom`. -/
theorem SPTree.altFrom_parallel (b : Option Bool) (l r : SPTree) :
    SPTree.altFrom b (.parallel l r) =
      (match b with | some false => 1 | _ => 0) +
        max (l.altFrom (some true)) (r.altFrom (some true)) := rfl

/-- Root equation for `SPTree.alt`. -/
theorem SPTree.alt_eq (T : SPTree) : T.alt = T.altFrom none := rfl

/-- Every SP-decomposition tree yields a two-terminal series-parallel underlying simple graph. -/
theorem SPTree.toMultiGraph_toSimpleGraph_isTTSP (T : SPTree) :
    IsTwoTerminalSeriesParallel T.toMultiGraph.toSimpleGraph
      T.toMultiGraph.source T.toMultiGraph.sink := by
  induction T with
  | leaf =>
    let e : SimpleGraph.completeGraph (Fin 2) ≃g edgeMultiGraph.toSimpleGraph :=
      { toFun := fun i ↦ if i.1 = 0 then false else true
        invFun := fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp [TwoTermMultiGraph.toSimpleGraph, edgeMultiGraph] }
    exact IsTwoTerminalSeriesParallel.edge (s := false) (t := true) (by decide) e.symm
  | series l r ihl ihr =>
    change IsTwoTerminalSeriesParallel (seriesMulti l.toMultiGraph r.toMultiGraph).toSimpleGraph
      (.inl l.toMultiGraph.source) (.inr ⟨r.toMultiGraph.sink, r.toMultiGraph.source_ne_sink.symm⟩)
    rw [seriesMulti_toSimpleGraph_eq]
    exact IsTwoTerminalSeriesParallel.series ihl ihr r.toMultiGraph.source_ne_sink
  | parallel l r ihl ihr =>
    change IsTwoTerminalSeriesParallel (parallelMulti l.toMultiGraph r.toMultiGraph).toSimpleGraph
      (.inl l.toMultiGraph.source) (.inl l.toMultiGraph.sink)
    rw [parallelMulti_toSimpleGraph_eq]
    exact IsTwoTerminalSeriesParallel.parallel ihl ihr

/-- `T.alt` is bounded above by `T.altFrom b` for any parent-type context `b`. -/
theorem SPTree.alt_le_altFrom (b : Option Bool) (T : SPTree) :
    T.alt ≤ T.altFrom b := by
  cases T with
  | leaf => exact le_rfl
  | series l r => cases b <;> simp [SPTree.alt, SPTree.altFrom]
  | parallel l r => cases b <;> simp [SPTree.alt, SPTree.altFrom]

/-- Source degree in a parallel composition is the sum of source degrees. -/
theorem parallelMulti_degree_source {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    [Fintype (V₁ ⊕ {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink})] :
    (parallelMulti G₁ G₂).degree (.inl G₁.source) =
      G₁.degree G₁.source + G₂.degree G₂.source := by
  classical
  unfold TwoTermMultiGraph.degree
  have hsum_eq :
      (∑ x : V₁ ⊕ {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink},
        (parallelMulti G₁ G₂).mult (.inl G₁.source) x) =
      (∑ x : V₁, (parallelMulti G₁ G₂).mult (.inl G₁.source) (.inl x)) +
      (∑ y : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink},
        (parallelMulti G₁ G₂).mult (.inl G₁.source) (.inr y)) := by
    convert Fintype.sum_sum_type (fun x ↦ (parallelMulti G₁ G₂).mult (.inl G₁.source) x)
  rw [hsum_eq]
  have hL : (∑ x : V₁, (parallelMulti G₁ G₂).mult (.inl G₁.source) (.inl x)) =
      (∑ x : V₁, G₁.mult G₁.source x) + G₂.mult G₂.source G₂.sink := by
    have hpt : ∀ x : V₁, (parallelMulti G₁ G₂).mult (.inl G₁.source) (.inl x) =
        G₁.mult G₁.source x + if x = G₁.sink then G₂.mult G₂.source G₂.sink else 0 := by
      intro x
      simp only [parallelMulti, true_and, G₁.source_ne_sink, false_and, or_false]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ G₁.sink,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hR : (∑ y : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink},
      (parallelMulti G₁ G₂).mult (.inl G₁.source) (.inr y)) + G₂.mult G₂.source G₂.sink =
      ∑ y : V₂, G₂.mult G₂.source y := by
    have hpt : ∀ y : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink},
        (parallelMulti G₁ G₂).mult (.inl G₁.source) (.inr y) = G₂.mult G₂.source y.1 := by
      intro y
      simp only [parallelMulti, ↓reduceIte, G₁.source_ne_sink, Nat.add_zero]
    simp_rw [hpt]
    have hsub : (∑ y : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}, G₂.mult G₂.source y.1) =
        ∑ y ∈ Finset.univ.filter (fun y : V₂ ↦ y ≠ G₂.source ∧ y ≠ G₂.sink),
          G₂.mult G₂.source y := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun y : V₂ ↦ y ≠ G₂.source ∧ y ≠ G₂.sink)
        (fun _ ↦ by simp)]
    rw [hsub]
    have hsplit : (∑ y : V₂, G₂.mult G₂.source y) =
        (∑ y ∈ Finset.univ.filter (fun y : V₂ ↦ y ≠ G₂.source ∧ y ≠ G₂.sink),
          G₂.mult G₂.source y) +
        (∑ y ∈ Finset.univ.filter (fun y : V₂ ↦ ¬(y ≠ G₂.source ∧ y ≠ G₂.sink)),
          G₂.mult G₂.source y) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcomp : Finset.univ.filter (fun y : V₂ ↦ ¬(y ≠ G₂.source ∧ y ≠ G₂.sink)) =
        {G₂.source, G₂.sink} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [hsplit, hcomp, Finset.sum_pair G₂.source_ne_sink, G₂.loopless, Nat.zero_add]
  omega

/-- Source degree in a series composition equals the source degree of the first component. -/
theorem seriesMulti_degree_source {V₁ V₂ : Type*} [Fintype V₁]
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    [Fintype (V₁ ⊕ {y : V₂ // y ≠ G₂.source})] :
    (seriesMulti G₁ G₂).degree (.inl G₁.source) = G₁.degree G₁.source := by
  classical
  have : Finite {y : V₂ // y ≠ G₂.source} :=
    Finite.of_injective (Sum.inr : {y : V₂ // y ≠ G₂.source} → V₁ ⊕ _) Sum.inr_injective
  let _ := Fintype.ofFinite {y : V₂ // y ≠ G₂.source}
  unfold TwoTermMultiGraph.degree
  have hsum_eq :
      (∑ x : V₁ ⊕ {y : V₂ // y ≠ G₂.source},
        (seriesMulti G₁ G₂).mult (.inl G₁.source) x) =
      (∑ x : V₁, (seriesMulti G₁ G₂).mult (.inl G₁.source) (.inl x)) +
      (∑ y : {y : V₂ // y ≠ G₂.source},
        (seriesMulti G₁ G₂).mult (.inl G₁.source) (.inr y)) := by
    convert Fintype.sum_sum_type (fun x ↦ (seriesMulti G₁ G₂).mult (.inl G₁.source) x)
  rw [hsum_eq]
  have hR : ∑ y : {y : V₂ // y ≠ G₂.source},
      (seriesMulti G₁ G₂).mult (.inl G₁.source) (.inr y) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [seriesMulti, G₁.source_ne_sink]
  rw [hR, Nat.add_zero]
  rfl

/-- Every SP-decomposition tree has positive source degree (`≥ 1`). -/
theorem SPTree.source_degree_pos (T : SPTree) :
    1 ≤ T.toMultiGraph.degree T.toMultiGraph.source := by
  classical
  induction T with
  | leaf =>
    change 1 ≤ ∑ b : Bool, edgeMultiGraph.mult false b
    decide
  | series l r ihl _ =>
    have heq := seriesMulti_degree_source l.toMultiGraph r.toMultiGraph
    change 1 ≤ (seriesMulti l.toMultiGraph r.toMultiGraph).degree (.inl l.toMultiGraph.source)
    rw [heq]; exact ihl
  | parallel l r ihl ihr =>
    have heq := parallelMulti_degree_source l.toMultiGraph r.toMultiGraph
    change 1 ≤ (parallelMulti l.toMultiGraph r.toMultiGraph).degree (.inl l.toMultiGraph.source)
    rw [heq]; omega

/-! ## Canonical Melon Multigraphs and Fat Paths -/

/-- Canonical `k`-melon multigraph on `MelonVert len` (`source` to `sink` via `k` paths of lengths
`len i`). Multiple length-`1` paths contribute parallel `source`–`sink` edges. -/
@[expose] def melonMultiGraph {k : ℕ} (len : Fin k → ℕ) : TwoTermMultiGraph (MelonVert len) where
  mult u v :=
    match u, v with
    | .source, .sink => (Finset.univ.filter fun i : Fin k ↦ len i = 1).card
    | .sink, .source => (Finset.univ.filter fun i : Fin k ↦ len i = 1).card
    | .source, .inner i j => if j.1 + 2 = len i then 1 else 0
    | .inner i j, .source => if j.1 + 2 = len i then 1 else 0
    | .sink, .inner i j => if j.1 = 0 then 1 else 0
    | .inner i j, .sink => if j.1 = 0 then 1 else 0
    | .inner i₁ j₁, .inner i₂ j₂ =>
        if i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) then 1 else 0
    | _, _ => 0
  symm u v := by
    cases u <;> cases v <;> try rfl
    dsimp
    have hiff : ∀ {i₁ i₂ : Fin k} {a b : ℕ},
        (i₁ = i₂ ∧ (a + 1 = b ∨ b + 1 = a)) ↔ (i₂ = i₁ ∧ (b + 1 = a ∨ a + 1 = b)) := by
      intro i₁ i₂ a b; constructor <;> rintro ⟨h1, h2 | h2⟩ <;> exact ⟨h1.symm, by omega⟩
    simp only [hiff]
  loopless v := by
    cases v <;> try rfl
    dsimp; simp
  source := .source
  sink := .sink
  source_ne_sink := by intro h; cases h

/-- Source terminal of `melonMultiGraph len`. -/
theorem melonMultiGraph_source {k : ℕ} (len : Fin k → ℕ) :
    (melonMultiGraph len).source = .source := rfl

/-- Sink terminal of `melonMultiGraph len`. -/
theorem melonMultiGraph_sink {k : ℕ} (len : Fin k → ℕ) :
    (melonMultiGraph len).sink = .sink := rfl

/-- Multiplicity between `source` and `sink` in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_source_sink {k : ℕ} (len : Fin k → ℕ) :
    (melonMultiGraph len).mult .source .sink =
      (Finset.univ.filter fun i : Fin k ↦ len i = 1).card := rfl

/-- Multiplicity between `sink` and `source` in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_sink_source {k : ℕ} (len : Fin k → ℕ) :
    (melonMultiGraph len).mult .sink .source =
      (Finset.univ.filter fun i : Fin k ↦ len i = 1).card := rfl

/-- Multiplicity between `source` and an inner vertex in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_source_inner {k : ℕ} (len : Fin k → ℕ)
    (i : Fin k) (j : Fin (len i - 1)) :
    (melonMultiGraph len).mult .source (.inner i j) = if j.1 + 2 = len i then 1 else 0 := rfl

/-- Multiplicity between an inner vertex and `source` in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_inner_source {k : ℕ} (len : Fin k → ℕ)
    (i : Fin k) (j : Fin (len i - 1)) :
    (melonMultiGraph len).mult (.inner i j) .source = if j.1 + 2 = len i then 1 else 0 := rfl

/-- Multiplicity between `sink` and an inner vertex in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_sink_inner {k : ℕ} (len : Fin k → ℕ)
    (i : Fin k) (j : Fin (len i - 1)) :
    (melonMultiGraph len).mult .sink (.inner i j) = if j.1 = 0 then 1 else 0 := rfl

/-- Multiplicity between an inner vertex and `sink` in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_inner_sink {k : ℕ} (len : Fin k → ℕ)
    (i : Fin k) (j : Fin (len i - 1)) :
    (melonMultiGraph len).mult (.inner i j) .sink = if j.1 = 0 then 1 else 0 := rfl

/-- Multiplicity between two inner vertices in `melonMultiGraph len`. -/
theorem melonMultiGraph_mult_inner_inner {k : ℕ} (len : Fin k → ℕ)
    (i₁ i₂ : Fin k) (j₁ : Fin (len i₁ - 1)) (j₂ : Fin (len i₂ - 1)) :
    (melonMultiGraph len).mult (.inner i₁ j₁) (.inner i₂ j₂) =
      if i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) then 1 else 0 := rfl

/-- For positive lengths `len`, the underlying simple graph of `melonMultiGraph len` is
`melonGraph len`. -/
theorem melonMultiGraph_toSimpleGraph_eq {k : ℕ} (len : Fin k → ℕ) :
    (melonMultiGraph len).toSimpleGraph = melonGraph len := by
  ext u v
  cases u with
  | source =>
    cases v with
    | source =>
      exact ⟨fun h ↦ False.elim (Nat.lt_irrefl 0 h),
        fun h ↦ absurd h ((melonGraph len).loopless.irrefl _)⟩
    | sink =>
      rw [SimpleGraph.adj_comm (G := melonGraph len), melonGraph_adj_sink_source]
      change 0 < (Finset.univ.filter fun i : Fin k ↦ len i = 1).card ↔ ∃ i, len i = 1
      rw [Finset.card_pos]
      simp [Finset.Nonempty]
    | inner i j =>
      rw [melonGraph_adj_source_inner]
      change 0 < (if j.1 + 2 = len i then 1 else 0) ↔ j.1 + 2 = len i
      split_ifs with h <;> simp [h]
  | sink =>
    cases v with
    | source =>
      rw [melonGraph_adj_sink_source]
      change 0 < (Finset.univ.filter fun i : Fin k ↦ len i = 1).card ↔ ∃ i, len i = 1
      rw [Finset.card_pos]
      simp [Finset.Nonempty]
    | sink =>
      exact ⟨fun h ↦ False.elim (Nat.lt_irrefl 0 h),
        fun h ↦ absurd h ((melonGraph len).loopless.irrefl _)⟩
    | inner i j =>
      rw [melonGraph_adj_sink_inner]
      change 0 < (if j.1 = 0 then 1 else 0) ↔ j.1 = 0
      split_ifs with h <;> simp [h]
  | inner i₁ j₁ =>
    cases v with
    | source =>
      rw [SimpleGraph.adj_comm (G := melonGraph len), melonGraph_adj_source_inner]
      change 0 < (if j₁.1 + 2 = len i₁ then 1 else 0) ↔ j₁.1 + 2 = len i₁
      split_ifs with h <;> simp [h]
    | sink =>
      rw [SimpleGraph.adj_comm (G := melonGraph len), melonGraph_adj_sink_inner]
      change 0 < (if j₁.1 = 0 then 1 else 0) ↔ j₁.1 = 0
      split_ifs with h <;> simp [h]
    | inner i₂ j₂ =>
      rw [melonGraph_adj_inner_inner]
      change 0 < (if i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) then 1 else 0) ↔
        i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
      split_ifs with h <;> simp [h]

/-- A path of `m ≥ 1` consecutive bundles of parallel edges (`mults i` edges between vertex `i`
and vertex `i + 1`), with terminals `0` and `m`. -/
def fatPathMultiGraph {m : ℕ} (hm : 1 ≤ m) (mults : Fin m → ℕ) :
    TwoTermMultiGraph (Fin (m + 1)) where
  mult u v :=
    if h : u.1 + 1 = v.1 then mults ⟨u.1, by omega⟩
    else if h' : v.1 + 1 = u.1 then mults ⟨v.1, by omega⟩
    else 0
  symm u v := by
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · rfl
    · rfl
  loopless v := by simp
  source := ⟨0, by omega⟩
  sink := Fin.last m
  source_ne_sink := by intro h; have := congrArg Fin.val h; simp at this; omega

/-! ## Composition Isomorphisms for Melons and Fat Paths -/

private def edgeMultiGraph_iso_oneMelon :
    edgeMultiGraph ≃tm melonMultiGraph (fun _ : Fin 1 ↦ 1) where
  toEquiv :=
    { toFun := fun b ↦ if b then .sink else .source
      invFun := fun v ↦
        match v with
        | .source => false
        | .sink => true
        | .inner _ j => Fin.elim0 j
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun v ↦ by cases v with
        | source => rfl
        | sink => rfl
        | inner _ j => exact Fin.elim0 j }
  map_mult a b := by
    cases a <;> cases b <;> simp [edgeMultiGraph, melonMultiGraph]
  map_source := rfl
  map_sink := rfl

private def edgeMultiGraph_iso_fatPath :
    edgeMultiGraph ≃tm fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ 1) where
  toEquiv :=
    { toFun := fun b ↦ if b then Fin.last 1 else ⟨0, by decide⟩
      invFun := fun i ↦ if i.1 = 0 then false else true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_mult a b := by
    cases a <;> cases b <;> simp [edgeMultiGraph, fatPathMultiGraph]
  map_source := rfl
  map_sink := rfl

/-- Series composition of a 1-melon of length `a` and a 1-melon of length `b` is a 1-melon of
length `a + b`. Note that in `MelonVert`, `inner 0 j` is indexed from `sink` (`j = 0`) toward
`source` (`j = L - 2`), so vertices of the second melon `G₂` sit at indices `< b - 1`, the merged
vertex `G₁.sink = G₂.source` sits at index `b - 1`, and vertices of `G₁` sit at `b + j`. -/
private noncomputable def seriesMulti_oneMelon_iso {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    seriesMulti (melonMultiGraph (fun _ : Fin 1 ↦ a)) (melonMultiGraph (fun _ : Fin 1 ↦ b)) ≃tm
      melonMultiGraph (fun _ : Fin 1 ↦ a + b) := by
  let f : MelonVert (fun _ : Fin 1 ↦ a) ⊕
      {y : MelonVert (fun _ : Fin 1 ↦ b) // y ≠ .source} →
      MelonVert (fun _ : Fin 1 ↦ a + b)
    | .inl .source => .source
    | .inl .sink => .inner 0 ⟨b - 1, by omega⟩
    | .inl (.inner _ j) => .inner 0 ⟨b + j.1, by have := j.isLt; omega⟩
    | .inr ⟨.sink, _⟩ => .sink
    | .inr ⟨.inner _ j, _⟩ => .inner 0 ⟨j.1, by have := j.isLt; omega⟩
    | .inr ⟨.source, h⟩ => (h rfl).elim
  let g : MelonVert (fun _ : Fin 1 ↦ a + b) →
      MelonVert (fun _ : Fin 1 ↦ a) ⊕ {y : MelonVert (fun _ : Fin 1 ↦ b) // y ≠ .source}
    | .source => .inl .source
    | .sink => .inr ⟨.sink, fun h ↦ by cases h⟩
    | .inner _ j =>
        if h1 : j.1 < b - 1 then .inr ⟨.inner 0 ⟨j.1, h1⟩, fun h ↦ by cases h⟩
        else if h2 : j.1 = b - 1 then .inl .sink
        else .inl (.inner 0 ⟨j.1 - b, by have := j.isLt; omega⟩)
  refine
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun x ↦ by
            rcases x with x | ⟨y, hy⟩
            · cases x with
              | source => rfl
              | sink =>
                dsimp [f, g]
                simp only [Nat.lt_irrefl, ↓reduceDIte]
                rfl
              | inner i j =>
                have hi : i = 0 := Subsingleton.elim i 0
                subst hi
                have hj := j.isLt
                have h1 : ¬ b + j.1 < b - 1 := by omega
                have h2 : ¬ b + j.1 = b - 1 := by omega
                dsimp [f, g]
                simp only [h1, h2, ↓reduceDIte]
                exact congrArg (Sum.inl ∘ MelonVert.inner 0) (Fin.ext (by dsimp; omega))
            · cases y with
              | source => exact (hy rfl).elim
              | sink => rfl
              | inner i j =>
                have hi : i = 0 := Subsingleton.elim i 0
                subst hi
                dsimp [f, g]
                simp only [j.isLt, ↓reduceDIte]
                rfl
          right_inv := fun v ↦ by
            cases v with
            | source => rfl
            | sink => rfl
            | inner i j =>
              have hi : i = 0 := Subsingleton.elim i 0
              subst hi
              dsimp [g]
              split_ifs with h1 h2
              · rfl
              · exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp [f]; omega))
              · exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp [f]; omega)) }
      map_mult := fun x y ↦ ?_
      map_source := rfl
      map_sink := rfl }
  change (melonMultiGraph (fun _ : Fin 1 ↦ a + b)).mult (f x) (f y) =
    (seriesMulti (melonMultiGraph (fun _ : Fin 1 ↦ a))
      (melonMultiGraph (fun _ : Fin 1 ↦ b))).mult x y
  rcases x with x | ⟨x, hx⟩ <;> rcases y with y | ⟨y, hy⟩
  · cases x <;> cases y <;> simp only [f, seriesMulti, melonMultiGraph, true_and]
    · have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ a = 1).card = if a = 1 then 1 else 0 := by
        split_ifs with h <;> simp [h]
      rw [hcard]; split_ifs <;> omega
    · split_ifs <;> omega
    · have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ a = 1).card = if a = 1 then 1 else 0 := by
        split_ifs with h <;> simp [h]
      rw [hcard]; split_ifs <;> omega
    · simp
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rename_i i₁ j₁ i₂ j₂
      have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
      have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
      subst hi1; subst hi2
      simp only [true_and]; split_ifs <;> omega
  · cases y with
    | source => exact (hy rfl).elim
    | sink =>
      cases x <;> simp only [f, seriesMulti, melonMultiGraph, reduceCtorEq, ↓reduceIte]
      · have hne : a + b ≠ 1 := by omega
        simp [hne]
      · have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ b = 1).card = if b = 1 then 1 else 0 := by
          split_ifs with h <;> simp [h]
        rw [hcard]; split_ifs <;> omega
      · split_ifs <;> omega
    | inner i₂ j₂ =>
      have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0; subst hi2
      have hj2 := j₂.isLt
      cases x <;> simp only [f, seriesMulti, melonMultiGraph, reduceCtorEq, ↓reduceIte, true_and]
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
  · cases x with
    | source => exact (hx rfl).elim
    | sink =>
      cases y <;> simp only [f, seriesMulti, melonMultiGraph, reduceCtorEq, ↓reduceIte]
      · have hne : a + b ≠ 1 := by omega
        simp [hne]
      · have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ b = 1).card = if b = 1 then 1 else 0 := by
          split_ifs with h <;> simp [h]
        rw [hcard]; split_ifs <;> omega
      · split_ifs <;> omega
    | inner i₁ j₁ =>
      have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0; subst hi1
      have hj1 := j₁.isLt
      cases y <;> simp only [f, seriesMulti, melonMultiGraph, reduceCtorEq, ↓reduceIte, true_and]
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
  · cases x with
    | source => exact (hx rfl).elim
    | sink =>
      cases y with
      | source => exact (hy rfl).elim
      | sink => rfl
      | inner i₂ j₂ => simp [f, seriesMulti, melonMultiGraph]
    | inner i₁ j₁ =>
      cases y with
      | source => exact (hy rfl).elim
      | sink => simp [f, seriesMulti, melonMultiGraph]
      | inner i₂ j₂ =>
        have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
        have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
        subst hi1; subst hi2
        simp [f, seriesMulti, melonMultiGraph]

private lemma melonVert_inner_eq {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    {j₁ : Fin (len i₁ - 1)} {j₂ : Fin (len i₂ - 1)}
    (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    (MelonVert.inner i₁ j₁ : MelonVert len) = MelonVert.inner i₂ j₂ := by
  subst hi; exact congrArg (MelonVert.inner i₁) (Fin.ext hj)

/-- Parallel composition of a `k₁`-melon and a `k₂`-melon is a `(k₁ + k₂)`-melon with concatenated
path lengths `Fin.append len₁ len₂`. -/
private noncomputable def parallelMulti_melon_iso {k₁ k₂ : ℕ}
    (len₁ : Fin k₁ → ℕ) (len₂ : Fin k₂ → ℕ) :
    parallelMulti (melonMultiGraph len₁) (melonMultiGraph len₂) ≃tm
      melonMultiGraph (Fin.append len₁ len₂) := by
  let len := Fin.append len₁ len₂
  have hlen_l : ∀ i : Fin k₁, len (Fin.castAdd k₂ i) = len₁ i := fun i ↦
    Fin.append_left len₁ len₂ i
  have hlen_r : ∀ i : Fin k₂, len (Fin.natAdd k₁ i) = len₂ i := fun i ↦
    Fin.append_right len₁ len₂ i
  let f : MelonVert len₁ ⊕ {y : MelonVert len₂ // y ≠ .source ∧ y ≠ .sink} → MelonVert len
    | .inl .source => .source
    | .inl .sink => .sink
    | .inl (.inner i j) => .inner (Fin.castAdd k₂ i) ⟨j.1, by rw [hlen_l]; exact j.isLt⟩
    | .inr ⟨.inner i j, _⟩ => .inner (Fin.natAdd k₁ i) ⟨j.1, by rw [hlen_r]; exact j.isLt⟩
    | .inr ⟨.source, h⟩ => (h.1 rfl).elim
    | .inr ⟨.sink, h⟩ => (h.2 rfl).elim
  let g : MelonVert len → MelonVert len₁ ⊕ {y : MelonVert len₂ // y ≠ .source ∧ y ≠ .sink}
    | .source => .inl .source
    | .sink => .inl .sink
    | .inner i j =>
        if hi : i.1 < k₁ then
          have heq : i = Fin.castAdd k₂ ⟨i.1, hi⟩ := Fin.ext rfl
          .inl (.inner ⟨i.1, hi⟩ ⟨j.1, by rw [← hlen_l, ← heq]; exact j.isLt⟩)
        else
          have heq : i = Fin.natAdd k₁ ⟨i.1 - k₁, by omega⟩ := Fin.ext (by dsimp; omega)
          .inr ⟨.inner ⟨i.1 - k₁, by omega⟩ ⟨j.1, by rw [← hlen_r, ← heq]; exact j.isLt⟩,
            ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
  have hcard_append : (Finset.univ.filter fun i : Fin (k₁ + k₂) ↦ len i = 1).card =
      (Finset.univ.filter fun i : Fin k₁ ↦ len₁ i = 1).card +
      (Finset.univ.filter fun i : Fin k₂ ↦ len₂ i = 1).card := by
    classical
    have hsum : ∀ {n : ℕ} (p : Fin n → ℕ),
        (Finset.univ.filter fun i : Fin n ↦ p i = 1).card =
        ∑ i : Fin n, if p i = 1 then 1 else 0 := fun p ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum len, hsum len₁, hsum len₂, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hlen_l]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hlen_r]
  refine
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun x ↦ by
            rcases x with x | ⟨y, hy1, hy2⟩
            · cases x with
              | source => rfl
              | sink => rfl
              | inner i j =>
                dsimp [f, g]
                simp only [i.isLt, ↓reduceDIte]
                exact congrArg Sum.inl (melonVert_inner_eq (Fin.ext rfl) rfl)
            · cases y with
              | source => exact (hy1 rfl).elim
              | sink => exact (hy2 rfl).elim
              | inner i j =>
                have hnot : ¬ k₁ + i.1 < k₁ := by omega
                dsimp [f, g]
                simp only [hnot, ↓reduceDIte]
                exact congrArg Sum.inr (Subtype.ext (melonVert_inner_eq
                  (Fin.ext (by dsimp; omega)) rfl))
          right_inv := fun v ↦ by
            cases v with
            | source => rfl
            | sink => rfl
            | inner i j =>
              dsimp [g]
              split_ifs with hi
              · exact melonVert_inner_eq (Fin.ext rfl) rfl
              · exact melonVert_inner_eq (Fin.ext (by dsimp; omega)) rfl }
      map_mult := fun x y ↦ ?_
      map_source := rfl
      map_sink := rfl }
  change (melonMultiGraph len).mult (f x) (f y) =
    (parallelMulti (melonMultiGraph len₁) (melonMultiGraph len₂)).mult x y
  rcases x with x | ⟨x, hx1, hx2⟩ <;> rcases y with y | ⟨y, hy1, hy2⟩
  · cases x <;> cases y <;> simp only [f, parallelMulti, melonMultiGraph]
    · simp
    · simp [hcard_append]
    · simp [hlen_l]
    · simp [hcard_append]
    · simp
    · simp
    · simp [hlen_l]
    · simp
    · simp [Fin.castAdd_inj]
  · cases y with
    | source => exact (hy1 rfl).elim
    | sink => exact (hy2 rfl).elim
    | inner i₂ j₂ =>
      cases x <;> simp only [f, parallelMulti, melonMultiGraph]
      · simp [hlen_r]
      · simp
      · rename_i i₁ j₁
        have hne : Fin.castAdd k₂ i₁ ≠ Fin.natAdd k₁ i₂ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
  · cases x with
    | source => exact (hx1 rfl).elim
    | sink => exact (hx2 rfl).elim
    | inner i₁ j₁ =>
      cases y <;> simp only [f, parallelMulti, melonMultiGraph]
      · simp [hlen_r]
      · simp
      · rename_i i₂ j₂
        have hne : Fin.natAdd k₁ i₁ ≠ Fin.castAdd k₂ i₂ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
  · cases x with
    | source => exact (hx1 rfl).elim
    | sink => exact (hx2 rfl).elim
    | inner i₁ j₁ =>
      cases y with
      | source => exact (hy1 rfl).elim
      | sink => exact (hy2 rfl).elim
      | inner i₂ j₂ =>
        have hinj : Fin.natAdd k₁ i₁ = Fin.natAdd k₁ i₂ ↔ i₁ = i₂ :=
          ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
           fun h ↦ by rw [h]⟩
        simp [f, parallelMulti, melonMultiGraph, hinj]

/-- Parallel composition of two single dipoles adds their multiplicities. -/
private noncomputable def parallelMulti_dipole_iso (a b : ℕ) :
    parallelMulti (fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ a))
      (fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ b)) ≃tm
      fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ a + b) := by
  let f : Fin 2 ⊕ {y : Fin 2 // y ≠ ⟨0, by decide⟩ ∧ y ≠ Fin.last 1} → Fin 2
    | .inl i => i
    | .inr ⟨y, hy1, hy2⟩ =>
      False.elim (by fin_cases y <;> [exact hy1 rfl; exact hy2 rfl])
  refine
    { toEquiv :=
        { toFun := f
          invFun := .inl
          left_inv := fun x ↦ by
            rcases x with i | ⟨y, hy1, hy2⟩
            · rfl
            · fin_cases y <;> [exact (hy1 rfl).elim; exact (hy2 rfl).elim]
          right_inv := fun _ ↦ rfl }
      map_mult := fun x y ↦ ?_
      map_source := rfl
      map_sink := rfl }
  change (fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ a + b)).mult (f x) (f y) =
    (parallelMulti (fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ a))
      (fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ b))).mult x y
  rcases x with i | ⟨x, hx1, hx2⟩
  · rcases y with j | ⟨y, hy1, hy2⟩
    · fin_cases i <;> fin_cases j <;>
        simp [f, parallelMulti, fatPathMultiGraph]
    · fin_cases y <;> [exact (hy1 rfl).elim; exact (hy2 rfl).elim]
  · fin_cases x <;> [exact (hx1 rfl).elim; exact (hx2 rfl).elim]

/-- Series composition of two fat paths concatenates their multiplicity tuples. -/
private noncomputable def seriesMulti_fatPath_iso {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (mults₁ : Fin m₁ → ℕ) (mults₂ : Fin m₂ → ℕ) :
    seriesMulti (fatPathMultiGraph hm₁ mults₁) (fatPathMultiGraph hm₂ mults₂) ≃tm
      fatPathMultiGraph (by omega : 1 ≤ m₁ + m₂) (Fin.append mults₁ mults₂) := by
  let f : Fin (m₁ + 1) ⊕ {y : Fin (m₂ + 1) // y ≠ ⟨0, by omega⟩} → Fin (m₁ + m₂ + 1)
    | .inl i => ⟨i.1, by omega⟩
    | .inr ⟨y, _⟩ => ⟨m₁ + y.1, by omega⟩
  let g : Fin (m₁ + m₂ + 1) → Fin (m₁ + 1) ⊕ {y : Fin (m₂ + 1) // y ≠ ⟨0, by omega⟩} :=
    fun i ↦
      if hi : i.1 ≤ m₁ then .inl ⟨i.1, by omega⟩
      else .inr ⟨⟨i.1 - m₁, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  refine
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun x ↦ by
            rcases x with i | ⟨y, hy⟩
            · have hi : i.1 ≤ m₁ := by omega
              dsimp [f, g]; simp only [hi, ↓reduceDIte]; rfl
            · simp only [fatPathMultiGraph] at hy
              have hy0 : 0 < y.1 := by
                by_contra h
                exact hy (Fin.ext (by dsimp; omega))
              have hnot : ¬ m₁ + y.1 ≤ m₁ := by omega
              dsimp [f, g]; simp only [hnot, ↓reduceDIte]
              exact congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp; omega)))
          right_inv := fun i ↦ by
            dsimp [g]
            split_ifs with hi
            · rfl
            · exact Fin.ext (by dsimp [f]; omega) }
      map_mult := fun x y ↦ ?_
      map_source := by exact Fin.ext rfl
      map_sink := by
        exact Fin.ext (by
          change (f (.inr ⟨(fatPathMultiGraph hm₂ mults₂).sink,
            (fatPathMultiGraph hm₂ mults₂).source_ne_sink.symm⟩)).1 =
            (fatPathMultiGraph (by omega : 1 ≤ m₁ + m₂) (Fin.append mults₁ mults₂)).sink.1
          simp [f, fatPathMultiGraph, Fin.last]) }
  change (fatPathMultiGraph (by omega : 1 ≤ m₁ + m₂) (Fin.append mults₁ mults₂)).mult (f x) (f y) =
    (seriesMulti (fatPathMultiGraph hm₁ mults₁) (fatPathMultiGraph hm₂ mults₂)).mult x y
  rcases x with i | ⟨x, hx⟩ <;> rcases y with j | ⟨y, hy⟩
  · simp only [f, seriesMulti, fatPathMultiGraph]
    split_ifs with h1 h2
    · have heq : (⟨i.1, by omega⟩ : Fin (m₁ + m₂)) = Fin.castAdd m₂ ⟨i.1, by omega⟩ := rfl
      rw [heq]; exact Fin.append_left mults₁ mults₂ _
    · have heq : (⟨j.1, by omega⟩ : Fin (m₁ + m₂)) = Fin.castAdd m₂ ⟨j.1, by omega⟩ := rfl
      rw [heq]; exact Fin.append_left mults₁ mults₂ _
    · rfl
  · simp only [fatPathMultiGraph] at hy
    have hy0 : 0 < y.1 := by by_contra h; exact hy (Fin.ext (by dsimp; omega))
    simp only [f, seriesMulti, fatPathMultiGraph]
    by_cases hi : i = Fin.last m₁
    · subst hi
      simp only [↓reduceIte]
      have h1 : ¬ m₁ + y.1 + 1 = (Fin.last m₁).1 := by simp [Fin.last]; omega
      by_cases hy1 : y.1 = 1
      · have hpos1 : (Fin.last m₁).1 + 1 = m₁ + y.1 := by simp [Fin.last]; omega
        have hpos2 : 0 + 1 = y.1 := by omega
        simp only [hpos1, hpos2, ↓reduceDIte]
        have heq : (⟨(Fin.last m₁).1, by simp [Fin.last]; omega⟩ : Fin (m₁ + m₂)) =
            Fin.natAdd m₁ ⟨0, by omega⟩ := Fin.ext (by simp [Fin.last])
        rw [heq, Fin.append_right]
      · have hneg1 : ¬ (Fin.last m₁).1 + 1 = m₁ + y.1 := by simp [Fin.last]; omega
        have hneg2 : ¬ 0 + 1 = y.1 := by omega
        have hneg3 : ¬ y.1 + 1 = 0 := by omega
        simp only [hneg1, h1, hneg2, hneg3, ↓reduceDIte]
    · have hi_lt : i.1 < m₁ := by
        have hle := i.isLt
        by_contra h
        exact hi (Fin.ext (by simp [Fin.last]; omega))
      have hneg1 : ¬ i.1 + 1 = m₁ + y.1 := by omega
      have hneg2 : ¬ m₁ + y.1 + 1 = i.1 := by omega
      simp only [hi, hneg1, hneg2, ↓reduceIte, ↓reduceDIte]
  · simp only [fatPathMultiGraph] at hx
    have hx0 : 0 < x.1 := by by_contra h; exact hx (Fin.ext (by dsimp; omega))
    simp only [f, seriesMulti, fatPathMultiGraph]
    by_cases hj : j = Fin.last m₁
    · subst hj
      simp only [↓reduceIte]
      have h1 : ¬ m₁ + x.1 + 1 = (Fin.last m₁).1 := by simp [Fin.last]; omega
      by_cases hx1 : x.1 = 1
      · have hpos1 : (Fin.last m₁).1 + 1 = m₁ + x.1 := by simp [Fin.last]; omega
        have hpos2 : 0 + 1 = x.1 := by omega
        simp only [h1, hpos1, hpos2, ↓reduceDIte]
        have heq : (⟨(Fin.last m₁).1, by simp [Fin.last]; omega⟩ : Fin (m₁ + m₂)) =
            Fin.natAdd m₁ ⟨0, by omega⟩ := Fin.ext (by simp [Fin.last])
        rw [heq, Fin.append_right]
      · have hneg1 : ¬ (Fin.last m₁).1 + 1 = m₁ + x.1 := by simp [Fin.last]; omega
        have hneg2 : ¬ 0 + 1 = x.1 := by omega
        have hneg3 : ¬ x.1 + 1 = 0 := by omega
        simp only [h1, hneg1, hneg2, hneg3, ↓reduceDIte]
    · have hj_lt : j.1 < m₁ := by
        have hle := j.isLt
        by_contra h
        exact hj (Fin.ext (by simp [Fin.last]; omega))
      have hneg1 : ¬ m₁ + x.1 + 1 = j.1 := by omega
      have hneg2 : ¬ j.1 + 1 = m₁ + x.1 := by omega
      simp only [hj, hneg1, hneg2, ↓reduceIte, ↓reduceDIte]
  · simp only [f, seriesMulti, fatPathMultiGraph]
    have h1 : (m₁ + x.1 + 1 = m₁ + y.1) ↔ (x.1 + 1 = y.1) := by omega
    have h2 : (m₁ + y.1 + 1 = m₁ + x.1) ↔ (y.1 + 1 = x.1) := by omega
    by_cases hxy : x.1 + 1 = y.1
    · have hxy' : m₁ + x.1 + 1 = m₁ + y.1 := h1.mpr hxy
      simp only [hxy', hxy, ↓reduceDIte]
      have heq : (⟨m₁ + x.1, by omega⟩ : Fin (m₁ + m₂)) = Fin.natAdd m₁ ⟨x.1, by omega⟩ := rfl
      rw [heq]; exact Fin.append_right mults₁ mults₂ _
    · by_cases hyx : y.1 + 1 = x.1
      · have hxy' : ¬ m₁ + x.1 + 1 = m₁ + y.1 := fun h ↦ hxy (h1.mp h)
        have hyx' : m₁ + y.1 + 1 = m₁ + x.1 := h2.mpr hyx
        simp only [hxy', hyx', hxy, hyx, ↓reduceDIte]
        have heq : (⟨m₁ + y.1, by omega⟩ : Fin (m₁ + m₂)) = Fin.natAdd m₁ ⟨y.1, by omega⟩ := rfl
        rw [heq]; exact Fin.append_right mults₁ mults₂ _
      · have hxy' : ¬ m₁ + x.1 + 1 = m₁ + y.1 := fun h ↦ hxy (h1.mp h)
        have hyx' : ¬ m₁ + y.1 + 1 = m₁ + x.1 := fun h ↦ hyx (h2.mp h)
        simp only [hxy', hyx', hxy, hyx, ↓reduceDIte]

/-! ## Forward Direction of Lemma `lem:alt`: Existence and Universal Bound -/

/-- Build a series-only SP-decomposition tree for a 1-melon (path) of length `L ≥ 1`. -/
private def pathSPTree : ℕ → SPTree
  | 0 => .leaf
  | 1 => .leaf
  | n + 2 => .series .leaf (pathSPTree (n + 1))

private theorem pathSPTree_altFrom_false (L : ℕ) : (pathSPTree L).altFrom (some false) = 0 := by
  induction L with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp [pathSPTree, SPTree.altFrom, ih]

private theorem pathSPTree_iso {L : ℕ} (hL : 1 ≤ L) :
    Nonempty ((pathSPTree L).toMultiGraph ≃tm melonMultiGraph (fun _ : Fin 1 ↦ L)) := by
  induction L with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨edgeMultiGraph_iso_oneMelon⟩
    | succ m =>
      obtain ⟨er⟩ := ih (by omega)
      have h1 := seriesMulti_iso edgeMultiGraph_iso_oneMelon er
      have h2 := seriesMulti_oneMelon_iso (a := 1) (b := m + 1) le_rfl (by omega)
      have hsum : 1 + (m + 1) = m + 2 := by omega
      have h3 : melonMultiGraph (fun _ : Fin 1 ↦ 1 + (m + 1)) ≃tm
          melonMultiGraph (fun _ : Fin 1 ↦ m + 2) := by
        rw [hsum]; exact TwoTermMultiGraph.Iso.refl _
      exact ⟨(h1.trans h2).trans h3⟩

/-- **Lemma `lem:alt` (Forward direction — existence)**: every $k$-melon multigraph ($k \ge 1$)
admits an SP-decomposition tree `T` with `T.alt ≤ 1` (and `T.alt = 0` when $k = 1$). -/
theorem melon_exists_spTree_alt_le_one {k : ℕ} (hk : 1 ≤ k) (len : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ len i) :
    ∃ T : SPTree, T.alt ≤ 1 ∧ (k = 1 → T.alt = 0) ∧
      Nonempty (T.toMultiGraph ≃tm melonMultiGraph len) := by
  suffices h : ∃ T : SPTree, T.altFrom (some true) ≤ 1 ∧
      (k = 1 → T.altFrom (some false) = 0) ∧
      Nonempty (T.toMultiGraph ≃tm melonMultiGraph len) by
    obtain ⟨T, hT1, hT0, he⟩ := h
    exact ⟨T, (T.alt_le_altFrom (some true)).trans hT1,
      fun hk1 ↦ Nat.eq_zero_of_le_zero ((T.alt_le_altFrom (some false)).trans_eq (hT0 hk1)), he⟩
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨pathSPTree (len 0), ?_, fun _ ↦ pathSPTree_altFrom_false (len 0), ?_⟩
      · cases hT : pathSPTree (len 0) with
        | leaf => simp [SPTree.altFrom]
        | series l r =>
          have h0 := pathSPTree_altFrom_false (len 0)
          rw [hT] at h0
          simp only [SPTree.altFrom, Nat.zero_add] at h0 ⊢
          omega
        | parallel l r =>
          have h0 := pathSPTree_altFrom_false (len 0)
          rw [hT] at h0
          simp [SPTree.altFrom] at h0
      · have hfn : (fun _ : Fin 1 ↦ len 0) = len := funext fun i ↦ by
          rw [Subsingleton.elim i 0]
        rw [← hfn]
        exact pathSPTree_iso (hpos 0)
    | succ m =>
      let len₁ : Fin (m + 1) → ℕ := fun i ↦ len i.castSucc
      let len₂ : Fin 1 → ℕ := fun _ ↦ len (Fin.last (m + 1))
      obtain ⟨T₁, hT₁, _, ⟨e₁⟩⟩ := ih (by omega) len₁ (fun i ↦ hpos i.castSucc)
      obtain ⟨e₂⟩ := pathSPTree_iso (hpos (Fin.last (m + 1)))
      let T₂ := pathSPTree (len (Fin.last (m + 1)))
      have hT₂ : T₂.altFrom (some true) ≤ 1 := by
        cases hT : T₂ with
        | leaf => simp [SPTree.altFrom]
        | series l r =>
          have h0 := pathSPTree_altFrom_false (len (Fin.last (m + 1)))
          rw [show pathSPTree (len (Fin.last (m + 1))) = T₂ from rfl, hT] at h0
          simp only [SPTree.altFrom, Nat.zero_add] at h0 ⊢; omega
        | parallel l r =>
          have h0 := pathSPTree_altFrom_false (len (Fin.last (m + 1)))
          rw [show pathSPTree (len (Fin.last (m + 1))) = T₂ from rfl, hT] at h0
          simp [SPTree.altFrom] at h0
      refine ⟨.parallel T₁ T₂, ?_, fun h ↦ by omega, ?_⟩
      · simp only [SPTree.altFrom, Nat.zero_add]
        exact max_le hT₁ hT₂
      · have happ : Fin.append len₁ len₂ = len := by
          funext i
          by_cases hi : i.1 < m + 1
          · have heq : i = Fin.castAdd 1 ⟨i.1, hi⟩ := Fin.ext rfl
            rw [heq, Fin.append_left]
            rfl
          · have heq : i = Fin.natAdd (m + 1) ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
            rw [heq, Fin.append_right]
            dsimp [len₂]
            congr 1
        have hcomp := (parallelMulti_iso e₁ e₂).trans (parallelMulti_melon_iso len₁ len₂)
        rw [happ] at hcomp
        exact ⟨hcomp⟩

/-! ## Converse Direction of Lemma `lem:alt` -/

private theorem spTree_seriesOnly_is_oneMelon (T : SPTree) (h : T.altFrom (some false) = 0) :
    ∃ L : ℕ, 1 ≤ L ∧ Nonempty (T.toMultiGraph ≃tm melonMultiGraph (fun _ : Fin 1 ↦ L)) := by
  induction T with
  | leaf => exact ⟨1, le_rfl, ⟨edgeMultiGraph_iso_oneMelon⟩⟩
  | parallel l r _ _ => simp [SPTree.altFrom] at h
  | series l r ihl ihr =>
    simp only [SPTree.altFrom, Nat.zero_add] at h
    have hl : l.altFrom (some false) = 0 := by omega
    have hr : r.altFrom (some false) = 0 := by omega
    obtain ⟨a, ha, ⟨e₁⟩⟩ := ihl hl
    obtain ⟨b, hb, ⟨e₂⟩⟩ := ihr hr
    exact ⟨a + b, by omega,
      ⟨(seriesMulti_iso e₁ e₂).trans (seriesMulti_oneMelon_iso ha hb)⟩⟩

private theorem spTree_parallelOnly_is_dipole (T : SPTree) (h : T.altFrom (some true) = 0) :
    ∃ c : ℕ, 1 ≤ c ∧
      Nonempty (T.toMultiGraph ≃tm fatPathMultiGraph (m := 1) le_rfl (fun _ ↦ c)) := by
  induction T with
  | leaf => exact ⟨1, le_rfl, ⟨edgeMultiGraph_iso_fatPath⟩⟩
  | series l r _ _ => simp [SPTree.altFrom] at h
  | parallel l r ihl ihr =>
    simp only [SPTree.altFrom, Nat.zero_add] at h
    have hl : l.altFrom (some true) = 0 := by omega
    have hr : r.altFrom (some true) = 0 := by omega
    obtain ⟨a, ha, ⟨e₁⟩⟩ := ihl hl
    obtain ⟨b, hb, ⟨e₂⟩⟩ := ihr hr
    exact ⟨a + b, by omega,
      ⟨(parallelMulti_iso e₁ e₂).trans (parallelMulti_dipole_iso a b)⟩⟩

private theorem spTree_altFrom_true_le_one_is_melon (T : SPTree)
    (h : T.altFrom (some true) ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ len : Fin k → ℕ, (∀ i, 1 ≤ len i) ∧
      Nonempty (T.toMultiGraph ≃tm melonMultiGraph len) := by
  induction T with
  | leaf => exact ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ le_rfl, ⟨edgeMultiGraph_iso_oneMelon⟩⟩
  | series l r _ _ =>
    simp only [SPTree.altFrom] at h
    have h0 : (SPTree.series l r).altFrom (some false) = 0 := by
      simp only [SPTree.altFrom, Nat.zero_add]; omega
    obtain ⟨L, hL, he⟩ := spTree_seriesOnly_is_oneMelon (.series l r) h0
    exact ⟨1, le_rfl, fun _ ↦ L, fun _ ↦ hL, he⟩
  | parallel l r ihl ihr =>
    simp only [SPTree.altFrom, Nat.zero_add] at h
    obtain ⟨k₁, hk₁, len₁, hp₁, ⟨e₁⟩⟩ := ihl (by omega)
    obtain ⟨k₂, hk₂, len₂, hp₂, ⟨e₂⟩⟩ := ihr (by omega)
    refine ⟨k₁ + k₂, by omega, Fin.append len₁ len₂, fun i ↦ ?_,
      ⟨(parallelMulti_iso e₁ e₂).trans (parallelMulti_melon_iso len₁ len₂)⟩⟩
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [Fin.append_left]; exact hp₁ a
    · rw [Fin.append_right]; exact hp₂ b

private theorem spTree_altFrom_false_le_one_is_fatPath (T : SPTree)
    (h : T.altFrom (some false) ≤ 1) :
    ∃ (m : ℕ) (hm : 1 ≤ m), ∃ mults : Fin m → ℕ, (∀ i, 1 ≤ mults i) ∧
      Nonempty (T.toMultiGraph ≃tm fatPathMultiGraph hm mults) := by
  induction T with
  | leaf => exact ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ le_rfl, ⟨edgeMultiGraph_iso_fatPath⟩⟩
  | parallel l r _ _ =>
    simp only [SPTree.altFrom] at h
    have h0 : (SPTree.parallel l r).altFrom (some true) = 0 := by
      simp only [SPTree.altFrom, Nat.zero_add]; omega
    obtain ⟨c, hc, he⟩ := spTree_parallelOnly_is_dipole (.parallel l r) h0
    exact ⟨1, le_rfl, fun _ ↦ c, fun _ ↦ hc, he⟩
  | series l r ihl ihr =>
    simp only [SPTree.altFrom, Nat.zero_add] at h
    obtain ⟨m₁, hm₁, mults₁, hp₁, ⟨e₁⟩⟩ := ihl (by omega)
    obtain ⟨m₂, hm₂, mults₂, hp₂, ⟨e₂⟩⟩ := ihr (by omega)
    refine ⟨m₁ + m₂, by omega, Fin.append mults₁ mults₂, fun i ↦ ?_,
      ⟨(seriesMulti_iso e₁ e₂).trans (seriesMulti_fatPath_iso hm₁ hm₂ mults₁ mults₂)⟩⟩
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [Fin.append_left]; exact hp₁ a
    · rw [Fin.append_right]; exact hp₂ b

/-- **Lemma `lem:alt` (Converse direction)**: every SP-decomposition tree `T` with `T.alt ≤ 1`
represents either a `k`-melon multigraph (`k ≥ 1`) or a path with possibly multiple edges
(`fatPathMultiGraph`). -/
theorem spTree_alt_le_one_melon_or_fatPath (T : SPTree) (h : T.alt ≤ 1) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃ len : Fin k → ℕ, (∀ i, 1 ≤ len i) ∧
        Nonempty (T.toMultiGraph ≃tm melonMultiGraph len)) ∨
    (∃ (m : ℕ) (hm : 1 ≤ m), ∃ mults : Fin m → ℕ, (∀ i, 1 ≤ mults i) ∧
        Nonempty (T.toMultiGraph ≃tm fatPathMultiGraph hm mults)) := by
  cases T with
  | leaf =>
    left; exact ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ le_rfl, ⟨edgeMultiGraph_iso_oneMelon⟩⟩
  | parallel l r =>
    left
    have h' : (SPTree.parallel l r).altFrom (some true) ≤ 1 := by
      simpa [SPTree.alt, SPTree.altFrom] using h
    exact spTree_altFrom_true_le_one_is_melon (.parallel l r) h'
  | series l r =>
    right
    have h' : (SPTree.series l r).altFrom (some false) ≤ 1 := by
      simpa [SPTree.alt, SPTree.altFrom] using h
    exact spTree_altFrom_false_le_one_is_fatPath (.series l r) h'

end

end Papers.arxiv_2504_04897
