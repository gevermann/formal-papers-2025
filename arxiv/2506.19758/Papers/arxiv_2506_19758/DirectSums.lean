module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Towers, Ismael Gutierrez, Luis
   Fernandez, "The nilpotent graph of a finite-dimensional Lie algebra", arXiv:2506.19758,
   https://arxiv.org/abs/2506.19758v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19758.NilpotentGraph

/-!
# Nilpotent Graphs of Direct Sums of Lie Algebras

This module formalizes Section 5 of *The nilpotent graph of a finite-dimensional Lie algebra*:
adjacency in direct products, connectedness of $\Gamma_{\mathfrak{N}}(L_1 \times L_2)$ for
non-nilpotent factors, and invariance of connected components and their cardinality under taking a
direct product with a nilpotent factor.

## Main declarations

* `Papers.arxiv_2506_19758.nilpotentGraph_prod_adj_iff`: graph-level product adjacency
  equivalence from `LieAlgebra.isNilpotent_lieSpan_pair_prod_iff`.
* `Papers.arxiv_2506_19758.connected_nilpotentGraph_prod`: Proposition 5.3 — if $L_1$ and $L_2$
  are Noetherian (in particular finite-dimensional) non-nilpotent Lie algebras, then
  $\Gamma_{\mathfrak{N}}(L_1 \times L_2)$ is connected.
* `Papers.arxiv_2506_19758.connectedComponentProdNilpotentEquiv`,
  `Papers.arxiv_2506_19758.natCard_connectedComponent_prod_nilpotent`,
  `Papers.arxiv_2506_19758.connected_nilpotentGraph_prod_nilpotent_iff`,
  `Papers.arxiv_2506_19758.connected_nilpotentGraph_iff_forall_prod_nilpotent`: Theorem 5.4 — for
  any nilpotent Lie algebra $L$, the connected components of $\Gamma_{\mathfrak{N}}(L_1 \times L)$
  biject with those of $\Gamma_{\mathfrak{N}}(L_1)$, preserving component count $\kappa$ and
  connectedness.
* `Papers.arxiv_2506_19758.witness_connected_nilpotentGraph_affineLine_prod`: concrete
  intended-domain witness of Proposition 5.3 on
  `TauCeti.LieAlgebra.AffineLine (ZMod 2) × LieAlgebra.JordanSolvable3 (ZMod 2)`.

## Source correspondence

From David Towers, Ismael Gutierrez, and Luis Fernandez,
*The nilpotent graph of a finite-dimensional Lie algebra* (`arXiv:2506.19758v1`):
* Section 5 (Lemma 5.1):
  `LieAlgebra.isNilpotent_lieSpan_pair_prod_iff` (`PaperLib.Algebra.Lie.Nilpotentizer`) and
  `nilpotentGraph_prod_adj_iff`.
* Section 5 (Corollary 5.2 and finite direct-sum remark): `LieAlgebra.nilpotentizer_prod` and
  `LieAlgebra.nilpotentizer_pi` (`PaperLib.Algebra.Lie.Nilpotentizer`).
* Section 5 (Proposition 5.3): `connected_nilpotentGraph_prod` and
  `witness_connected_nilpotentGraph_affineLine_prod`.
* Section 5 (Theorem 5.4):
  `connectedComponentProdNilpotentEquiv`, `natCard_connectedComponent_prod_nilpotent`,
  `connected_nilpotentGraph_prod_nilpotent_iff`,
  `connected_nilpotentGraph_iff_forall_prod_nilpotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19758

open LieAlgebra

section ProductAdjacency

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- Adjacency in `nilpotentGraph R (L₁ × L₂)` decomposes coordinatewise into nilpotency of the
pair-generated subalgebras in `L₁` and `L₂`. -/
theorem nilpotentGraph_prod_adj_iff
    (u v : {p : L₁ × L₂ // p ∉ nilpotentizer R (L₁ × L₂)}) :
    (nilpotentGraph R (L₁ × L₂)).Adj u v ↔
      u ≠ v ∧
        LieRing.IsNilpotent (LieSubalgebra.lieSpan R L₁ {u.1.1, v.1.1}) ∧
        LieRing.IsNilpotent (LieSubalgebra.lieSpan R L₂ {u.1.2, v.1.2}) := by
  rw [nilpotentGraph_adj, isNilpotent_lieSpan_pair_prod_iff]

/-- If `a ∉ nil(L₁)`, then `(a, b) ∉ nil(L₁ × L₂)` for any `b : L₂`. -/
theorem notMem_nilpotentizer_prod_of_left {a : L₁} (ha : a ∉ nilpotentizer R L₁) (b : L₂) :
    (a, b) ∉ nilpotentizer R (L₁ × L₂) := by
  rw [nilpotentizer_prod, Set.mem_prod]
  exact fun h ↦ ha h.1

private lemma notMem_nilpotentizer_prod_of_right (a : L₁) {b : L₂} (hb : b ∉ nilpotentizer R L₂) :
    (a, b) ∉ nilpotentizer R (L₁ × L₂) := by
  rw [nilpotentizer_prod, Set.mem_prod]
  exact fun h ↦ hb h.2

private lemma reachable_prod_of_left_zero
    (x : L₁) (y : L₂) (hx : x ∉ nilpotentizer R L₁) :
    (nilpotentGraph R (L₁ × L₂)).Reachable
      ⟨(x, y), notMem_nilpotentizer_prod_of_left hx y⟩
      ⟨(x, 0), notMem_nilpotentizer_prod_of_left hx 0⟩ := by
  by_cases hy : y = 0
  · subst hy; exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    rw [nilpotentGraph_prod_adj_iff]
    refine ⟨fun h ↦ hy (congrArg (fun u ↦ u.1.2) h), ?_, ?_⟩
    · exact self_mem_nilpotentizerAt x
    · exact zero_mem_nilpotentizerAt (R := R) y

private lemma reachable_prod_of_right_zero
    (x : L₁) (y : L₂) (hy : y ∉ nilpotentizer R L₂) :
    (nilpotentGraph R (L₁ × L₂)).Reachable
      ⟨(x, y), notMem_nilpotentizer_prod_of_right x hy⟩
      ⟨(0, y), notMem_nilpotentizer_prod_of_right 0 hy⟩ := by
  by_cases hx : x = 0
  · subst hx; exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    rw [nilpotentGraph_prod_adj_iff]
    refine ⟨fun h ↦ hx (congrArg (fun u ↦ u.1.1) h), ?_, ?_⟩
    · exact zero_mem_nilpotentizerAt (R := R) x
    · exact self_mem_nilpotentizerAt y

private lemma reachable_prod_axis
    {a : L₁} {b : L₂} (ha : a ∉ nilpotentizer R L₁) (hb : b ∉ nilpotentizer R L₂) :
    (nilpotentGraph R (L₁ × L₂)).Reachable
      ⟨(a, 0), notMem_nilpotentizer_prod_of_left ha 0⟩
      ⟨(0, b), notMem_nilpotentizer_prod_of_right 0 hb⟩ := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ zero_mem_nilpotentizer)
  refine SimpleGraph.Adj.reachable ?_
  rw [nilpotentGraph_prod_adj_iff]
  refine ⟨fun h ↦ ha0 (congrArg (fun u ↦ u.1.1) h), ?_, ?_⟩
  · exact zero_mem_nilpotentizerAt (R := R) a
  · exact mem_nilpotentizerAt_comm.mp (zero_mem_nilpotentizerAt (R := R) b)

private lemma reachable_prod_via_left
    {a : L₁} (ha : a ∈ nilpotentizer R L₁) (b : L₂)
    (hb : (a, b) ∉ nilpotentizer R (L₁ × L₂))
    {z : L₁} (hz : z ∉ nilpotentizer R L₁) :
    (nilpotentGraph R (L₁ × L₂)).Reachable
      ⟨(a, b), hb⟩ ⟨(z, 0), notMem_nilpotentizer_prod_of_left hz 0⟩ := by
  refine SimpleGraph.Adj.reachable ?_
  rw [nilpotentGraph_prod_adj_iff]
  refine ⟨fun h ↦ hz (by
      have heq : a = z := congrArg (fun u ↦ u.1.1) h
      exact heq ▸ ha), ?_, ?_⟩
  · exact ha z
  · exact zero_mem_nilpotentizerAt (R := R) b

private lemma reachable_prod_via_right
    (a : L₁) {b : L₂} (hb : b ∈ nilpotentizer R L₂)
    (ha : (a, b) ∉ nilpotentizer R (L₁ × L₂))
    {w : L₂} (hw : w ∉ nilpotentizer R L₂) :
    (nilpotentGraph R (L₁ × L₂)).Reachable
      ⟨(a, b), ha⟩ ⟨(0, w), notMem_nilpotentizer_prod_of_right 0 hw⟩ := by
  refine SimpleGraph.Adj.reachable ?_
  rw [nilpotentGraph_prod_adj_iff]
  refine ⟨fun h ↦ hw (by
      have heq : b = w := congrArg (fun u ↦ u.1.2) h
      exact heq ▸ hb), ?_, ?_⟩
  · exact zero_mem_nilpotentizerAt (R := R) a
  · exact hb w

/-- If `L₁` and `L₂` are Noetherian non-nilpotent `R`-Lie algebras, then
`nilpotentGraph R (L₁ × L₂)` is connected. -/
theorem connected_nilpotentGraph_prod [IsNoetherian R L₁] [IsNoetherian R L₂]
    (h1 : ¬ LieRing.IsNilpotent L₁) (h2 : ¬ LieRing.IsNilpotent L₂) :
    (nilpotentGraph R (L₁ × L₂)).Connected := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : L₁, z₁ ∉ nilpotentizer R L₁ := by
    obtain ⟨v⟩ := (nonempty_nilpotentGraph_iff (R := R) (L := L₁)).mpr h1
    exact ⟨v.1, v.2⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : L₂, z₂ ∉ nilpotentizer R L₂ := by
    obtain ⟨v⟩ := (nonempty_nilpotentGraph_iff (R := R) (L := L₂)).mpr h2
    exact ⟨v.1, v.2⟩
  refine
    { preconnected := fun u v ↦ ?_
      nonempty := ⟨⟨(z₁, 0), notMem_nilpotentizer_prod_of_left hz₁ 0⟩⟩ }
  by_cases hu1 : u.1.1 ∈ nilpotentizer R L₁ <;> by_cases hv1 : v.1.1 ∈ nilpotentizer R L₁
  · exact (reachable_prod_via_left hu1 u.1.2 u.2 hz₁).trans
      (reachable_prod_via_left hv1 v.1.2 v.2 hz₁).symm
  · have hu2 : u.1.2 ∉ nilpotentizer R L₂ := fun hmem ↦ by
      have hu_prod : u.1 ∈ nilpotentizer R L₁ ×ˢ nilpotentizer R L₂ := ⟨hu1, hmem⟩
      rw [← nilpotentizer_prod] at hu_prod
      exact u.2 hu_prod
    have p1 := reachable_prod_of_right_zero u.1.1 u.1.2 hu2
    have p2 := reachable_prod_axis hv1 hu2
    have p3 := reachable_prod_of_left_zero v.1.1 v.1.2 hv1
    exact (p1.trans p2.symm).trans p3.symm
  · have hv2 : v.1.2 ∉ nilpotentizer R L₂ := fun hmem ↦ by
      have hv_prod : v.1 ∈ nilpotentizer R L₁ ×ˢ nilpotentizer R L₂ := ⟨hv1, hmem⟩
      rw [← nilpotentizer_prod] at hv_prod
      exact v.2 hv_prod
    have p1 := reachable_prod_of_left_zero u.1.1 u.1.2 hu1
    have p2 := reachable_prod_axis hu1 hv2
    have p3 := reachable_prod_of_right_zero v.1.1 v.1.2 hv2
    exact (p1.trans p2).trans p3.symm
  · have hu2_or : u.1.2 ∈ nilpotentizer R L₂ ∨ u.1.2 ∉ nilpotentizer R L₂ := em _
    have hv2_or : v.1.2 ∈ nilpotentizer R L₂ ∨ v.1.2 ∉ nilpotentizer R L₂ := em _
    rcases hu2_or with hu2 | hu2
    · rcases hv2_or with hv2 | hv2
      · exact (reachable_prod_via_right u.1.1 hu2 u.2 hz₂).trans
          (reachable_prod_via_right v.1.1 hv2 v.2 hz₂).symm
      · have p1 := reachable_prod_of_left_zero u.1.1 u.1.2 hu1
        have p2 := reachable_prod_axis hu1 hv2
        have p3 := reachable_prod_of_right_zero v.1.1 v.1.2 hv2
        exact (p1.trans p2).trans p3.symm
    · have p1 := reachable_prod_of_right_zero u.1.1 u.1.2 hu2
      have p2 := reachable_prod_axis hv1 hu2
      have p3 := reachable_prod_of_left_zero v.1.1 v.1.2 hv1
      exact (p1.trans p2.symm).trans p3.symm

end ProductAdjacency

/-! ### 2. Direct product with a nilpotent Lie algebra (Theorem 5.4) -/

section ProdNilpotent

/-- If `L` is nilpotent and `p ∉ nil(L₁ × L)`, then `p.1 ∉ nil(L₁)`. -/
theorem notMem_nilpotentizer_fst_of_prod_nilpotent
    {R L₁ L : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    {p : L₁ × L} (hp : p ∉ nilpotentizer R (L₁ × L)) : p.1 ∉ nilpotentizer R L₁ := by
  intro h1
  apply hp
  rw [nilpotentizer_prod, Set.mem_prod]
  refine ⟨h1, fun y ↦ ?_⟩
  exact Function.Injective.lieAlgebra_isNilpotent
    (f := (LieSubalgebra.lieSpan R L {p.2, y}).incl) Subtype.val_injective

private lemma nilpotent_lieSpan_pair_in_nilpotent
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] (a b : L) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L {a, b}) :=
  Function.Injective.lieAlgebra_isNilpotent
    (f := (LieSubalgebra.lieSpan R L {a, b}).incl) Subtype.val_injective

private def prodNilpotentFstVertex
    (R L₁ L : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    (v : {p : L₁ × L // p ∉ nilpotentizer R (L₁ × L)}) : {x : L₁ // x ∉ nilpotentizer R L₁} :=
  ⟨v.1.1, notMem_nilpotentizer_fst_of_prod_nilpotent v.2⟩

private def nilpotentGraphProdNilpotentInl
    (R L₁ L : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] :
    nilpotentGraph R L₁ ↪g nilpotentGraph R (L₁ × L) :=
  let emb : {x : L₁ // x ∉ nilpotentizer R L₁} ↪
      {p : L₁ × L // p ∉ nilpotentizer R (L₁ × L)} :=
    ⟨fun v ↦ ⟨(v.1, 0), fun h ↦ v.2 (by
      rw [nilpotentizer_prod, Set.mem_prod] at h
      exact h.1)⟩, fun u v h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)⟩
  { toEmbedding := emb
    map_rel_iff' := by
      intro u v
      rw [nilpotentGraph_prod_adj_iff, nilpotentGraph_adj]
      refine ⟨?_, ?_⟩
      · rintro ⟨hne, h1, _⟩
        exact ⟨fun heq ↦ hne (Subtype.ext (Prod.ext (congrArg Subtype.val heq) rfl)), h1⟩
      · rintro ⟨hne, h1⟩
        refine ⟨fun heq ↦ hne (Subtype.ext (congrArg (fun z ↦ z.1.1) heq)), h1, ?_⟩
        exact self_mem_nilpotentizerAt (R := R) (0 : L) }

private lemma reachable_fst_of_prod_nilpotent
    {R L₁ L : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    {u v : {p : L₁ × L // p ∉ nilpotentizer R (L₁ × L)}}
    (h : (nilpotentGraph R (L₁ × L)).Reachable u v) :
    (nilpotentGraph R L₁).Reachable
      (prodNilpotentFstVertex R L₁ L u)
      (prodNilpotentFstVertex R L₁ L v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab _ ih =>
    rw [nilpotentGraph_prod_adj_iff] at hab
    by_cases heq : a.1.1 = b.1.1
    · have hsub : prodNilpotentFstVertex R L₁ L a = prodNilpotentFstVertex R L₁ L b :=
        Subtype.ext heq
      rw [hsub]
      exact ih
    · have hadj : (nilpotentGraph R L₁).Adj
          (prodNilpotentFstVertex R L₁ L a)
          (prodNilpotentFstVertex R L₁ L b) := by
        rw [nilpotentGraph_adj]
        exact ⟨fun hne ↦ heq (congrArg Subtype.val hne), hab.2.1⟩
      exact hadj.reachable.trans ih

/-- For any Lie algebra `L₁` and any nilpotent Lie algebra `L`, projection onto `L₁` induces an
equivalence between the connected components of `nilpotentGraph R (L₁ × L)` and those of
`nilpotentGraph R L₁`. -/
def connectedComponentProdNilpotentEquiv
    (R L₁ L : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] :
    (nilpotentGraph R (L₁ × L)).ConnectedComponent ≃ (nilpotentGraph R L₁).ConnectedComponent where
  toFun C := SimpleGraph.ConnectedComponent.lift
    (fun v ↦ (nilpotentGraph R L₁).connectedComponentMk (prodNilpotentFstVertex R L₁ L v))
    (fun _ _ p _ ↦ SimpleGraph.ConnectedComponent.eq.mpr
      (reachable_fst_of_prod_nilpotent p.reachable))
    C
  invFun := SimpleGraph.ConnectedComponent.map (nilpotentGraphProdNilpotentInl R L₁ L).toHom
  left_inv C := C.ind fun v ↦ by
    change SimpleGraph.ConnectedComponent.map (nilpotentGraphProdNilpotentInl R L₁ L).toHom
      ((nilpotentGraph R L₁).connectedComponentMk (prodNilpotentFstVertex R L₁ L v)) =
      (nilpotentGraph R (L₁ × L)).connectedComponentMk v
    rw [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq]
    by_cases hv2 : v.1.2 = 0
    · have heq : (nilpotentGraphProdNilpotentInl R L₁ L).toHom
          (prodNilpotentFstVertex R L₁ L v) = v :=
        Subtype.ext (Prod.ext rfl hv2.symm)
      rw [heq]
    · refine SimpleGraph.Adj.reachable ?_
      rw [nilpotentGraph_prod_adj_iff]
      refine ⟨fun heq ↦ hv2 (congrArg (fun z ↦ z.1.2) heq).symm, ?_, ?_⟩
      · exact self_mem_nilpotentizerAt v.1.1
      · exact nilpotent_lieSpan_pair_in_nilpotent (R := R) (0 : L) v.1.2
  right_inv C := C.ind fun v ↦ rfl

private lemma connectedComponentProdNilpotentEquiv_apply_mk_aux
    {R L₁ L : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    (v : {p : L₁ × L // p ∉ nilpotentizer R (L₁ × L)}) :
    connectedComponentProdNilpotentEquiv R L₁ L
        ((nilpotentGraph R (L₁ × L)).connectedComponentMk v) =
      (nilpotentGraph R L₁).connectedComponentMk
        ⟨v.1.1, notMem_nilpotentizer_fst_of_prod_nilpotent v.2⟩ :=
  rfl

@[simp]
theorem connectedComponentProdNilpotentEquiv_apply_mk
    {R L₁ L : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    (v : {p : L₁ × L // p ∉ nilpotentizer R (L₁ × L)}) :
    connectedComponentProdNilpotentEquiv R L₁ L
        ((nilpotentGraph R (L₁ × L)).connectedComponentMk v) =
      (nilpotentGraph R L₁).connectedComponentMk
        ⟨v.1.1, notMem_nilpotentizer_fst_of_prod_nilpotent v.2⟩ :=
  connectedComponentProdNilpotentEquiv_apply_mk_aux v

private lemma connectedComponentProdNilpotentEquiv_symm_apply_mk_aux
    {R L₁ L : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    (v : {x : L₁ // x ∉ nilpotentizer R L₁}) :
    (connectedComponentProdNilpotentEquiv R L₁ L).symm
        ((nilpotentGraph R L₁).connectedComponentMk v) =
      (nilpotentGraph R (L₁ × L)).connectedComponentMk
        ⟨(v.1, 0), notMem_nilpotentizer_prod_of_left v.2 0⟩ :=
  rfl

@[simp]
theorem connectedComponentProdNilpotentEquiv_symm_apply_mk
    {R L₁ L : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L]
    (v : {x : L₁ // x ∉ nilpotentizer R L₁}) :
    (connectedComponentProdNilpotentEquiv R L₁ L).symm
        ((nilpotentGraph R L₁).connectedComponentMk v) =
      (nilpotentGraph R (L₁ × L)).connectedComponentMk
        ⟨(v.1, 0), notMem_nilpotentizer_prod_of_left v.2 0⟩ :=
  connectedComponentProdNilpotentEquiv_symm_apply_mk_aux v

/-- For any nilpotent Lie algebra `L`, `nilpotentGraph R (L₁ × L)` and `nilpotentGraph R L₁` have
the same number of connected components. -/
theorem natCard_connectedComponent_prod_nilpotent
    (R L₁ L : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] :
    Nat.card (nilpotentGraph R (L₁ × L)).ConnectedComponent =
      Nat.card (nilpotentGraph R L₁).ConnectedComponent :=
  Nat.card_congr (connectedComponentProdNilpotentEquiv R L₁ L)

/-- For any nilpotent Lie algebra `L`, `nilpotentGraph R (L₁ × L)` is connected if and only if
`nilpotentGraph R L₁` is connected. -/
theorem connected_nilpotentGraph_prod_nilpotent_iff
    (R L₁ L : Type*) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] :
    (nilpotentGraph R (L₁ × L)).Connected ↔ (nilpotentGraph R L₁).Connected := by
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff,
    ← SimpleGraph.card_connectedComponent_eq_one_iff,
    natCard_connectedComponent_prod_nilpotent]

section UniversalNilpotentFactor

universe u

/-- `nilpotentGraph F L₁` is connected if and only if `nilpotentGraph F (L₁ × L)` is connected for
every finite-dimensional nilpotent Lie algebra `L` over `F`. -/
theorem connected_nilpotentGraph_iff_forall_prod_nilpotent
    {F : Type*} {L₁ : Type u} [Field F] [LieRing L₁] [LieAlgebra F L₁] :
    (nilpotentGraph F L₁).Connected ↔
      ∀ (L : Type u) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieRing.IsNilpotent L],
        (nilpotentGraph F (L₁ × L)).Connected := by
  constructor
  · intro h L _ _ _ _
    exact (connected_nilpotentGraph_prod_nilpotent_iff F L₁ L).mpr h
  · intro h
    let L0 := ↥(⊥ : LieSubalgebra F L₁)
    have _ : Subsingleton L0 := ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.1 = 0 := (LieSubalgebra.mem_bot _).mp x.2
      have hy : y.1 = 0 := (LieSubalgebra.mem_bot _).mp y.2
      exact hx.trans hy.symm⟩
    have _ : FiniteDimensional F L0 := inferInstance
    exact (connected_nilpotentGraph_prod_nilpotent_iff F L₁ L0).mp (h L0)

end UniversalNilpotentFactor

end ProdNilpotent

/-! ### 3. Concrete witness for Proposition 5.3 -/

section Witness

/-- Concrete witness over `ZMod 2`: `AffineLine (ZMod 2)` and `JordanSolvable3 (ZMod 2)` are
non-nilpotent finite-dimensional Lie algebras, and
`nilpotentGraph (ZMod 2) (AffineLine (ZMod 2) × JordanSolvable3 (ZMod 2))` is connected. -/
theorem witness_connected_nilpotentGraph_affineLine_prod :
    let F := ZMod 2
    let A := TauCeti.LieAlgebra.AffineLine F
    let B := JordanSolvable3 F
    ¬ LieRing.IsNilpotent A ∧ ¬ LieRing.IsNilpotent B ∧
      (nilpotentGraph F (A × B)).Connected := by
  let F := ZMod 2
  let A := TauCeti.LieAlgebra.AffineLine F
  let B := JordanSolvable3 F
  have hA : ¬ LieRing.IsNilpotent A := by
    intro hnil
    have huniv := (nilpotentizer_eq_univ_iff_isNilpotent (R := F) (L := A)).mpr hnil
    rw [LieAlgebra.AffineLine.nilpotentizer_eq_bot F] at huniv
    have hmem : TauCeti.LieAlgebra.AffineLine.dilation F ∈ ({0} : Set A) :=
      huniv ▸ Set.mem_univ _
    have h0 := congrArg Prod.fst hmem
    simp at h0
  have hB : ¬ LieRing.IsNilpotent B := JordanSolvable3.not_isNilpotent F
  exact ⟨hA, hB, connected_nilpotentGraph_prod (R := F) hA hB⟩

end Witness

end Papers.arxiv_2506_19758
