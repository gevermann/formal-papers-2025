module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.CayleyTransfer
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2504_04134.ColorGraph

/-!
# Digraph, Simple-Graph, and Normal Cayley Graph Bridges

Bridges `ColorGraph.cayley` to directed graphs (`Digraph`), simple undirected graphs
(`SimpleGraph.rightCayley`, `SimpleGraph.mulCayley`), connectivity and generation criteria, and the
conjugacy-closure characterization of normal Cayley graphs
(`main.tex`, `arXiv:2504.04134v1`, Section 2 `lines 84–85` and
`lines 111–116`).

## Main declarations

- `ColorGraph.ofDigraph`, `ColorGraph.ofSimpleGraph`, `ColorGraph.ofDigraph_toDigraph`.
- `isSymmetric_digraph_rightCayley_iff`, `isLoopless_digraph_rightCayley_iff`,
  `toSimpleGraphStrict_digraph_rightCayley`, `isStronglyConnected_digraph_rightCayley_iff`,
  `isStronglyConnected_digraph_rightCayley_iff_subgroup_of_finite`,
  `adjMatrix_digraph_rightCayley` (for canonical `Digraph.rightCayley` and
  `Digraph.rightCayleyIsoCayleyInv`).
- `toDigraph_rightCayley`, `connected_rightCayley_iff`,
  `adjMatrix_rightCayley_eq_adjMatrix_cayley`, `adjMatrix_mulCayley_eq_reindex_adjMatrix_cayley`,
  `charpoly_adjMatrix_mulCayley_eq_charpoly_cayley`,
  `spectrum_adjMatrix_mulCayley_eq_spectrum_cayley`, `mulVec_adjMatrix_mulCayley_iff`.
- `ColorGraph.ofDigraph_rightCayley`, `ColorGraph.cayley_eq_ofDigraph_rightCayley_of_zero_or_one`,
  `ColorGraph.ofSimpleGraph_rightCayley`, `ColorGraph.ofSimpleGraph_mulCayley_comap_inv`,
  `ColorGraph.indicator_one_mem_classFunction_iff`,
  `ColorGraph.indicator_one_mem_classFunction_iff_isConj`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`):
  - Section 2 (`lines 84–85`): `ColorGraph.ofDigraph`, `ColorGraph.ofSimpleGraph`,
    `ColorGraph.ofDigraph_rightCayley`, `ColorGraph.ofSimpleGraph_rightCayley`,
    `ColorGraph.ofSimpleGraph_mulCayley_comap_inv`, `isStronglyConnected_digraph_rightCayley_iff`,
    `connected_rightCayley_iff` (bridging to `Digraph.rightCayley` and
    `Digraph.rightCayleyIsoCayleyInv`).
  - Section 2 (`lines 111–116`): `ColorGraph.indicator_one_mem_classFunction_iff`,
    `ColorGraph.indicator_one_mem_classFunction_iff_isConj`.
-/

public section

namespace Papers.arxiv_2504_04134

open scoped Matrix Pointwise

namespace ColorGraph

section DigraphAndSimpleGraph

/-- View any directed graph `D : Digraph V` as a `{0, 1}`-valued color graph `ColorGraph V`. -/
noncomputable def ofDigraph {V : Type*} (D : Digraph V) : ColorGraph V := by
  classical exact ⟨fun u v ↦ if D.Adj u v then 1 else 0⟩

/-- Definitional unfolding of `ColorGraph.ofDigraph` under a decidable adjacency relation. -/
theorem ofDigraph_def {V : Type*} (D : Digraph V) [DecidableRel D.Adj] :
    ofDigraph D = ⟨fun u v ↦ if D.Adj u v then 1 else 0⟩ := by
  classical
  ext u v
  simp only [ofDigraph]
  split_ifs <;> rfl

@[simp, grind =]
theorem ofDigraph_color {V : Type*} (D : Digraph V) (u v : V) [Decidable (D.Adj u v)] :
    (ofDigraph D).color u v = if D.Adj u v then 1 else 0 := by
  classical
  dsimp only [ofDigraph]
  by_cases h : D.Adj u v <;> simp [h]

@[simp]
theorem adjMatrix_ofDigraph {V : Type*} (D : Digraph V) :
    (ofDigraph D).adjMatrix = D.adjMatrix ℂ := by
  classical
  ext u v
  simp only [adjMatrix_apply, ofDigraph_color, Digraph.adjMatrix_apply]

/-- View any simple graph `G : SimpleGraph V` as a `{0, 1}`-valued color graph `ColorGraph V`. -/
noncomputable def ofSimpleGraph {V : Type*} (G : SimpleGraph V) : ColorGraph V := by
  classical exact ⟨fun u v ↦ if G.Adj u v then 1 else 0⟩

/-- Definitional unfolding of `ColorGraph.ofSimpleGraph` under a decidable adjacency relation. -/
theorem ofSimpleGraph_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    ofSimpleGraph G = ⟨fun u v ↦ if G.Adj u v then 1 else 0⟩ := by
  classical
  ext u v
  simp only [ofSimpleGraph]
  split_ifs <;> rfl

@[simp, grind =]
theorem ofSimpleGraph_color {V : Type*} (G : SimpleGraph V) (u v : V) [Decidable (G.Adj u v)] :
    (ofSimpleGraph G).color u v = if G.Adj u v then 1 else 0 := by
  classical
  dsimp only [ofSimpleGraph]
  by_cases h : G.Adj u v <;> simp [h]

@[simp]
theorem adjMatrix_ofSimpleGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).adjMatrix = G.adjMatrix ℂ := by
  ext u v
  simp only [adjMatrix_apply, ofSimpleGraph_color, SimpleGraph.adjMatrix_apply]

/-- Viewing `G.toDigraph` as a color graph coincides with `ColorGraph.ofSimpleGraph G`. -/
theorem ofDigraph_toDigraph {V : Type*} (G : SimpleGraph V) :
    ofDigraph G.toDigraph = ofSimpleGraph G := by
  classical
  ext u v
  simp only [ofDigraph_color, SimpleGraph.toDigraph_adj, ofSimpleGraph_color]

end DigraphAndSimpleGraph

end ColorGraph

section RightCayleyGraphs

variable {G : Type*} [Group G]

/-- `Digraph.rightCayley G S` is symmetric iff `S` is inverse-closed (`S⁻¹ = S`). -/
theorem isSymmetric_digraph_rightCayley_iff (S : Set G) :
    (Digraph.rightCayley G S).IsSymmetric ↔ S⁻¹ = S := by
  constructor
  · intro h
    ext s
    constructor
    · intro hs
      have h1 : (Digraph.rightCayley G S).Adj 1 s⁻¹ := by simpa [Set.mem_inv] using hs
      simpa using h h1
    · intro hs
      have h1 : (Digraph.rightCayley G S).Adj 1 s := by simpa using hs
      simpa [Set.mem_inv] using h h1
  · intro hSymm u v huv
    rw [Digraph.rightCayley_adj] at huv ⊢
    have hmem : (v * u⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr huv
    rwa [mul_inv_rev, inv_inv, hSymm] at hmem

/-- `Digraph.rightCayley G S` is loopless iff `1 ∉ S`. -/
theorem isLoopless_digraph_rightCayley_iff (S : Set G) :
    (Digraph.rightCayley G S).IsLoopless ↔ (1 : G) ∉ S := by
  constructor
  · intro h h1
    exact h 1 (by simpa using h1)
  · intro h g hg
    rw [Digraph.rightCayley_adj, mul_inv_cancel] at hg
    exact h hg

/-- Under `S⁻¹ = S`, the strict underlying simple graph of `Digraph.rightCayley G S` is
`SimpleGraph.rightCayley S`. -/
theorem toSimpleGraphStrict_digraph_rightCayley {S : Set G} (hSymm : S⁻¹ = S) :
    (Digraph.rightCayley G S).toSimpleGraphStrict = SimpleGraph.rightCayley S := by
  ext u v
  change u ≠ v ∧ (Digraph.rightCayley G S).Adj u v ∧ (Digraph.rightCayley G S).Adj v u ↔
    (SimpleGraph.rightCayley S).Adj u v
  simp only [Digraph.rightCayley_adj, SimpleGraph.rightCayley_adj_of_symm hSymm]
  constructor
  · rintro ⟨hne, huv, _⟩
    exact ⟨hne, huv⟩
  · rintro ⟨hne, huv⟩
    have hvu : u * v⁻¹ ∈ S := by
      have hmem : (v * u⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr huv
      rwa [mul_inv_rev, inv_inv, hSymm] at hmem
    exact ⟨hne, huv, hvu⟩

/-- `Digraph.rightCayley G S` is strongly connected iff `S` generates `G` as a monoid. -/
theorem isStronglyConnected_digraph_rightCayley_iff (S : Set G) :
    @Quiver.IsStronglyConnected G ⟨(Digraph.rightCayley G S).AdjHom⟩ ↔
      Submonoid.closure S = ⊤ := by
  rw [Digraph.isStronglyConnected_iff]
  constructor
  · intro hsc
    have hall : ∀ g : G, g ∈ Submonoid.closure S := by
      intro g
      have hwalk : Relation.ReflTransGen (Digraph.rightCayley G S).Adj 1 g := hsc 1 g
      induction hwalk with
      | refl => exact Submonoid.one_mem _
      | @tail a b _ hab ih =>
        rw [Digraph.rightCayley_adj] at hab
        have hmul : b * a⁻¹ * a = b := inv_mul_cancel_right b a
        rw [← hmul]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure hab) ih
    exact eq_top_iff.mpr fun g _ ↦ hall g
  · intro hgen u v
    have hreach : ∀ x ∈ Submonoid.closure S,
        Relation.ReflTransGen (Digraph.rightCayley G S).Adj u (x * u) := by
      intro x hx
      induction hx using Submonoid.closure_induction generalizing u with
      | mem s hs =>
        exact Relation.ReflTransGen.single (by simp [hs])
      | one =>
        simpa using Relation.ReflTransGen.refl
      | mul a b _ _ iha ihb =>
        rw [mul_assoc]
        exact (ihb u).trans (iha (b * u))
    have hvu : v * u⁻¹ ∈ Submonoid.closure S := by
      rw [hgen]
      trivial
    simpa [inv_mul_cancel_right] using hreach (v * u⁻¹) hvu

/-- On a finite group `G`, `Digraph.rightCayley G S` is strongly connected iff `S` generates `G` as
a group. -/
theorem isStronglyConnected_digraph_rightCayley_iff_subgroup_of_finite [Finite G] (S : Set G) :
    @Quiver.IsStronglyConnected G ⟨(Digraph.rightCayley G S).AdjHom⟩ ↔
      Subgroup.closure S = ⊤ := by
  rw [isStronglyConnected_digraph_rightCayley_iff, ← Subgroup.closure_toSubmonoid_of_finite]
  constructor
  · intro h
    ext g
    simp only [Subgroup.mem_top, iff_true]
    change g ∈ (Subgroup.closure S).toSubmonoid
    rw [h]
    trivial
  · intro h
    ext g
    simp only [Submonoid.mem_top, iff_true]
    change g ∈ Subgroup.closure S
    rw [h]
    trivial

/-- The adjacency matrix of `Digraph.rightCayley G S` over `ℂ` equals the adjacency matrix of
`ColorGraph.cayley G (S.indicator (1 : G → ℂ))`. -/
theorem adjMatrix_digraph_rightCayley (S : Set G) :
    (Digraph.rightCayley G S).adjMatrix ℂ =
      (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix := by
  classical
  ext u v
  simp only [Digraph.adjMatrix_apply, Digraph.rightCayley_adj, ColorGraph.adjMatrix_apply,
    ColorGraph.cayley_color, Set.indicator_apply, Pi.one_apply]

/-- When `S⁻¹ = S` and `1 ∉ S`, the bidirected digraph of `SimpleGraph.rightCayley S` equals
`Digraph.rightCayley G S`. -/
theorem toDigraph_rightCayley {S : Set G} (hSymm : S⁻¹ = S) (h1 : (1 : G) ∉ S) :
    (SimpleGraph.rightCayley S).toDigraph = Digraph.rightCayley G S := by
  ext u v
  simp only [SimpleGraph.toDigraph_adj, SimpleGraph.rightCayley_adj_of_symm hSymm,
    Digraph.rightCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦ h1 ?_, h⟩⟩
  simpa [heq] using h

/-- `SimpleGraph.rightCayley S` is connected iff `S` generates `G` as a subgroup. -/
theorem connected_rightCayley_iff (S : Set G) :
    (SimpleGraph.rightCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  constructor
  · intro hconn
    rw [eq_top_iff]
    intro g _
    obtain ⟨w⟩ := hconn 1 g
    have hmem : ∀ {u v : G},
        (SimpleGraph.rightCayley S).Walk u v → v * u⁻¹ ∈ Subgroup.closure S := by
      intro u v p
      induction p with
      | nil => simp
      | @cons a b c hadj _ ih =>
        rw [SimpleGraph.rightCayley_adj_iff_mul_inv] at hadj
        have hstep : b * a⁻¹ ∈ Subgroup.closure S := by
          rcases hadj.2 with h | h
          · exact Subgroup.subset_closure h
          · have hinv : (b * a⁻¹)⁻¹ ∈ Subgroup.closure S := by
              simpa [mul_inv_rev] using Subgroup.subset_closure h
            exact (Subgroup.inv_mem_iff (Subgroup.closure S)).mp hinv
        have hmul : c * a⁻¹ = (c * b⁻¹) * (b * a⁻¹) := by group
        rw [hmul]
        exact Subgroup.mul_mem _ ih hstep
    simpa using hmem w
  · exact SimpleGraph.connected_rightCayley_of_closure_eq_top

/-- When `S⁻¹ = S` and `1 ∉ S`, `(SimpleGraph.rightCayley S).adjMatrix ℂ` equals
`(ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix`. -/
theorem adjMatrix_rightCayley_eq_adjMatrix_cayley {S : Set G} (hSymm : S⁻¹ = S) (h1 : (1 : G) ∉ S)
    [DecidableRel (SimpleGraph.rightCayley S).Adj] :
    (SimpleGraph.rightCayley S).adjMatrix ℂ =
      (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix := by
  classical
  ext u v
  simp only [SimpleGraph.adjMatrix_apply, ColorGraph.adjMatrix_apply, ColorGraph.cayley_color,
    Set.indicator_apply, Pi.one_apply]
  by_cases hmem : v * u⁻¹ ∈ S
  · have hadj : (SimpleGraph.rightCayley S).Adj u v :=
      (SimpleGraph.rightCayley_adj_of_symm hSymm).mpr
        ⟨fun heq ↦ h1 (by simpa [heq] using hmem), hmem⟩
    simp only [hadj, hmem, ↓reduceIte]
  · have hnadj : ¬ (SimpleGraph.rightCayley S).Adj u v :=
      fun hadj ↦ hmem ((SimpleGraph.rightCayley_adj_of_symm hSymm).mp hadj).2
    simp only [hnadj, hmem, ↓reduceIte]

/-- When `S⁻¹ = S` and `1 ∉ S`, `(SimpleGraph.mulCayley S).adjMatrix ℂ` is the reindexing by
`Equiv.inv G` of `(ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix`. -/
theorem adjMatrix_mulCayley_eq_reindex_adjMatrix_cayley {S : Set G} (hSymm : S⁻¹ = S)
    (h1 : (1 : G) ∉ S) [DecidableRel (SimpleGraph.mulCayley S).Adj] :
    (SimpleGraph.mulCayley S).adjMatrix ℂ =
      Matrix.reindex (Equiv.inv G) (Equiv.inv G)
        (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix := by
  classical
  rw [← adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1]
  exact ((SimpleGraph.rightCayleyInvIso S).reindex_adjMatrix ℂ).symm

/-- When `S⁻¹ = S` and `1 ∉ S`, `(SimpleGraph.mulCayley S).adjMatrix ℂ` has the same
characteristic polynomial as `(ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix`. -/
theorem charpoly_adjMatrix_mulCayley_eq_charpoly_cayley [Fintype G] [DecidableEq G]
    {S : Set G} (hSymm : S⁻¹ = S) (h1 : (1 : G) ∉ S)
    [DecidableRel (SimpleGraph.mulCayley S).Adj] :
    ((SimpleGraph.mulCayley S).adjMatrix ℂ).charpoly =
      (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix.charpoly := by
  rw [adjMatrix_mulCayley_eq_reindex_adjMatrix_cayley hSymm h1, Matrix.charpoly_reindex]

/-- When `S⁻¹ = S` and `1 ∉ S`, `(SimpleGraph.mulCayley S).adjMatrix ℂ` has the same spectrum as
`(ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix`. -/
theorem spectrum_adjMatrix_mulCayley_eq_spectrum_cayley [Fintype G] [DecidableEq G]
    {S : Set G} (hSymm : S⁻¹ = S) (h1 : (1 : G) ∉ S)
    [DecidableRel (SimpleGraph.mulCayley S).Adj] :
    spectrum ℂ ((SimpleGraph.mulCayley S).adjMatrix ℂ) =
      spectrum ℂ (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_adjMatrix_mulCayley_eq_charpoly_cayley hSymm h1]

/-- When `S⁻¹ = S` and `1 ∉ S`, `v` is a `μ`-eigenvector of `(SimpleGraph.mulCayley S).adjMatrix ℂ`
iff `fun g ↦ v g⁻¹` is a `μ`-eigenvector of `(ColorGraph.cayley G (S.indicator 1)).adjMatrix`. -/
theorem mulVec_adjMatrix_mulCayley_iff [Fintype G] {S : Set G} (hSymm : S⁻¹ = S)
    (h1 : (1 : G) ∉ S) [DecidableRel (SimpleGraph.mulCayley S).Adj] (μ : ℂ) (v : G → ℂ) :
    (SimpleGraph.mulCayley S).adjMatrix ℂ *ᵥ v = μ • v ↔
      (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix *ᵥ (fun g ↦ v g⁻¹) =
        μ • (fun g ↦ v g⁻¹) := by
  rw [adjMatrix_mulCayley_eq_reindex_adjMatrix_cayley hSymm h1]
  constructor
  · intro hv
    ext x
    have hx := congrFun hv x⁻¹
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.inv_symm, Equiv.inv_apply, inv_inv, Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc
      ∑ y : G, (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix x y * v y⁻¹
          = ∑ y : G, (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix x y⁻¹ * v y :=
            (Fintype.sum_equiv (Equiv.inv G) _ _ fun y ↦ by simp).symm
      _ = μ * v x⁻¹ := hx
  · intro hv
    ext x
    have hx := congrFun hv x⁻¹
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.inv_symm, Equiv.inv_apply, inv_inv, Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc
      ∑ y : G, (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix x⁻¹ y⁻¹ * v y
          = ∑ y : G, (ColorGraph.cayley G (S.indicator (1 : G → ℂ))).adjMatrix x⁻¹ y * v y⁻¹ :=
            Fintype.sum_equiv (Equiv.inv G) _ _ fun y ↦ by simp
      _ = μ * v x := hx

end RightCayleyGraphs

namespace ColorGraph

section CayleyGraphBridges

variable {G : Type*} [Group G]

/-- The Cayley color graph of an indicator weight `S.indicator 1` coincides with
`ColorGraph.ofDigraph (Digraph.rightCayley G S)`. -/
theorem ofDigraph_rightCayley (S : Set G) :
    ofDigraph (Digraph.rightCayley G S) = cayley G (S.indicator (1 : G → ℂ)) := by
  classical
  ext g g'
  simp only [ofDigraph_color, Digraph.rightCayley_adj, cayley_color, Set.indicator_apply,
    Pi.one_apply]

/-- Pulling `ColorGraph.cayley G (S.indicator 1)` back along `g ↦ g⁻¹` yields the color graph of
`Digraph.cayley G S⁻¹`. -/
theorem cayley_comap_inv_eq_ofDigraph_cayley (S : Set G) :
    (cayley G (S.indicator (1 : G → ℂ))).comap (fun g : G ↦ g⁻¹) =
      ofDigraph (Digraph.cayley G S⁻¹) := by
  classical
  ext g g'
  simp only [comap_color, cayley_color, ofDigraph_color, Digraph.cayley_adj, inv_inv, Set.mem_inv,
    mul_inv_rev, Set.indicator_apply, Pi.one_apply]

/-- If `α : G → ℂ` takes values only in `{0, 1}`, then `ColorGraph.cayley G α` equals
`ofDigraph (Digraph.rightCayley G {g | α g = 1})`. -/
theorem cayley_eq_ofDigraph_rightCayley_of_zero_or_one {α : G → ℂ}
    (h01 : ∀ g : G, α g = 0 ∨ α g = 1) :
    cayley G α = ofDigraph (Digraph.rightCayley G {g | α g = 1}) := by
  rw [ofDigraph_rightCayley]
  ext g g'
  simp only [cayley_color, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rcases h01 (g' * g⁻¹) with h | h <;> simp [h]

/-- When `S⁻¹ = S` and `1 ∉ S`, `ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S)` equals
`ColorGraph.cayley G (S.indicator 1)`. -/
theorem ofSimpleGraph_rightCayley {S : Set G} (hSymm : S⁻¹ = S) (h1 : (1 : G) ∉ S) :
    ofSimpleGraph (SimpleGraph.rightCayley S) = cayley G (S.indicator (1 : G → ℂ)) := by
  rw [← ofDigraph_toDigraph, toDigraph_rightCayley hSymm h1, ofDigraph_rightCayley]

/-- If `α : G → ℂ` takes values in `{0, 1}`, satisfies `α g⁻¹ = α g`, and `α 1 = 0`, then
`ColorGraph.cayley G α` equals `ofSimpleGraph (SimpleGraph.rightCayley {g | α g = 1})`. -/
theorem cayley_eq_ofSimpleGraph_rightCayley_of_zero_or_one {α : G → ℂ}
    (h01 : ∀ g : G, α g = 0 ∨ α g = 1) (hsym : ∀ g : G, α g⁻¹ = α g) (h1 : α 1 = 0) :
    cayley G α = ofSimpleGraph (SimpleGraph.rightCayley {g | α g = 1}) := by
  have hS : ({g : G | α g = 1})⁻¹ = {g : G | α g = 1} := by
    ext g
    simp [hsym]
  have hnot : (1 : G) ∉ ({g : G | α g = 1}) := by
    simp [h1]
  rw [ofSimpleGraph_rightCayley hS hnot]
  exact (cayley_eq_ofDigraph_rightCayley_of_zero_or_one h01).trans
    (ofDigraph_rightCayley _)

/-- When `S⁻¹ = S` and `1 ∉ S`, pulling `ofSimpleGraph (SimpleGraph.mulCayley S)` back along
`g ↦ g⁻¹` recovers `ColorGraph.cayley G (S.indicator 1)`. -/
theorem ofSimpleGraph_mulCayley_comap_inv {S : Set G} (hSymm : S⁻¹ = S) (h1 : (1 : G) ∉ S) :
    (ofSimpleGraph (SimpleGraph.mulCayley S)).comap (fun g : G ↦ g⁻¹) =
      cayley G (S.indicator (1 : G → ℂ)) := by
  classical
  ext g g'
  simp only [comap_color, ofSimpleGraph_color, SimpleGraph.mulCayley_adj, ne_eq, inv_inj, inv_inv,
    cayley_color, Set.indicator_apply, Pi.one_apply]
  by_cases hmem : g' * g⁻¹ ∈ S
  · have hadj : g ≠ g' ∧ (g * g'⁻¹ ∈ S ∨ g' * g⁻¹ ∈ S) :=
      ⟨fun heq ↦ h1 (by simpa [heq] using hmem), Or.inr hmem⟩
    split_ifs with hL
    · rfl
    · exact absurd hadj hL
  · have hnadj : ¬ (g ≠ g' ∧ (g * g'⁻¹ ∈ S ∨ g' * g⁻¹ ∈ S)) := by
      rintro ⟨_, h | h⟩
      · have hinv : (g * g'⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr h
        rw [mul_inv_rev, inv_inv, hSymm] at hinv
        exact hmem hinv
      · exact hmem h
    simp only [hnadj, ↓reduceIte]
    simp only [hmem, ↓reduceIte]

/-- The indicator function `S.indicator (1 : G → ℂ)` is a class function iff `S` is closed under
conjugation in `G`. -/
theorem indicator_one_mem_classFunction_iff (S : Set G) :
    S.indicator (1 : G → ℂ) ∈ TauCeti.ClassFunction ℂ G ↔
      ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S := by
  rw [TauCeti.ClassFunction.mem_iff]
  constructor
  · intro h g x hx
    have hval := h x g
    rw [Set.indicator_of_mem hx, Pi.one_apply] at hval
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hval
    exact zero_ne_one hval
  · intro h x g
    by_cases hx : x ∈ S
    · have hgx : g * x * g⁻¹ ∈ S := h g x hx
      simp only [Set.indicator_of_mem hgx, Set.indicator_of_mem hx, Pi.one_apply]
    · have hgx : g * x * g⁻¹ ∉ S := fun hmem ↦ hx (by simpa [mul_assoc] using h g⁻¹ _ hmem)
      simp only [Set.indicator_of_notMem hgx, Set.indicator_of_notMem hx]

/-- The indicator function `S.indicator (1 : G → ℂ)` is a class function iff `S` is a union of
conjugacy classes of `G` (`IsConj`-invariant). -/
theorem indicator_one_mem_classFunction_iff_isConj (S : Set G) :
    S.indicator (1 : G → ℂ) ∈ TauCeti.ClassFunction ℂ G ↔
      ∀ x y : G, IsConj x y → (x ∈ S ↔ y ∈ S) := by
  rw [indicator_one_mem_classFunction_iff]
  constructor
  · intro h x y hxy
    obtain ⟨g, rfl⟩ := isConj_iff.mp hxy
    refine ⟨h g x, fun hy ↦ ?_⟩
    simpa [mul_assoc] using h g⁻¹ (g * x * g⁻¹) hy
  · intro h g x hx
    exact (h x (g * x * g⁻¹) (isConj_iff.mpr ⟨g, rfl⟩)).mp hx

end CayleyGraphBridges

end ColorGraph

end Papers.arxiv_2504_04134

end
