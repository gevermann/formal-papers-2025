module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.Ring

/-!
# Adjacency Permutations, Directed Cycles, and Sachs Elementary Subgraph Definitions

This module develops the shared cycle, subgraph, and permutation infrastructure used in the
proofs of Schwenk's recurrence and Sachs' coefficient theorem for `arXiv:2506.06934v1` under
standard Lean axioms:

1. **Cycle vertex sets, component/cycle counts, and Sachs subgraphs**: `cycleVerts`,
   `cyclesContaining`, `componentCount`, `cycleCount`, `cycleCount_eq_card_allSimpleCycles`,
   `IsSachsSubgraph`, `finite_subgraph`, and `sachsSubgraphs` on canonical `SimpleGraph` and
   `SimpleGraph.Subgraph` carriers.
2. **Adjacency-permutation determinant expansion**: `charpoly_adjMatrix_eq_map_intCast`,
   `charpoly_induce_congr`, `adjPerms`, `permSignWeight`,
   `permSignWeight_eq_neg_one_pow_cycleFactorsFinset`, `charpoly_adjMatrix_int_eq_sum_adjPerms`,
   and `charpoly_induce_compl_int_eq_sum_disjoint`.
3. **Directed-cycle edge sets**: `dicycleEdges`, `dicycleEdges_inv`,
   `mem_support_iff_exists_mem_dicycleEdges`, `apply_apply_ne_self_of_three_le`,
   `inv_ne_self_of_three_le`, and `eq_or_eq_inv_of_dicycleEdges_eq`.

## Main declarations

- `Papers.arxiv_2506_06934.cycleVerts`, `Papers.arxiv_2506_06934.cyclesContaining`
- `Papers.arxiv_2506_06934.componentCount`, `Papers.arxiv_2506_06934.cycleCount`,
  `Papers.arxiv_2506_06934.cycleCount_eq_card_allSimpleCycles`
- `Papers.arxiv_2506_06934.IsSachsSubgraph`, `Papers.arxiv_2506_06934.finite_subgraph`,
  `Papers.arxiv_2506_06934.sachsSubgraphs`
- `Papers.arxiv_2506_06934.adjPerms`, `Papers.arxiv_2506_06934.permSignWeight`,
  `Papers.arxiv_2506_06934.charpoly_adjMatrix_int_eq_sum_adjPerms`,
  `Papers.arxiv_2506_06934.charpoly_induce_compl_int_eq_sum_disjoint`
- `Papers.arxiv_2506_06934.dicycleEdges`,
  `Papers.arxiv_2506_06934.eq_or_eq_inv_of_dicycleEdges_eq`

## Source correspondence

- `double_star_DS.tex`:
  - Shared definitions for `\label{thm: schwenk_charpoly}` (Theorem 2.2) and `\label{sachs}`
    (Theorem 3.1): `cycleVerts`, `cyclesContaining`, `componentCount`, `cycleCount`,
    `IsSachsSubgraph`, `sachsSubgraphs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial Finset

/-! ### 1. Cycle Vertex Sets, Component/Cycle Counts, and Sachs Elementary Subgraphs -/

/-- The vertex set $V(Z)$ of an unoriented simple cycle $Z$ in $G$, defined as the union of the
endpoint sets of all edges in $Z$. -/
def cycleVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V} (Z : SimpleCycle G) : Finset V :=
  Z.edges.biUnion Sym2.toFinset

/-- Definitional expansion of `cycleVerts`. -/
lemma cycleVerts_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} (Z : SimpleCycle G) :
    cycleVerts Z = Z.edges.biUnion Sym2.toFinset := by rfl

/-- Membership characterization of `cycleVerts`. -/
@[simp, grind =]
lemma mem_cycleVerts_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Z : SimpleCycle G}
    {v : V} : v ∈ cycleVerts Z ↔ ∃ e ∈ Z.edges, v ∈ e := by
  simp [cycleVerts_def]

/-- The finite collection $\mathcal{C}(v)$ of unoriented simple cycles of a finite simple graph $G$
that contain a given vertex $v$. -/
noncomputable def cyclesContaining {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) : Finset (SimpleCycle G) :=
  G.allSimpleCycles.filter fun Z ↦ v ∈ cycleVerts Z

/-- Definitional expansion of `cyclesContaining`. -/
lemma cyclesContaining_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    cyclesContaining G v = G.allSimpleCycles.filter fun Z ↦ v ∈ cycleVerts Z := by rfl

/-- Membership characterization of `cyclesContaining`. -/
@[simp, grind =]
lemma mem_cyclesContaining_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {Z : SimpleCycle G} :
    Z ∈ cyclesContaining G v ↔ v ∈ cycleVerts Z := by
  simp [cyclesContaining_def]

/-- The number $k(M)$ of connected components of a simple graph $M$. -/
noncomputable def componentCount {W : Type*} (M : SimpleGraph W) : ℕ :=
  Nat.card M.ConnectedComponent

/-- Definitional expansion of `componentCount`. -/
lemma componentCount_def {W : Type*} (M : SimpleGraph W) :
    componentCount M = Nat.card M.ConnectedComponent := by rfl

/-- On a graph with finitely many connected components, `componentCount M` equals
`Fintype.card M.ConnectedComponent`. -/
@[simp, grind =]
lemma componentCount_eq_fintypeCard {W : Type*} (M : SimpleGraph W)
    [Fintype M.ConnectedComponent] :
    componentCount M = Fintype.card M.ConnectedComponent := by
  rw [componentCount_def, Nat.card_eq_fintype_card]

/-- The number $c(M)$ of unoriented simple cycles of a simple graph $M$. -/
noncomputable def cycleCount {W : Type*} (M : SimpleGraph W) : ℕ :=
  Nat.card (SimpleCycle M)

/-- Definitional expansion of `cycleCount`. -/
lemma cycleCount_def {W : Type*} (M : SimpleGraph W) :
    cycleCount M = Nat.card (SimpleCycle M) := by rfl

/-- On a finite vertex type, `cycleCount M` equals the cardinality of `M.allSimpleCycles`. -/
@[simp, grind =]
theorem cycleCount_eq_card_allSimpleCycles {W : Type*} [Fintype W] (M : SimpleGraph W) :
    cycleCount M = #M.allSimpleCycles := by
  let ft := Fintype.ofFinite (SimpleCycle M)
  rw [cycleCount_def, allSimpleCycles_def, @Nat.card_eq_fintype_card _ ft,
    ← @Finset.card_univ _ ft]

/-- Predicate characterizing when a subgraph $H$ of $G$ belongs to the $n$-vertex Sachs elementary
subgraph collection $\mathcal{G}_n$: $H$ has $n$ vertices and each connected component of $H$ is
isomorphic either to a cycle graph $C_m$ ($m \ge 3$) or to the complete graph $K_2$. -/
def IsSachsSubgraph {V : Type*} (G : SimpleGraph V) (n : ℕ) (H : G.Subgraph) : Prop :=
  H.verts.ncard = n ∧
    ∀ C : H.coe.ConnectedComponent,
      (∃ m, 3 ≤ m ∧ Nonempty (H.coe.induce C.supp ≃g cycleGraph m)) ∨
        Nonempty (H.coe.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2)))

/-- Definitional expansion of `IsSachsSubgraph`. -/
lemma isSachsSubgraph_def {V : Type*} (G : SimpleGraph V) (n : ℕ) (H : G.Subgraph) :
    IsSachsSubgraph G n H =
      (H.verts.ncard = n ∧
        ∀ C : H.coe.ConnectedComponent,
          (∃ m, 3 ≤ m ∧ Nonempty (H.coe.induce C.supp ≃g cycleGraph m)) ∨
            Nonempty (H.coe.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2)))) := by rfl

/-- Logical characterization of `IsSachsSubgraph`. -/
@[grind =]
theorem isSachsSubgraph_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} {H : G.Subgraph} :
    IsSachsSubgraph G n H ↔
      H.verts.ncard = n ∧
        ∀ C : H.coe.ConnectedComponent,
          (∃ m, 3 ≤ m ∧ Nonempty (H.coe.induce C.supp ≃g cycleGraph m)) ∨
            Nonempty (H.coe.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) := by rfl

/-- Finiteness of `G.Subgraph` on a finite vertex type, established by injecting each subgraph into
its vertex subset and adjacency relation via `Subgraph.ext`. -/
theorem finite_subgraph {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Subgraph :=
  Finite.of_injective (fun H : G.Subgraph ↦ (H.verts, H.Adj)) fun _ _ h ↦
    Subgraph.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The finite set $\mathcal{G}_n$ of all $n$-vertex Sachs elementary subgraphs of a finite simple
graph $G$. -/
noncomputable def sachsSubgraphs {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    Finset G.Subgraph :=
  @Finset.filter _ (IsSachsSubgraph G n) (Classical.decPred _)
    (@Finset.univ G.Subgraph (Fintype.ofFinite G.Subgraph))

/-- Definitional expansion of `sachsSubgraphs`. -/
lemma sachsSubgraphs_def {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    sachsSubgraphs G n =
      @Finset.filter _ (IsSachsSubgraph G n) (Classical.decPred _)
        (@Finset.univ G.Subgraph (Fintype.ofFinite G.Subgraph)) := by rfl

/-- Membership characterization of `sachsSubgraphs`. -/
@[simp, grind =]
lemma mem_sachsSubgraphs_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {H : G.Subgraph} :
    H ∈ sachsSubgraphs G n ↔ IsSachsSubgraph G n H := by
  rw [sachsSubgraphs_def]
  exact ⟨fun h ↦ (@Finset.mem_filter _ (IsSachsSubgraph G n) (Classical.decPred _) _ _).mp h |>.2,
    fun h ↦ (@Finset.mem_filter _ (IsSachsSubgraph G n) (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ (Fintype.ofFinite G.Subgraph) H, h⟩⟩

/-! ### 2. Adjacency Permutations, Integer Characteristic Polynomial, and Directed Cycles -/

private lemma adjMatrix_eq_map_intCast {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    G.adjMatrix R = (G.adjMatrix ℤ).map (Int.castRingHom R) := by
  ext i j
  simp only [Matrix.map_apply, adjMatrix_apply, Int.coe_castRingHom]
  split_ifs <;> simp

/-- Base-change identity: the adjacency characteristic polynomial of `G` over any commutative ring
`R` is the image of its integer characteristic polynomial under `Int.castRingHom R`. -/
lemma charpoly_adjMatrix_eq_map_intCast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly = ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom R) := by
  rw [adjMatrix_eq_map_intCast G R, Matrix.charpoly_map]

/-- Congruence of induced-subgraph adjacency characteristic polynomials along set equality. -/
lemma charpoly_induce_congr {V R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s₁ s₂ : Set V} [Fintype s₁] [DecidableEq s₁]
    [Fintype s₂] [DecidableEq s₂] (h : s₁ = s₂) :
    ((G.induce s₁).adjMatrix R).charpoly = ((G.induce s₂).adjMatrix R).charpoly := by
  let e : s₁ ≃ s₂ :=
    ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun x ↦ ⟨x.1, h.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hadj : (G.induce s₁).adjMatrix R =
      Matrix.reindex e.symm e.symm ((G.induce s₂).adjMatrix R) := by
    ext i j; simp [e, adjMatrix_apply]
  rw [hadj, Matrix.charpoly_reindex]

/-- The finite set of permutations of `V` whose moved vertices each map along an edge of `G`. -/
noncomputable def adjPerms {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Equiv.Perm V) :=
  @Finset.filter _ (fun σ : Equiv.Perm V ↦ ∀ w ∈ σ.support, G.Adj w (σ w))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `adjPerms`. -/
lemma adjPerms_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    adjPerms G =
      @Finset.filter _ (fun σ : Equiv.Perm V ↦ ∀ w ∈ σ.support, G.Adj w (σ w))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization of `adjPerms`. -/
lemma mem_adjPerms_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ adjPerms G ↔ ∀ w ∈ σ.support, G.Adj w (σ w) := by
  simp [adjPerms]

/-- Signed determinant weight `sign(σ) * (-1)^{|supp(σ)|}` of a permutation `σ` in the
characteristic polynomial expansion of an adjacency matrix. -/
def permSignWeight {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ #σ.support

/-- Definitional expansion of `permSignWeight`. -/
lemma permSignWeight_def {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    permSignWeight σ = (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ #σ.support := by rfl

/-- Every cycle permutation has signed adjacency-determinant weight `-1`. -/
lemma permSignWeight_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    {c : Equiv.Perm V} (hc : c.IsCycle) :
    permSignWeight c = -1 := by
  rw [permSignWeight, hc.sign, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, neg_mul, ← pow_add, ← two_mul]
  simp [pow_mul]

/-- Multiplicativity of `permSignWeight` on disjoint permutations. -/
lemma permSignWeight_mul_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {σ τ : Equiv.Perm V} (hd : Equiv.Perm.Disjoint σ τ) :
    permSignWeight (σ * τ) = permSignWeight σ * permSignWeight τ := by
  rw [permSignWeight, permSignWeight, permSignWeight, map_mul, Units.val_mul,
    hd.card_support_mul, pow_add]
  ring

private lemma support_eq_biUnion_cycleFactorsFinset {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) :
    σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support :=
  Finset.ext fun _ ↦ by
    rw [Finset.mem_biUnion, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]

/-- The signed adjacency-determinant weight of `σ` equals `(-1)` raised to the number of disjoint
cycle factors of `σ`. -/
lemma permSignWeight_eq_neg_one_pow_cycleFactorsFinset {V : Type*} [Fintype V]
    [DecidableEq V] (σ : Equiv.Perm V) :
    permSignWeight σ = (-1 : ℤ) ^ #σ.cycleFactorsFinset := by
  have hsign : (Equiv.Perm.sign σ : ℤ) =
      ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℤ) := by
    let φ : Equiv.Perm V →* ℤ := (Units.coeHom ℤ).comp Equiv.Perm.sign
    have h1 := congrArg φ (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    simpa [φ] using h1.symm
  have hcard : #σ.support = ∑ c ∈ σ.cycleFactorsFinset, #c.support := by
    rw [support_eq_biUnion_cycleFactorsFinset σ, Finset.card_biUnion]
    intro c₁ hc₁ c₂ hc₂ hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne).disjoint_support
  rw [permSignWeight, hsign, hcard, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have hcongr : ∏ c ∈ σ.cycleFactorsFinset, ((Equiv.Perm.sign c : ℤ) * (-1 : ℤ) ^ #c.support) =
      ∏ _c ∈ σ.cycleFactorsFinset, (-1 : ℤ) :=
    Finset.prod_congr rfl fun c hc ↦
      permSignWeight_isCycle (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  rw [hcongr, Finset.prod_const]

/-- Leibniz expansion of the integer adjacency characteristic polynomial of `G` indexed by
adjacency permutations `adjPerms G`. -/
lemma charpoly_adjMatrix_int_eq_sum_adjPerms {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).charpoly =
      ∑ σ ∈ adjPerms G,
        Polynomial.C (permSignWeight σ) * Polynomial.X ^ (Fintype.card V - #σ.support) := by
  change (G.adjMatrix ℤ).charmatrix.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (adjPerms G))]
  · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hadj := mem_adjPerms_iff.mp hσ
    rw [← Finset.prod_compl_mul_prod σ.support]
    have hfix : ∏ w ∈ σ.supportᶜ, (G.adjMatrix ℤ).charmatrix w (σ w) =
        Polynomial.X ^ (Fintype.card V - #σ.support) := by
      have hc : #(σ.supportᶜ) = Fintype.card V - #σ.support := Finset.card_compl σ.support
      rw [← hc, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hnw : σ w = w := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hw)
      rw [hnw, Matrix.charmatrix_apply_eq, adjMatrix_apply]
      simp
    have hmov : ∏ w ∈ σ.support, (G.adjMatrix ℤ).charmatrix w (σ w) =
        (-1 : ℤ[X]) ^ #σ.support := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hne : w ≠ σ w := (Equiv.Perm.mem_support.mp hw).symm
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, adjMatrix_apply]
      simp [hadj w hw]
    rw [hfix, hmov, Units.smul_def, zsmul_eq_mul, permSignWeight]
    simp only [map_mul, map_pow, map_neg, map_one, ← Polynomial.C_eq_intCast, Int.cast_id]
    ring
  · intro σ _ hnot
    rw [mem_adjPerms_iff] at hnot
    push Not at hnot
    obtain ⟨w, hw, hnadj⟩ := hnot
    have hne : w ≠ σ w := (Equiv.Perm.mem_support.mp hw).symm
    have hz : (G.adjMatrix ℤ).charmatrix w (σ w) = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, adjMatrix_apply]
      simp [hnadj]
    rw [Finset.prod_eq_zero (Finset.mem_univ w) hz, smul_zero]

/-- Adjacency-permutation expansion of the integer characteristic polynomial of `G` with a finite
vertex subset `S` deleted, indexed by permutations in `adjPerms G` disjoint from `S`. -/
lemma charpoly_induce_compl_int_eq_sum_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ((G.induce ((S : Set V)ᶜ : Set V)).adjMatrix ℤ).charpoly =
      ∑ σ ∈ (adjPerms G).filter (fun σ ↦ Disjoint σ.support S),
        Polynomial.C (permSignWeight σ) *
          Polynomial.X ^ ((Fintype.card V - #S) - #σ.support) := by
  let U := ((S : Set V)ᶜ : Set V)
  have hcardU : Fintype.card U = Fintype.card V - #S := by
    let eU : U ≃ ↑(Sᶜ : Finset V) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eU, Fintype.card_coe, Finset.card_compl]
  rw [charpoly_adjMatrix_int_eq_sum_adjPerms, hcardU]
  have hsupp_of : ∀ τ : Equiv.Perm U,
      (Equiv.Perm.ofSubtype τ).support = τ.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro τ; ext w
    simp only [Equiv.Perm.mem_support, Finset.mem_map, Function.Embedding.coeFn_mk]
    by_cases hw : w ∈ U
    · simp only [Equiv.Perm.ofSubtype_apply_of_mem τ hw, ne_eq]
      exact ⟨fun hne ↦ ⟨⟨w, hw⟩, fun h ↦ hne (congrArg Subtype.val h), rfl⟩,
        fun ⟨⟨w', _⟩, hne, heq⟩ ↦ by subst heq; exact fun h ↦ hne (Subtype.ext h)⟩
    · simp only [Equiv.Perm.ofSubtype_apply_of_not_mem τ hw, ne_eq, not_true_eq_false, false_iff]
      rintro ⟨⟨_, hw'⟩, _, rfl⟩; exact hw hw'
  refine Finset.sum_nbij (fun τ : Equiv.Perm U ↦ Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
  · intro τ hτ
    have hadjτ := mem_adjPerms_iff.mp hτ
    refine Finset.mem_filter.mpr ⟨mem_adjPerms_iff.mpr fun w hw ↦ ?_, ?_⟩
    · rw [hsupp_of] at hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      simp only [Function.Embedding.coeFn_mk, Equiv.Perm.ofSubtype_apply_of_mem τ x.2]
      exact hadjτ x hx
    · rw [hsupp_of, Finset.disjoint_left]
      intro w hw hS; obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw; exact x.2 hS
  · intro τ₁ _ τ₂ _ hEq
    ext x
    simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] using
      congrFun (congrArg DFunLike.coe hEq) x.1
  · intro σ hσ
    obtain ⟨hadjσ, hdisj⟩ := Finset.mem_filter.mp hσ
    have hmemU : ∀ w : V, σ w ∈ U ↔ w ∈ U := by
      intro w; simp only [U, Set.mem_compl_iff, Finset.mem_coe]
      refine ⟨fun hnot hwS ↦ hnot ?_, fun hwS hnot ↦ hwS ?_⟩
      · rwa [Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj hwS)]
      · have hfix := Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj hnot)
        rwa [← σ.injective hfix]
    let τ : Equiv.Perm U := σ.subtypePerm hmemU
    refine ⟨τ, Finset.mem_coe.mpr (mem_adjPerms_iff.mpr fun x hx ↦ ?_), ?_⟩
    · have hx_sup : x.1 ∈ σ.support := by
        rw [Equiv.Perm.mem_support] at hx ⊢; exact fun h ↦ hx (Subtype.ext h)
      exact (mem_adjPerms_iff.mp hadjσ) x.1 hx_sup
    · ext w
      by_cases hw : w ∈ U
      · simp [τ, Equiv.Perm.ofSubtype_apply_of_mem _ hw]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hw]
        exact (Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj
          (by simpa [U] using hw))).symm
  · intro τ _
    have hcard_eq : #(Equiv.Perm.ofSubtype τ).support = #τ.support := by
      rw [hsupp_of, Finset.card_map]
    have hwt : permSignWeight (Equiv.Perm.ofSubtype τ) = permSignWeight τ := by
      rw [permSignWeight, permSignWeight, Equiv.Perm.sign_ofSubtype, hcard_eq]
    rw [hwt, hcard_eq]

/-! ### 3. Directed-Cycle Edge Sets and Orientation Uniqueness -/

/-- The undirected edge set `{ s(x, c x) | x ∈ c.support }` traversed by a permutation `c`. -/
def dicycleEdges {V : Type*} [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    Finset (Sym2 V) :=
  c.support.image fun x ↦ s(x, c x)

/-- Definitional expansion of `dicycleEdges`. -/
lemma dicycleEdges_def {V : Type*} [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    dicycleEdges c = c.support.image fun x ↦ s(x, c x) := by rfl

/-- A vertex lies in the support of `c` if and only if it is incident to an edge in
`dicycleEdges c`. -/
lemma mem_support_iff_exists_mem_dicycleEdges {V : Type*} [Fintype V] [DecidableEq V]
    (c : Equiv.Perm V) (x : V) :
    x ∈ c.support ↔ ∃ e ∈ dicycleEdges c, x ∈ e := by
  simp only [dicycleEdges, Finset.mem_image]
  refine ⟨fun hx ↦ ⟨s(x, c x), ⟨x, hx, rfl⟩, Sym2.mem_mk_left x (c x)⟩, ?_⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
  rcases Sym2.mem_iff.mp hxy with rfl | rfl
  · exact hy
  · exact Equiv.Perm.apply_mem_support.mpr hy

/-- Reversing a permutation preserves its undirected edge set `dicycleEdges`. -/
lemma dicycleEdges_inv {V : Type*} [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    dicycleEdges c⁻¹ = dicycleEdges c := by
  ext e
  simp only [dicycleEdges, Finset.mem_image, Equiv.Perm.support_inv]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ x, ?_, by rw [Sym2.eq_swap]; simp⟩
    rw [← Equiv.Perm.support_inv] at hx ⊢
    exact Equiv.Perm.apply_mem_support.mpr hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c x, Equiv.Perm.apply_mem_support.mpr hx, by simp [Sym2.eq_swap]⟩

/-- A cycle of length at least `3` has no period-`2` point in its support. -/
lemma apply_apply_ne_self_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {c : Equiv.Perm V} (hc : c.IsCycle) (h3 : 3 ≤ #c.support) {u : V} (hu : u ∈ c.support) :
    c (c u) ≠ u := fun h ↦ by
  have hle : #c.support ≤ 2 := hc.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one <| (hc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr
      (by simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply] using h))
  omega

/-- A cycle of length at least `3` is strictly distinct from its inverse. -/
lemma inv_ne_self_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {c : Equiv.Perm V} (hc : c.IsCycle) (h3 : 3 ≤ #c.support) :
    c⁻¹ ≠ c := fun h ↦ by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
  exact apply_apply_ne_self_of_three_le hc h3 hu (by nth_rw 1 [← h]; simp)

private lemma apply_eq_or_inv_apply_of_dicycleEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {c₁ c₂ : Equiv.Perm V} (heq : dicycleEdges c₁ = dicycleEdges c₂) {x : V}
    (hx : x ∈ c₂.support) : c₂ x = c₁ x ∨ c₂ x = c₁⁻¹ x := by
  have hm : s(x, c₂ x) ∈ c₁.support.image (fun y ↦ s(y, c₁ y)) := by
    change s(x, c₂ x) ∈ dicycleEdges c₁
    rw [heq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, _, hsym⟩ := Finset.mem_image.mp hm
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact Or.inl h2.symm
  · exact Or.inr (c₁.injective (by simp [h2]))

private lemma eq_of_dicycleEdges_eq_of_apply_eq {V : Type*} [Fintype V] [DecidableEq V]
    {c₁ c₂ : Equiv.Perm V} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (h3 : 3 ≤ #c₁.support)
    (heq : dicycleEdges c₁ = dicycleEdges c₂) {u : V} (hu : u ∈ c₁.support)
    (hu_eq : c₂ u = c₁ u) : c₂ = c₁ := by
  have hsup : c₁.support = c₂.support := by
    ext x
    rw [mem_support_iff_exists_mem_dicycleEdges, mem_support_iff_exists_mem_dicycleEdges, heq]
  have h3' : 3 ≤ #c₂.support := hsup ▸ h3
  have hpow : ∀ k : ℕ, c₂ ((c₁ ^ k) u) = c₁ ((c₁ ^ k) u) := by
    intro k
    induction k with
    | zero => simpa using hu_eq
    | succ k ih =>
      let x := (c₁ ^ k) u
      have hx₁ : x ∈ c₁.support := Equiv.Perm.pow_apply_mem_support.mpr hu
      have hx₂ : x ∈ c₂.support := hsup ▸ hx₁
      have hz₂ : c₁ x ∈ c₂.support := hsup ▸ (Equiv.Perm.apply_mem_support.mpr hx₁)
      have hpow_succ : (c₁ ^ (k + 1)) u = c₁ x := by simp [x, pow_succ', Equiv.Perm.mul_apply]
      rw [hpow_succ]
      rcases apply_eq_or_inv_apply_of_dicycleEdges_eq heq hz₂ with h1 | h2
      · exact h1
      · have hinv : c₁⁻¹ (c₁ x) = x := c₁.symm_apply_apply x
        rw [hinv] at h2
        exact (apply_apply_ne_self_of_three_le hc₂ h3' hx₂ (by rw [ih, h2])).elim
  ext w
  by_cases hw : w ∈ c₁.support
  · obtain ⟨k, _, rfl⟩ :=
      (hc₁.sameCycle (Equiv.Perm.mem_support.mp hu) (Equiv.Perm.mem_support.mp hw)).exists_pow_eq'
    exact hpow k
  · rw [Equiv.Perm.notMem_support.mp hw, Equiv.Perm.notMem_support.mp (hsup ▸ hw)]

/-- Two cycles of length at least `3` with the same undirected edge set are either equal or
inverses of each other. -/
lemma eq_or_eq_inv_of_dicycleEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {c₁ c₂ : Equiv.Perm V} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (h3 : 3 ≤ #c₁.support)
    (heq : dicycleEdges c₁ = dicycleEdges c₂) : c₂ = c₁ ∨ c₂ = c₁⁻¹ := by
  have hsup : c₁.support = c₂.support := by
    ext x
    rw [mem_support_iff_exists_mem_dicycleEdges, mem_support_iff_exists_mem_dicycleEdges, heq]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c₁.support)
  rcases apply_eq_or_inv_apply_of_dicycleEdges_eq heq (hsup ▸ hu) with h1 | h2
  · exact Or.inl (eq_of_dicycleEdges_eq_of_apply_eq hc₁ hc₂ h3 heq hu h1)
  · exact Or.inr (eq_of_dicycleEdges_eq_of_apply_eq hc₁.inv hc₂
      (by simpa using h3) ((dicycleEdges_inv c₁).trans heq) (by simpa using hu) h2)

end Papers.arxiv_2506_06934
