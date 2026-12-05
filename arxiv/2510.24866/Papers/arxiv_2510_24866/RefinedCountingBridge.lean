module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.DiagramExpansion
public import Papers.arxiv_2510_24866.TreeGraphs
public import Papers.arxiv_2510_24866.ConcreteDiagrams
public import Papers.arxiv_2510_24866.TreeSymmetry
public import Papers.arxiv_2510_24866.TreeCounting
public import PaperLib.Combinatorics.Enumerative.WardPolynomial

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Field

/-!
# Combinatorial Bridge for the Refined Counting Function (Section 3.4 & Table 4)

Formalization of the combinatorial bridge between series-reduced tree Feynman diagrams
(`TreeFeynmanGraph`, `LeafLabeledDiagram`, `diagramAutGroup`, `ConcreteDiagrams`) and the
refined counting polynomial `refinedCountingCoeff` (`counting.tex:896-965`, specifically
`910-912`, `918-920`, `923-925`, `937-940`, `944`, and Table 4 at `948-962`) of Mohammad
Alminawi, *Covariance of Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3`
(`CC BY 4.0`, `counting.tex`), under standard Lean axioms.

## Main declarations

- `treeVertexWeight`, `treeVertexWeight_relabelInternal`, `treeVertexWeight_relabelExternal`,
  `diagramWeight`, `diagramWeight_mk`, `diagramWeight_smul`, `diagramWeight_starGraphFeynman`,
  `diagramWeight_star4`, `diagramWeight_cubicPair4`, `diagramWeight_snowflake6`,
  `diagramWeight_caterpillar6`.
- `card_tree_degree_seq`, `card_fun_fiber_eq`, `treeFeynmanGraphProfileEquiv`,
  `card_treeFeynmanGraph_profile`.
- `refinedCountingCoeff_eq_sum_leafLabeledDiagram`, `orbitWeight`, `orbitWeight_mk`,
  `sum_diagramWeight_eq_sum_orbits`, `refinedCountingCoeff_eq_sum_orbits`,
  `refinedCountingCoeff_sym_eq_wardPoly`.
- `refinedCountingCoeff_table4`, `wardPoly_sum_eq_coeff_wardGenSeries`,
  `leafLabeledDiagram_six_four_mem_orbits`, `refinedCountingCoeff_six_four_eq_orbits`,
  `exists_refinedCountingBridge_witness`.
-/

public section

namespace Papers.arxiv_2510_24866

open SimpleGraph
open scoped Papers.arxiv_2510_24866

/-! ### 1. Vertex-Profile Weight on Tree Diagrams -/

section VertexWeights

variable {R : Type*} [CommRing R]

/-- Scoped `Fintype` instance on `Perm (Fin n)`-orbits of `LeafLabeledDiagram n k`. -/
noncomputable scoped instance instFintypeOrbitQuotientLeafLabeledDiagram (n k : ℕ) :
    Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) := by
  classical exact Quotient.fintype _

private def relabelInternalIso {n k : ℕ} (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    (relabelInternal τ T).1 ≃g T.1 where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin n)) τ.symm
  map_rel_iff' {x y} := by
    rw [relabelInternal_adj_iff]; rcases x with i | u <;> rcases y with j | v <;> rfl

private def relabelExternalIso {n k : ℕ} (σ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k) :
    (relabelExternal σ T).1 ≃g T.1 where
  toEquiv := Equiv.sumCongr σ.symm (Equiv.refl (Fin k))
  map_rel_iff' {x y} := by
    rw [relabelExternal_adj_iff]; rcases x with i | u <;> rcases y with j | v <;> rfl

/-- Vertex-profile weight of a tree Feynman diagram `T` (`counting.tex:932-944`). -/
noncomputable def treeVertexWeight (a : ℕ → ℕ → R) {n k : ℕ} (T : TreeFeynmanGraph n k) : R := by
  classical exact ∏ u : Fin k, a (T.1.degree (.inr u)) (T.internalNeighborCount (.inr u))

/-- Instance-independent defining formula for `treeVertexWeight` via `Set.ncard`. -/
theorem treeVertexWeight_def (a : ℕ → ℕ → R) {n k : ℕ} (T : TreeFeynmanGraph n k) :
    treeVertexWeight a T =
      ∏ u : Fin k, a (T.1.neighborSet (.inr u)).ncard (T.internalNeighborCount (.inr u)) := by
  classical simp only [treeVertexWeight, SimpleGraph.ncard_neighborSet]

/-- Evaluation formula for `treeVertexWeight` using any `Fintype` neighborhood instances. -/
theorem treeVertexWeight_eq (a : ℕ → ℕ → R) {n k : ℕ} (T : TreeFeynmanGraph n k)
    [∀ u : Fin k, Fintype (T.1.neighborSet (.inr u))] :
    treeVertexWeight a T =
      ∏ u : Fin k, a (T.1.degree (.inr u)) (T.internalNeighborCount (.inr u)) := by
  rw [treeVertexWeight_def]; simp_rw [SimpleGraph.ncard_neighborSet]

/-- Any graph isomorphism between tree Feynman diagrams preserves `treeVertexWeight`. -/
theorem treeVertexWeight_eq_of_iso (a : ℕ → ℕ → R) {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (T₂ : TreeFeynmanGraph n₂ k₂) (φ : T₁.1 ≃g T₂.1) :
    treeVertexWeight a T₁ = treeVertexWeight a T₂ := by
  rw [treeVertexWeight_def, treeVertexWeight_def]
  refine Finset.prod_bij (fun u _ ↦ (T₁.iso_maps_inr T₂ φ u).choose)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ _ u₂ _ heq ↦ Sum.inr.inj <| φ.injective <| by
      rw [(T₁.iso_maps_inr T₂ φ u₁).choose_spec, (T₁.iso_maps_inr T₂ φ u₂).choose_spec, heq])
    (fun v _ ↦ by
      obtain ⟨u, hu⟩ := T₂.iso_maps_inr T₁ φ.symm v
      exact ⟨u, Finset.mem_univ _, Sum.inr.inj <| (T₁.iso_maps_inr T₂ φ u).choose_spec.symm.trans
        (by rw [← hu, φ.apply_symm_apply])⟩)
    (fun u _ ↦ by
      have hs := (T₁.iso_maps_inr T₂ φ u).choose_spec
      have hnc : (T₁.1.neighborSet (.inr u)).ncard =
          (T₂.1.neighborSet (.inr (T₁.iso_maps_inr T₂ φ u).choose)).ncard := by
        rw [← hs, ← φ.image_neighborSet (v := .inr u), Set.ncard_image_of_injective _ φ.injective]
      have hinc := T₁.iso_internalNeighborCount_eq T₂ φ (.inr u)
      rw [hs] at hinc; rw [hnc, hinc])

/-- Internal relabeling preserves `treeVertexWeight`. -/
@[simp]
theorem treeVertexWeight_relabelInternal (a : ℕ → ℕ → R) {n k : ℕ}
    (τ : Equiv.Perm (Fin k)) (T : TreeFeynmanGraph n k) :
    treeVertexWeight a (relabelInternal τ T) = treeVertexWeight a T :=
  treeVertexWeight_eq_of_iso a (relabelInternal τ T) T (relabelInternalIso τ T)

/-- External leg relabeling preserves `treeVertexWeight`. -/
@[simp]
theorem treeVertexWeight_relabelExternal (a : ℕ → ℕ → R) {n k : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : TreeFeynmanGraph n k) :
    treeVertexWeight a (relabelExternal σ T) = treeVertexWeight a T :=
  treeVertexWeight_eq_of_iso a (relabelExternal σ T) T (relabelExternalIso σ T)

/-- Vertex-profile weight descended to `LeafLabeledDiagram n k`. -/
noncomputable def diagramWeight (a : ℕ → ℕ → R) {n k : ℕ} (d : LeafLabeledDiagram n k) : R :=
  Quotient.lift (treeVertexWeight a) (fun _ _ h ↦ by
    obtain ⟨τ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    rw [smul_treeFeynmanGraph_def, treeVertexWeight_relabelInternal]) d

/-- Definitional unfolding of `diagramWeight` on quotient classes. -/
@[simp]
theorem diagramWeight_mk (a : ℕ → ℕ → R) {n k : ℕ} (T : TreeFeynmanGraph n k) :
    diagramWeight a (⟦T⟧ : LeafLabeledDiagram n k) = treeVertexWeight a T := by
  rw [diagramWeight, Quotient.lift_mk]

/-- External leg permutations preserve `diagramWeight`. -/
@[simp]
theorem diagramWeight_smul (a : ℕ → ℕ → R) {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (d : LeafLabeledDiagram n k) :
    diagramWeight a (σ • d) = diagramWeight a d :=
  Quotient.inductionOn d fun _ ↦ by simp

/-- Graph-isomorphic tree diagrams yield equal `diagramWeight`. -/
theorem diagramWeight_eq_of_iso (a : ℕ → ℕ → R) {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (T₂ : TreeFeynmanGraph n₂ k₂) (φ : T₁.1 ≃g T₂.1) :
    diagramWeight a (⟦T₁⟧ : LeafLabeledDiagram n₁ k₁) =
      diagramWeight a (⟦T₂⟧ : LeafLabeledDiagram n₂ k₂) := by
  simpa using treeVertexWeight_eq_of_iso a T₁ T₂ φ

/-- Summing `treeVertexWeight` over internal-labeled trees equals `k!` times the sum of
`diagramWeight` over `LeafLabeledDiagram n k`. -/
theorem sum_treeVertexWeight_eq_factorial_mul_sum_diagramWeight (a : ℕ → ℕ → R) (n k : ℕ) :
    (∑ T : TreeFeynmanGraph n k, treeVertexWeight a T) =
      (k.factorial : R) * ∑ d : LeafLabeledDiagram n k, diagramWeight a d := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun T : TreeFeynmanGraph n k ↦ (⟦T⟧ : LeafLabeledDiagram n k)) (treeVertexWeight a),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∀ T ∈ Finset.univ.filter (fun T : TreeFeynmanGraph n k ↦
      (⟦T⟧ : LeafLabeledDiagram n k) = d), treeVertexWeight a T = diagramWeight a d :=
    fun T hT ↦ by rw [← (Finset.mem_filter.mp hT).2, diagramWeight_mk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun T : TreeFeynmanGraph n k ↦
      (⟦T⟧ : LeafLabeledDiagram n k) = d)).card = Fintype.card (Equiv.Perm (Fin k)) := by
    symm; refine Finset.card_bij (fun τ _ ↦ relabelInternal τ d.out)
      (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [LeafLabeledDiagram.mk_relabelInternal, Quotient.out_eq]⟩)
      (fun τ₁ _ τ₂ _ heq ↦ by
        have h := congrArg (relabelInternal τ₂⁻¹) heq
        rw [← relabelInternal_mul, ← relabelInternal_mul, inv_mul_cancel, relabelInternal_one,
          relabelInternal_eq_self_iff] at h
        exact (inv_mul_eq_one.mp h).symm)
      (fun T hT ↦ by
        have hmk : (⟦T⟧ : LeafLabeledDiagram n k) = ⟦d.out⟧ :=
          (Finset.mem_filter.mp hT).2.trans (Quotient.out_eq d).symm
        obtain ⟨τ, hτ⟩ := LeafLabeledDiagram.mk_eq_iff.mp hmk
        exact ⟨τ, Finset.mem_univ _, hτ⟩)
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- Weight of the `n`-point contact star diagram (`starGraphFeynman n hn`) equals `a n 0`. -/
theorem diagramWeight_starGraphFeynman (a : ℕ → ℕ → R) {n : ℕ} (hn : 3 ≤ n) :
    diagramWeight a (⟦starGraphFeynman n hn⟧ : LeafLabeledDiagram n 1) = a n 0 := by
  classical
  rw [diagramWeight_mk, treeVertexWeight_def, Fin.prod_univ_one]
  have hdeg : ((starGraphFeynman n hn).1.neighborSet (.inr 0)).ncard = n := by
    have hs : (starGraphFeynman n hn).1.neighborSet (.inr 0) = Sum.inl '' Set.univ := by
      ext (i | u)
      · simp [SimpleGraph.mem_neighborSet, starGraphFeynman_adj_iff]
      · obtain rfl := Fin.eq_zero u; simp [SimpleGraph.mem_neighborSet]
    rw [hs, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hinc : (starGraphFeynman n hn).internalNeighborCount (.inr 0) = 0 := by
    rw [TreeFeynmanGraph.internalNeighborCount_eq, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro u _; obtain rfl := Fin.eq_zero u
    exact (starGraphFeynman n hn).1.loopless.irrefl (.inr 0)
  rw [hdeg, hinc]

/-- Weight of the 4-point contact diagram `star4` equals `a 4 0`. -/
theorem diagramWeight_star4 (a : ℕ → ℕ → R) :
    diagramWeight a (⟦star4⟧ : LeafLabeledDiagram 4 1) = a 4 0 := by
  rw [treeFeynmanGraph_one_eq_star (by decide) star4, diagramWeight_starGraphFeynman]

end VertexWeights

/-! ### 2. Degree-Sequence and Fiber Decompositions (`k ≥ 2`) -/

section ProfileDecomposition

private lemma sum_sub_add_mul {k : ℕ} (f : Fin k → ℕ) (c : ℕ) (hc : ∀ u, c ≤ f u) :
    (∑ u : Fin k, (f u - c)) + k * c = ∑ u : Fin k, f u := by
  calc (∑ u : Fin k, (f u - c)) + k * c
      = ∑ u : Fin k, ((f u - c) + c) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    _ = ∑ u : Fin k, f u := Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hc u)

private lemma ncard_neighborSet_comap_inr {n k : ℕ} (T : TreeFeynmanGraph n k) (u : Fin k) :
    ((T.1.comap Sum.inr).neighborSet u).ncard = T.internalNeighborCount (.inr u) := by
  classical
  rw [TreeFeynmanGraph.internalNeighborCount_eq, SimpleGraph.ncard_neighborSet,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma isTree_comap_inr {n k : ℕ} (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) :
    (T.1.comap (Sum.inr : Fin k → Fin n ⊕ Fin k)).IsTree := by
  let e : Fin k ≃ ↥(T.1.leafSetᶜ) :=
    { toFun := fun u ↦ ⟨.inr u, fun h ↦ T.not_isLeaf_inr u (SimpleGraph.mem_leafSet_iff.mp h)⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl i => False.elim (hx (SimpleGraph.mem_leafSet_iff.mpr (T.isLeaf_inl i)))
        | .inr u => u
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with i | u
        · exact False.elim (hx (SimpleGraph.mem_leafSet_iff.mpr (T.isLeaf_inl i)))
        · rfl }
  let hiso : T.1.comap (Sum.inr : Fin k → Fin n ⊕ Fin k) ≃g T.1.induce T.1.leafSetᶜ :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact (SimpleGraph.Iso.isTree_iff hiso).mpr
    (T.isTree.isTree_induce_compl_leafSet (T.three_le_card_verts hk))

private lemma one_le_internalNeighborCount_inr {n k : ℕ} (T : TreeFeynmanGraph n k)
    (hk : 2 ≤ k) (u : Fin k) : 1 ≤ T.internalNeighborCount (.inr u) := by
  have hne : ∃ v : Fin k, v ≠ u := by
    rcases eq_or_ne u ⟨0, by omega⟩ with rfl | h
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, h.symm⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨p⟩ := (isTree_comap_inr T (by omega)).connected u v
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ hadj _ =>
    rw [← ncard_neighborSet_comap_inr]
    exact Nat.succ_le_iff.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hadj⟩)

private lemma sum_internalNeighborCount_inr {n k : ℕ} (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) :
    ∑ u : Fin k, T.internalNeighborCount (.inr u) = 2 * k - 2 := by
  classical
  have hedge := (isTree_comap_inr T hk).card_edgeFinset
  rw [Fintype.card_fin] at hedge
  have hhand := (T.1.comap Sum.inr).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin k, (T.1.comap Sum.inr).degree u = T.internalNeighborCount (.inr u) :=
    fun u ↦ by rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_comap_inr]
  simp_rw [hdeg] at hhand; omega

private lemma card_leafAnchor_fiber_add_internalNeighborCount {n k : ℕ} (T : TreeFeynmanGraph n k)
    (hk : 1 ≤ k) (u : Fin k) :
    (Finset.univ.filter fun i : Fin n ↦ T.leafAnchor hk i = u).card +
        T.internalNeighborCount (.inr u) =
      (T.1.neighborSet (.inr u)).ncard := by
  classical
  rw [TreeFeynmanGraph.internalNeighborCount_eq, SimpleGraph.ncard_neighborSet,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (Fin n ⊕ Fin k) :=
    (Finset.univ.filter fun i : Fin n ↦ T.leafAnchor hk i = u).image Sum.inl
  let B : Finset (Fin n ⊕ Fin k) :=
    (Finset.univ.filter fun w : Fin k ↦ T.1.Adj (.inr u) (.inr w)).image Sum.inr
  have hdisj : Disjoint A B := by rw [Finset.disjoint_left]; simp [A, B]
  have hunion : T.1.neighborFinset (.inr u) = A ∪ B := by
    ext (i | w)
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false]
      exact ⟨fun h ↦ (Sum.inr.inj (T.eq_leafAnchor_of_adj hk h.symm)).symm,
        fun h ↦ h ▸ (T.adj_inl_leafAnchor hk i).symm⟩
    · simp [A, B, SimpleGraph.mem_neighborFinset]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private lemma internalNeighborCount_le_degree {n k : ℕ} (T : TreeFeynmanGraph n k) (hk : 1 ≤ k)
    (u : Fin k) : T.internalNeighborCount (.inr u) ≤ (T.1.neighborSet (.inr u)).ncard := by
  have h := card_leafAnchor_fiber_add_internalNeighborCount T hk u; omega

/-- Weight of the 4-point s-channel diagram `cubicPair4` equals `a 3 1 ^ 2`. -/
theorem diagramWeight_cubicPair4 {R : Type*} [CommRing R] (a : ℕ → ℕ → R) :
    diagramWeight a (⟦cubicPair4⟧ : LeafLabeledDiagram 4 2) = a 3 1 ^ 2 := by
  classical
  have hhom := (isHomogeneousValence_iff 3 cubicPair4).mp
    (isHomogeneousValence_three_of_add_two (by decide) cubicPair4)
  have hsum := sum_internalNeighborCount_inr cubicPair4 (by decide)
  have h1 := one_le_internalNeighborCount_inr cubicPair4 (by decide)
  rw [Fin.sum_univ_two] at hsum
  have ha := h1 0; have hb := h1 1
  rw [diagramWeight_mk, treeVertexWeight_eq, Fin.prod_univ_two, hhom 0, hhom 1,
    show cubicPair4.internalNeighborCount (.inr 0) = 1 by omega,
    show cubicPair4.internalNeighborCount (.inr 1) = 1 by omega, sq]

/-- For `2 ≤ k` and `l : Fin k → ℕ` with `∀ u, 1 ≤ l u` and `∑ u, l u = 2 * k - 2`,
the number of labeled trees on `Fin k` with degree sequence `l` satisfies
`|Trees(l)| * ∏ u, (l u - 1)! = (k - 2)!`. -/
theorem card_tree_degree_seq {k : ℕ} (hk : 2 ≤ k) (l : Fin k → ℕ) (hl1 : ∀ u, 1 ≤ l u)
    (hsum : ∑ u : Fin k, l u = 2 * k - 2)
    [∀ (G : SimpleGraph (Fin k)) (u : Fin k), Fintype (G.neighborSet u)]
    [Fintype {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, G.degree u = l u}] :
    Fintype.card {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, G.degree u = l u} *
        (∏ u : Fin k, (l u - 1).factorial) =
      (k - 2).factorial := by
  classical
  have heq : {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, G.degree u = l u} ≃
      {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, (G.neighborSet u).ncard = l u} :=
    Equiv.subtypeEquivRight fun G ↦ and_congr_right fun _ ↦
      forall_congr' fun u ↦ by rw [SimpleGraph.ncard_neighborSet]
  have hsub : ∑ u : Fin k, (l u - 1) = k - 2 := by
    have := sum_sub_add_mul l 1 hl1; rw [mul_one] at this; omega
  rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card,
    SimpleGraph.natCard_isTree_ncard_neighborSet_eq (by simpa using hk) l]
  split_ifs with hcond
  · rw [mul_comm, Nat.multinomial_spec, hsub]
  · exact absurd ⟨hl1, by simpa [Fintype.card_fin] using hsub⟩ hcond

/-- Multinomial fiber count: for any `c : Fin k → ℕ` summing to `n`,
`|{f : Fin n → Fin k // ∀ u, |f⁻¹(u)| = c u}| * ∏ u, (c u)! = n!`. -/
theorem card_fun_fiber_eq :
    ∀ (n k : ℕ) (c : Fin k → ℕ), (∑ u : Fin k, c u = n) →
      Fintype.card {f : Fin n → Fin k //
          ∀ u, (Finset.univ.filter fun i : Fin n ↦ f i = u).card = c u} *
        (∏ u : Fin k, (c u).factorial) = n.factorial
  | 0, k, c, hc => by
    have hc0 : ∀ u : Fin k, c u = 0 := fun u ↦ Nat.eq_zero_of_le_zero <|
      hc ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    have huniq : Fintype.card {f : Fin 0 → Fin k //
        ∀ u, (Finset.univ.filter fun i : Fin 0 ↦ f i = u).card = c u} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun u ↦ by simp [hc0 u]⟩,
        fun ⟨_, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
    rw [huniq, one_mul, Finset.prod_eq_one (fun u _ ↦ by simp [hc0 u]), Nat.factorial_zero]
  | n + 1, k, c, hc => by
    classical
    let S := Finset.univ.filter fun f : Fin (n + 1) → Fin k ↦
      ∀ u, (Finset.univ.filter fun i : Fin (n + 1) ↦ f i = u).card = c u
    have hfib : ∀ (f : Fin (n + 1) → Fin k) (u : Fin k),
        (Finset.univ.filter fun i : Fin (n + 1) ↦ f i = u).card =
          (Finset.univ.filter fun i : Fin n ↦ f i.castSucc = u).card +
            if f (Fin.last n) = u then 1 else 0 := fun f u ↦ by
      simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]
    have hScard : Fintype.card {f : Fin (n + 1) → Fin k //
        ∀ u, (Finset.univ.filter fun i : Fin (n + 1) ↦ f i = u).card = c u} = S.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp [S])
    rw [hScard, Finset.card_eq_sum_card_fiberwise (f := fun f ↦ f (Fin.last n))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.sum_mul]
    have hterm : ∀ u₀ : Fin k,
        (S.filter fun f ↦ f (Fin.last n) = u₀).card * (∏ u : Fin k, (c u).factorial) =
          c u₀ * n.factorial := fun u₀ ↦ by
      by_cases hu₀ : c u₀ = 0
      · have hempty : S.filter (fun f ↦ f (Fin.last n) = u₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; rintro f hf heq
          have h0 := (Finset.mem_filter.mp hf).2 u₀
          rw [hu₀, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          exact h0 (Finset.mem_univ _) heq
        rw [hempty, Finset.card_empty, zero_mul, hu₀, zero_mul]
      · have hu1 : 1 ≤ c u₀ := Nat.pos_of_ne_zero hu₀
        let c' : Fin k → ℕ := fun u ↦ if u = u₀ then c u - 1 else c u
        have hbij : (S.filter fun f ↦ f (Fin.last n) = u₀).card =
            Fintype.card {g : Fin n → Fin k //
              ∀ u, (Finset.univ.filter fun i : Fin n ↦ g i = u).card = c' u} := by
          rw [← Fintype.card_coe]; refine Fintype.card_congr
            { toFun := fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f i.castSucc, fun u ↦ by
                have hmem := Finset.mem_filter.mp hf
                have hS := (Finset.mem_filter.mp hmem.1).2 u
                have hs := hfib f u; rw [hS, hmem.2] at hs
                by_cases hu : u = u₀
                · subst hu; simp only [c', ↓reduceIte] at hs ⊢; omega
                · have hne : u₀ ≠ u := fun h ↦ hu h.symm
                  simp only [c', hu, hne, ↓reduceIte, add_zero] at hs ⊢; exact hs.symm⟩
              invFun := fun ⟨g, hg⟩ ↦ ⟨Fin.snoc (α := fun _ ↦ Fin k) g u₀,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ by
                  have hs := hfib (Fin.snoc (α := fun _ ↦ Fin k) g u₀) u
                  simp only [Fin.snoc_castSucc, Fin.snoc_last, hg u] at hs
                  by_cases hu : u = u₀
                  · simp only [c', hu, ↓reduceIte] at hs ⊢; omega
                  · simp only [c', hu, Ne.symm hu, ↓reduceIte, add_zero] at hs; exact hs⟩,
                Fin.snoc_last _ _⟩⟩
              left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun i ↦ by
                induction i using Fin.lastCases with
                | cast j => simp
                | last => simp [(Finset.mem_filter.mp hf).2]
              right_inv := fun ⟨g, _⟩ ↦ Subtype.ext <| funext fun i ↦ by simp }
        have hsum_c' : ∑ u : Fin k, c' u = n := by
          have h1 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ u₀)
          have h2 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ u₀)
          have hr : ∑ u ∈ Finset.univ.erase u₀, c' u = ∑ u ∈ Finset.univ.erase u₀, c u :=
            Finset.sum_congr rfl fun u hu ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.mem_erase.mp hu).1
          have hu_eq : c' u₀ = c u₀ - 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          rw [hr, hu_eq] at h1; omega
        have hprod_c : ∏ u : Fin k, (c u).factorial = c u₀ * ∏ u : Fin k, (c' u).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ (c u).factorial) (Finset.mem_univ u₀),
            ← Finset.mul_prod_erase Finset.univ (fun u ↦ (c' u).factorial) (Finset.mem_univ u₀)]
          have hr : ∏ u ∈ Finset.univ.erase u₀, (c u).factorial =
              ∏ u ∈ Finset.univ.erase u₀, (c' u).factorial :=
            Finset.prod_congr rfl fun u hu ↦ by simp [c', (Finset.mem_erase.mp hu).1]
          have hsub : c u₀ = (c u₀ - 1) + 1 := (Nat.sub_add_cancel hu1).symm
          have hfac : (c u₀).factorial = c u₀ * (c' u₀).factorial := by
            conv_lhs => rw [hsub, Nat.factorial_succ]
            simp [c', ← hsub]
          rw [hr, hfac, mul_assoc]
        rw [hbij, hprod_c, mul_comm (c u₀), ← mul_assoc, card_fun_fiber_eq n k c' hsum_c']
        ring
    simp_rw [hterm, ← Finset.sum_mul, hc, Nat.factorial_succ]

section ProfileEquiv

private def treeFromProfileGraph {n k : ℕ} (G : SimpleGraph (Fin k)) (f : Fin n → Fin k) :
    SimpleGraph (Fin n ⊕ Fin k) where
  Adj
    | .inl i, .inr u => f i = u
    | .inr u, .inl i => f i = u
    | .inr u, .inr v => G.Adj u v
    | .inl _, .inl _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | u <;> rcases y with j | v <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with i | u <;> [exact h; exact G.loopless.irrefl u h]⟩

private lemma treeFromProfileGraph_isTree {n k : ℕ} (hk : 2 ≤ k)
    (d l : Fin k → ℕ) (hd : ∀ u, 3 ≤ d u) (hld : ∀ u, l u ≤ d u)
    (hdsum : ∑ u : Fin k, (d u - 2) = n - 2) (G : SimpleGraph (Fin k))
    (hG : G.IsTree) (hGl : ∀ u, (G.neighborSet u).ncard = l u) (f : Fin n → Fin k)
    (hf : ∀ u, (Finset.univ.filter fun i : Fin n ↦ f i = u).card = d u - l u) :
    IsSeriesReduced n k (treeFromProfileGraph G f) ∧
      (∀ u, ((treeFromProfileGraph G f).neighborSet (.inr u)).ncard = d u) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have h4n : 4 ≤ n := by
    have : k ≤ ∑ u : Fin k, (d u - 2) := by
      simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
        fun u (_ : u ∈ Finset.univ) ↦ show 1 ≤ d u - 2 by have := hd u; omega
    omega
  let H := treeFromProfileGraph G f
  have hreach_inr : ∀ u v : Fin k, H.Reachable (.inr u) (.inr v) := fun u v ↦ by
    obtain ⟨p⟩ := hG.connected u v; exact p.map ⟨Sum.inr, fun h ↦ h⟩ |>.reachable
  have hconn : H.Connected := by
    have : Nonempty (Fin n ⊕ Fin k) := ⟨.inr ⟨0, hk1⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    rcases x with i | u <;> rcases y with j | v
    · exact (Adj.reachable (show H.Adj (.inl i) (.inr (f i)) from rfl)).trans
        ((hreach_inr (f i) (f j)).trans
          (Adj.reachable (show H.Adj (.inr (f j)) (.inl j) from rfl)))
    · exact (Adj.reachable (show H.Adj (.inl i) (.inr (f i)) from rfl)).trans (hreach_inr (f i) v)
    · exact (hreach_inr u (f j)).trans
        (Adj.reachable (show H.Adj (.inr (f j)) (.inl j) from rfl))
    · exact hreach_inr u v
  have hdeg_inl : ∀ i : Fin n, H.degree (.inl i) = 1 := fun i ↦ by
    have hs : H.neighborSet (.inl i) = {.inr (f i)} := by
      ext (j | u) <;> simp [H, treeFromProfileGraph, eq_comm]
    rw [← SimpleGraph.ncard_neighborSet, hs, Set.ncard_singleton]
  have hdeg_inr : ∀ u : Fin k, H.degree (.inr u) = d u := fun u ↦ by
    let A : Finset (Fin n ⊕ Fin k) := (Finset.univ.filter fun i : Fin n ↦ f i = u).image Sum.inl
    let B : Finset (Fin n ⊕ Fin k) := (G.neighborFinset u).image Sum.inr
    have hdisj : Disjoint A B := by rw [Finset.disjoint_left]; simp [A, B]
    have hnf : H.neighborFinset (.inr u) = A ∪ B := by
      ext (i | w) <;> simp [H, A, B, SimpleGraph.mem_neighborFinset] <;> rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, hf u,
      SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.ncard_neighborSet, hGl u]
    exact Nat.sub_add_cancel (hld u)
  have htree : H.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
    have hhand := H.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type, SimpleGraph.edgeFinset_card] at hhand
    have hsum1 : ∑ i : Fin n, H.degree (.inl i) = n := by simp [hdeg_inl]
    have hsum2 : ∑ u : Fin k, H.degree (.inr u) = n + 2 * k - 2 := by
      simp_rw [hdeg_inr]
      have := sum_sub_add_mul d 2 (fun u ↦ by have := hd u; omega); omega
    simp only [hsum1, hsum2, Fintype.card_eq_nat_card, Nat.card_sum, Nat.card_fin] at hhand ⊢
    omega
  refine ⟨(isSeriesReduced_iff).mpr ⟨htree, hdeg_inl, fun u ↦ ?_⟩, fun u ↦ ?_⟩
  · rw [hdeg_inr u]; exact hd u
  · rw [SimpleGraph.ncard_neighborSet, hdeg_inr u]

/-- Decomposition equivalence (`k ≥ 2`) splitting a series-reduced tree Feynman diagram with
degree profile `(d, l)` into an internal labeled tree on `Fin k` of degree sequence `l` and an
external leaf-attachment map `Fin n → Fin k` with fiber sizes `d u - l u`. -/
noncomputable def treeFeynmanGraphProfileEquiv {n k : ℕ} (hk : 2 ≤ k) (d l : Fin k → ℕ)
    (hd : ∀ u, 3 ≤ d u) (_hl1 : ∀ u, 1 ≤ l u) (hld : ∀ u, l u ≤ d u)
    (hdsum : ∑ u : Fin k, (d u - 2) = n - 2) (_hlsum : ∑ u : Fin k, l u = 2 * k - 2)
    [∀ (T : TreeFeynmanGraph n k) (u : Fin k), Fintype (T.1.neighborSet (.inr u))]
    [∀ (G : SimpleGraph (Fin k)) (u : Fin k), Fintype (G.neighborSet u)] :
    {T : TreeFeynmanGraph n k //
        (∀ u, T.1.degree (.inr u) = d u) ∧ (∀ u, T.internalNeighborCount (.inr u) = l u)} ≃
      {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, G.degree u = l u} ×
        {f : Fin n → Fin k //
          ∀ u, (Finset.univ.filter fun i : Fin n ↦ f i = u).card = d u - l u} :=
  have hk1 : 1 ≤ k := by omega
  { toFun := fun ⟨T, hTd, hTl⟩ ↦
      ( ⟨T.1.comap Sum.inr, isTree_comap_inr T hk1, fun u ↦ by
          rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_comap_inr, hTl u]⟩,
        ⟨T.leafAnchor hk1, fun u ↦ by
          have h := card_leafAnchor_fiber_add_internalNeighborCount T hk1 u
          rw [SimpleGraph.ncard_neighborSet, hTd u, hTl u] at h; omega⟩ )
    invFun := fun ⟨⟨G, hG, hGl⟩, ⟨f, hf⟩⟩ ↦ by
      classical
      have hbuild := treeFromProfileGraph_isTree hk d l hd hld hdsum G hG
        (fun u ↦ by rw [SimpleGraph.ncard_neighborSet, hGl u]) f hf
      let T' : TreeFeynmanGraph n k := ⟨treeFromProfileGraph G f, hbuild.1⟩
      refine ⟨T', fun u ↦ ?_, fun u ↦ ?_⟩
      · rw [← SimpleGraph.ncard_neighborSet]; exact hbuild.2 u
      · rw [TreeFeynmanGraph.internalNeighborCount_eq T', ← hGl u,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp [T', SimpleGraph.mem_neighborFinset]; rfl
    left_inv := fun ⟨T, _, _⟩ ↦ by
      apply Subtype.ext; ext x y
      rcases x with i | u <;> rcases y with j | v
      · simp [treeFromProfileGraph, T.not_adj_inl_inl hk1]
      · exact ⟨fun h ↦ h ▸ T.adj_inl_leafAnchor hk1 i,
          fun h ↦ Sum.inr.inj (T.eq_leafAnchor_of_adj hk1 h).symm⟩
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm T.1]
        exact ⟨fun h ↦ h ▸ T.adj_inl_leafAnchor hk1 j,
          fun h ↦ Sum.inr.inj (T.eq_leafAnchor_of_adj hk1 h).symm⟩
      · rfl
    right_inv := fun ⟨⟨G, hG, hGl⟩, ⟨f, hf⟩⟩ ↦ by
      apply Prod.ext
      · apply Subtype.ext; ext u v; rfl
      · apply Subtype.ext; funext i
        have hbuild := treeFromProfileGraph_isTree hk d l hd hld hdsum G hG
          (fun u ↦ by rw [SimpleGraph.ncard_neighborSet, hGl u]) f hf
        let T' : TreeFeynmanGraph n k := ⟨treeFromProfileGraph G f, hbuild.1⟩
        exact (Sum.inr.inj (T'.eq_leafAnchor_of_adj hk1 (show T'.1.Adj (.inl i) (.inr (f i)) from
          rfl))).symm }

/-- Exact count of internal-labeled tree Feynman diagrams with degree profile `(d, l)`:
`|Trees(d, l)| * ∏ u, (d u - l u)! * (l u - 1)! = n! * (k - 2)!`. -/
theorem card_treeFeynmanGraph_profile {n k : ℕ} (hk : 2 ≤ k) (d l : Fin k → ℕ)
    (hd : ∀ u, 3 ≤ d u) (hl1 : ∀ u, 1 ≤ l u) (hld : ∀ u, l u ≤ d u)
    (hdsum : ∑ u : Fin k, (d u - 2) = n - 2) (hlsum : ∑ u : Fin k, l u = 2 * k - 2)
    [∀ (T : TreeFeynmanGraph n k) (u : Fin k), Fintype (T.1.neighborSet (.inr u))]
    [Fintype {T : TreeFeynmanGraph n k //
      (∀ u, T.1.degree (.inr u) = d u) ∧ (∀ u, T.internalNeighborCount (.inr u) = l u)}] :
    Fintype.card {T : TreeFeynmanGraph n k //
        (∀ u, T.1.degree (.inr u) = d u) ∧ (∀ u, T.internalNeighborCount (.inr u) = l u)} *
        (∏ u : Fin k, (d u - l u).factorial * (l u - 1).factorial) =
      n.factorial * (k - 2).factorial := by
  classical
  have h4n : 4 ≤ n := by
    have : k ≤ ∑ u : Fin k, (d u - 2) := by
      simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
        fun u (_ : u ∈ Finset.univ) ↦ show 1 ≤ d u - 2 by have := hd u; omega
    omega
  have hcsum : ∑ u : Fin k, (d u - l u) = n := by
    have hadd : (∑ u : Fin k, (d u - l u)) + ∑ u : Fin k, l u = ∑ u : Fin k, d u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hld u)
    have := sum_sub_add_mul d 2 (fun u ↦ by have := hd u; omega); omega
  rw [Fintype.card_congr (treeFeynmanGraphProfileEquiv hk d l hd hl1 hld hdsum hlsum),
    Fintype.card_prod, Finset.prod_mul_distrib]
  have hT := card_tree_degree_seq hk l hl1 hlsum
  have hF := card_fun_fiber_eq n k (fun u ↦ d u - l u) hcsum
  calc (Fintype.card {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, G.degree u = l u} *
        Fintype.card {f : Fin n → Fin k //
          ∀ u, (Finset.univ.filter fun i : Fin n ↦ f i = u).card = d u - l u}) *
        ((∏ u : Fin k, (d u - l u).factorial) * ∏ u : Fin k, (l u - 1).factorial)
      = (Fintype.card {f : Fin n → Fin k //
            ∀ u, (Finset.univ.filter fun i : Fin n ↦ f i = u).card = d u - l u} *
          ∏ u : Fin k, (d u - l u).factorial) *
        (Fintype.card {G : SimpleGraph (Fin k) // G.IsTree ∧ ∀ u, G.degree u = l u} *
          ∏ u : Fin k, (l u - 1).factorial) := by ring
    _ = n.factorial * (k - 2).factorial := by rw [hF, hT]

end ProfileEquiv

end ProfileDecomposition

/-! ### 3. Main Bridge, Orbit-Stabilizer Grouping, and Ward Polynomial Specialization -/

section MainBridge

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable def innerY (a : ℕ → ℕ → R) (i : ℕ) : Polynomial R :=
  ∑ l ∈ Finset.Icc 1 (i + 2),
    Polynomial.C (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
      a (i + 2) l) * Polynomial.X ^ l

private noncomputable def qPoly (a : ℕ → ℕ → R) (i : ℕ) : Polynomial R :=
  ∑ l ∈ Finset.range (i + 2),
    Polynomial.C (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) *
      a (i + 2) (l + 1)) * Polynomial.X ^ l

private lemma innerY_eq_X_mul_qPoly (a : ℕ → ℕ → R) (i : ℕ) :
    innerY a i = Polynomial.X * qPoly a i := by
  rw [innerY, qPoly, Finset.mul_sum]
  refine Finset.sum_bij (fun l _ ↦ l - 1)
    (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
    (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
    (fun l hl ↦ ⟨l + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos l,
      by rw [Finset.mem_range] at hl; omega⟩, Nat.add_sub_cancel l 1⟩)
    (fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl.1
      rw [Nat.add_sub_cancel, show i + 2 - (m + 1) = i + 1 - m by omega, pow_succ']
      ring)

private lemma coeff_qPoly (a : ℕ → ℕ → R) (i l : ℕ) (hl : l ≤ i + 1) :
    (qPoly a i).coeff l =
      algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) * a (i + 2) (l + 1) := by
  rw [qPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single l (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm)
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  simp

private lemma refinedCountingCoeff_coeff_expand (a : ℕ → ℕ → R) {n k : ℕ} (hk : 2 ≤ k) :
    refinedCountingCoeff a n k =
      algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 (n - k - 1))).filter
            (fun p ↦ ∑ u : Fin k, p u = n - 2),
          ∑ l ∈ (Fintype.piFinset (fun u : Fin k ↦ Finset.Icc 1 (p u + 2))).filter
              (fun l ↦ ∑ u : Fin k, l u = 2 * k - 2),
            ∏ u : Fin k,
              algebraMap ℚ R (((p u + 2 - l u).factorial * (l u - 1).factorial : ℚ)⁻¹) *
                a (p u + 2) (l u) := by
  rw [refinedCountingCoeff_of_two_le a n hk]; congr 1
  change (((∑ i ∈ Finset.Icc 1 (n - k - 1),
    Polynomial.C (innerY a i) * Polynomial.X ^ i) ^ k).coeff (n - 2)).coeff (2 * k - 2) = _
  have hpow :
      (∑ i ∈ Finset.Icc 1 (n - k - 1), Polynomial.C (innerY a i) * Polynomial.X ^ i) ^ k =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 (n - k - 1)),
          Polynomial.C (∏ u : Fin k, innerY a (p u)) * Polynomial.X ^ (∑ u : Fin k, p u) := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hpow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : ∑ u : Fin k, p u = n - 2
  · simp only [hp, ↓reduceIte]
    have hprod :
        (∏ u : Fin k, innerY a (p u)) =
          ∑ l ∈ Fintype.piFinset (fun u : Fin k ↦ Finset.Icc 1 (p u + 2)),
            Polynomial.C (∏ u : Fin k,
              algebraMap ℚ R (((p u + 2 - l u).factorial * (l u - 1).factorial : ℚ)⁻¹) *
                a (p u + 2) (l u)) * Polynomial.X ^ (∑ u : Fin k, l u) := by
      simp only [innerY, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : ∑ u : Fin k, l u = 2 * k - 2 <;> simp [hl, eq_comm]
  · simp [hp, Ne.symm hp]

private lemma profile_mem_sigma {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2)
    (T : TreeFeynmanGraph n k) :
    (⟨fun u ↦ (T.1.neighborSet (.inr u)).ncard - 2,
        fun u ↦ T.internalNeighborCount (.inr u)⟩ : Σ _ : Fin k → ℕ, Fin k → ℕ) ∈
      ((Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 (n - k - 1))).filter
        (fun p ↦ ∑ u : Fin k, p u = n - 2)).sigma
        (fun p ↦ (Fintype.piFinset (fun u : Fin k ↦ Finset.Icc 1 (p u + 2))).filter
          (fun l ↦ ∑ u : Fin k, l u = 2 * k - 2)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hdeg : ∀ u : Fin k, 3 ≤ T.1.degree (.inr u) := fun u ↦ T.three_le_degree_inr u
  have hadd := sum_sub_add_mul (fun u : Fin k ↦ T.1.degree (.inr u)) 2
    (fun u ↦ by have := hdeg u; omega)
  have hs := T.sum_degree_inr_eq_sub_two hk1
  have hdsum : ∑ u : Fin k, (T.1.degree (.inr u) - 2) = n - 2 := by omega
  simp_rw [SimpleGraph.ncard_neighborSet]
  rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_filter, Fintype.mem_piFinset]
  dsimp only
  refine ⟨⟨fun u ↦ Finset.mem_Icc.mpr ⟨by have := hdeg u; omega, ?_⟩, hdsum⟩,
    fun u ↦ Finset.mem_Icc.mpr ⟨one_le_internalNeighborCount_inr T hk2 u, ?_⟩,
    sum_internalNeighborCount_inr T hk1⟩
  · have hother : k - 1 ≤ ∑ v ∈ Finset.univ.erase u, (T.1.degree (.inr v) - 2) := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ u), smul_eq_mul] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ.erase u) ↦
          show 1 ≤ T.1.degree (.inr v) - 2 by have := hdeg v; omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun v : Fin k ↦ T.1.degree (.inr v) - 2)
      (Finset.mem_univ u)
    omega
  · have hle := internalNeighborCount_le_degree T hk1 u
    rw [SimpleGraph.ncard_neighborSet] at hle; have := hdeg u; omega

/-- **Main Combinatorial Bridge Theorem (`counting.tex:937-940`)**:
for all `3 ≤ n`, `k ∈ Finset.Icc 1 (n - 2)`, and any vertex-profile weight `a : ℕ → ℕ → R`,
`refinedCountingCoeff a n k = ∑ d : LeafLabeledDiagram n k, diagramWeight a d`. -/
theorem refinedCountingCoeff_eq_sum_leafLabeledDiagram (a : ℕ → ℕ → R) {n k : ℕ}
    (hn : 3 ≤ n) (hk : k ∈ Finset.Icc 1 (n - 2)) :
    refinedCountingCoeff a n k = ∑ d : LeafLabeledDiagram n k, diagramWeight a d := by
  classical
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases hk_one : k = 1
  · subst hk_one; rw [refinedCountingCoeff_one]
    have huniq : ∀ d : LeafLabeledDiagram n 1,
        d = (⟦starGraphFeynman n hn⟧ : LeafLabeledDiagram n 1) := fun d ↦
      Quotient.inductionOn d fun T ↦ by rw [treeFeynmanGraph_one_eq_star hn T]
    rw [Finset.sum_eq_single (⟦starGraphFeynman n hn⟧ : LeafLabeledDiagram n 1)
      (fun d _ hd ↦ absurd (huniq d) hd) (fun h ↦ absurd (Finset.mem_univ _) h),
      diagramWeight_starGraphFeynman a hn]
  · have hk2 : 2 ≤ k := by omega
    suffices hmul : (k.factorial : R) * refinedCountingCoeff a n k =
        (k.factorial : R) * ∑ d : LeafLabeledDiagram n k, diagramWeight a d by
      have hres := congrArg (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * ·) hmul
      have hinv : algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
      simpa only [← mul_assoc, hinv, one_mul] using hres
    rw [← sum_treeVertexWeight_eq_factorial_mul_sum_diagramWeight,
      refinedCountingCoeff_coeff_expand a hk2, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
      ← map_mul]
    have hk_rat :
        (k.factorial : ℚ) * ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) =
          (n.factorial * (k - 2).factorial : ℚ) := by
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    rw [hk_rat, map_mul, map_natCast, map_natCast, Finset.mul_sum]
    let prof : TreeFeynmanGraph n k → Σ _ : (Fin k → ℕ), (Fin k → ℕ) := fun T ↦
      ⟨fun u ↦ T.1.degree (.inr u) - 2, fun u ↦ T.internalNeighborCount (.inr u)⟩
    have hmaps : ∀ T ∈ (Finset.univ : Finset (TreeFeynmanGraph n k)),
        prof T ∈ ((Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 (n - k - 1))).filter
          (fun p ↦ ∑ u : Fin k, p u = n - 2)).sigma
          (fun p ↦ (Fintype.piFinset (fun u : Fin k ↦ Finset.Icc 1 (p u + 2))).filter
            (fun l ↦ ∑ u : Fin k, l u = 2 * k - 2)) := fun T _ ↦ by
      simpa only [prof, SimpleGraph.ncard_neighborSet] using profile_mem_sigma hk2 hkn T
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (treeVertexWeight a), Finset.sum_sigma]
    symm; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hp hl
    let d : Fin k → ℕ := fun u ↦ p u + 2
    have hd : ∀ u, 3 ≤ d u := fun u ↦ by
      have h1 := (Finset.mem_Icc.mp (hp.1 u)).1; dsimp [d]; omega
    have hl1 : ∀ u, 1 ≤ l u := fun u ↦ (Finset.mem_Icc.mp (hl.1 u)).1
    have hld : ∀ u, l u ≤ d u := fun u ↦ (Finset.mem_Icc.mp (hl.1 u)).2
    have hdsum : ∑ u : Fin k, (d u - 2) = n - 2 := by simpa [d] using hp.2
    have hconst : ∀ T ∈ Finset.univ.filter (fun T : TreeFeynmanGraph n k ↦ prof T = ⟨p, l⟩),
        treeVertexWeight a T = ∏ u : Fin k, a (d u) (l u) := fun T hT ↦ by
      have hpT : (fun u ↦ T.1.degree (.inr u) - 2) = p :=
        congrArg Sigma.fst (Finset.mem_filter.mp hT).2
      have hlT : (fun u ↦ T.internalNeighborCount (.inr u)) = l := by
        have h2 := (Finset.mem_filter.mp hT).2; cases h2; rfl
      rw [treeVertexWeight_eq]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hdu := congrFun hpT u; have h3 := T.three_le_degree_inr u
      rw [show T.1.degree (.inr u) = d u by dsimp [d]; omega, congrFun hlT u]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hfib_equiv :
        {T : TreeFeynmanGraph n k // prof T = ⟨p, l⟩} ≃
          {T : TreeFeynmanGraph n k //
            (∀ u, T.1.degree (.inr u) = d u) ∧ (∀ u, T.internalNeighborCount (.inr u) = l u)} :=
      { toFun := fun ⟨T, hT⟩ ↦ ⟨T, fun u ↦ by
            have h1 := congrFun (congrArg Sigma.fst hT) u; have h3 := T.three_le_degree_inr u
            dsimp [prof, d] at h1 ⊢; omega,
          fun u ↦ by have h2 : (fun v ↦ T.internalNeighborCount (.inr v)) = l := by cases hT; rfl
                     exact congrFun h2 u⟩
        invFun := fun ⟨T, h1, h2⟩ ↦
          ⟨T, Sigma.ext (funext fun u ↦ by dsimp [prof]; rw [h1 u]; simp [d])
            (heq_of_eq (funext h2))⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr hfib_equiv, Finset.prod_mul_distrib,
      ← mul_assoc]
    congr 1
    have hprof_rat :
        (Fintype.card {T : TreeFeynmanGraph n k //
            (∀ u, T.1.degree (.inr u) = d u) ∧
              (∀ u, T.internalNeighborCount (.inr u) = l u)} : ℚ) *
          (∏ u : Fin k, ((d u - l u).factorial * (l u - 1).factorial : ℚ)) =
          ((n.factorial : ℚ) * ((k - 2).factorial : ℚ)) := by
      exact_mod_cast card_treeFeynmanGraph_profile hk2 d l hd hl1 hld hdsum hl.2
    have hden_ne : (∏ u : Fin k, ((d u - l u).factorial * (l u - 1).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [← map_prod (algebraMap ℚ R), Finset.prod_inv_distrib,
      ← map_natCast (algebraMap ℚ R) n.factorial,
      ← map_natCast (algebraMap ℚ R) (k - 2).factorial,
      ← map_mul (algebraMap ℚ R) (n.factorial : ℚ), ← map_mul (algebraMap ℚ R),
      ← map_natCast (algebraMap ℚ R)]
    congr 1; simp only [d] at hprof_rat ⊢; rw [← hprof_rat]; field_simp

private lemma card_diagramAutGroup_eq_of_iso {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (T₂ : TreeFeynmanGraph n₂ k₂) (φ : T₁.1 ≃g T₂.1) :
    Fintype.card (diagramAutGroup T₁) = Fintype.card (diagramAutGroup T₂) :=
  Fintype.card_congr
    { toFun := fun ψ ↦ φ.symm.trans (ψ.trans φ), invFun := fun ψ ↦ φ.trans (ψ.trans φ.symm),
      left_inv := fun ψ ↦ by ext x; simp, right_inv := fun ψ ↦ by ext x; simp }

/-- Orbit weight `(n! / |Aut(T)|) * diagramWeight a ⟦T⟧` of a `Perm (Fin n)`-orbit
(`counting.tex:944`). -/
noncomputable def orbitWeight {S : Type*} [CommRing S] (a : ℕ → ℕ → S) {n k : ℕ}
    (ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) : S :=
  Quotient.liftOn ω
    (fun d ↦ Quotient.liftOn d
      (fun T ↦ (n.factorial / Fintype.card (diagramAutGroup T) : S) * diagramWeight a ⟦T⟧)
      (fun _ T₂ h ↦ by
        obtain ⟨τ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        rw [smul_treeFeynmanGraph_def,
          card_diagramAutGroup_eq_of_iso _ T₂ (relabelInternalIso τ T₂),
          LeafLabeledDiagram.mk_relabelInternal]))
    (fun _ d₂ h ↦ by
      obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      refine Quotient.inductionOn d₂ fun T ↦ ?_
      rw [smul_leafLabeledDiagram_mk, Quotient.liftOn_mk, Quotient.liftOn_mk,
        card_diagramAutGroup_eq_of_iso _ T (relabelExternalIso σ T),
        ← smul_leafLabeledDiagram_mk, diagramWeight_smul])

omit [Algebra ℚ R] in
/-- Evaluation of `orbitWeight` on the orbit class of a diagram `T`. -/
theorem orbitWeight_mk (a : ℕ → ℕ → R) {n k : ℕ} (T : TreeFeynmanGraph n k) :
    orbitWeight a
        (⟦(⟦T⟧ : LeafLabeledDiagram n k)⟧ :
          MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) =
      (n.factorial / Fintype.card (diagramAutGroup T) : R) * diagramWeight a ⟦T⟧ := by
  rw [orbitWeight, Quotient.liftOn_mk, Quotient.liftOn_mk]

omit [Algebra ℚ R] in
/-- Orbit-Stabilizer grouping of `∑ d : LeafLabeledDiagram n k, diagramWeight a d` into
`Equiv.Perm (Fin n)`-orbits (`counting.tex:944`). -/
theorem sum_diagramWeight_eq_sum_orbits (a : ℕ → ℕ → R) (n k : ℕ) :
    (∑ d : LeafLabeledDiagram n k, diagramWeight a d) =
      ∑ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k),
        orbitWeight a ω := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun d : LeafLabeledDiagram n k ↦
      (⟦d⟧ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)))
    (diagramWeight a)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hrep : (⟦(⟦ω.out.out⟧ : LeafLabeledDiagram n k)⟧ :
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) = ω := by
    rw [Quotient.out_eq, Quotient.out_eq]
  generalize hT : ω.out.out = T
  rw [hT] at hrep; subst hrep
  have hconst : ∀ d ∈ Finset.univ.filter (fun d : LeafLabeledDiagram n k ↦
      (⟦d⟧ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) =
        ⟦(⟦T⟧ : LeafLabeledDiagram n k)⟧),
      diagramWeight a d = diagramWeight a ⟦T⟧ := fun d hd ↦ by
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.eq.mp (Finset.mem_filter.mp hd).2))
    exact diagramWeight_smul a σ ⟦T⟧
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, orbitWeight_mk]
  have hcard : (Finset.univ.filter (fun d : LeafLabeledDiagram n k ↦
      (⟦d⟧ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) =
        ⟦(⟦T⟧ : LeafLabeledDiagram n k)⟧)).card =
      n.factorial / Fintype.card (diagramAutGroup T) := by
    rw [← card_orbit_leafLabeledDiagram T, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d, MulAction.mem_orbit_iff.mpr
          (MulAction.orbitRel_apply.mp (Quotient.eq.mp (Finset.mem_filter.mp hd).2))⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mp hd))⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard]

/-- **Orbit-Stabilizer Grouping Theorem (`counting.tex:944`)**:
for `3 ≤ n` and `k ∈ Finset.Icc 1 (n - 2)`, `refinedCountingCoeff a n k` sums
`(n! / |Aut(T)|) * diagramWeight a ⟦T⟧` over all `Equiv.Perm (Fin n)`-orbits. -/
theorem refinedCountingCoeff_eq_sum_orbits (a : ℕ → ℕ → R) {n k : ℕ}
    (hn : 3 ≤ n) (hk : k ∈ Finset.Icc 1 (n - 2)) :
    refinedCountingCoeff a n k =
      ∑ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k),
        let T := ω.out.out
        (n.factorial / Fintype.card (diagramAutGroup T) : R) * diagramWeight a ⟦T⟧ := by
  rw [refinedCountingCoeff_eq_sum_leafLabeledDiagram a hn hk, sum_diagramWeight_eq_sum_orbits]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hmk : (⟦(⟦ω.out.out⟧ : LeafLabeledDiagram n k)⟧ :
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (LeafLabeledDiagram n k)) = ω := by
    rw [Quotient.out_eq, Quotient.out_eq]
  conv_lhs => rw [← hmk, orbitWeight_mk]

/-- **Specialization to Multivariate Ward Polynomials (`counting.tex:616-619, 923-925, 963`)**:
for any `aSym : ℕ → R`, `3 ≤ n`, and `k ∈ Finset.Icc 1 (n - 2)`,
`refinedCountingCoeff (fun m _ ↦ aSym (m - 2)) n k = Combinatorics.wardPoly (n - 2) k aSym`. -/
theorem refinedCountingCoeff_sym_eq_wardPoly (aSym : ℕ → R) {n k : ℕ}
    (hn : 3 ≤ n) (hk : k ∈ Finset.Icc 1 (n - 2)) :
    refinedCountingCoeff (fun m _ ↦ aSym (m - 2)) n k =
      Combinatorics.wardPoly (n - 2) k aSym := by
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases hk_one : k = 1
  · subst hk_one; rw [refinedCountingCoeff_one, Combinatorics.wardPoly_one (by omega)]
  · have hk2 : 2 ≤ k := by omega
    rw [refinedCountingCoeff_of_two_le _ _ hk2]
    let M := n - k - 1
    have hq_sym : ∀ i : ℕ,
        qPoly (fun m _ ↦ aSym (m - 2)) i =
          (Polynomial.X + 1) ^ (i + 1) *
            Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * aSym i) := fun i ↦ by
      rw [add_pow, Finset.sum_mul, qPoly]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hli : l ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hch_q : (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) =
          ((i + 1).factorial : ℚ)⁻¹ * ((i + 1).choose l : ℚ) := by
        have hch : ((i + 1).choose l : ℚ) * (l.factorial : ℚ) * ((i + 1 - l).factorial : ℚ) =
            ((i + 1).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hli
        have h1 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        have h2 : ((i + 1 - l).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1 - l))
        have h3 : ((i + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
        field_simp; linarith
      rw [show i + 2 - 2 = i by omega, hch_q, one_pow, mul_one,
        ← Polynomial.C_eq_natCast (R := R)]
      simp only [map_mul, map_natCast]; ring
    have hgen :
        (∑ i ∈ Finset.Icc 1 M,
            Polynomial.C (∑ l ∈ Finset.Icc 1 (i + 2),
              Polynomial.C (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
                aSym (i + 2 - 2)) * Polynomial.X ^ l) * Polynomial.X ^ i) =
          Polynomial.C (Polynomial.X * (Polynomial.X + 1)) *
            ∑ i ∈ Finset.Icc 1 M,
              Polynomial.C (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * aSym i) *
                (Polynomial.X + 1) ^ i) * Polynomial.X ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.C (innerY (fun m _ ↦ aSym (m - 2)) i) * Polynomial.X ^ i = _
      rw [innerY_eq_X_mul_qPoly, hq_sym i, map_mul, map_mul, map_pow, pow_succ']
      simp only [map_mul, map_pow]; ring
    rw [hgen, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
    let u : ℕ → R := fun m ↦
      if m ≤ M then algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * aSym m else 0
    have hpow_coeff :
        ((∑ i ∈ Finset.Icc 1 M,
            Polynomial.C (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * aSym i) *
              (Polynomial.X + 1) ^ i) * Polynomial.X ^ i) ^ k).coeff (n - 2) =
          (Polynomial.X + 1) ^ (n - 2) *
            Polynomial.C (algebraMap ℚ R ((k.factorial : ℚ) / ((n - 2).factorial : ℚ)) *
              Combinatorics.incompleteBellPoly (n - 2) k
                (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * aSym m)) := by
      rw [Polynomial.coeff_pow_sum_Icc]
      have hfun : (fun m ↦ if m ≤ M then Polynomial.C (algebraMap ℚ R
          (((m + 1).factorial : ℚ)⁻¹) * aSym m) * (Polynomial.X + 1) ^ m else 0) =
          fun m ↦ (Polynomial.X + 1) ^ m *
            Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * u m) := by
        funext m; by_cases hm : m ≤ M
        · have hfac : (((m + 1).factorial : ℚ)⁻¹) =
              (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ := by
            rw [Nat.factorial_succ]; push_cast; rw [mul_inv]; ring
          simp only [hm, ↓reduceIte, u, hfac, map_mul]; ring
        · simp [hm, u]
      have hord :
          ordBellPoly (n - 2) k (fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * u m) =
            algebraMap ℚ R ((k.factorial : ℚ) / ((n - 2).factorial : ℚ)) *
              Combinatorics.incompleteBellPoly (n - 2) k u := by
        rw [Combinatorics.incompleteBellPoly_def, ← mul_assoc, ← map_mul]
        have hd0 : ((n - 2).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
        have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [show ((k.factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            (((n - 2).factorial : ℚ) / (k.factorial : ℚ)) = 1 by field_simp, map_one, one_mul]
      have hcon := Combinatorics.incompleteBellPoly_congr_sub
        (x := u) (y := fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * aSym m) hk1 (by omega)
        fun m _ hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd (show m ≤ M by dsimp [M]; omega) h
      rw [hfun, ordBellPoly_pow_mul, ← map_ordBellPoly Polynomial.C, hord, hcon]
    rw [hpow_coeff]
    have hpoly_mul : ∀ p : R,
        (Polynomial.X * (Polynomial.X + 1)) ^ k *
            ((Polynomial.X + 1) ^ (n - 2) * Polynomial.C p) =
          Polynomial.X ^ k * (Polynomial.X + 1) ^ (n + k - 2) * Polynomial.C p := fun p ↦ by
      rw [mul_pow, mul_assoc (Polynomial.X ^ k), ← mul_assoc ((Polynomial.X + 1) ^ k),
        ← pow_add, show k + (n - 2) = n + k - 2 by omega]; ring
    rw [hpoly_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k ≤ 2 * k - 2) h),
      show 2 * k - 2 - k = k - 2 by omega, Polynomial.coeff_X_add_one_pow,
      Combinatorics.wardPoly_def]
    have hrat_eq : ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
          ((n + k - 2).choose (k - 2) : ℚ) * ((k.factorial : ℚ) / ((n - 2).factorial : ℚ)) =
        ((n - 2 + k).factorial : ℚ) / ((n - 2).factorial : ℚ) := by
      have hch : ((n + k - 2).choose (k - 2) : ℚ) * ((k - 2).factorial : ℚ) * (n.factorial : ℚ) =
          ((n + k - 2).factorial : ℚ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial (by omega : k - 2 ≤ n + k - 2)
        rw [show n + k - 2 - (k - 2) = n by omega] at hc; exact_mod_cast hc
      have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2 : ((k - 2).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
      have h3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h4 : ((n - 2).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
      rw [show n - 2 + k = n + k - 2 by omega]
      rw [show ((n + k - 2).choose (k - 2) : ℚ) =
          ((n + k - 2).factorial : ℚ) / (((k - 2).factorial : ℚ) * (n.factorial : ℚ)) by
        rw [eq_div_iff (mul_ne_zero h2 h3)]; linarith]
      field_simp
    rw [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, hrat_eq]

/-- Setting all vertex weights to `1` recovers the Ward number `W(n - 2, k)`. -/
theorem refinedCountingCoeff_const_one {n k : ℕ} (hn : 3 ≤ n) (hk : k ∈ Finset.Icc 1 (n - 2)) :
    refinedCountingCoeff (fun _ _ ↦ (1 : R)) n k = (Nat.wardNumber (n - 2) k : R) := by
  have h := refinedCountingCoeff_sym_eq_wardPoly (fun _ ↦ (1 : R)) hn hk
  rwa [Combinatorics.wardPoly_const_one] at h

/-- Constant-`1` specialization of the sum over `LeafLabeledDiagram n k` recovers
`W(n - 2, k)`. -/
theorem sum_leafLabeledDiagram_const_one {n k : ℕ} (hn : 3 ≤ n)
    (hk : k ∈ Finset.Icc 1 (n - 2)) :
    (∑ _d : LeafLabeledDiagram n k, (1 : R)) = (Nat.wardNumber (n - 2) k : R) := by
  have h := refinedCountingCoeff_eq_sum_leafLabeledDiagram (fun _ _ ↦ (1 : R)) hn hk
  have hw : ∀ d : LeafLabeledDiagram n k, diagramWeight (fun _ _ ↦ (1 : R)) d = 1 := fun d ↦
    Quotient.inductionOn d fun T ↦ by
      rw [diagramWeight_mk, treeVertexWeight_def]; exact Finset.prod_eq_one fun _ _ ↦ rfl
  simp_rw [hw] at h; rw [← h, refinedCountingCoeff_const_one hn hk]

end MainBridge

/-! ### 4. Table 4, Generating Functional (`counting.tex:910-912, 923-925`), `(6, 4)` Orbits -/

section TableAndGenerating

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma coeff_one_mul (P Q : Polynomial R) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

omit [Algebra ℚ R] in
private lemma coeff_two_mul (P Q : Polynomial R) :
    (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

private lemma algebraMap_rat_nat {q : ℚ} {n : ℕ} (h : q = n) :
    algebraMap ℚ R q = (n : R) := by rw [h, map_natCast]

private lemma coeff_q1_012 (a : ℕ → ℕ → R) :
    (qPoly a 1).coeff 0 = algebraMap ℚ R (2⁻¹ : ℚ) * a 3 1 ∧
    (qPoly a 1).coeff 1 = a 3 2 ∧
    (qPoly a 1).coeff 2 = algebraMap ℚ R (2⁻¹ : ℚ) * a 3 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_qPoly a 1 0 (by decide)]; norm_num [Nat.factorial]
  · rw [coeff_qPoly a 1 1 (by decide)]; norm_num [Nat.factorial]
  · rw [coeff_qPoly a 1 2 (by decide)]; norm_num [Nat.factorial]

private lemma coeff_two_q1_sq (a : ℕ → ℕ → R) :
    (qPoly a 1 ^ 2).coeff 0 = algebraMap ℚ R (4⁻¹ : ℚ) * a 3 1 ^ 2 ∧
    (qPoly a 1 ^ 2).coeff 1 = a 3 1 * a 3 2 ∧
    (qPoly a 1 ^ 2).coeff 2 = algebraMap ℚ R (2⁻¹ : ℚ) * a 3 1 * a 3 3 + a 3 2 ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := coeff_q1_012 a; rw [pow_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, h0]
    have hq : algebraMap ℚ R (2⁻¹ : ℚ) * algebraMap ℚ R (2⁻¹ : ℚ) = algebraMap ℚ R 4⁻¹ := by
      rw [← map_mul]; norm_num
    linear_combination a 3 1 ^ 2 * hq
  · rw [coeff_one_mul, h0, h1]
    have hq : algebraMap ℚ R (2⁻¹ : ℚ) + algebraMap ℚ R (2⁻¹ : ℚ) = 1 := by
      rw [← map_add]; norm_num
    linear_combination (a 3 1 * a 3 2) * hq
  · rw [coeff_two_mul, h0, h1, h2]
    have hq : algebraMap ℚ R (2⁻¹ : ℚ) * algebraMap ℚ R (2⁻¹ : ℚ) +
        algebraMap ℚ R (2⁻¹ : ℚ) * algebraMap ℚ R (2⁻¹ : ℚ) = algebraMap ℚ R 2⁻¹ := by
      rw [← map_mul, ← map_add]; norm_num
    linear_combination (a 3 1 * a 3 3) * hq

private lemma refinedCountingCoeff_sub_two (a : ℕ → ℕ → R) {n : ℕ} (hn : 4 ≤ n) :
    refinedCountingCoeff a n (n - 2) =
      algebraMap ℚ R ((n.factorial * (n - 4).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
        (qPoly a 1 ^ (n - 2)).coeff (n - 4) := by
  rw [refinedCountingCoeff_of_two_le a n (by omega : 2 ≤ n - 2),
    show n - (n - 2) - 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton]
  change algebraMap ℚ R _ * (((Polynomial.C (innerY a 1) * Polynomial.X ^ 1) ^ (n - 2)).coeff
    (n - 2)).coeff (2 * (n - 2) - 2) = _
  rw [innerY_eq_X_mul_qPoly, pow_one, mul_pow, ← Polynomial.C_pow, mul_pow,
    Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
    show 2 * (n - 2) - 2 - (n - 2) = n - 4 by omega, show n - 2 - 2 = n - 4 by omega]

/-- Table 4 entry `(n, k) = (4, 2)`: `refinedCountingCoeff a 4 2 = 3 * a 3 1 ^ 2`. -/
theorem refinedCountingCoeff_four_two (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 4 2 = 3 * a 3 1 ^ 2 := by
  rw [refinedCountingCoeff_sub_two a (by decide), show 4 - 2 = 2 by decide,
    show 4 - 4 = 0 by decide, (coeff_two_q1_sq a).1]
  have hq : algebraMap ℚ R ((Nat.factorial 4 * Nat.factorial 0 : ℚ) / Nat.factorial 2) *
      algebraMap ℚ R (4⁻¹ : ℚ) = 3 :=
    (map_mul _ _ _).symm.trans (algebraMap_rat_nat (by norm_num [Nat.factorial]))
  linear_combination (a 3 1 ^ 2) * hq

omit [Algebra ℚ R] in
private lemma coeff_sum_Icc_sq (f : ℕ → Polynomial R) (M m : ℕ) :
    ((∑ i ∈ Finset.Icc 1 M, Polynomial.C (f i) * Polynomial.X ^ i) ^ 2).coeff m =
      ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, if m = i + j then f i * f j else 0 := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum, show ∀ i j, Polynomial.C (f i) * Polynomial.X ^ i *
    (Polynomial.C (f j) * Polynomial.X ^ j) = Polynomial.C (f i * f j) * Polynomial.X ^ (i + j)
    from fun i j ↦ by simp only [map_mul]; ring,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

/-- Table 4 entry `(n, k) = (5, 2)`: `refinedCountingCoeff a 5 2 = 10 * a 4 1 * a 3 1`. -/
theorem refinedCountingCoeff_five_two (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 5 2 = 10 * a 4 1 * a 3 1 := by
  rw [refinedCountingCoeff_of_two_le a 5 le_rfl]
  change algebraMap ℚ R _ * (((∑ i ∈ Finset.Icc 1 2,
    Polynomial.C (innerY a i) * Polynomial.X ^ i) ^ 2).coeff 3).coeff 2 = _
  rw [coeff_sum_Icc_sq, show Finset.Icc 1 2 = {1, 2} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add,
    innerY_eq_X_mul_qPoly, show Polynomial.X * qPoly a 1 * (Polynomial.X * qPoly a 2) =
      Polynomial.X ^ 2 * (qPoly a 1 * qPoly a 2) by ring,
    show Polynomial.X * qPoly a 2 * (Polynomial.X * qPoly a 1) =
      Polynomial.X ^ 2 * (qPoly a 1 * qPoly a 2) by ring,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', le_rfl, Nat.sub_self,
    Polynomial.mul_coeff_zero, coeff_qPoly a 1 0 (by decide), coeff_qPoly a 2 0 (by decide)]
  norm_num [Nat.factorial]
  have hq : algebraMap ℚ R 60 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 6) +
      algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 6)) = 10 := by
    simpa only [map_mul, map_add, map_ofNat, Nat.cast_ofNat] using algebraMap_rat_nat (R := R)
      (by norm_num : (60 : ℚ) * ((1 / 2 : ℚ) * (1 / 6) + (1 / 2 : ℚ) * (1 / 6)) = 10)
  linear_combination (a 4 1 * a 3 1) * hq

/-- Table 4 entry `(n, k) = (5, 3)`: `refinedCountingCoeff a 5 3 = 15 * a 3 2 * a 3 1 ^ 2`. -/
theorem refinedCountingCoeff_five_three (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 5 3 = 15 * a 3 2 * a 3 1 ^ 2 := by
  rw [refinedCountingCoeff_sub_two a (by decide), show 5 - 2 = 3 by decide,
    show 5 - 4 = 1 by decide, pow_succ (qPoly a 1) 2, coeff_one_mul,
    (coeff_two_q1_sq a).1, (coeff_two_q1_sq a).2.1, (coeff_q1_012 a).1, (coeff_q1_012 a).2.1]
  have hq : algebraMap ℚ R ((Nat.factorial 5 * Nat.factorial 1 : ℚ) / Nat.factorial 3) *
      (algebraMap ℚ R (4⁻¹ : ℚ) + algebraMap ℚ R (2⁻¹ : ℚ)) = 15 := by
    rw [← map_add, ← map_mul]; exact algebraMap_rat_nat (by norm_num [Nat.factorial])
  linear_combination (a 3 2 * a 3 1 ^ 2) * hq

/-- Table 4 entry `(n, k) = (6, 2)`:
`refinedCountingCoeff a 6 2 = 10 * a 4 1 ^ 2 + 15 * a 5 1 * a 3 1`. -/
theorem refinedCountingCoeff_six_two (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 6 2 = 10 * a 4 1 ^ 2 + 15 * a 5 1 * a 3 1 := by
  rw [refinedCountingCoeff_of_two_le a 6 le_rfl]
  change algebraMap ℚ R _ * (((∑ i ∈ Finset.Icc 1 3,
    Polynomial.C (innerY a i) * Polynomial.X ^ i) ^ 2).coeff 4).coeff 2 = _
  rw [coeff_sum_Icc_sq, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.mem_insert, OfNat.one_ne_ofNat,
    or_self, not_false_eq_true, Finset.sum_singleton, show (2 : ℕ) ≠ 3 by decide, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, innerY_eq_X_mul_qPoly,
    show Polynomial.X * qPoly a 1 * (Polynomial.X * qPoly a 3) =
      Polynomial.X ^ 2 * (qPoly a 1 * qPoly a 3) by ring,
    show Polynomial.X * qPoly a 2 * (Polynomial.X * qPoly a 2) =
      Polynomial.X ^ 2 * (qPoly a 2 * qPoly a 2) by ring,
    show Polynomial.X * qPoly a 3 * (Polynomial.X * qPoly a 1) =
      Polynomial.X ^ 2 * (qPoly a 1 * qPoly a 3) by ring,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', le_rfl, Nat.sub_self,
    Polynomial.mul_coeff_zero, coeff_qPoly a 1 0 (by decide), coeff_qPoly a 2 0 (by decide),
    coeff_qPoly a 3 0 (by decide)]
  norm_num [Nat.factorial]
  have hqa : algebraMap ℚ R 360 * (algebraMap ℚ R (1 / 6) * algebraMap ℚ R (1 / 6)) = 10 := by
    simpa only [map_mul, map_ofNat, Nat.cast_ofNat] using algebraMap_rat_nat (R := R)
      (by norm_num : (360 : ℚ) * ((1 / 6 : ℚ) * (1 / 6)) = 10)
  have hqb : algebraMap ℚ R 360 * (algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 24) +
      algebraMap ℚ R (1 / 2) * algebraMap ℚ R (1 / 24)) = 15 := by
    simpa only [map_mul, map_add, map_ofNat, Nat.cast_ofNat] using algebraMap_rat_nat (R := R)
      (by norm_num : (360 : ℚ) * ((1 / 2 : ℚ) * (1 / 24) + (1 / 2 : ℚ) * (1 / 24)) = 15)
  linear_combination (a 4 1 ^ 2) * hqa + (a 5 1 * a 3 1) * hqb

/-- Table 4 entry `(n, k) = (6, 3)`:
`refinedCountingCoeff a 6 3 = 45 * a 4 2 * a 3 1 ^ 2 + 60 * a 4 1 * a 3 2 * a 3 1`. -/
theorem refinedCountingCoeff_six_three (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 6 3 =
      45 * a 4 2 * a 3 1 ^ 2 + 60 * a 4 1 * a 3 2 * a 3 1 := by
  rw [refinedCountingCoeff_of_two_le a 6 (by decide), show 6 - 3 - 1 = 2 by decide,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  change algebraMap ℚ R _ * (((Polynomial.C (innerY a 1) * Polynomial.X ^ 1 +
    Polynomial.C (innerY a 2) * Polynomial.X ^ 2) ^ 3).coeff (6 - 2)).coeff (2 * 3 - 2) = _
  simp_rw [innerY_eq_X_mul_qPoly, pow_one]
  have hcube : (Polynomial.C (Polynomial.X * qPoly a 1) * Polynomial.X +
      Polynomial.C (Polynomial.X * qPoly a 2) * Polynomial.X ^ 2) ^ 3 =
      Polynomial.C ((Polynomial.X * qPoly a 1) ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (Polynomial.X ^ 3 * (3 * (qPoly a 1 ^ 2 * qPoly a 2))) * Polynomial.X ^ 4 +
        Polynomial.C (3 * (Polynomial.X * qPoly a 1) * (Polynomial.X * qPoly a 2) ^ 2) *
          Polynomial.X ^ 5 +
        Polynomial.C ((Polynomial.X * qPoly a 2) ^ 3) * Polynomial.X ^ 6 := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [hcube, show 6 - 2 = 4 by decide]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; norm_num
  simp only [Polynomial.coeff_X_pow_mul', show 3 ≤ 4 by decide, ↓reduceIte,
    show 4 - 3 = 1 by decide, Polynomial.coeff_ofNat_mul, coeff_one_mul,
    (coeff_two_q1_sq a).1, (coeff_two_q1_sq a).2.1,
    coeff_qPoly a 2 0 (by decide), coeff_qPoly a 2 1 (by decide)]
  norm_num [Nat.factorial]
  have hqa : algebraMap ℚ R 120 *
      (3 * (algebraMap ℚ R (1 / 4) * algebraMap ℚ R (1 / 2))) = 45 := by
    simpa only [map_mul, map_ofNat, Nat.cast_ofNat] using
      algebraMap_rat_nat (R := R) (by norm_num : (120 : ℚ) * (3 * ((1 / 4 : ℚ) * (1 / 2))) = 45)
  have hqb : algebraMap ℚ R 120 * (3 * algebraMap ℚ R (1 / 6)) = 60 := by
    simpa only [map_mul, map_ofNat, Nat.cast_ofNat] using
      algebraMap_rat_nat (R := R) (by norm_num : (120 : ℚ) * (3 * (1 / 6 : ℚ)) = 60)
  linear_combination (a 4 2 * a 3 1 ^ 2) * hqa + (a 4 1 * a 3 2 * a 3 1) * hqb

/-- Table 4 entry `(n, k) = (6, 4)`:
`refinedCountingCoeff a 6 4 = 90 * a 3 2 ^ 2 * a 3 1 ^ 2 + 15 * a 3 3 * a 3 1 ^ 3`. -/
theorem refinedCountingCoeff_six_four (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 6 4 =
      90 * a 3 2 ^ 2 * a 3 1 ^ 2 + 15 * a 3 3 * a 3 1 ^ 3 := by
  rw [refinedCountingCoeff_sub_two a (by decide), show 6 - 2 = 4 by decide,
    show 6 - 4 = 2 by decide, show qPoly a 1 ^ 4 = qPoly a 1 ^ 2 * qPoly a 1 ^ 2 by ring,
    coeff_two_mul, (coeff_two_q1_sq a).1, (coeff_two_q1_sq a).2.1, (coeff_two_q1_sq a).2.2]
  have hqa : algebraMap ℚ R ((Nat.factorial 6 * Nat.factorial 2 : ℚ) / Nat.factorial 4) *
      (algebraMap ℚ R 4⁻¹ + algebraMap ℚ R 4⁻¹ + 1) = 90 := by
    rw [← map_add, ← map_one (algebraMap ℚ R), ← map_add, ← map_mul]
    exact algebraMap_rat_nat (by norm_num [Nat.factorial])
  have hqb : algebraMap ℚ R ((Nat.factorial 6 * Nat.factorial 2 : ℚ) / Nat.factorial 4) *
      (algebraMap ℚ R 4⁻¹ * algebraMap ℚ R 2⁻¹ + algebraMap ℚ R 4⁻¹ * algebraMap ℚ R 2⁻¹) =
      15 := by
    rw [← map_mul, ← map_add, ← map_mul]; exact algebraMap_rat_nat (by norm_num [Nat.factorial])
  linear_combination (a 3 2 ^ 2 * a 3 1 ^ 2) * hqa + (a 3 3 * a 3 1 ^ 3) * hqb

/-- Table 4 (`counting.tex:948-962`): all exact polynomial entries of `refinedCountingCoeff` for
`n = 2..6` and `k = 1..4`. -/
theorem refinedCountingCoeff_table4 (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 2 1 = a 2 0 ∧
    refinedCountingCoeff a 3 1 = a 3 0 ∧
    refinedCountingCoeff a 4 1 = a 4 0 ∧
    refinedCountingCoeff a 4 2 = 3 * a 3 1 ^ 2 ∧
    refinedCountingCoeff a 5 1 = a 5 0 ∧
    refinedCountingCoeff a 5 2 = 10 * a 4 1 * a 3 1 ∧
    refinedCountingCoeff a 5 3 = 15 * a 3 2 * a 3 1 ^ 2 ∧
    refinedCountingCoeff a 6 1 = a 6 0 ∧
    refinedCountingCoeff a 6 2 = 10 * a 4 1 ^ 2 + 15 * a 5 1 * a 3 1 ∧
    refinedCountingCoeff a 6 3 = 45 * a 4 2 * a 3 1 ^ 2 + 60 * a 4 1 * a 3 2 * a 3 1 ∧
    refinedCountingCoeff a 6 4 = 90 * a 3 2 ^ 2 * a 3 1 ^ 2 + 15 * a 3 3 * a 3 1 ^ 3 :=
  ⟨refinedCountingCoeff_one a 2, refinedCountingCoeff_one a 3, refinedCountingCoeff_one a 4,
   refinedCountingCoeff_four_two a, refinedCountingCoeff_one a 5, refinedCountingCoeff_five_two a,
   refinedCountingCoeff_five_three a, refinedCountingCoeff_one a 6,
   refinedCountingCoeff_six_two a, refinedCountingCoeff_six_three a,
   refinedCountingCoeff_six_four a⟩

open scoped PowerSeries in
/-- Explicit bivariate generating-polynomial form (`counting.tex:923-925`). -/
theorem wardPoly_sum_eq_coeff_wardGenSeries (a : ℕ → R) (n : ℕ) :
    ((n - 2).factorial : R) *
        PowerSeries.coeff (n - 2)
          (∑ k ∈ Finset.Icc 1 (n - 2),
            (((n + k - 2).choose k : ℕ) : R⟦X⟧) * (PowerSeries.wardGenSeries a) ^ k) =
      ∑ k ∈ Finset.Icc 1 (n - 2), Combinatorics.wardPoly (n - 2) k a := by
  by_cases hn : 3 ≤ n
  · rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcoeff := PowerSeries.coeff_inv_factorial_smul_wardGenSeries_pow (n - 2) k a
    rw [PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
      ← map_mul] at hcoeff
    have hns : ((((n + k - 2).choose k : ℕ) : R⟦X⟧) * (PowerSeries.wardGenSeries a) ^ k) =
        ((n + k - 2).choose k : R) • (PowerSeries.wardGenSeries a) ^ k := by
      rw [PowerSeries.smul_eq_C_mul, map_natCast]
    rw [hns, PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc, ← hcoeff]
    congr 1
    have hch : ((n - 2 + k).choose k : ℚ) * (k.factorial : ℚ) * ((n - 2).factorial : ℚ) =
        ((n - 2 + k).factorial : ℚ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - 2 + k)
      rw [show n - 2 + k - k = n - 2 by omega] at hc; exact_mod_cast hc
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((n - 2).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
    rw [show n + k - 2 = n - 2 + k by omega, ← map_natCast (algebraMap ℚ R) ((n - 2).factorial),
      ← map_natCast (algebraMap ℚ R) ((n - 2 + k).choose k), ← map_mul]
    congr 1; rw [← hch]; field_simp
  · rw [show n - 2 = 0 by omega]; simp

open scoped PowerSeries in
/-- Generating-series form of `counting.tex:923-925` directly matching `refinedCountingCoeff`
summed over `k = 1 .. n - 2`. -/
theorem refinedCountingCoeff_sym_sum_eq_coeff_wardGenSeries (a : ℕ → R) (n : ℕ) :
    ((n - 2).factorial : R) *
        PowerSeries.coeff (n - 2)
          (∑ k ∈ Finset.Icc 1 (n - 2),
            (((n + k - 2).choose k : ℕ) : R⟦X⟧) * (PowerSeries.wardGenSeries a) ^ k) =
      ∑ k ∈ Finset.Icc 1 (n - 2), refinedCountingCoeff (fun m _ ↦ a (m - 2)) n k := by
  rw [wardPoly_sum_eq_coeff_wardGenSeries]
  by_cases hn : 3 ≤ n
  · exact Finset.sum_congr rfl fun k hk ↦ (refinedCountingCoeff_sym_eq_wardPoly a hn hk).symm
  · rw [show n - 2 = 0 by omega]; simp

open scoped PowerSeries in
/-- Constant-`1` generating functional form (`counting.tex:910-912`). -/
theorem totalWardNumber_eq_coeff_wardGenSeries (n : ℕ) :
    ((n - 2).factorial : R) *
        PowerSeries.coeff (n - 2)
          (∑ k ∈ Finset.Icc 1 (n - 2),
            (((n + k - 2).choose k : ℕ) : R⟦X⟧) *
              (PowerSeries.wardGenSeries (fun _ ↦ (1 : R))) ^ k) =
      (Nat.totalWardNumber (n - 2) : R) := by
  rw [wardPoly_sum_eq_coeff_wardGenSeries, Nat.totalWardNumber_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Combinatorics.wardPoly_const_one (n - 2) k

/-- The `Equiv.Perm (Fin 6)`-orbits of `⟦snowflake6⟧` and `⟦caterpillar6⟧` in
`LeafLabeledDiagram 6 4` are disjoint. -/
theorem disjoint_orbit_snowflake6_caterpillar6 :
    Disjoint
      (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦snowflake6⟧ : LeafLabeledDiagram 6 4))
      (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4)) := by
  rw [Set.disjoint_left]; rintro d ⟨σ₁, rfl⟩ ⟨σ₂, h⟩
  change σ₂ • (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) = σ₁ • ⟦snowflake6⟧ at h
  have heq : (σ₂⁻¹ * σ₁) • (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) = ⟦caterpillar6⟧ := by
    rw [mul_smul, ← h, inv_smul_smul]
  rw [smul_leafLabeledDiagram_mk, LeafLabeledDiagram.mk_eq_iff] at heq
  obtain ⟨τ, hτ⟩ := heq
  exact isEmpty_iso_snowflake6_caterpillar6.false
    (((relabelExternalIso (σ₂⁻¹ * σ₁) snowflake6).symm.trans
      { toEquiv := Equiv.refl _, map_rel_iff' := fun {x y} ↦ by rw [hτ]; rfl }).trans
      (relabelInternalIso τ caterpillar6))

private lemma card_toFinset_orbit {G α : Type*} [Group G] [MulAction G α]
    (x : α) [Fintype (MulAction.orbit G x)] :
    (MulAction.orbit G x).toFinset.card = Fintype.card (MulAction.orbit G x) := by
  classical rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset)

/-- Orbit exhaustion for `(n, k) = (6, 4)`: the orbits of `⟦snowflake6⟧` (`15`) and
`⟦caterpillar6⟧` (`90`) exhaust `LeafLabeledDiagram 6 4` (`15 + 90 = 105 = W(4, 4)`). -/
theorem leafLabeledDiagram_six_four_mem_orbits (d : LeafLabeledDiagram 6 4) :
    d ∈ MulAction.orbit (Equiv.Perm (Fin 6)) (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) ∨
      d ∈ MulAction.orbit (Equiv.Perm (Fin 6)) (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) := by
  classical
  let O₁ :=
    (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦snowflake6⟧ : LeafLabeledDiagram 6 4)).toFinset
  let O₂ :=
    (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4)).toFinset
  have hunion : (O₁ ∪ O₂).card = (Finset.univ : Finset (LeafLabeledDiagram 6 4)).card := by
    rw [Finset.card_union_of_disjoint
        (Set.disjoint_toFinset.mpr disjoint_orbit_snowflake6_caterpillar6),
      card_toFinset_orbit, card_orbit_snowflake6, card_toFinset_orbit, card_orbit_caterpillar6,
      Finset.card_univ, table2_leafLabeledDiagram_entries.2.2.2.2.2]
  have hmem : d ∈ O₁ ∪ O₂ := (Finset.eq_univ_of_card (O₁ ∪ O₂) hunion) ▸ Finset.mem_univ d
  simpa only [O₁, O₂, Set.mem_toFinset] using Finset.mem_union.mp hmem

omit [Algebra ℚ R] in
/-- Orbit sum decomposition at `(n, k) = (6, 4)`:
`∑ d : LeafLabeledDiagram 6 4, diagramWeight a d =`
`15 * diagramWeight a ⟦snowflake6⟧ + 90 * diagramWeight a ⟦caterpillar6⟧`. -/
theorem sum_leafLabeledDiagram_six_four_eq (a : ℕ → ℕ → R) :
    (∑ d : LeafLabeledDiagram 6 4, diagramWeight a d) =
      15 * diagramWeight a (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) +
        90 * diagramWeight a (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) := by
  classical
  let O₁ :=
    (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦snowflake6⟧ : LeafLabeledDiagram 6 4)).toFinset
  let O₂ :=
    (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4)).toFinset
  have hsum_orb : ∀ (T : TreeFeynmanGraph 6 4),
      ∑ d ∈ (MulAction.orbit (Equiv.Perm (Fin 6)) (⟦T⟧ : LeafLabeledDiagram 6 4)).toFinset,
          diagramWeight a d =
        (Fintype.card (MulAction.orbit (Equiv.Perm (Fin 6))
          (⟦T⟧ : LeafLabeledDiagram 6 4)) : R) *
          diagramWeight a (⟦T⟧ : LeafLabeledDiagram 6 4) := fun T ↦ by
    have hconst : ∀ d ∈ (MulAction.orbit (Equiv.Perm (Fin 6))
        (⟦T⟧ : LeafLabeledDiagram 6 4)).toFinset,
        diagramWeight a d = diagramWeight a (⟦T⟧ : LeafLabeledDiagram 6 4) := fun d hd ↦ by
      obtain ⟨σ, rfl⟩ := Set.mem_toFinset.mp hd; exact diagramWeight_smul a σ ⟦T⟧
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_toFinset_orbit, nsmul_eq_mul]
  have huniv : O₁ ∪ O₂ = Finset.univ := by
    ext d; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true, O₁, O₂]
    exact leafLabeledDiagram_six_four_mem_orbits d
  rw [← huniv,
    Finset.sum_union (Set.disjoint_toFinset.mpr disjoint_orbit_snowflake6_caterpillar6),
    hsum_orb snowflake6, hsum_orb caterpillar6, card_orbit_snowflake6, card_orbit_caterpillar6]
  norm_num

/-- Explicit orbit bridge at `(n, k) = (6, 4)` (`counting.tex:937-940, 944`, Table 4):
`refinedCountingCoeff a 6 4` equals
`15 * diagramWeight a ⟦snowflake6⟧ + 90 * diagramWeight a ⟦caterpillar6⟧`. -/
theorem refinedCountingCoeff_six_four_eq_orbits (a : ℕ → ℕ → R) :
    refinedCountingCoeff a 6 4 =
      15 * diagramWeight a (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) +
        90 * diagramWeight a (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) := by
  rw [refinedCountingCoeff_eq_sum_leafLabeledDiagram a (by decide)
    (Finset.mem_Icc.mpr ⟨by decide, by decide⟩), sum_leafLabeledDiagram_six_four_eq]

private def hasSnowProfile (T : TreeFeynmanGraph 6 4) : Prop :=
  ∃ u : Fin 4, T.internalNeighborCount (.inr u) = 3

private lemma treeVertexWeight_of_six_four {S : Type*} [CommRing S] (b : ℕ → ℕ → S)
    (T : TreeFeynmanGraph 6 4) :
    (hasSnowProfile T → treeVertexWeight b T = b 3 3 * b 3 1 ^ 3) ∧
      (¬ hasSnowProfile T → treeVertexWeight b T = b 3 2 ^ 2 * b 3 1 ^ 2) := by
  classical
  have hhom := (isHomogeneousValence_iff 3 T).mp
    (isHomogeneousValence_three_of_add_two (by decide) T)
  let f : Fin 4 → ℕ := fun u ↦ T.internalNeighborCount (.inr u)
  have hf_ge : ∀ u : Fin 4, 1 ≤ f u := one_le_internalNeighborCount_inr T (by decide)
  have hf_le : ∀ u : Fin 4, f u ≤ 3 := fun u ↦ by
    have hle := internalNeighborCount_le_degree T (by decide) u
    rw [SimpleGraph.ncard_neighborSet, hhom u] at hle; exact hle
  have hf_sum : f 0 + f 1 + f 2 + f 3 = 6 := by
    have hs := sum_internalNeighborCount_inr T (by decide)
    rw [Fin.sum_univ_four] at hs; exact hs
  have hval : treeVertexWeight b T = b 3 (f 0) * b 3 (f 1) * b 3 (f 2) * b 3 (f 3) := by
    rw [treeVertexWeight_eq, Fin.prod_univ_four, hhom 0, hhom 1, hhom 2, hhom 3]
  have h0 := hf_ge 0; have h1 := hf_ge 1; have h2 := hf_ge 2; have h3 := hf_ge 3
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hno ↦ ?_⟩
  · rw [hval]; fin_cases u
    · change f 0 = 3 at hu
      rw [hu, show f 1 = 1 by omega, show f 2 = 1 by omega, show f 3 = 1 by omega]; ring
    · change f 1 = 3 at hu
      rw [hu, show f 0 = 1 by omega, show f 2 = 1 by omega, show f 3 = 1 by omega]; ring
    · change f 2 = 3 at hu
      rw [hu, show f 0 = 1 by omega, show f 1 = 1 by omega, show f 3 = 1 by omega]; ring
    · change f 3 = 3 at hu
      rw [hu, show f 0 = 1 by omega, show f 1 = 1 by omega, show f 2 = 1 by omega]; ring
  · have hf_le2 : ∀ u : Fin 4, f u ≤ 2 := fun u ↦ by
      have := hf_le u; have hne : f u ≠ 3 := fun h ↦ hno ⟨u, h⟩; omega
    have g0 := hf_le2 0; have g1 := hf_le2 1; have g2 := hf_le2 2; have g3 := hf_le2 3
    rw [hval]
    rcases (by omega : f 0 = 1 ∨ f 0 = 2) with e0 | e0 <;>
      rcases (by omega : f 1 = 1 ∨ f 1 = 2) with e1 | e1 <;>
      rcases (by omega : f 2 = 1 ∨ f 2 = 2) with e2 | e2 <;>
      rcases (by omega : f 3 = 1 ∨ f 3 = 2) with e3 | e3 <;>
      first | omega | (rw [e0, e1, e2, e3]; ring)

private lemma six_four_profiles :
    hasSnowProfile snowflake6 ∧ ¬ hasSnowProfile caterpillar6 := by
  classical
  let a₀ : ℕ → ℕ → ℚ := fun _ l ↦ if l = 2 then 0 else 1
  have hw : ∀ T, diagramWeight a₀ (⟦T⟧ : LeafLabeledDiagram 6 4) =
      if hasSnowProfile T then 1 else 0 := fun T ↦ by
    by_cases h : hasSnowProfile T <;>
      simp [diagramWeight_mk, (treeVertexWeight_of_six_four a₀ T).1,
        (treeVertexWeight_of_six_four a₀ T).2, h, a₀]
  have h15 : 15 * diagramWeight a₀ (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) +
      90 * diagramWeight a₀ (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) = 15 := by
    rw [← refinedCountingCoeff_six_four_eq_orbits a₀, refinedCountingCoeff_six_four a₀]
    norm_num [a₀]
  rw [hw snowflake6, hw caterpillar6] at h15
  split_ifs at h15 with hs hc <;> norm_num at h15
  exact ⟨hs, hc⟩

omit [Algebra ℚ R] in
/-- Weight of the 6-point snowflake diagram `snowflake6` equals `a 3 3 * a 3 1 ^ 3`
(`counting.tex:821-854, 944`). -/
theorem diagramWeight_snowflake6 (a : ℕ → ℕ → R) :
    diagramWeight a (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) = a 3 3 * a 3 1 ^ 3 := by
  rw [diagramWeight_mk]; exact (treeVertexWeight_of_six_four a snowflake6).1 six_four_profiles.1

omit [Algebra ℚ R] in
/-- Weight of the 6-point caterpillar diagram `caterpillar6` equals `a 3 2 ^ 2 * a 3 1 ^ 2`
(`counting.tex:856-890, 944`). -/
theorem diagramWeight_caterpillar6 (a : ℕ → ℕ → R) :
    diagramWeight a (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) = a 3 2 ^ 2 * a 3 1 ^ 2 := by
  rw [diagramWeight_mk]; exact (treeVertexWeight_of_six_four a caterpillar6).2 six_four_profiles.2

/-- Non-vacuity and separation witness on `ℚ` for the Section 3.4 combinatorial bridge. -/
theorem exists_refinedCountingBridge_witness :
    ∃ (a : ℕ → ℕ → ℚ) (aSym : ℕ → ℚ),
      refinedCountingCoeff a 4 2 = ∑ d : LeafLabeledDiagram 4 2, diagramWeight a d ∧
      refinedCountingCoeff a 6 4 = 120 ∧
      diagramWeight a (⟦snowflake6⟧ : LeafLabeledDiagram 6 4) = 2 ∧
      diagramWeight a (⟦caterpillar6⟧ : LeafLabeledDiagram 6 4) = 1 ∧
      refinedCountingCoeff (fun m _ ↦ aSym (m - 2)) 5 3 =
        Combinatorics.wardPoly 3 3 aSym := by
  refine ⟨fun _ l ↦ if l = 3 then (2 : ℚ) else 1, fun m ↦ (m : ℚ), ?_, ?_, ?_, ?_, ?_⟩
  · exact refinedCountingCoeff_eq_sum_leafLabeledDiagram _ (by decide)
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  · rw [refinedCountingCoeff_six_four]; norm_num
  · rw [diagramWeight_snowflake6]; norm_num
  · rw [diagramWeight_caterpillar6]; norm_num
  · exact refinedCountingCoeff_sym_eq_wardPoly _ (by decide)
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)

end TableAndGenerating

end Papers.arxiv_2510_24866
