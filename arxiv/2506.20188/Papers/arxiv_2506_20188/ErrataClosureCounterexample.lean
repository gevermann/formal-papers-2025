module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.ErrataClosureSetup

/-!
# Refutation of Closure Functional Equivalence Implying Dual-Span Equality or Variant Status

This module formalizes the genuine-carrier counterexamples to  of
`arXiv:2506.20188` under standard Lean axioms. For `closureEquivElemA` and `closureEquivElemB` on
`triangleCell` and `trianglePolySpace 2` (which satisfy all standing Section 2 assumptions by
`ErrataClosureSymmetry.lean`), we prove:

1. Equal per-entity DOF counts (`card_entityDofIndices_closureEquivElem_eq`) and equivalent closure
   functional sets (`AreEquivalentSameEntity`) on every sub-entity `e : TriangleEntity`
   (`areEquivalentSameEntity_closure_closureEquivElem`), via `LinearMap.id` on edges.
2. Yet their closure DOF dual spans and uncontrolled trace spaces on `.e0` are distinct
   (`closureDofSpan_e0_closureEquivElem_ne`, `uncontrolledTrace_e0_closureEquivElem_ne`), refuting
   the paper's proof step.
3. Moreover, their `.f0`-entity functional sets are not equivalent
   (`not_areEquivalentSameEntity_f0_closureEquivElem`), even under arbitrary scalar `L²` Piola or
   affine-pushforward symmetries (`not_exists_f0_smul_idPushforward_kronecker`,
   `not_exists_f0_l2PiolaPushforward_kronecker`), so `¬ IsVariant`, `¬ IsVariantDual`, and
   `¬ verifySameCellVariant` hold.

## Main declarations

* `Papers.arxiv_2506_20188.card_entityDofIndices_closureEquivElem_eq`,
  `Papers.arxiv_2506_20188.areEquivalentSameEntity_closure_edge_id_closureEquivElem`,
  `Papers.arxiv_2506_20188.areEquivalentSameEntity_closure_closureEquivElem`.
* `Papers.arxiv_2506_20188.closureDofSpan_e0_closureEquivElem_ne`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_e0_closureEquivElem_ne`,
  `Papers.arxiv_2506_20188.not_areEquivalentSameEntity_f0_closureEquivElem`,
  `Papers.arxiv_2506_20188.not_isVariantDual_closureEquivElem`,
  `Papers.arxiv_2506_20188.not_isVariant_closureEquivElem`,
  `Papers.arxiv_2506_20188.not_verifySameCellVariant_closureEquivElem`.
* `Papers.arxiv_2506_20188.not_exists_f0_smul_idPushforward_kronecker`,
  `Papers.arxiv_2506_20188.not_exists_f0_l2PiolaPushforward_kronecker`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  (lines 1820–1866): refutation of the proof step (line 1857) and lemma
    statement (lines 1827–1829).

## Formalization Notes

*  (`main.tex` lines 1820–1866 of `arXiv:2506.20188`): equivalence of closure
  functional sets `L|_{cl(E)}` and `L̃|_{cl(E)}` on every sub-entity `E` does not imply
  `span(L|_{cl(E)}) = span(L̃|_{cl(E)})` or equivalence of `L|_E` and `L̃|_E`.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### Closure Equivalence vs. Distinct Dual Spans and Non-Variant Status -/

section ClosureEquivalenceRefutation

/-- `closureEquivElemA` and `closureEquivElemB` assign the exact same number of DOFs to every
sub-entity `e : TriangleEntity`. -/
theorem card_entityDofIndices_closureEquivElem_eq (e : TriangleEntity) :
    (closureEquivElemA.dual.entityDofIndices e).card =
      (closureEquivElemB.dual.entityDofIndices e).card := by
  let e' : triangleCell.Entity := e
  change (closureEquivDualA.entityDofIndices e').card = (closureEquivDualB.entityDofIndices e').card
  rcases entityDofs_of_six closureEquivDualA closureEquivDualA_dim (fun _ ↦ rfl) with
    ⟨⟨a0, a1, a2⟩, ⟨ae0, ae1, ae2⟩, af0⟩
  rcases entityDofs_of_six closureEquivDualB closureEquivDualB_dim (fun _ ↦ rfl) with
    ⟨⟨b0, b1, b2⟩, ⟨be0, be1, be2⟩, bf0⟩
  cases e
  · change (closureEquivDualA.entityDofIndices (.v0 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.v0 : triangleCell.Entity)).card
    rw [a0, b0]; rfl
  · change (closureEquivDualA.entityDofIndices (.v1 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.v1 : triangleCell.Entity)).card
    rw [a1, b1]; rfl
  · change (closureEquivDualA.entityDofIndices (.v2 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.v2 : triangleCell.Entity)).card
    rw [a2, b2]; rfl
  · change (closureEquivDualA.entityDofIndices (.e0 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.e0 : triangleCell.Entity)).card
    rw [ae0, be0, Finset.card_singleton, Finset.card_singleton]
  · change (closureEquivDualA.entityDofIndices (.e1 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.e1 : triangleCell.Entity)).card
    rw [ae1, be1, Finset.card_singleton, Finset.card_singleton]
  · change (closureEquivDualA.entityDofIndices (.e2 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.e2 : triangleCell.Entity)).card
    rw [ae2, be2, Finset.card_singleton, Finset.card_singleton]
  · change (closureEquivDualA.entityDofIndices (.f0 : triangleCell.Entity)).card =
      (closureEquivDualB.entityDofIndices (.f0 : triangleCell.Entity)).card
    rw [af0, bf0, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton,
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

/-- On every edge `e` of `triangleCell`, the closure functional sets of `closureEquivElemA` and
`closureEquivElemB` are equivalent via the identity linear map `LinearMap.id`. -/
theorem areEquivalentSameEntity_closure_edge_id_closureEquivElem {e : TriangleEntity}
    (he : triangleCell.IsEdge e) :
    ∃ eqv : closureEquivElemA.dual.closureDofIndices e ≃
        closureEquivElemB.dual.closureDofIndices e,
      ∀ i j : closureEquivElemA.dual.closureDofIndices e,
        closureEquivElemB.dual.dofs (eqv i).1
          (LinearMap.id (R := ℝ)
            (⟨closureEquivElemA.dual.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩ :
              Submodule.span ℝ
                (Set.range fun m : closureEquivElemA.dual.closureDofIndices e ↦
                  closureEquivElemA.dual.basisFun m.1))).1 =
          if i = j then 1 else 0 := by
  let e' : triangleCell.Entity := e
  change ∃ eqv : closureEquivDualA.closureDofIndices e' ≃ closureEquivDualB.closureDofIndices e',
    ∀ i j : closureEquivDualA.closureDofIndices e',
      closureEquivDualB.dofs (eqv i).1
        (LinearMap.id (R := ℝ)
          (⟨closureEquivDualA.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩ :
            Submodule.span ℝ
              (Set.range fun m : closureEquivDualA.closureDofIndices e' ↦
                closureEquivDualA.basisFun m.1))).1 =
        if i = j then 1 else 0
  rcases closureDofs_of_six closureEquivDualA closureEquivDualA_dim (fun _ ↦ rfl) with
    ⟨_, ⟨hce0A, hce1A, hce2A⟩, _⟩
  rcases closureDofs_of_six closureEquivDualB closureEquivDualB_dim (fun _ ↦ rfl) with
    ⟨_, ⟨hce0B, hce1B, hce2B⟩, _⟩
  have hedge_id {e'' : triangleCell.Entity} {k : Fin 6}
      (hIA : closureEquivDualA.closureDofIndices e'' = {Fin.cast closureEquivDualA_dim.symm k})
      (hIB : closureEquivDualB.closureDofIndices e'' = {Fin.cast closureEquivDualB_dim.symm k})
      (hval : closureEquivDofB k (closureEquivShapeA k) = 1) :
      ∃ eqv : closureEquivDualA.closureDofIndices e'' ≃ closureEquivDualB.closureDofIndices e'',
        ∀ i j : closureEquivDualA.closureDofIndices e'',
          closureEquivDualB.dofs (eqv i).1
            (LinearMap.id (R := ℝ)
              (⟨closureEquivDualA.basisFun j.1, Submodule.subset_span ⟨j, rfl⟩⟩ :
                Submodule.span ℝ
                  (Set.range fun m : closureEquivDualA.closureDofIndices e'' ↦
                    closureEquivDualA.basisFun m.1))).1 =
            if i = j then 1 else 0 := by
    let eqv : closureEquivDualA.closureDofIndices e'' ≃ closureEquivDualB.closureDofIndices e'' :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hIA, hIB, Finset.card_singleton])
    refine ⟨eqv, fun i j ↦ ?_⟩
    have hiA : i.1 = Fin.cast closureEquivDualA_dim.symm k :=
      Finset.mem_singleton.mp (by rw [← hIA]; exact i.2)
    have hjA : j.1 = Fin.cast closureEquivDualA_dim.symm k :=
      Finset.mem_singleton.mp (by rw [← hIA]; exact j.2)
    have hij : i = j := Subtype.ext (hiA.trans hjA.symm)
    have heqv : (eqv i).1 = Fin.cast closureEquivDualB_dim.symm k :=
      Finset.mem_singleton.mp (by rw [← hIB]; exact (eqv i).2)
    subst hij; simp only [LinearMap.id_apply, ↓reduceIte, heqv]
    change closureEquivDofB k (closureEquivDualA.basisFun i.1).1 = 1
    rw [closureEquivDualA_basisFun_val, hiA]; exact hval
  have he' : triangleEntityDim e = 1 := he
  cases e
  · rw [triangleEntityDim_v0] at he'; omega
  · rw [triangleEntityDim_v1] at he'; omega
  · rw [triangleEntityDim_v2] at he'; omega
  · exact hedge_id hce0A hce0B (by norm_num [closureEquivDofB_def, closureEquivShapeA_def])
  · exact hedge_id hce1A hce1B (by norm_num [closureEquivDofB_def, closureEquivShapeA_def])
  · exact hedge_id hce2A hce2B (by norm_num [closureEquivDofB_def, closureEquivShapeA_def])
  · rw [triangleEntityDim_f0] at he'; omega

/-- On EVERY sub-entity `e : TriangleEntity`, the closure functional sets of `closureEquivElemA`
and `closureEquivElemB` are equivalent (`AreEquivalentSameEntity`). -/
theorem areEquivalentSameEntity_closure_closureEquivElem (e : TriangleEntity) :
    AreEquivalentSameEntity closureEquivElemA.dual closureEquivElemB.dual
      (closureEquivElemA.dual.closureDofIndices e)
      (closureEquivElemB.dual.closureDofIndices e) := by
  let e' : triangleCell.Entity := e
  change AreEquivalentSameEntity closureEquivDualA closureEquivDualB
    (closureEquivDualA.closureDofIndices e') (closureEquivDualB.closureDofIndices e')
  rcases closureDofs_of_six closureEquivDualA closureEquivDualA_dim (fun _ ↦ rfl) with
    ⟨⟨hcv0A, hcv1A, hcv2A⟩, _, hcf0A⟩
  rcases closureDofs_of_six closureEquivDualB closureEquivDualB_dim (fun _ ↦ rfl) with
    ⟨⟨hcv0B, hcv1B, hcv2B⟩, _, hcf0B⟩
  have hempty {e'' : triangleCell.Entity}
      (h0A : closureEquivDualA.closureDofIndices e'' = ∅)
      (h0B : closureEquivDualB.closureDofIndices e'' = ∅) :
      AreEquivalentSameEntity closureEquivDualA closureEquivDualB
        (closureEquivDualA.closureDofIndices e'') (closureEquivDualB.closureDofIndices e'') :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe, h0A, h0B, Finset.card_empty]),
      LinearMap.id, fun i ↦ False.elim (Finset.notMem_empty i.1 (by rw [← h0A]; exact i.2))⟩
  cases e
  · exact hempty hcv0A hcv0B
  · exact hempty hcv1A hcv1B
  · exact hempty hcv2A hcv2B
  · obtain ⟨eqv, h⟩ := areEquivalentSameEntity_closure_edge_id_closureEquivElem (e := .e0) rfl
    exact ⟨eqv, LinearMap.id, h⟩
  · obtain ⟨eqv, h⟩ := areEquivalentSameEntity_closure_edge_id_closureEquivElem (e := .e1) rfl
    exact ⟨eqv, LinearMap.id, h⟩
  · obtain ⟨eqv, h⟩ := areEquivalentSameEntity_closure_edge_id_closureEquivElem (e := .e2) rfl
    exact ⟨eqv, LinearMap.id, h⟩
  · apply areEquivalentSameEntity_of_span_eq
    have hf0A : closureEquivDualA.closureDofIndices (.f0 : triangleCell.Entity) = Finset.univ :=
      hcf0A
    have hf0B : closureEquivDualB.closureDofIndices (.f0 : triangleCell.Entity) = Finset.univ :=
      hcf0B
    change Submodule.span ℝ
        (closureEquivDualA.dofs ''
          (closureEquivDualA.closureDofIndices (.f0 : triangleCell.Entity) :
            Set (Fin closureEquivDualA.dim))) =
      Submodule.span ℝ
        (closureEquivDualB.dofs ''
          (closureEquivDualB.closureDofIndices (.f0 : triangleCell.Entity) :
            Set (Fin closureEquivDualB.dim)))
    rw [hf0A, hf0B, Finset.coe_univ, Set.image_univ, Finset.coe_univ, Set.image_univ,
      closureEquivDualA.span_range_dofs, closureEquivDualB.span_range_dofs]

/-- **Proof-step refutation**: on edge `.e0`, the closure DOF dual spans of `closureEquivElemA` and
`closureEquivElemB` are distinct despite their closure functional sets being equivalent. -/
theorem closureDofSpan_e0_closureEquivElem_ne :
    closureEquivElemA.dual.closureDofSpan .e0 ≠ closureEquivElemB.dual.closureDofSpan .e0 := by
  change closureEquivDualA.closureDofSpan (.e0 : triangleCell.Entity) ≠
    closureEquivDualB.closureDofSpan (.e0 : triangleCell.Entity)
  intro hspan
  rcases closureDofs_of_six closureEquivDualA closureEquivDualA_dim (fun _ ↦ rfl) with
    ⟨_, ⟨hce0A, _, _⟩, _⟩
  rcases closureDofs_of_six closureEquivDualB closureEquivDualB_dim (fun _ ↦ rfl) with
    ⟨_, ⟨hce0B, _, _⟩, _⟩
  let p := closureEquivDualA.basisFun (Fin.cast closureEquivDualA_dim.symm 4)
  have hpA : ∀ i ∈ closureEquivDualA.closureDofIndices (.e0 : triangleCell.Entity),
      closureEquivDualA.dofs i p = 0 := fun i hi ↦ by
    have hi' : i = Fin.cast closureEquivDualA_dim.symm 0 :=
      Finset.mem_singleton.mp (by rw [← hce0A]; exact hi)
    rw [hi', CiarletDualBasis.dofs_basisFun]; simp [Fin.ext_iff]
  have hp_ann : ∀ φ ∈ closureEquivDualB.closureDofSpan (.e0 : triangleCell.Entity), φ p = 0 := by
    rw [← hspan]
    exact (forall_closureDofIndices_eq_zero_iff closureEquivDualA
      (.e0 : triangleCell.Entity) p).mp hpA
  let i0B : Fin closureEquivDualB.dim := Fin.cast closureEquivDualB_dim.symm 0
  have h0B : i0B ∈ closureEquivDualB.closureDofIndices (.e0 : triangleCell.Entity) := by
    rw [hce0B]; simp [i0B]
  have hdof0 : closureEquivDualB.dofs i0B p = 0 :=
    hp_ann _ (Submodule.subset_span ⟨i0B, h0B, rfl⟩)
  have hval : closureEquivDualB.dofs i0B p = 1 / 4 := by
    change closureEquivDofB 0 (closureEquivDualA.basisFun _).1 = 1 / 4
    rw [closureEquivDualA_basisFun_val]
    norm_num [closureEquivDofB_def, closureEquivShapeA_def]
  linarith

/-- On edge `.e0`, `closureEquivElemA` and `closureEquivElemB` have distinct uncontrolled trace
spaces. -/
theorem uncontrolledTrace_e0_closureEquivElem_ne :
    uncontrolledTrace closureEquivElemA.dual .e0 ≠
      uncontrolledTrace closureEquivElemB.dual .e0 :=
  mt (uncontrolledTrace_eq_iff_closureDofSpan_eq
    closureEquivElemA.dual closureEquivElemB.dual .e0).mp closureDofSpan_e0_closureEquivElem_ne

private lemma closureEquivElemA_f0_dofs : closureEquivElemA.dual.entityDofIndices .f0 =
    {Fin.cast closureEquivElemA_dual_dim.symm 3, Fin.cast closureEquivElemA_dual_dim.symm 4,
     Fin.cast closureEquivElemA_dual_dim.symm 5} :=
  (entityDofs_of_six closureEquivElemA.dual closureEquivElemA_dual_dim (fun _ ↦ rfl)).2.2

private lemma closureEquivElemB_f0_dofs : closureEquivElemB.dual.entityDofIndices .f0 =
    {Fin.cast closureEquivElemB_dual_dim.symm 3, Fin.cast closureEquivElemB_dual_dim.symm 4,
     Fin.cast closureEquivElemB_dual_dim.symm 5} :=
  (entityDofs_of_six closureEquivElemB.dual closureEquivElemB_dual_dim (fun _ ↦ rfl)).2.2

private lemma dofB_f0_eq_zero_of_vanish_midpoints {i : Fin closureEquivElemB.dual.dim}
    (hi : i ∈ closureEquivElemB.dual.entityDofIndices .f0) (p : trianglePolySpace 2)
    (hm0 : p.1 ![1 / 2, 1 / 2] = 0) (hm1 : p.1 ![0, 1 / 2] = 0) (hm2 : p.1 ![1 / 2, 0] = 0) :
    closureEquivElemB.dual.dofs i p = 0 := by
  rw [closureEquivElemB_f0_dofs] at hi
  let k : Fin 6 := Fin.cast closureEquivElemB_dual_dim i
  have hmem : k = 3 ∨ k = 4 ∨ k = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast] at hi
    simp only [k, Fin.ext_iff, Fin.val_cast]; exact hi
  change closureEquivDofB k p.1 = 0
  rcases hmem with hk | hk | hk <;> rw [hk] <;> first | exact hm0 | exact hm1 | exact hm2

private lemma f0_spanA_vanishes_at_midpoints
    (p : Submodule.span ℝ (Set.range fun j : closureEquivElemA.dual.entityDofIndices .f0 ↦
      closureEquivElemA.dual.basisFun j.1)) :
    p.1.1 ![1 / 2, 1 / 2] = 0 ∧ p.1.1 ![0, 1 / 2] = 0 ∧ p.1.1 ![1 / 2, 0] = 0 := by
  refine Submodule.span_induction (p := fun q _ ↦
      q.1 ![1 / 2, 1 / 2] = 0 ∧ q.1 ![0, 1 / 2] = 0 ∧ q.1 ![1 / 2, 0] = 0)
    ?_ ⟨rfl, rfl, rfl⟩
    (fun x y _ _ hx hy ↦ ⟨by change x.1 _ + y.1 _ = 0; rw [hx.1, hy.1, add_zero],
      by change x.1 _ + y.1 _ = 0; rw [hx.2.1, hy.2.1, add_zero],
      by change x.1 _ + y.1 _ = 0; rw [hx.2.2, hy.2.2, add_zero]⟩)
    (fun c x _ hx ↦ ⟨by change c * x.1 _ = 0; rw [hx.1, mul_zero],
      by change c * x.1 _ = 0; rw [hx.2.1, mul_zero],
      by change c * x.1 _ = 0; rw [hx.2.2, mul_zero]⟩) p.2
  rintro _ ⟨⟨idx, hidx⟩, rfl⟩
  rw [closureEquivElemA_f0_dofs] at hidx
  let k : Fin 6 := Fin.cast closureEquivElemA_dual_dim idx
  have hmem : k = 3 ∨ k = 4 ∨ k = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast] at hidx
    simp only [k, Fin.ext_iff, Fin.val_cast]; exact hidx
  rw [closureEquivElemA_basisFun_val]
  change closureEquivShapeA k ![1 / 2, 1 / 2] = 0 ∧
    closureEquivShapeA k ![0, 1 / 2] = 0 ∧ closureEquivShapeA k ![1 / 2, 0] = 0
  rcases hmem with hk | hk | hk <;> rw [hk] <;> norm_num [closureEquivShapeA_def]

/-- **Conclusion refutation**: on the interior face `.f0`, the functional sets of
`closureEquivElemA` and `closureEquivElemB` are NOT equivalent. -/
theorem not_areEquivalentSameEntity_f0_closureEquivElem :
    ¬ AreEquivalentSameEntity closureEquivElemA.dual closureEquivElemB.dual
        (closureEquivElemA.dual.entityDofIndices .f0)
        (closureEquivElemB.dual.entityDofIndices .f0) := by
  rintro ⟨eqv, F, hF⟩
  let jidx : Fin closureEquivElemA.dual.dim := Fin.cast closureEquivElemA_dual_dim.symm 3
  have h3 : jidx ∈ closureEquivElemA.dual.entityDofIndices .f0 := by
    rw [closureEquivElemA_f0_dofs]; exact Finset.mem_insert_self _ _
  let j₀ : closureEquivElemA.dual.entityDofIndices .f0 := ⟨jidx, h3⟩
  have h1 := hF j₀ j₀; simp only [↓reduceIte] at h1
  let q := F ⟨closureEquivElemA.dual.basisFun j₀.1, Submodule.subset_span ⟨j₀, rfl⟩⟩
  rcases f0_spanA_vanishes_at_midpoints q with ⟨hm0, hm1, hm2⟩
  exact one_ne_zero (h1.symm.trans (dofB_f0_eq_zero_of_vanish_midpoints (eqv j₀).2 q.1 hm0 hm1 hm2))

/-- `closureEquivElemA.dual` and `closureEquivElemB.dual` are not variant dual bases. -/
theorem not_isVariantDual_closureEquivElem :
    ¬ IsVariantDual closureEquivElemA.dual closureEquivElemB.dual :=
  fun h ↦ not_areEquivalentSameEntity_f0_closureEquivElem (h .f0)

/-- `closureEquivElemA` and `closureEquivElemB` are not Ciarlet element variants. -/
theorem not_isVariant_closureEquivElem :
    ¬ IsVariant closureEquivElemA closureEquivElemB := by
  rintro ⟨hc, hs, hvar⟩
  rw [Subsingleton.elim hc rfl, Subsingleton.elim hs rfl] at hvar
  exact not_isVariantDual_closureEquivElem hvar

/-- Same-cell element verification (`verifySameCellVariant`) rejects `(closureEquivElemA,
closureEquivElemB)`. -/
theorem not_verifySameCellVariant_closureEquivElem :
    ¬ verifySameCellVariant closureEquivElemA closureEquivElemB :=
  mt isVariant_of_verifySameCellVariant not_isVariant_closureEquivElem

/-- Pushing forward any `.f0`-basis function of `closureEquivElemA` along any affine automorphism
`g` of `refTriangle` and scaling by `c : ℝ` stays inside `trianglePolySpace 2`. -/
theorem smul_idPushforward_f0_mem_trianglePolySpace (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (hg : g '' refTriangle = refTriangle) (c : ℝ)
    (j : closureEquivElemA.dual.entityDofIndices .f0) :
    c • FiniteElement.idPushforward (R := ℝ) g.toEquiv (closureEquivElemA.dual.basisFun j.1).1 ∈
      trianglePolySpace 2 := by
  let idx : Fin closureEquivElemA.dual.dim := j.1
  have hj' : idx ∈ closureEquivElemA.dual.entityDofIndices .f0 := j.2
  rw [closureEquivElemA_f0_dofs] at hj'
  have hj : Fin.cast closureEquivElemA_dual_dim idx ∈ ({3, 4, 5} : Finset (Fin 6)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast] at hj' ⊢
    exact hj'
  obtain ⟨m, _, hm, _⟩ := f0_pushforward_perm hg hj
  rw [closureEquivElemA_basisFun_val]; change c • idPushforward (R := ℝ) g.toEquiv
    (closureEquivShapeA (Fin.cast closureEquivElemA_dual_dim j.1)) ∈ trianglePolySpace 2
  rw [hm]; exact Submodule.smul_mem _ c (closureEquivShapeA_mem m)

/-- **Geometric-pushforward refutation on `.f0`**: for EVERY affine automorphism `g` preserving
`refTriangle` and EVERY scalar `c : ℝ`, no DOF bijection pairs `closureEquivElemB`'s `.f0`-DOFs
via Kronecker delta against `c • idPushforward g (closureEquivElemA.dual.basisFun j)`. -/
theorem not_exists_f0_smul_idPushforward_kronecker (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (hg : g '' refTriangle = refTriangle) (c : ℝ) :
    ¬ ∃ eqv : closureEquivElemA.dual.entityDofIndices .f0 ≃
        closureEquivElemB.dual.entityDofIndices .f0,
      ∀ i j : closureEquivElemA.dual.entityDofIndices .f0,
        closureEquivElemB.dual.dofs (eqv i).1
          ⟨c • FiniteElement.idPushforward (R := ℝ) g.toEquiv
              (closureEquivElemA.dual.basisFun j.1).1,
            smul_idPushforward_f0_mem_trianglePolySpace g hg c j⟩ =
          if i = j then 1 else 0 := by
  rintro ⟨eqv, hkr⟩
  let jidx : Fin closureEquivElemA.dual.dim := Fin.cast closureEquivElemA_dual_dim.symm 3
  have h3 : jidx ∈ closureEquivElemA.dual.entityDofIndices .f0 := by
    rw [closureEquivElemA_f0_dofs]; exact Finset.mem_insert_self _ _
  let j₀ : closureEquivElemA.dual.entityDofIndices .f0 := ⟨jidx, h3⟩
  have h1 := hkr j₀ j₀; simp only [↓reduceIte] at h1
  obtain ⟨m, hm, heq, _⟩ := f0_pushforward_perm hg (k := 3) (by decide)
  have hvan : closureEquivShapeA m ![1 / 2, 1 / 2] = 0 ∧
      closureEquivShapeA m ![0, 1 / 2] = 0 ∧ closureEquivShapeA m ![1 / 2, 0] = 0 := by
    rcases (by simpa using hm : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl <;>
      norm_num [closureEquivShapeA_def]
  have hpt {pt : Fin 2 → ℝ} (hzero : closureEquivShapeA m pt = 0) :
      (c • FiniteElement.idPushforward (R := ℝ) g.toEquiv
        (closureEquivElemA.dual.basisFun j₀.1).1) pt = 0 := by
    change c * (idPushforward (R := ℝ) g.toEquiv (closureEquivElemA.dual.basisFun jidx).1) pt = 0
    rw [closureEquivElemA_basisFun_val]
    change c * idPushforward (R := ℝ) g.toEquiv (closureEquivShapeA 3) pt = 0
    rw [heq, hzero, mul_zero]
  have h0 := dofB_f0_eq_zero_of_vanish_midpoints (eqv j₀).2
    ⟨c • FiniteElement.idPushforward (R := ℝ) g.toEquiv (closureEquivElemA.dual.basisFun j₀.1).1,
      smul_idPushforward_f0_mem_trianglePolySpace g hg c j₀⟩
    (hpt hvan.1) (hpt hvan.2.1) (hpt hvan.2.2)
  exact one_ne_zero (h1.symm.trans h0)

/-- Scalar `L²` Piola pushforward corollary on `.f0`: for every affine automorphism `g` preserving
`refTriangle`, `l2PiolaPushforward g` cannot map the `.f0`-basis functions of `closureEquivElemA`
to a dual-paired family for `closureEquivElemB`. -/
theorem not_exists_f0_l2PiolaPushforward_kronecker (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (hg : g '' refTriangle = refTriangle) :
    ¬ ∃ (eqv : closureEquivElemA.dual.entityDofIndices .f0 ≃
          closureEquivElemB.dual.entityDofIndices .f0)
        (hmem : ∀ j : closureEquivElemA.dual.entityDofIndices .f0,
          l2PiolaPushforward g (closureEquivElemA.dual.basisFun j.1).1 ∈ trianglePolySpace 2),
      ∀ i j : closureEquivElemA.dual.entityDofIndices .f0,
        closureEquivElemB.dual.dofs (eqv i).1
          ⟨l2PiolaPushforward g (closureEquivElemA.dual.basisFun j.1).1, hmem j⟩ =
          if i = j then 1 else 0 := by
  rintro ⟨eqv, hmem, hkr⟩
  refine not_exists_f0_smul_idPushforward_kronecker g hg
    (LinearMap.toMatrix' g.linear.toLinearMap).det⁻¹ ⟨eqv, fun i j ↦ ?_⟩
  simpa only [← l2PiolaPushforward_eq_smul_idPushforward] using hkr i j

end ClosureEquivalenceRefutation

end Papers.arxiv_2506_20188
