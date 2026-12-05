module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Polynomial Representation of the Partition Function

This module formalizes the combinatorial partition-function polynomial representation and complex
root factorization for both the two-parameter modified edge-triangle model and the three-parameter
exponential random graph model of `arXiv:2507.17484v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_17484.graphCountByTriEdge`: number of simple graphs on `n` vertices with `m`
  triangles and `ℓ` edges, together with its equivalence with edge-subset counts and the explicit
  `n = 3` worked values.
* `Papers.arxiv_2507_17484.triWeight`, `Papers.arxiv_2507_17484.maxFloorTriangles`,
  `Papers.arxiv_2507_17484.floorTriWeight`: combinatorial weights grouping simple graphs by exact
  and integer-part normalized triangle counts.
* `Papers.arxiv_2507_17484.partitionPoly`, `Papers.arxiv_2507_17484.monicPartitionPoly`:
  complex partition polynomial and its monic normalization for the modified edge-triangle model,
  together with degree, coefficient positivity, evaluation at `e^α`, and complex root-product
  factorization.
* `Papers.arxiv_2507_17484.partitionPoly3p`, `Papers.arxiv_2507_17484.monicPartitionPoly3p`:
  complex partition polynomial and root-product factorization for the three-parameter exponential
  random graph model.

## Source correspondence

* Subsection 4.1, equations `\eqref{pr}`, `\eqref{polinomio}`, and
  `\eqref{pf_bis}`: `graphCountByTriEdge`, `triWeight`, `sum_exp_edgeTriangle_eq_sum_triWeight`,
  `sum_exp_edgeTriangle_three`, `partitionPoly`, `monicPartitionPoly`,
  `eval_partitionPoly_eq_prod_roots`, and the `n = 3` identities.
* Equation `\eqref{Ham_3p}` polynomial representation: `floorTriWeight3p`, `partitionPoly3p`,
  `eval_partitionPoly3p_exp`, and `eval_partitionPoly3p_eq_prod_roots`.
-/

public section

open Filter Set Polynomial
open scoped BigOperators

namespace Papers.arxiv_2507_17484

/-! ### Combinatorial Graph Counts and Partition Polynomial -/

/-- The finite set of all unordered distinct vertex pairs on `Fin n`, i.e. the edge set of the
complete graph on `n` vertices. -/
def completeEdgeFinset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e ↦ ¬e.IsDiag

theorem mem_completeEdgeFinset {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ completeEdgeFinset n ↔ ¬e.IsDiag := by
  simp [completeEdgeFinset]

@[simp]
theorem completeEdgeFinset_eq_top_edgeFinset (n : ℕ) :
    completeEdgeFinset n = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  ext e; simp [completeEdgeFinset]

theorem card_completeEdgeFinset (n : ℕ) : (completeEdgeFinset n).card = n.choose 2 := by
  rw [completeEdgeFinset_eq_top_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- The finite set of edge-triangles inside `completeEdgeFinset n`, where each triangle is
represented by the three edges spanned by a `3`-element subset of `Fin n`. -/
def edgeTriangleFinset (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).image
    fun s ↦ s.sym2.filter fun e ↦ ¬e.IsDiag

private theorem sym2_filter_not_isDiag_injOn (n : ℕ) :
    Set.InjOn (fun s : Finset (Fin n) ↦ s.sym2.filter fun e ↦ ¬e.IsDiag)
      ((Finset.univ : Finset (Fin n)).powersetCard 3) := by
  intro s₁ hs₁ s₂ hs₂ h
  have hc₁ : s₁.card = 3 := (Finset.mem_powersetCard.mp hs₁).2
  have hc₂ : s₂.card = 3 := (Finset.mem_powersetCard.mp hs₂).2
  have hsub : ∀ {a b : Finset (Fin n)}, a.card = 3 →
      (a.sym2.filter fun e ↦ ¬e.IsDiag) ⊆ (b.sym2.filter fun e ↦ ¬e.IsDiag) → a ⊆ b := by
    intro a b ha hab x hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < a.card) x
    have hmem : s(x, y) ∈ a.sym2.filter fun e ↦ ¬e.IsDiag := by
      simp [hx, hy, Sym2.mk_isDiag_iff, hyx.symm]
    have hmem' := hab hmem
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff] at hmem'
    exact hmem'.1.1
  exact Finset.Subset.antisymm (hsub hc₁ h.subset) (hsub hc₂ h.symm.subset)

@[simp]
theorem card_edgeTriangleFinset (n : ℕ) : (edgeTriangleFinset n).card = n.choose 3 := by
  rw [edgeTriangleFinset, Finset.card_image_of_injOn (sym2_filter_not_isDiag_injOn n),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of simple graphs on `Fin n` having `m` triangles (`3`-cliques) and `ℓ` edges. -/
noncomputable def graphCountByTriEdge (n m ℓ : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) //
    Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} = m ∧ Nat.card G.edgeSet = ℓ}

theorem graphCountByTriEdge_def (n m ℓ : ℕ) :
    graphCountByTriEdge n m ℓ =
      Nat.card {G : SimpleGraph (Fin n) //
        Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} = m ∧ Nat.card G.edgeSet = ℓ} := by
  rfl

private theorem natCard_triangles_eq_card_cliqueFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} =
      (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
        fun s : Finset (Fin n) ↦ G.IsClique (s : Set (Fin n))).card := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun s _ ↦ s.1) (fun s _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun s hs ↦ ?_
  · simp [Finset.mem_powersetCard, s.2.isClique, s.2.card_eq]
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    exact ⟨⟨s, ⟨hs.2, hs.1⟩⟩, Finset.mem_univ _, rfl⟩

private theorem natCard_edgeSet_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    Nat.card G.edgeSet = ((completeEdgeFinset n).filter fun e ↦ e ∈ G.edgeSet).card := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  congr 1; ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter, mem_completeEdgeFinset]
  exact ⟨fun he ↦ ⟨G.not_isDiag_of_mem_edgeSet he, he⟩, fun he ↦ he.2⟩

/-- Equivalence between `graphCountByTriEdge n m ℓ` and the number of subsets `S` of
`completeEdgeFinset n` of cardinality `ℓ` that contain exactly `m` edge-triangles. -/
theorem graphCountByTriEdge_eq_card_edgeSubsets (n m ℓ : ℕ) :
    graphCountByTriEdge n m ℓ =
      ((completeEdgeFinset n).powerset.filter fun S ↦
        S.card = ℓ ∧ ((edgeTriangleFinset n).filter fun t ↦ t ⊆ S).card = m).card := by
  classical
  have hcl_iff : ∀ (G : SimpleGraph (Fin n)) (s : Finset (Fin n)),
      (∀ e ∈ s.sym2, ¬e.IsDiag → e ∈ G.edgeSet) ↔ G.IsClique (s : Set (Fin n)) := by
    intro G s
    constructor
    · intro hsub x hx y hy hxy
      exact hsub s(x, y) (Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩)
        (by simp [Sym2.mk_isDiag_iff, hxy])
    · intro hcl e he hnd
      rcases e with ⟨x, y⟩
      simp only [Finset.mk_mem_sym2_iff] at he
      simp only [Sym2.mk_isDiag_iff] at hnd
      exact hcl he.1 he.2 hnd
  rw [graphCountByTriEdge, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij
    (fun G _ ↦ (completeEdgeFinset n).filter fun e ↦ e ∈ G.edgeSet) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · rw [← natCard_edgeSet_eq_card_edgeFinset]; exact hG.2
    · rw [← hG.1, natCard_triangles_eq_card_cliqueFinset, edgeTriangleFinset, Finset.filter_image]
      refine (Finset.card_image_of_injOn
        ((sym2_filter_not_isDiag_injOn n).mono (Finset.filter_subset _ _))).trans ?_
      congr 1; ext s
      rw [Finset.mem_filter, Finset.mem_filter, and_congr_right]
      intro _
      refine Iff.trans ⟨fun h e he hnd ↦
          (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨he, hnd⟩))).2,
        fun h e he ↦ ?_⟩ (hcl_iff G s)
      have he' := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨mem_completeEdgeFinset.mpr he'.2, h e he'.1 he'.2⟩
  · intro G₁ _ G₂ _ h
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simpa [Sym2.mk_isDiag_iff, hxy] using Finset.ext_iff.mp h s(x, y)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    have hGS_fin : ((completeEdgeFinset n).filter fun e ↦ e ∈ G.edgeSet) = S := by
      ext e
      simp only [G, Finset.mem_filter, mem_completeEdgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
      exact ⟨fun h ↦ h.2.1, fun he ↦ ⟨mem_completeEdgeFinset.mp (hS.1 he), he,
        mem_completeEdgeFinset.mp (hS.1 he)⟩⟩
    refine ⟨G, ?_, by convert hGS_fin⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [natCard_triangles_eq_card_cliqueFinset, ← hS.2.2, edgeTriangleFinset, Finset.filter_image]
      symm
      refine (Finset.card_image_of_injOn
        ((sym2_filter_not_isDiag_injOn n).mono (Finset.filter_subset _ _))).trans ?_
      congr 1; ext s
      rw [Finset.mem_filter, Finset.mem_filter, and_congr_right]
      intro _
      refine Iff.trans ⟨fun h e he hnd ↦ ?_, fun h e he ↦ ?_⟩ (hcl_iff G s)
      · have heS : e ∈ S := h (Finset.mem_filter.mpr ⟨he, hnd⟩)
        simp [G, heS, hnd]
      · have he' := Finset.mem_filter.mp he
        have hmem : e ∈ G.edgeSet := h e he'.1 he'.2
        simp only [G, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
          Sym2.mem_diagSet] at hmem
        exact hmem.1
    · rw [natCard_edgeSet_eq_card_edgeFinset]
      convert hS.2.1 using 2

theorem natCard_triangles_le_choose_three {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} ≤ n.choose 3 := by
  classical
  rw [natCard_triangles_eq_card_cliqueFinset]
  exact (Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

theorem natCard_edgeSet_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    Nat.card G.edgeSet ≤ n.choose 2 := by
  classical
  rw [natCard_edgeSet_eq_card_edgeFinset, ← card_completeEdgeFinset n]
  exact Finset.card_filter_le _ _

theorem natCard_triangles_bot (n : ℕ) :
    Nat.card {s : Finset (Fin n) // (⊥ : SimpleGraph (Fin n)).IsNClique 3 s} = 0 := by
  classical
  rw [natCard_triangles_eq_card_cliqueFinset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hcl
  have hc : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
  have hle : s.card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ (SimpleGraph.isClique_bot_iff.mp hcl) ha hb
  omega

private theorem natCard_edgeSet_bot (n : ℕ) : Nat.card (⊥ : SimpleGraph (Fin n)).edgeSet = 0 := by
  simp

theorem natCard_triangles_top (n : ℕ) :
    Nat.card {s : Finset (Fin n) // (⊤ : SimpleGraph (Fin n)).IsNClique 3 s} = n.choose 3 := by
  classical
  rw [natCard_triangles_eq_card_cliqueFinset, Finset.filter_true_of_mem (by simp),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem natCard_edgeSet_top (n : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
  classical
  rw [natCard_edgeSet_eq_card_edgeFinset, Finset.filter_true_of_mem (by simp),
    card_completeEdgeFinset]

@[simp]
theorem graphCountByTriEdge_zero_zero (n : ℕ) : graphCountByTriEdge n 0 0 = 1 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]
  have h : ((completeEdgeFinset n).powerset.filter fun S ↦
      S.card = 0 ∧ ((edgeTriangleFinset n).filter fun t ↦ t ⊆ S).card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
    refine ⟨fun h ↦ h.2.1, ?_⟩
    rintro rfl
    refine ⟨Finset.empty_subset _, rfl, Finset.filter_eq_empty_iff.mpr fun t ht hsub ↦ ?_⟩
    rw [Finset.subset_empty] at hsub
    simp only [edgeTriangleFinset, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at ht
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) x
    have hmem : s(x, y) ∈ t := by rw [← hst]; simp [hx, hy, Sym2.mk_isDiag_iff, hyx.symm]
    simp [hsub] at hmem
  rw [h, Finset.card_singleton]

theorem graphCountByTriEdge_top_pos (n : ℕ) :
    0 < graphCountByTriEdge n (n.choose 3) (n.choose 2) := by
  rw [graphCountByTriEdge]
  have : Nonempty {G : SimpleGraph (Fin n) //
      Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} = n.choose 3 ∧
        Nat.card G.edgeSet = n.choose 2} :=
    ⟨⟨⊤, natCard_triangles_top n, natCard_edgeSet_top n⟩⟩
  exact Nat.card_pos

theorem graphCountByTriEdge_three_zero_zero : graphCountByTriEdge 3 0 0 = 1 :=
  graphCountByTriEdge_zero_zero 3

theorem graphCountByTriEdge_three_zero_one : graphCountByTriEdge 3 0 1 = 3 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

theorem graphCountByTriEdge_three_zero_two : graphCountByTriEdge 3 0 2 = 3 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

theorem graphCountByTriEdge_three_zero_three : graphCountByTriEdge 3 0 3 = 0 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

theorem graphCountByTriEdge_three_one_zero : graphCountByTriEdge 3 1 0 = 0 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

theorem graphCountByTriEdge_three_one_one : graphCountByTriEdge 3 1 1 = 0 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

theorem graphCountByTriEdge_three_one_two : graphCountByTriEdge 3 1 2 = 0 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

theorem graphCountByTriEdge_three_one_three : graphCountByTriEdge 3 1 3 = 1 := by
  rw [graphCountByTriEdge_eq_card_edgeSubsets]; decide

/-- The edge-weighted triangle count coefficient summing `G^{(n)}_{m,ℓ} e^{hℓ}` over all edge
cardinalities `0 ≤ ℓ ≤ n.choose 2`. -/
noncomputable def triWeight (n m : ℕ) (h : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (n.choose 2 + 1), (graphCountByTriEdge n m ℓ : ℝ) * Real.exp (h * ℓ)

theorem triWeight_def (n m : ℕ) (h : ℝ) :
    triWeight n m h =
      ∑ ℓ ∈ Finset.range (n.choose 2 + 1), (graphCountByTriEdge n m ℓ : ℝ) * Real.exp (h * ℓ) := by
  rfl

theorem triWeight_nonneg (n m : ℕ) (h : ℝ) : 0 ≤ triWeight n m h :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem triWeight_zero_pos (n : ℕ) (h : ℝ) : 0 < triWeight n 0 h := by
  rw [triWeight]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum
      (f := fun ℓ : ℕ ↦ (graphCountByTriEdge n 0 ℓ : ℝ) * Real.exp (h * ℓ))
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  simp [graphCountByTriEdge_zero_zero]

theorem triWeight_choose_three_pos (n : ℕ) (h : ℝ) : 0 < triWeight n (n.choose 3) h := by
  rw [triWeight]
  refine lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr (graphCountByTriEdge_top_pos n)) (Real.exp_pos _))
    (Finset.single_le_sum
      (f := fun ℓ : ℕ ↦ (graphCountByTriEdge n (n.choose 3) ℓ : ℝ) * Real.exp (h * ℓ))
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self _)))

private theorem sum_simpleGraph_by_triWeight (n : ℕ) (φ : ℕ → ℝ) (h : ℝ) :
    ∑ G : SimpleGraph (Fin n),
      φ (Nat.card {s : Finset (Fin n) // G.IsNClique 3 s}) *
        Real.exp (h * (Nat.card G.edgeSet : ℝ)) =
      ∑ m ∈ Finset.range (n.choose 3 + 1), φ m * triWeight n m h := by
  classical
  let tri (G : SimpleGraph (Fin n)) : ℕ := Nat.card {s : Finset (Fin n) // G.IsNClique 3 s}
  let edg (G : SimpleGraph (Fin n)) : ℕ := Nat.card G.edgeSet
  have htri : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      tri G ∈ Finset.range (n.choose 3 + 1) := fun G _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (natCard_triangles_le_choose_three G))
  rw [← Finset.sum_fiberwise_of_maps_to htri]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hedg : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ tri G = m),
      edg G ∈ Finset.range (n.choose 2 + 1) := fun G _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (natCard_edgeSet_le_choose_two G))
  rw [← Finset.sum_fiberwise_of_maps_to hedg, triWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hconst : ∀ G ∈ ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun G ↦ tri G = m)).filter (fun G ↦ edg G = ℓ),
      φ (tri G) * Real.exp (h * (edg G : ℝ)) = φ m * Real.exp (h * ℓ) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [hG.1, hG.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ tri G = m)).filter
      (fun G ↦ edg G = ℓ)).card = graphCountByTriEdge n m ℓ := by
    rw [Finset.filter_filter, graphCountByTriEdge, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]; ring

/-- Decomposition of the standard edge-triangle partition function by exact triangle count `m` and
edge weight `triWeight n m h`. -/
theorem sum_exp_edgeTriangle_eq_sum_triWeight (n : ℕ) (α h : ℝ) :
    ∑ G : SimpleGraph (Fin n),
      Real.exp ((α / n) * (Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} : ℝ) +
        h * (Nat.card G.edgeSet : ℝ)) =
      ∑ m ∈ Finset.range (n.choose 3 + 1), (Real.exp α) ^ ((m : ℝ) / n) * triWeight n m h := by
  rw [← sum_simpleGraph_by_triWeight n (fun m ↦ (Real.exp α) ^ ((m : ℝ) / n)) h]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos α), Real.log_exp]
  congr 2; ring

/-- Worked `n = 3` evaluation of the fractional-power expansion of the edge-triangle partition
function. -/
theorem sum_triWeight_three (α h : ℝ) :
    ∑ m ∈ Finset.range (Nat.choose 3 3 + 1), (Real.exp α) ^ ((m : ℝ) / 3) * triWeight 3 m h =
      (1 + 3 * Real.exp h + 3 * Real.exp (2 * h)) +
        (Real.exp α) ^ ((1 : ℝ) / 3) * Real.exp (3 * h) := by
  have hc3 : Nat.choose 3 3 = 1 := by decide
  have hc2 : Nat.choose 3 2 = 3 := by decide
  rw [hc3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, triWeight, hc2,
    Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, Nat.cast_one]
  simp only [graphCountByTriEdge_three_zero_zero, graphCountByTriEdge_three_zero_one,
    graphCountByTriEdge_three_zero_two, graphCountByTriEdge_three_zero_three,
    graphCountByTriEdge_three_one_zero, graphCountByTriEdge_three_one_one,
    graphCountByTriEdge_three_one_two, graphCountByTriEdge_three_one_three,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_mul, Real.exp_zero, mul_one,
    add_zero, zero_add]
  rw [show h * 2 = 2 * h by ring, show h * 3 = 3 * h by ring]
  ring

theorem sum_exp_edgeTriangle_three (α h : ℝ) :
    ∑ G : SimpleGraph (Fin 3),
      Real.exp ((α / 3) * (Nat.card {s : Finset (Fin 3) // G.IsNClique 3 s} : ℝ) +
        h * (Nat.card G.edgeSet : ℝ)) =
      (1 + 3 * Real.exp h + 3 * Real.exp (2 * h)) +
        (Real.exp α) ^ ((1 : ℝ) / 3) * Real.exp (3 * h) := by
  simpa using (sum_exp_edgeTriangle_eq_sum_triWeight 3 α h).trans (sum_triWeight_three α h)

/-- Maximum integer part `\lfloor (n - 1)(n - 2) / 6 \rfloor` of the normalized triangle count
`T_n / n` on `n` vertices. -/
def maxFloorTriangles (n : ℕ) : ℕ := (n - 1) * (n - 2) / 6

theorem maxFloorTriangles_def (n : ℕ) : maxFloorTriangles n = (n - 1) * (n - 2) / 6 := by rfl

theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * ((n - 1) * (n - 2)) := by
  rcases n with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · change 6 * (k + 3).choose 3 = (k + 3) * ((k + 2) * (k + 1))
    have h1 : (k + 3).choose 3 * 6 = (k + 3) * (k + 2) * (k + 1) := by
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.choose_succ_succ (m + 3) 2, Nat.add_mul]
        have h2 : (m + 3).choose 2 * 6 = (m + 3) * (m + 2) * 3 := by
          clear ih
          induction m with
          | zero => rfl
          | succ j ih2 =>
            rw [show j + 1 + 3 = (j + 3) + 1 by omega, Nat.choose_succ_succ (j + 3) 1,
              Nat.choose_one_right, Nat.add_mul]
            linarith
        linarith
    linarith

@[simp]
theorem choose_three_div_eq_maxFloorTriangles (n : ℕ) :
    n.choose 3 / n = maxFloorTriangles n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · have hchoose : n.choose 3 = n * ((n - 1) * (n - 2)) / 6 := by
      rw [← six_mul_choose_three n, Nat.mul_div_right _ (by positivity)]
    rw [hchoose, Nat.div_div_eq_div_mul, mul_comm 6 n,
      Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hn), maxFloorTriangles]

/-- Grouped weight summing `triWeight n m h` over all triangle counts `m` with `m / n = k`. -/
noncomputable def floorTriWeight (n k : ℕ) (h : ℝ) : ℝ :=
  ∑ m ∈ (Finset.range (n.choose 3 + 1)).filter (fun m ↦ m / n = k), triWeight n m h

theorem floorTriWeight_def (n k : ℕ) (h : ℝ) :
    floorTriWeight n k h =
      ∑ m ∈ (Finset.range (n.choose 3 + 1)).filter (fun m ↦ m / n = k), triWeight n m h := by
  rfl

theorem floorTriWeight_nonneg (n k : ℕ) (h : ℝ) : 0 ≤ floorTriWeight n k h :=
  Finset.sum_nonneg fun _ _ ↦ triWeight_nonneg _ _ _

theorem floorTriWeight_eq_zero_of_gt {n k : ℕ} (hk : maxFloorTriangles n < k) (h : ℝ) :
    floorTriWeight n k h = 0 := by
  rw [floorTriWeight, Finset.sum_eq_zero]
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  have hle : m / n ≤ maxFloorTriangles n := by
    rw [← choose_three_div_eq_maxFloorTriangles]
    exact Nat.div_le_div_right (Nat.le_of_lt_succ hm.1)
  omega

theorem floorTriWeight_zero_pos (n : ℕ) (h : ℝ) : 0 < floorTriWeight n 0 h := by
  rw [floorTriWeight]
  exact lt_of_lt_of_le (triWeight_zero_pos n h)
    (Finset.single_le_sum (f := fun m ↦ triWeight n m h)
      (fun _ _ ↦ triWeight_nonneg _ _ _) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), Nat.zero_div n⟩))

theorem floorTriWeight_maxFloorTriangles_pos (n : ℕ) (h : ℝ) :
    0 < floorTriWeight n (maxFloorTriangles n) h := by
  rw [floorTriWeight]
  exact lt_of_lt_of_le (triWeight_choose_three_pos n h)
    (Finset.single_le_sum (f := fun m ↦ triWeight n m h)
      (fun _ _ ↦ triWeight_nonneg _ _ _) (by simp [choose_three_div_eq_maxFloorTriangles]))

private theorem ne_zero_of_mem_roots_of_coeff_zero_ne_zero {P : Polynomial ℂ}
    (h0 : P.coeff 0 ≠ 0) {ζ : ℂ} (hζ : ζ ∈ P.roots) : ζ ≠ 0 := by
  rintro rfl
  exact h0 (by simpa [coeff_zero_eq_eval_zero] using isRoot_of_mem_roots hζ)

private theorem eval_eq_coeff_zero_mul_prod_one_sub_div_roots {P : Polynomial ℂ}
    (h0 : P.coeff 0 ≠ 0) (z : ℂ) :
    P.eval z = P.coeff 0 * (P.roots.map fun ζ ↦ 1 - z / ζ).prod := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hprod_ne : P.roots.prod ≠ 0 :=
    Multiset.prod_ne_zero fun hmem ↦ ne_zero_of_mem_roots_of_coeff_zero_ne_zero h0 hmem rfl
  have hmap : P.roots.map (fun ζ ↦ 1 - z / ζ) =
      P.roots.map (fun ζ ↦ (-1 : ℂ) * (ζ⁻¹ * (z - ζ))) := by
    refine Multiset.map_congr rfl fun ζ hζ ↦ ?_
    have hζ0 : ζ ≠ 0 := ne_zero_of_mem_roots_of_coeff_zero_ne_zero h0 hζ
    field_simp [hζ0]; ring
  rw [hsp.coeff_zero_eq_leadingCoeff_mul_prod_roots, hsp.natDegree_eq_card_roots, hmap,
    Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  have hinv : ∀ s : Multiset ℂ, (s.map fun x : ℂ ↦ x⁻¹).prod = (s.prod)⁻¹ := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_comm]
  rw [hinv P.roots, hsp.eval_eq_prod_roots]
  have hsign : (-1 : ℂ) ^ P.roots.card * (-1 : ℂ) ^ P.roots.card = 1 := by
    rw [← mul_pow]; norm_num
  calc P.leadingCoeff * (P.roots.map fun a ↦ z - a).prod
    _ = ((-1 : ℂ) ^ P.roots.card * (-1 : ℂ) ^ P.roots.card) * P.leadingCoeff *
          (P.roots.prod * (P.roots.prod)⁻¹) * (P.roots.map fun a ↦ z - a).prod := by
        rw [hsign, mul_inv_cancel₀ hprod_ne]; ring
    _ = (-1 : ℂ) ^ P.roots.card * P.leadingCoeff * P.roots.prod *
          ((-1 : ℂ) ^ P.roots.card * ((P.roots.prod)⁻¹ * (P.roots.map fun x ↦ z - x).prod)) := by
        ring

private theorem coeff_sum_C_ofReal_mul_X_pow (d : ℕ) (w : ℕ → ℝ)
    (hw : ∀ k, d < k → w k = 0) (k : ℕ) :
    (∑ j ∈ Finset.range (d + 1), Polynomial.C ((w j : ℝ) : ℂ) * Polynomial.X ^ j).coeff k =
      ((w k : ℝ) : ℂ) := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have heq : (∑ j ∈ Finset.range (d + 1), if k = j then ((w j : ℝ) : ℂ) else 0) =
      ∑ j ∈ Finset.range (d + 1), if j = k then ((w j : ℝ) : ℂ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [eq_comm]
  rw [heq, Finset.sum_ite_eq']
  by_cases hk : k ∈ Finset.range (d + 1)
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, eq_comm, Complex.ofReal_eq_zero]
    exact hw k (by rw [Finset.mem_range] at hk; omega)

private theorem eval_ofReal_sum_C_ofReal_mul_X_pow (d : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.range (d + 1), Polynomial.C ((w k : ℝ) : ℂ) * Polynomial.X ^ k).eval (x : ℂ) =
      ((∑ k ∈ Finset.range (d + 1), w k * x ^ k : ℝ) : ℂ) := by
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  norm_cast

/-- Complex partition polynomial
`\hat{Z}_{\bar{n}}(z) = \sum_{k=0}^{\bar{n}} \widetilde{K}_{k,h} z^k`
of the modified edge-triangle model. -/
noncomputable def partitionPoly (n : ℕ) (h : ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (maxFloorTriangles n + 1),
    Polynomial.C ((floorTriWeight n k h : ℝ) : ℂ) * Polynomial.X ^ k

theorem partitionPoly_def (n : ℕ) (h : ℝ) :
    partitionPoly n h =
      ∑ k ∈ Finset.range (maxFloorTriangles n + 1),
        Polynomial.C ((floorTriWeight n k h : ℝ) : ℂ) * Polynomial.X ^ k := by
  rfl

@[simp, grind =]
theorem coeff_partitionPoly (n : ℕ) (h : ℝ) (k : ℕ) :
    (partitionPoly n h).coeff k = ((floorTriWeight n k h : ℝ) : ℂ) :=
  coeff_sum_C_ofReal_mul_X_pow (maxFloorTriangles n) (fun j ↦ floorTriWeight n j h)
    (fun _ hk ↦ floorTriWeight_eq_zero_of_gt hk h) k

theorem coeff_partitionPoly_re (n : ℕ) (h : ℝ) (k : ℕ) :
    ((partitionPoly n h).coeff k).re = floorTriWeight n k h := by simp

theorem coeff_partitionPoly_im (n : ℕ) (h : ℝ) (k : ℕ) :
    ((partitionPoly n h).coeff k).im = 0 := by simp

@[simp]
theorem natDegree_partitionPoly (n : ℕ) (h : ℝ) :
    (partitionPoly n h).natDegree = maxFloorTriangles n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by simp [floorTriWeight_eq_zero_of_gt hk h])
    (by simp [(floorTriWeight_maxFloorTriangles_pos n h).ne'])

@[simp]
theorem leadingCoeff_partitionPoly (n : ℕ) (h : ℝ) :
    (partitionPoly n h).leadingCoeff = ((floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ) := by
  rw [leadingCoeff, natDegree_partitionPoly, coeff_partitionPoly]

theorem partitionPoly_ne_zero (n : ℕ) (h : ℝ) : partitionPoly n h ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_partitionPoly]
  exact Complex.ofReal_ne_zero.mpr (floorTriWeight_maxFloorTriangles_pos n h).ne'

/-- Evaluating `partitionPoly n h` at `z = e^α` recovers the partition function of the modified
edge-triangle Hamiltonian with integer-part normalized triangle count. -/
theorem eval_partitionPoly_exp (n : ℕ) (α h : ℝ) :
    (partitionPoly n h).eval ((Real.exp α : ℝ) : ℂ) =
      ((∑ G : SimpleGraph (Fin n),
        Real.exp (α * ((Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n : ℕ) : ℝ) +
          h * (Nat.card G.edgeSet : ℝ)) : ℝ) : ℂ) := by
  rw [partitionPoly, eval_ofReal_sum_C_ofReal_mul_X_pow]
  congr 1
  have hmaps_m : ∀ m ∈ Finset.range (n.choose 3 + 1),
      m / n ∈ Finset.range (maxFloorTriangles n + 1) := fun m hm ↦ by
    rw [Finset.mem_range] at hm ⊢
    have hle : m / n ≤ maxFloorTriangles n := by
      rw [← choose_three_div_eq_maxFloorTriangles]
      exact Nat.div_le_div_right (Nat.le_of_lt_succ hm)
    omega
  have hgroup :
      ∑ k ∈ Finset.range (maxFloorTriangles n + 1), floorTriWeight n k h * Real.exp α ^ k =
        ∑ m ∈ Finset.range (n.choose 3 + 1), Real.exp α ^ (m / n) * triWeight n m h := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [floorTriWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(Finset.mem_filter.mp hm).2, mul_comm]
  rw [hgroup, ← sum_simpleGraph_by_triWeight n (fun m ↦ Real.exp α ^ (m / n)) h]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Real.exp_add, ← Real.exp_nat_mul, mul_comm ((_ / n : ℕ) : ℝ) α]

theorem eval_partitionPoly_ofReal (n : ℕ) (h x : ℝ) :
    (partitionPoly n h).eval (x : ℂ) =
      ((∑ k ∈ Finset.range (maxFloorTriangles n + 1), floorTriWeight n k h * x ^ k : ℝ) : ℂ) :=
  eval_ofReal_sum_C_ofReal_mul_X_pow _ _ x

theorem eval_partitionPoly_ofReal_im (n : ℕ) (h x : ℝ) :
    ((partitionPoly n h).eval (x : ℂ)).im = 0 := by
  rw [eval_partitionPoly_ofReal]; exact Complex.ofReal_im _

theorem eval_partitionPoly_ofReal_pos (n : ℕ) (h : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((partitionPoly n h).eval (x : ℂ)).re := by
  rw [eval_partitionPoly_ofReal, Complex.ofReal_re]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (f := fun k ↦ floorTriWeight n k h * x ^ k)
      (fun k _ ↦ mul_nonneg (floorTriWeight_nonneg n k h) (pow_nonneg hx k))
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  simp [floorTriWeight_zero_pos]

/-- Monic normalization
`\hat{Z}'_{\bar{n}}(z) = \widetilde{K}_{\bar{n},h}^{-1} \hat{Z}_{\bar{n}}(z)`
of the partition polynomial. -/
noncomputable def monicPartitionPoly (n : ℕ) (h : ℝ) : Polynomial ℂ :=
  Polynomial.C (((floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ)⁻¹) * partitionPoly n h

theorem monicPartitionPoly_def (n : ℕ) (h : ℝ) :
    monicPartitionPoly n h =
      Polynomial.C (((floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ)⁻¹) *
        partitionPoly n h := by
  rfl

theorem monic_monicPartitionPoly (n : ℕ) (h : ℝ) : (monicPartitionPoly n h).Monic := by
  have hne : ((floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (floorTriWeight_maxFloorTriangles_pos n h).ne'
  rw [Monic, monicPartitionPoly, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_partitionPoly,
    inv_mul_cancel₀ hne]

@[simp]
theorem natDegree_monicPartitionPoly (n : ℕ) (h : ℝ) :
    (monicPartitionPoly n h).natDegree = maxFloorTriangles n := by
  have hne : (((floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (floorTriWeight_maxFloorTriangles_pos n h).ne')
  rw [monicPartitionPoly, natDegree_C_mul hne, natDegree_partitionPoly]

@[simp]
theorem roots_monicPartitionPoly (n : ℕ) (h : ℝ) :
    (monicPartitionPoly n h).roots = (partitionPoly n h).roots := by
  have hne : (((floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (floorTriWeight_maxFloorTriangles_pos n h).ne')
  rw [monicPartitionPoly, roots_C_mul _ hne]

theorem card_roots_monicPartitionPoly (n : ℕ) (h : ℝ) :
    (monicPartitionPoly n h).roots.card = maxFloorTriangles n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_monicPartitionPoly]

theorem ne_zero_of_mem_roots_monicPartitionPoly {n : ℕ} {h : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ (monicPartitionPoly n h).roots) : ζ ≠ 0 := by
  rw [roots_monicPartitionPoly] at hζ
  exact ne_zero_of_mem_roots_of_coeff_zero_ne_zero
    (by
      rw [coeff_partitionPoly]
      exact Complex.ofReal_ne_zero.mpr (floorTriWeight_zero_pos n h).ne')
    hζ

/-- Complex root-product factorization
`\hat{Z}_{\bar{n}}(z) = \widetilde{K}_{0,h} \prod (1 - z / \zeta)` of the partition polynomial. -/
theorem eval_partitionPoly_eq_prod_roots (n : ℕ) (h : ℝ) (z : ℂ) :
    (partitionPoly n h).eval z =
      ((floorTriWeight n 0 h : ℝ) : ℂ) *
        ((monicPartitionPoly n h).roots.map fun ζ ↦ 1 - z / ζ).prod := by
  rw [roots_monicPartitionPoly, ← coeff_partitionPoly n h 0]
  exact eval_eq_coeff_zero_mul_prod_one_sub_div_roots
    (by
      rw [coeff_partitionPoly]
      exact Complex.ofReal_ne_zero.mpr (floorTriWeight_zero_pos n h).ne')
    z

theorem eval_monicPartitionPoly_eq_prod_roots (n : ℕ) (h : ℝ) (z : ℂ) :
    (monicPartitionPoly n h).eval z =
      ((floorTriWeight n 0 h / floorTriWeight n (maxFloorTriangles n) h : ℝ) : ℂ) *
        ((monicPartitionPoly n h).roots.map fun ζ ↦ 1 - z / ζ).prod := by
  have hr := roots_monicPartitionPoly n h
  rw [hr, monicPartitionPoly, eval_mul, eval_C, eval_partitionPoly_eq_prod_roots, hr,
    Complex.ofReal_div, div_eq_inv_mul]
  ring

/-! ### Three-Parameter Partition Polynomial -/

theorem six_mul_choose_three_div (n : ℕ) : 6 * n.choose 3 / n = (n - 1) * (n - 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · rw [six_mul_choose_three, Nat.mul_div_right _ (Nat.pos_of_ne_zero hn)]

/-- Grouped partition-function coefficient for the three-parameter exponential random graph model
at `z = e^{\beta_2}`, grouping graphs on `Fin n` by `\lfloor 6 T_n / n \rfloor = k`. -/
noncomputable def floorTriWeight3p (n k : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : ℝ :=
  ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun G ↦ 6 * Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n = k),
    Real.exp (β₃ * (n : ℝ) ^ 2 * ((Nat.card (H₃ →g G) : ℝ) / (n : ℝ) ^ Fintype.card V₃) +
      2 * β₁ * (Nat.card G.edgeSet : ℝ))

theorem floorTriWeight3p_def (n k : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) :
    floorTriWeight3p n k H₃ β₁ β₃ =
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
          (fun G ↦ 6 * Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n = k),
        Real.exp (β₃ * (n : ℝ) ^ 2 * ((Nat.card (H₃ →g G) : ℝ) / (n : ℝ) ^ Fintype.card V₃) +
          2 * β₁ * (Nat.card G.edgeSet : ℝ)) := by
  rfl

theorem floorTriWeight3p_nonneg (n k : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : 0 ≤ floorTriWeight3p n k H₃ β₁ β₃ :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

theorem floorTriWeight3p_eq_zero_of_gt {n k : ℕ} {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) (hk : 6 * n.choose 3 / n < k) :
    floorTriWeight3p n k H₃ β₁ β₃ = 0 := by
  rw [floorTriWeight3p, Finset.sum_eq_zero]
  intro G hG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
  have hle : 6 * Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n ≤ 6 * n.choose 3 / n :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 6 (natCard_triangles_le_choose_three G))
  omega

theorem floorTriWeight3p_zero_pos (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : 0 < floorTriWeight3p n 0 H₃ β₁ β₃ := by
  rw [floorTriWeight3p]
  exact lt_of_lt_of_le (Real.exp_pos _)
    (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le)
      (a := (⊥ : SimpleGraph (Fin n))) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [Nat.zero_div]⟩))

theorem floorTriWeight3p_top_pos (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : 0 < floorTriWeight3p n (6 * n.choose 3 / n) H₃ β₁ β₃ := by
  rw [floorTriWeight3p]
  exact lt_of_lt_of_le (Real.exp_pos _)
    (Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le)
      (a := (⊤ : SimpleGraph (Fin n)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [natCard_triangles_top]⟩))

/-- Complex partition polynomial for the three-parameter exponential random graph model in the
variable `z = e^{\beta_2}` of degree `6 * n.choose 3 / n = (n - 1) * (n - 2)`. -/
noncomputable def partitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (6 * n.choose 3 / n + 1),
    Polynomial.C ((floorTriWeight3p n k H₃ β₁ β₃ : ℝ) : ℂ) * Polynomial.X ^ k

theorem partitionPoly3p_def (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) :
    partitionPoly3p n H₃ β₁ β₃ =
      ∑ k ∈ Finset.range (6 * n.choose 3 / n + 1),
        Polynomial.C ((floorTriWeight3p n k H₃ β₁ β₃ : ℝ) : ℂ) * Polynomial.X ^ k := by
  rfl

@[simp, grind =]
theorem coeff_partitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) (k : ℕ) :
    (partitionPoly3p n H₃ β₁ β₃).coeff k = ((floorTriWeight3p n k H₃ β₁ β₃ : ℝ) : ℂ) :=
  coeff_sum_C_ofReal_mul_X_pow (6 * n.choose 3 / n) (fun j ↦ floorTriWeight3p n j H₃ β₁ β₃)
    (fun _ hk ↦ floorTriWeight3p_eq_zero_of_gt H₃ β₁ β₃ hk) k

@[simp]
theorem natDegree_partitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) :
    (partitionPoly3p n H₃ β₁ β₃).natDegree = 6 * n.choose 3 / n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
      by simp [floorTriWeight3p_eq_zero_of_gt H₃ β₁ β₃ hk])
    (by
      rw [coeff_partitionPoly3p]
      exact Complex.ofReal_ne_zero.mpr (floorTriWeight3p_top_pos n H₃ β₁ β₃).ne')

@[simp]
theorem leadingCoeff_partitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) :
    (partitionPoly3p n H₃ β₁ β₃).leadingCoeff =
      ((floorTriWeight3p n (6 * n.choose 3 / n) H₃ β₁ β₃ : ℝ) : ℂ) := by
  rw [leadingCoeff, natDegree_partitionPoly3p, coeff_partitionPoly3p]

theorem partitionPoly3p_ne_zero (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : partitionPoly3p n H₃ β₁ β₃ ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_partitionPoly3p]
  exact Complex.ofReal_ne_zero.mpr (floorTriWeight3p_top_pos n H₃ β₁ β₃).ne'

/-- Evaluating `partitionPoly3p n H₃ β₁ β₃` at `z = e^{\beta_2}` equals the partition function of
the modified three-parameter Hamiltonian. -/
theorem eval_partitionPoly3p_exp (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₂ β₃ : ℝ) :
    (partitionPoly3p n H₃ β₁ β₃).eval ((Real.exp β₂ : ℝ) : ℂ) =
      ((∑ G : SimpleGraph (Fin n),
        Real.exp (β₃ * (n : ℝ) ^ 2 *
            ((Nat.card (H₃ →g G) : ℝ) / (n : ℝ) ^ Fintype.card V₃) +
          β₂ * ((6 * Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n : ℕ) : ℝ) +
          2 * β₁ * (Nat.card G.edgeSet : ℝ)) : ℝ) : ℂ) := by
  rw [partitionPoly3p, eval_ofReal_sum_C_ofReal_mul_X_pow]
  congr 1; symm
  have hmaps : ∀ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      6 * Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n ∈
        Finset.range (6 * n.choose 3 / n + 1) := fun G _ ↦ by
    rw [Finset.mem_range]
    have hle : 6 * Nat.card {s : Finset (Fin n) // G.IsNClique 3 s} / n ≤ 6 * n.choose 3 / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_left 6 (natCard_triangles_le_choose_three G))
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [floorTriWeight3p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  rw [(Finset.mem_filter.mp hG).2, ← Real.exp_nat_mul, mul_comm (k : ℝ) β₂, ← Real.exp_add]
  congr 1; ring

theorem eval_partitionPoly3p_ofReal (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ x : ℝ) :
    (partitionPoly3p n H₃ β₁ β₃).eval (x : ℂ) =
      ((∑ k ∈ Finset.range (6 * n.choose 3 / n + 1),
        floorTriWeight3p n k H₃ β₁ β₃ * x ^ k : ℝ) : ℂ) :=
  eval_ofReal_sum_C_ofReal_mul_X_pow _ _ x

theorem eval_partitionPoly3p_ofReal_im (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ x : ℝ) :
    ((partitionPoly3p n H₃ β₁ β₃).eval (x : ℂ)).im = 0 := by
  rw [eval_partitionPoly3p_ofReal]; exact Complex.ofReal_im _

theorem eval_partitionPoly3p_ofReal_pos (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((partitionPoly3p n H₃ β₁ β₃).eval (x : ℂ)).re := by
  rw [eval_partitionPoly3p_ofReal, Complex.ofReal_re]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (f := fun k ↦ floorTriWeight3p n k H₃ β₁ β₃ * x ^ k)
      (fun k _ ↦ mul_nonneg (floorTriWeight3p_nonneg n k H₃ β₁ β₃) (pow_nonneg hx k))
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  simp [floorTriWeight3p_zero_pos]

/-- Monic normalization of the three-parameter partition polynomial `partitionPoly3p`. -/
noncomputable def monicPartitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : Polynomial ℂ :=
  Polynomial.C (((floorTriWeight3p n (6 * n.choose 3 / n) H₃ β₁ β₃ : ℝ) : ℂ)⁻¹) *
    partitionPoly3p n H₃ β₁ β₃

theorem monicPartitionPoly3p_def (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) :
    monicPartitionPoly3p n H₃ β₁ β₃ =
      Polynomial.C (((floorTriWeight3p n (6 * n.choose 3 / n) H₃ β₁ β₃ : ℝ) : ℂ)⁻¹) *
        partitionPoly3p n H₃ β₁ β₃ := by
  rfl

theorem monic_monicPartitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) : (monicPartitionPoly3p n H₃ β₁ β₃).Monic := by
  have hne : ((floorTriWeight3p n (6 * n.choose 3 / n) H₃ β₁ β₃ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (floorTriWeight3p_top_pos n H₃ β₁ β₃).ne'
  rw [Monic, monicPartitionPoly3p, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_partitionPoly3p,
    inv_mul_cancel₀ hne]

@[simp]
theorem roots_monicPartitionPoly3p (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) :
    (monicPartitionPoly3p n H₃ β₁ β₃).roots = (partitionPoly3p n H₃ β₁ β₃).roots := by
  have hne : (((floorTriWeight3p n (6 * n.choose 3 / n) H₃ β₁ β₃ : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (floorTriWeight3p_top_pos n H₃ β₁ β₃).ne')
  rw [monicPartitionPoly3p, roots_C_mul _ hne]

theorem ne_zero_of_mem_roots_partitionPoly3p {n : ℕ} {V₃ : Type*} [Fintype V₃]
    {H₃ : SimpleGraph V₃} {β₁ β₃ : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ (partitionPoly3p n H₃ β₁ β₃).roots) : ζ ≠ 0 :=
  ne_zero_of_mem_roots_of_coeff_zero_ne_zero
    (by
      rw [coeff_partitionPoly3p]
      exact Complex.ofReal_ne_zero.mpr (floorTriWeight3p_zero_pos n H₃ β₁ β₃).ne')
    hζ

/-- Complex root-product factorization of the three-parameter partition polynomial. -/
theorem eval_partitionPoly3p_eq_prod_roots (n : ℕ) {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ β₃ : ℝ) (z : ℂ) :
    (partitionPoly3p n H₃ β₁ β₃).eval z =
      ((floorTriWeight3p n 0 H₃ β₁ β₃ : ℝ) : ℂ) *
        ((monicPartitionPoly3p n H₃ β₁ β₃).roots.map fun ζ ↦ 1 - z / ζ).prod := by
  rw [roots_monicPartitionPoly3p, ← coeff_partitionPoly3p n H₃ β₁ β₃ 0]
  exact eval_eq_coeff_zero_mul_prod_one_sub_div_roots
    (by
      rw [coeff_partitionPoly3p]
      exact Complex.ofReal_ne_zero.mpr (floorTriWeight3p_zero_pos n H₃ β₁ β₃).ne')
    z

end Papers.arxiv_2507_17484
