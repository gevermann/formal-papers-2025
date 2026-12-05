module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19989.RicciFlow
public import Papers.arxiv_2509_19989.DiscreteFlow

/-!
# Non-Symmetric Triangle Benchmark

This module formalizes the non-symmetric triangle benchmark
of Bai, Li, Liu, and Lai (*Ricci Flow on Weighted Digraphs with Balancing Factor*,
`arXiv:2509.19989v1`), analyzing the four-edge non-symmetric directed triangle:

1. **Non-symmetric triangle geometry and lazy distributions**:
   `nonsymmetricTriangleDigraph` on `Fin 3` with arcs `e₁ = (0, 1)`, `e₂ = (1, 2)`,
   `e₃ = (2, 0)`, `e₄ = (0, 2)`, strong connectivity, looplessness, all nine unit shortest-path
   distances, directed metric instance, diameter $2$, and general/uniform lazy distributions.
2. **Four balancing-factor regimes at `t = 0` (`w₀ ≡ 1`, `σ = 4`, `α ∈ [1/2, 1]`)**:
   - Case 1 (`β ≡ 1/2`): $W_1$ distances, `α`-Ricci curvatures, Lin–Lu–Yau curvatures
     `(1, 1, 7/4, 7/4)`, average curvature `11/8`, and initial ODE signs.
   - Case 2 (`β = (2/3, 1/2, 1/3)`): $W_1$ distances, `α`-Ricci curvatures, Lin–Lu–Yau curvatures
     `(7/6, 7/6, 5/3, 5/3)`, repaired average curvature `17/12`, and initial ODE signs.
   - Case 3 (`β ≡ 1/5`) and Case 4 (`β ≡ 4/5`): repaired $W_1$ distances on `e₂`, `α`-Ricci and
     Lin–Lu–Yau curvatures, average curvature `9/8`, initial ODE signs, and complementary
     balancing symmetry.

## Main declarations

- `Papers.arxiv_2509_19989.nonsymmetricTriangleDigraph`,
  `Papers.arxiv_2509_19989.nonsymmetricTriangle_directedDistance`,
  `Papers.arxiv_2509_19989.nonsymmetricTriangle_lazyProbDist_general`
- `Papers.arxiv_2509_19989.case1_curvatures`,
  `Papers.arxiv_2509_19989.case1_sigmaAvgCurvature_and_signs`
- `Papers.arxiv_2509_19989.incidentDegRatioBalance`,
  `Papers.arxiv_2509_19989.case2_curvatures`,
  `Papers.arxiv_2509_19989.case2_sigmaAvgCurvature_and_signs`
- `Papers.arxiv_2509_19989.case3_curvatures`,
  `Papers.arxiv_2509_19989.case4_curvatures`,
  `Papers.arxiv_2509_19989.case3_case4_symmetry`

## Source correspondence

- `main.tex` (`\label{ex:nonsymmetric_triangle}`,
  `arXiv:2509.19989v1`).

## Formalization Notes

See `README.md#formalization-notes` and `TriangleCounterexamples.lean` for formal counterexamples to
the typographical
and computational discrepancies in `\label{ex:nonsymmetric_triangle}` (`μ_{v_3}^α(v_1)`, Case 2
`deg_x` vs incident-degree ratio and missing `1/σ` factor, Case 3 & Case 4 sign flips on `e₂`, and
Case 1 frozen-curvature exponential ansatz).
-/

public section

open Digraph Filter Finset Function ProbabilityTheory Relation Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Non-Symmetric Triangle Digraph, Metric, Diameter, and Lazy Distributions -/

section NonSymmetricTriangleSetup

/-- Directed non-symmetric triangle on `Fin 3` with arcs `(0, 1)`, `(1, 2)`, `(2, 0)`, and
`(0, 2)`. -/
@[expose] def nonsymmetricTriangleDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2)

/-- Adjacency characterization for `nonsymmetricTriangleDigraph`. -/
theorem nonsymmetricTriangleDigraph_adj (i j : Fin 3) :
    nonsymmetricTriangleDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) := by
  rfl

/-- Decidable adjacency instance for `nonsymmetricTriangleDigraph`. -/
instance : DecidableRel nonsymmetricTriangleDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2)))

/-- First directed edge `(0, 1)` of `nonsymmetricTriangleDigraph`. -/
@[expose] def ntEdge1 : DigraphEdge nonsymmetricTriangleDigraph := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩

/-- Second directed edge `(1, 2)` of `nonsymmetricTriangleDigraph`. -/
@[expose] def ntEdge2 : DigraphEdge nonsymmetricTriangleDigraph :=
  ⟨(1, 2), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Third directed edge `(2, 0)` of `nonsymmetricTriangleDigraph`. -/
@[expose] def ntEdge3 : DigraphEdge nonsymmetricTriangleDigraph :=
  ⟨(2, 0), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Fourth directed edge `(0, 2)` of `nonsymmetricTriangleDigraph`. -/
@[expose] def ntEdge4 : DigraphEdge nonsymmetricTriangleDigraph :=
  ⟨(0, 2), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

@[simp] theorem ntEdge1_fst : ntEdge1.1.1 = 0 := by rfl
@[simp] theorem ntEdge1_snd : ntEdge1.1.2 = 1 := by rfl
@[simp] theorem ntEdge2_fst : ntEdge2.1.1 = 1 := by rfl
@[simp] theorem ntEdge2_snd : ntEdge2.1.2 = 2 := by rfl
@[simp] theorem ntEdge3_fst : ntEdge3.1.1 = 2 := by rfl
@[simp] theorem ntEdge3_snd : ntEdge3.1.2 = 0 := by rfl
@[simp] theorem ntEdge4_fst : ntEdge4.1.1 = 0 := by rfl
@[simp] theorem ntEdge4_snd : ntEdge4.1.2 = 2 := by rfl

/-- Every directed edge of `nonsymmetricTriangleDigraph` is one of `ntEdge1`, `ntEdge2`,
`ntEdge3`, or `ntEdge4`. -/
theorem eq_ntEdge (e : DigraphEdge nonsymmetricTriangleDigraph) :
    e = ntEdge1 ∨ e = ntEdge2 ∨ e = ntEdge3 ∨ e = ntEdge4 := by
  rcases e with ⟨⟨i, j⟩, h⟩
  fin_cases i <;> fin_cases j <;> simp [nonsymmetricTriangleDigraph_adj] at h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Sum over all four directed edges of `nonsymmetricTriangleDigraph`. -/
theorem sum_digraphEdge_nonsymmetricTriangle
    (g : DigraphEdge nonsymmetricTriangleDigraph → ℝ) :
    ∑ e : DigraphEdge nonsymmetricTriangleDigraph, g e =
      g ntEdge1 + g ntEdge2 + g ntEdge3 + g ntEdge4 := by
  have huniv :
      (Finset.univ : Finset (DigraphEdge nonsymmetricTriangleDigraph)) =
        {ntEdge1, ntEdge2, ntEdge3, ntEdge4} := by
    ext e; simp [eq_ntEdge e]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `nonsymmetricTriangleDigraph` is strongly connected. -/
theorem nonsymmetricTriangleDigraph_isStronglyConnected :
    nonsymmetricTriangleDigraph.IsStronglyConnected := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ntEdge1.2
  · exact Relation.ReflTransGen.single ntEdge4.2
  · exact (Relation.ReflTransGen.single ntEdge2.2).tail ntEdge3.2
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ntEdge2.2
  · exact Relation.ReflTransGen.single ntEdge3.2
  · exact (Relation.ReflTransGen.single ntEdge3.2).tail ntEdge1.2
  · exact Relation.ReflTransGen.refl

/-- `nonsymmetricTriangleDigraph` has no self-loops. -/
theorem nonsymmetricTriangleDigraph_isLoopless :
    nonsymmetricTriangleDigraph.IsLoopless := by
  intro i h; fin_cases i <;> simp [nonsymmetricTriangleDigraph_adj] at h

/-- Unit-arc-length directed shortest-path distance on `nonsymmetricTriangleDigraph`. -/
noncomputable def ntUnitDist (u v : Fin 3) : ℝ :=
  directedDistance nonsymmetricTriangleDigraph (fun _ _ ↦ (1 : ℝ)) u v

/-- Definitional unfolding of `ntUnitDist`. -/
theorem ntUnitDist_def (u v : Fin 3) :
    ntUnitDist u v = directedDistance nonsymmetricTriangleDigraph (fun _ _ ↦ (1 : ℝ)) u v := by
  rfl

/-- Distinct vertices in a strongly connected digraph have unit shortest-path distance at least
`1`. -/
theorem one_le_unitWeightedDist_of_ne {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {u v : V} (huv : u ≠ v) :
    1 ≤ D.weightedDist (fun _ _ _ ↦ (1 : ℝ)) u v := by
  obtain ⟨p, _, hp⟩ := hD.exists_isPath_weightedPathLength_eq_weightedDist
    (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) u v
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (p.arrows_ne_nil huv)
  have hlen : 1 ≤ D.weightedPathLength (fun _ _ _ ↦ (1 : ℝ)) p := by
    rw [D.weightedPathLength_eq_sum_arrows, hal, List.map_cons, List.sum_cons]
    linarith [List.sum_nonneg (by simp : ∀ r ∈ l.map (fun _ ↦ (1 : ℝ)), (0 : ℝ) ≤ r)]
  linarith

private lemma two_le_unitWeightedDist_of_not_adj {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {u v : V} (huv : u ≠ v) (hnadj : ¬ D.Adj u v) :
    2 ≤ D.weightedDist (fun _ _ _ ↦ (1 : ℝ)) u v := by
  obtain ⟨p, _, hp⟩ := hD.exists_isPath_weightedPathLength_eq_weightedDist
    (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) u v
  have hlen2 : 2 ≤ p.length := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons q e =>
      cases q with
      | nil => exact (hnadj e.down).elim
      | cons q' e' => simp [Quiver.Path.length_cons]
  have hplen : D.weightedPathLength (fun _ _ _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
    rw [D.weightedPathLength_eq_sum_arrows]; simp
  have h2r : (2 : ℝ) ≤ p.length := by exact_mod_cast hlen2
  linarith

/-- Exact values of all nine pairwise shortest-path distances on `nonsymmetricTriangleDigraph`
with unit arc lengths. -/
theorem nonsymmetricTriangle_directedDistance :
    ntUnitDist 0 0 = 0 ∧ ntUnitDist 0 1 = 1 ∧ ntUnitDist 0 2 = 1 ∧
    ntUnitDist 1 0 = 2 ∧ ntUnitDist 1 1 = 0 ∧ ntUnitDist 1 2 = 1 ∧
    ntUnitDist 2 0 = 1 ∧ ntUnitDist 2 1 = 2 ∧ ntUnitDist 2 2 = 0 := by
  have hconn := nonsymmetricTriangleDigraph_isStronglyConnected
  have hadj : ∀ u v, nonsymmetricTriangleDigraph.Adj u v → ntUnitDist u v = 1 :=
    fun u v huv ↦ by
      rw [ntUnitDist_def, directedDistance_def]
      exact le_antisymm
        (nonsymmetricTriangleDigraph.weightedDist_le_of_adj _ (fun _ _ _ ↦ zero_le_one) huv)
        (one_le_unitWeightedDist_of_ne hconn
          (fun h ↦ nonsymmetricTriangleDigraph_isLoopless u (h ▸ huv)))
  have hdiag : ∀ u : Fin 3, ntUnitDist u u = 0 := fun u ↦ by
    rw [ntUnitDist_def, directedDistance_def]
    exact nonsymmetricTriangleDigraph.weightedDist_self _ (fun _ _ _ ↦ zero_le_one) u
  have h01 := hadj 0 1 ntEdge1.2
  have h12 := hadj 1 2 ntEdge2.2
  have h20 := hadj 2 0 ntEdge3.2
  have h02 := hadj 0 2 ntEdge4.2
  refine ⟨hdiag 0, h01, h02, ?_, hdiag 1, h12, h20, ?_, hdiag 2⟩
  · rw [ntUnitDist_def, directedDistance_def] at h12 h20 ⊢
    refine le_antisymm ?_
      (two_le_unitWeightedDist_of_not_adj hconn (by decide : (1 : Fin 3) ≠ 0) (by decide))
    linarith [hconn.weightedDist_triangle (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) 1 2 0]
  · rw [ntUnitDist_def, directedDistance_def] at h20 h01 ⊢
    refine le_antisymm ?_
      (two_le_unitWeightedDist_of_not_adj hconn (by decide : (2 : Fin 3) ≠ 1) (by decide))
    linarith [hconn.weightedDist_triangle (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) 2 0 1]

/-- `ntUnitDist` is a directed metric on `Fin 3`. -/
instance isDirectedMetric_nonsymmetricTriangle : IsDirectedMetric ntUnitDist :=
  isDirectedMetric_directedDistance nonsymmetricTriangleDigraph
    nonsymmetricTriangleDigraph_isStronglyConnected (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one)

/-- The directed graph diameter of `nonsymmetricTriangleDigraph` with unit arc lengths is `2`. -/
theorem nonsymmetricTriangle_graphDiameter :
    graphDiameter nonsymmetricTriangleDigraph (fun _ _ ↦ (1 : ℝ)) = 2 := by
  rcases nonsymmetricTriangle_directedDistance with
    ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩
  rw [graphDiameter_def, directedDiam_def]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_csSup (Set.Finite.bddAbove (Set.finite_range _))
      ⟨(1, 0), by dsimp only; rwa [← ntUnitDist_def]⟩)
  rintro r ⟨⟨u, v⟩, rfl⟩
  dsimp only
  rw [← ntUnitDist_def u v]
  fin_cases u <;> fin_cases v <;>
    simp [hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22]

private lemma nt_weightSums_eval {w : DigraphEdge nonsymmetricTriangleDigraph → ℝ} :
    let W := edgeWeightMatrix nonsymmetricTriangleDigraph w
    outWeightSum nonsymmetricTriangleDigraph W 0 = w ntEdge1 + w ntEdge4 ∧
    inWeightSum nonsymmetricTriangleDigraph W 0 = w ntEdge3 ∧
    outWeightSum nonsymmetricTriangleDigraph W 1 = w ntEdge2 ∧
    inWeightSum nonsymmetricTriangleDigraph W 1 = w ntEdge1 ∧
    outWeightSum nonsymmetricTriangleDigraph W 2 = w ntEdge3 ∧
    inWeightSum nonsymmetricTriangleDigraph W 2 = w ntEdge2 + w ntEdge4 := by
  intro W
  have h01 : nonsymmetricTriangleDigraph.Adj 0 1 := ntEdge1.2
  have h12 : nonsymmetricTriangleDigraph.Adj 1 2 := ntEdge2.2
  have h20 : nonsymmetricTriangleDigraph.Adj 2 0 := ntEdge3.2
  have h02 : nonsymmetricTriangleDigraph.Adj 0 2 := ntEdge4.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [W]
    rw [outWeightSum_def, outNeighbors_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [show ¬ nonsymmetricTriangleDigraph.Adj 0 0 from by decide, h01, h02, ↓reduceIte,
      zero_add, edgeWeightMatrix_adj _ w h01, edgeWeightMatrix_adj _ w h02]
    rfl
  · dsimp [W]
    rw [inWeightSum_def, inNeighbors_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [show ¬ nonsymmetricTriangleDigraph.Adj 0 0 from by decide,
      show ¬ nonsymmetricTriangleDigraph.Adj 1 0 from by decide, h20, ↓reduceIte,
      zero_add, edgeWeightMatrix_adj _ w h20]
    rfl
  · dsimp [W]
    rw [outWeightSum_def, outNeighbors_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [show ¬ nonsymmetricTriangleDigraph.Adj 1 0 from by decide,
      show ¬ nonsymmetricTriangleDigraph.Adj 1 1 from by decide, h12, ↓reduceIte,
      zero_add, edgeWeightMatrix_adj _ w h12]
    rfl
  · dsimp [W]
    rw [inWeightSum_def, inNeighbors_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [h01, show ¬ nonsymmetricTriangleDigraph.Adj 1 1 from by decide,
      show ¬ nonsymmetricTriangleDigraph.Adj 2 1 from by decide, ↓reduceIte,
      add_zero, edgeWeightMatrix_adj _ w h01]
    rfl
  · dsimp [W]
    rw [outWeightSum_def, outNeighbors_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [h20, show ¬ nonsymmetricTriangleDigraph.Adj 2 1 from by decide,
      show ¬ nonsymmetricTriangleDigraph.Adj 2 2 from by decide, ↓reduceIte,
      add_zero, edgeWeightMatrix_adj _ w h20]
    rfl
  · dsimp [W]
    rw [inWeightSum_def, inNeighbors_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [h02, h12, show ¬ nonsymmetricTriangleDigraph.Adj 2 2 from by decide, ↓reduceIte,
      add_zero, edgeWeightMatrix_adj _ w h12, edgeWeightMatrix_adj _ w h02]
    change w ntEdge4 + w ntEdge2 = w ntEdge2 + w ntEdge4
    ring

/-- General-weight balancing transition kernel values on `nonsymmetricTriangleDigraph`. -/
theorem nonsymmetricTriangle_balancingProbKernel_general
    {w : DigraphEdge nonsymmetricTriangleDigraph → ℝ} (hw : ∀ e, 0 < w e) (β : Fin 3 → ℝ) :
    let W := edgeWeightMatrix nonsymmetricTriangleDigraph w
    let w₁ := w ntEdge1
    let w₂ := w ntEdge2
    let w₄ := w ntEdge4
    balancingProbKernel nonsymmetricTriangleDigraph W β 0 0 = 0 ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 0 1 = β 0 * w₁ / (w₁ + w₄) ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 0 2 =
      1 - β 0 * w₁ / (w₁ + w₄) ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 1 0 = 1 - β 1 ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 1 1 = 0 ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 1 2 = β 1 ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 2 0 =
      1 - (1 - β 2) * w₂ / (w₂ + w₄) ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 2 1 =
      (1 - β 2) * w₂ / (w₂ + w₄) ∧
    balancingProbKernel nonsymmetricTriangleDigraph W β 2 2 = 0 := by
  intro W w₁ w₂ w₄
  have hconn := nonsymmetricTriangleDigraph_isStronglyConnected
  have hloop := nonsymmetricTriangleDigraph_isLoopless
  have h01 : nonsymmetricTriangleDigraph.Adj 0 1 := ntEdge1.2
  have h12 : nonsymmetricTriangleDigraph.Adj 1 2 := ntEdge2.2
  have h20 : nonsymmetricTriangleDigraph.Adj 2 0 := ntEdge3.2
  have h02 : nonsymmetricTriangleDigraph.Adj 0 2 := ntEdge4.2
  have hw14 : w₁ + w₄ ≠ 0 := (add_pos (hw ntEdge1) (hw ntEdge4)).ne'
  have hw24 : w₂ + w₄ ≠ 0 := (add_pos (hw ntEdge2) (hw ntEdge4)).ne'
  rcases nt_weightSums_eval (w := w) with ⟨hout0, hin0, hout1, hin1, hout2, hin2⟩
  have hker := balancingProbKernel_eq_of_isStronglyConnected nonsymmetricTriangleDigraph hconn W β
  refine ⟨balancingProbKernel_self_of_isLoopless _ hloop W β 0, ?_, ?_, ?_,
    balancingProbKernel_self_of_isLoopless _ hloop W β 1, ?_, ?_, ?_,
    balancingProbKernel_self_of_isLoopless _ hloop W β 2⟩
  · rw [hker 0 1, outProbKernel_def, inProbKernel_def]
    simp only [h01, show ¬ nonsymmetricTriangleDigraph.Adj 1 0 from by decide, ↓reduceIte]
    dsimp [W, w₁, w₄] at hout0 ⊢
    rw [edgeWeightMatrix_adj _ w h01, hout0, show w ⟨(0, 1), h01⟩ = w ntEdge1 from rfl]; ring
  · rw [hker 0 2, outProbKernel_def, inProbKernel_def]
    simp only [h02, h20, ↓reduceIte]
    dsimp [W, w₁, w₄] at hout0 hin0 hw14 ⊢
    rw [edgeWeightMatrix_adj _ w h02, edgeWeightMatrix_adj _ w h20, hout0, hin0,
      show w ⟨(0, 2), h02⟩ = w ntEdge4 from rfl, show w ⟨(2, 0), h20⟩ = w ntEdge3 from rfl,
      div_self (hw ntEdge3).ne']
    field_simp; ring
  · rw [hker 1 0, outProbKernel_def, inProbKernel_def]
    simp only [show ¬ nonsymmetricTriangleDigraph.Adj 1 0 from by decide, h01, ↓reduceIte]
    dsimp [W] at hin1 ⊢
    rw [edgeWeightMatrix_adj _ w h01, hin1, show w ⟨(0, 1), h01⟩ = w ntEdge1 from rfl,
      div_self (hw ntEdge1).ne']; ring
  · rw [hker 1 2, outProbKernel_def, inProbKernel_def]
    simp only [h12, show ¬ nonsymmetricTriangleDigraph.Adj 2 1 from by decide, ↓reduceIte]
    dsimp [W] at hout1 ⊢
    rw [edgeWeightMatrix_adj _ w h12, hout1, show w ⟨(1, 2), h12⟩ = w ntEdge2 from rfl,
      div_self (hw ntEdge2).ne']; ring
  · rw [hker 2 0, outProbKernel_def, inProbKernel_def]
    simp only [h20, h02, ↓reduceIte]
    dsimp [W, w₂, w₄] at hout2 hin2 hw24 ⊢
    rw [edgeWeightMatrix_adj _ w h20, edgeWeightMatrix_adj _ w h02, hout2, hin2,
      show w ⟨(2, 0), h20⟩ = w ntEdge3 from rfl, show w ⟨(0, 2), h02⟩ = w ntEdge4 from rfl,
      div_self (hw ntEdge3).ne']
    field_simp; ring
  · rw [hker 2 1, outProbKernel_def, inProbKernel_def]
    simp only [show ¬ nonsymmetricTriangleDigraph.Adj 2 1 from by decide, h12, ↓reduceIte]
    dsimp [W, w₂, w₄] at hin2 ⊢
    rw [edgeWeightMatrix_adj _ w h12, hin2, show w ⟨(1, 2), h12⟩ = w ntEdge2 from rfl]; ring

/-- General-weight `α`-lazy probability distributions at all three vertices of
`nonsymmetricTriangleDigraph`. -/
theorem nonsymmetricTriangle_lazyProbDist_general
    {w : DigraphEdge nonsymmetricTriangleDigraph → ℝ} (hw : ∀ e, 0 < w e)
    (β : Fin 3 → ℝ) (α : ℝ) :
    let W := edgeWeightMatrix nonsymmetricTriangleDigraph w
    let w₁ := w ntEdge1
    let w₂ := w ntEdge2
    let w₄ := w ntEdge4
    lazyProbDist nonsymmetricTriangleDigraph W β 0 α 0 = α ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 0 α 1 =
      (1 - α) * (β 0 * w₁ / (w₁ + w₄)) ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 0 α 2 =
      (1 - α) * (1 - β 0 * w₁ / (w₁ + w₄)) ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 1 α 0 = (1 - α) * (1 - β 1) ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 1 α 1 = α ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 1 α 2 = (1 - α) * β 1 ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 2 α 0 =
      (1 - α) * (1 - (1 - β 2) * w₂ / (w₂ + w₄)) ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 2 α 1 =
      (1 - α) * ((1 - β 2) * w₂ / (w₂ + w₄)) ∧
    lazyProbDist nonsymmetricTriangleDigraph W β 2 α 2 = α := by
  intro W w₁ w₂ w₄
  have hloop := nonsymmetricTriangleDigraph_isLoopless
  rcases nonsymmetricTriangle_balancingProbKernel_general hw β with
    ⟨_, hk01, hk02, hk10, _, hk12, hk20, hk21, _⟩
  refine ⟨lazyProbDist_self _ hloop W β 0 α, ?_, ?_, ?_,
    lazyProbDist_self _ hloop W β 1 α, ?_, ?_, ?_, lazyProbDist_self _ hloop W β 2 α⟩
  · rw [lazyProbDist_ne _ W β (by decide : (1 : Fin 3) ≠ 0) α, hk01]
  · rw [lazyProbDist_ne _ W β (by decide : (2 : Fin 3) ≠ 0) α, hk02]
  · rw [lazyProbDist_ne _ W β (by decide : (0 : Fin 3) ≠ 1) α, hk10]
  · rw [lazyProbDist_ne _ W β (by decide : (2 : Fin 3) ≠ 1) α, hk12]
  · rw [lazyProbDist_ne _ W β (by decide : (0 : Fin 3) ≠ 2) α, hk20]
  · rw [lazyProbDist_ne _ W β (by decide : (1 : Fin 3) ≠ 2) α, hk21]

/-- Uniform initial edge weights `w₀ ≡ 1` on `nonsymmetricTriangleDigraph` (`σ = 4`). -/
def ntInitWeights : DigraphEdge nonsymmetricTriangleDigraph → ℝ := fun _ ↦ 1

@[simp]
theorem ntInitWeights_apply (e : DigraphEdge nonsymmetricTriangleDigraph) :
    ntInitWeights e = 1 := by rfl

/-- Total initial graph volume of `ntInitWeights` equals `4`. -/
theorem graphVolume_ntInitWeights :
    graphVolume nonsymmetricTriangleDigraph ntInitWeights = 4 := by
  rw [graphVolume_def, sum_digraphEdge_nonsymmetricTriangle]
  simp only [ntInitWeights_apply]; norm_num

/-- Uniform initial-weight (`w₀ ≡ 1`, `σ = 4`) `α`-lazy distributions on
`nonsymmetricTriangleDigraph`. -/
theorem nonsymmetricTriangle_lazyProbDist_init (β : Fin 3 → ℝ) (α : ℝ) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 0 α 0 = α ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 0 α 1 = (1 - α) * (β 0 / 2) ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 0 α 2 = (1 - α) * (1 - β 0 / 2) ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 1 α 0 = (1 - α) * (1 - β 1) ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 1 α 1 = α ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 1 α 2 = (1 - α) * β 1 ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 2 α 0 = (1 - α) * ((1 + β 2) / 2) ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 2 α 1 = (1 - α) * ((1 - β 2) / 2) ∧
    lazyProbDist nonsymmetricTriangleDigraph W₀ β 2 α 2 = α := by
  intro W₀
  rcases nonsymmetricTriangle_lazyProbDist_general
    (w := ntInitWeights) (fun _ ↦ zero_lt_one) β α with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  change lazyProbDist nonsymmetricTriangleDigraph W₀ β 0 α 1 = _ at h01
  change lazyProbDist nonsymmetricTriangleDigraph W₀ β 0 α 2 = _ at h02
  change lazyProbDist nonsymmetricTriangleDigraph W₀ β 2 α 0 = _ at h20
  change lazyProbDist nonsymmetricTriangleDigraph W₀ β 2 α 1 = _ at h21
  rw [ntInitWeights_apply, ntInitWeights_apply] at h01 h02 h20 h21
  exact ⟨h00, by linarith, by linarith, h10, h11, h12, by linarith, by linarith, h22⟩

end NonSymmetricTriangleSetup

/-! ### 2. Reusable Primal–Dual Transport and Curvature Helpers -/

section TransportHelpers

private def ntPlan (p00 p01 p02 p10 p11 p12 p20 p21 p22 : ℝ) (q : Fin 3 × Fin 3) : ℝ :=
  if q.1 = 0 ∧ q.2 = 0 then p00 else if q.1 = 0 ∧ q.2 = 1 then p01
  else if q.1 = 0 ∧ q.2 = 2 then p02 else if q.1 = 1 ∧ q.2 = 0 then p10
  else if q.1 = 1 ∧ q.2 = 1 then p11 else if q.1 = 1 ∧ q.2 = 2 then p12
  else if q.1 = 2 ∧ q.2 = 0 then p20 else if q.1 = 2 ∧ q.2 = 1 then p21
  else if q.1 = 2 ∧ q.2 = 2 then p22 else 0

/-- Explicit three-vertex potential `(v0, v1, v2)` on `Fin 3`. -/
@[expose] def ntPotential (v0 v1 v2 : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then v0 else if i = 1 then v1 else v2

/-- Definitional unfolding of `ntPotential`. -/
theorem ntPotential_def (v0 v1 v2 : ℝ) (i : Fin 3) :
    ntPotential v0 v1 v2 i = if i = 0 then v0 else if i = 1 then v1 else v2 := by rfl

@[simp, grind =]
theorem ntPotential_zero (v0 v1 v2 : ℝ) : ntPotential v0 v1 v2 0 = v0 := by rfl

@[simp, grind =]
theorem ntPotential_one (v0 v1 v2 : ℝ) : ntPotential v0 v1 v2 1 = v1 := by rfl

@[simp, grind =]
theorem ntPotential_two (v0 v1 v2 : ℝ) : ntPotential v0 v1 v2 2 = v2 := by rfl

/-- Pairwise difference criterion for `1`-Lipschitz potentials with respect to `ntUnitDist`. -/
theorem nt_directedLipschitz_of_bounds (f : Fin 3 → ℝ)
    (h : f 1 - f 0 ≤ 1 ∧ f 2 - f 1 ≤ 1 ∧ f 0 - f 2 ≤ 1 ∧
      f 2 - f 0 ≤ 1 ∧ f 0 - f 1 ≤ 2 ∧ f 1 - f 2 ≤ 2) :
    DirectedLipschitz ntUnitDist 1 f := by
  rcases h with ⟨h01, h12, h20, h02, h10, h21⟩
  rcases nonsymmetricTriangle_directedDistance with
    ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩
  intro u v; rw [one_mul]
  fin_cases u <;> fin_cases v <;>
    simp [hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22] <;> linarith

private lemma nt_isProbDist_init (β : Fin 3 → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin 3) :
    IsProbDist (lazyProbDist nonsymmetricTriangleDigraph
      (edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights) β x α) :=
  isProbDist_lazyProbDist_of_isStronglyConnected _ nonsymmetricTriangleDigraph_isStronglyConnected
    (fun u v huv ↦ by rw [edgeWeightMatrix_adj _ _ huv]; exact zero_lt_one) (hβ x) hα

private lemma nt_probWasserstein_of_entries
    {μ ν : Fin 3 → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {μ0 μ1 μ2 ν0 ν1 ν2 val : ℝ}
    (hμ_eq : μ 0 = μ0 ∧ μ 1 = μ1 ∧ μ 2 = μ2) (hν_eq : ν 0 = ν0 ∧ ν 1 = ν1 ∧ ν 2 = ν2)
    (p00 p01 p02 p10 p11 p12 p20 p21 p22 : ℝ)
    (hpos : 0 ≤ p00 ∧ 0 ≤ p01 ∧ 0 ≤ p02 ∧ 0 ≤ p10 ∧ 0 ≤ p11 ∧ 0 ≤ p12 ∧
      0 ≤ p20 ∧ 0 ≤ p21 ∧ 0 ≤ p22)
    (hmarg : p00 + p01 + p02 = μ0 ∧ p10 + p11 + p12 = μ1 ∧ p20 + p21 + p22 = μ2 ∧
      p00 + p10 + p20 = ν0 ∧ p01 + p11 + p21 = ν1 ∧ p02 + p12 + p22 = ν2 ∧
      p01 + p02 + 2 * p10 + p12 + p20 + 2 * p21 = val)
    (v0 v1 v2 : ℝ)
    (hdual : (v1 - v0 ≤ 1 ∧ v2 - v1 ≤ 1 ∧ v0 - v2 ≤ 1 ∧
      v2 - v0 ≤ 1 ∧ v0 - v1 ≤ 2 ∧ v1 - v2 ≤ 2) ∧
      v0 * (ν0 - μ0) + v1 * (ν1 - μ1) + v2 * (ν2 - μ2) = val) :
    probWassersteinDist ntUnitDist μ ν = val := by
  rcases hμ_eq with ⟨hμ0, hμ1, hμ2⟩
  rcases hν_eq with ⟨hν0, hν1, hν2⟩
  rcases hpos with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  rcases hmarg with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hcost_eq⟩
  rcases hdual with ⟨hlip, hdual_eq⟩
  let P := ntPlan p00 p01 p02 p10 p11 p12 p20 p21 p22
  let f := ntPotential v0 v1 v2
  rcases nonsymmetricTriangle_directedDistance with
    ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩
  rw [probWassersteinDist_eq_wassersteinDist ntUnitDist hμ hν, wassersteinDist_def]
  have hP_real : P ∈ RealPlans hμ.toPMF hν.toPMF := by
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [P, ntPlan, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    · rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
      fin_cases i <;> rw [Fin.sum_univ_three] <;>
        simp [P, ntPlan, hμ0, hμ1, hμ2, ← hr0, ← hr1, ← hr2, add_assoc]
    · rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
      fin_cases j <;> rw [Fin.sum_univ_three] <;>
        simp [P, ntPlan, hν0, hν1, hν2, ← hc0, ← hc1, ← hc2, add_assoc]
  have hle :
      directedWasserstein ntUnitDist hμ.toPMF hν.toPMF ≤ val := by
    have hcost := directedWasserstein_le_cost ntUnitDist (TransportMatrix.ofRealFun hP_real)
    have hce : ((TransportMatrix.ofRealFun hP_real).cost
        fun q : Fin 3 × Fin 3 ↦ ntUnitDist q.1 q.2) = val := by
      rw [TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, P, ntPlan, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
        and_false, false_and, hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22]
      linarith
    linarith
  have hge :
      val ≤ directedWasserstein ntUnitDist hμ.toPMF hν.toPMF := by
    have hflip : DirectedLipschitz ntUnitDist 1 f :=
      nt_directedLipschitz_of_bounds f (by simpa [f, ntPotential] using hlip)
    have hdual := sum_mul_sub_le_directedWasserstein ntUnitDist hμ.toPMF hν.toPMF hflip
    simp only [ProbabilityTheory.IsProbDist.toReal_toPMF_apply, Fin.sum_univ_three, f,
      ntPotential, Fin.isValue, Fin.reduceEq, ↓reduceIte, hμ0, hμ1, hμ2, hν0, hν1, hν2] at hdual
    linarith
  exact le_antisymm hle hge

private lemma nt_edge_unitDist (e : DigraphEdge nonsymmetricTriangleDigraph) :
    ntUnitDist e.1.1 e.1.2 = 1 := by
  rcases nonsymmetricTriangle_directedDistance with ⟨_, hd01, hd02, _, _, hd12, hd20, _, _⟩
  rcases eq_ntEdge e with rfl | rfl | rfl | rfl <;> assumption

private lemma nt_alphaRicci_and_lly_of_wasserstein
    (β : Fin 3 → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (e : DigraphEdge nonsymmetricTriangleDigraph)
    {α₀ κ₀ : ℝ} (hα₀_nonneg : 0 ≤ α₀) (hα₀_lt : α₀ < 1)
    (hW : ∀ α ∈ Set.Icc α₀ 1,
      probWassersteinDist ntUnitDist
        (lazyProbDist nonsymmetricTriangleDigraph
          (edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights) β e.1.1 α)
        (lazyProbDist nonsymmetricTriangleDigraph
          (edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights) β e.1.2 α) =
      1 - κ₀ * (1 - α)) :
    (∀ α ∈ Set.Icc α₀ 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph
        (edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights) β ntUnitDist
        e.1.1 e.1.2 α = κ₀ * (1 - α)) ∧
    llyCurvature nonsymmetricTriangleDigraph
      (edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights) β ntUnitDist
      e.1.1 e.1.2 = κ₀ ∧
    edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights e = κ₀ := by
  have hconn := nonsymmetricTriangleDigraph_isStronglyConnected
  let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
  have hwpos : ∀ u v, nonsymmetricTriangleDigraph.Adj u v → 0 < W₀ u v := fun u v huv ↦ by
    dsimp [W₀]; rw [edgeWeightMatrix_adj _ _ huv]; exact zero_lt_one
  have hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel nonsymmetricTriangleDigraph W₀ β z u :=
    fun z u ↦ balancingProbKernel_nonneg _ (fun a b hab ↦ (hwpos a b hab).le) (hβ z) u
  have hP_sum : ∀ z, ∑ u : Fin 3, balancingProbKernel nonsymmetricTriangleDigraph W₀ β z u = 1 :=
    fun z ↦ sum_balancingProbKernel_eq_one _ hconn hwpos β z
  have halpha : ∀ α ∈ Set.Icc α₀ 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist e.1.1 e.1.2 α =
        κ₀ * (1 - α) := fun α hα ↦ by
    rw [alphaRicciCurvature_eq_prob _ W₀ β ntUnitDist e.1.1 e.1.2 (hP_nonneg e.1.1)
      (hP_sum e.1.1) (hP_nonneg e.1.2) (hP_sum e.1.2) ⟨hα₀_nonneg.trans hα.1, hα.2⟩,
      hW α hα, nt_edge_unitDist e]
    ring
  have hlim := tendsto_alphaRicciCurvature_div nonsymmetricTriangleDigraph W₀ β ntUnitDist
    (DigraphEdge.ne_of_isLoopless nonsymmetricTriangleDigraph_isLoopless e)
    (hP_nonneg e.1.1) (hP_sum e.1.1) (hP_nonneg e.1.2) (hP_sum e.1.2)
  have hconst : Tendsto
      (fun α : ℝ ↦
        alphaRicciCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist e.1.1 e.1.2 α / (1 - α))
      (𝓝[<] (1 : ℝ)) (𝓝 κ₀) := by
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds hα₀_lt one_lt_two] with α hα hlt1
    rw [halpha α ⟨hα.1.le, hlt1.le⟩]
    have h1a : 1 - α ≠ 0 := (sub_pos.2 hlt1).ne'
    field_simp
  have hlly : llyCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist e.1.1 e.1.2 = κ₀ :=
    tendsto_nhds_unique hlim hconst
  exact ⟨halpha, hlly, by rw [edgeCurvature_def]; exact hlly⟩

private lemma nt_case_curvatures_of_wasserstein
    (β : Fin 3 → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    {α₀ κ₁ κ₂ κ₃ κ₄ : ℝ} (hα₀_nonneg : 0 ≤ α₀) (hα₀_lt : α₀ < 1)
    (hW : ∀ α ∈ Set.Icc α₀ 1,
      let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
      let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ β
      probWassersteinDist ntUnitDist (μ 0 α) (μ 1 α) = 1 - κ₁ * (1 - α) ∧
      probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) = 1 - κ₂ * (1 - α) ∧
      probWassersteinDist ntUnitDist (μ 2 α) (μ 0 α) = 1 - κ₃ * (1 - α) ∧
      probWassersteinDist ntUnitDist (μ 0 α) (μ 2 α) = 1 - κ₄ * (1 - α)) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    (∀ α ∈ Set.Icc α₀ 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 0 1 α = κ₁ * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 1 2 α = κ₂ * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 2 0 α = κ₃ * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 0 2 α = κ₄ * (1 - α)) ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 0 1 = κ₁ ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 1 2 = κ₂ ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 2 0 = κ₃ ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ β ntUnitDist 0 2 = κ₄ ∧
    edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge1 = κ₁ ∧
    edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge2 = κ₂ ∧
    edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge3 = κ₃ ∧
    edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge4 = κ₄ := by
  have h1 := nt_alphaRicci_and_lly_of_wasserstein β hβ ntEdge1 hα₀_nonneg hα₀_lt
    fun α hα ↦ (hW α hα).1
  have h2 := nt_alphaRicci_and_lly_of_wasserstein β hβ ntEdge2 hα₀_nonneg hα₀_lt
    fun α hα ↦ (hW α hα).2.1
  have h3 := nt_alphaRicci_and_lly_of_wasserstein β hβ ntEdge3 hα₀_nonneg hα₀_lt
    fun α hα ↦ (hW α hα).2.2.1
  have h4 := nt_alphaRicci_and_lly_of_wasserstein β hβ ntEdge4 hα₀_nonneg hα₀_lt
    fun α hα ↦ (hW α hα).2.2.2
  exact ⟨fun α hα ↦ ⟨h1.1 α hα, h2.1 α hα, h3.1 α hα, h4.1 α hα⟩,
    h1.2.1, h2.2.1, h3.2.1, h4.2.1, h1.2.2, h2.2.2, h3.2.2, h4.2.2⟩

private lemma nt_sigmaAvgCurvature_eval (β : Fin 3 → ℝ) {κ₁ κ₂ κ₃ κ₄ : ℝ}
    (hk1 : edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge1 = κ₁)
    (hk2 : edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge2 = κ₂)
    (hk3 : edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge3 = κ₃)
    (hk4 : edgeCurvature nonsymmetricTriangleDigraph β ntUnitDist ntInitWeights ntEdge4 = κ₄) :
    sigmaAvgCurvature nonsymmetricTriangleDigraph β ntUnitDist 4 ntInitWeights =
      (κ₁ + κ₂ + κ₃ + κ₄) / 4 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph β ntUnitDist 4 ntInitWeights ntEdge1 =
      (κ₁ + κ₂ + κ₃ + κ₄) / 4 - κ₁ ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph β ntUnitDist 4 ntInitWeights ntEdge2 =
      (κ₁ + κ₂ + κ₃ + κ₄) / 4 - κ₂ ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph β ntUnitDist 4 ntInitWeights ntEdge3 =
      (κ₁ + κ₂ + κ₃ + κ₄) / 4 - κ₃ ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph β ntUnitDist 4 ntInitWeights ntEdge4 =
      (κ₁ + κ₂ + κ₃ + κ₄) / 4 - κ₄ := by
  have havg : sigmaAvgCurvature nonsymmetricTriangleDigraph β ntUnitDist 4 ntInitWeights =
      (κ₁ + κ₂ + κ₃ + κ₄) / 4 := by
    rw [sigmaAvgCurvature_def, avgCurvature_def, sum_digraphEdge_nonsymmetricTriangle,
      hk1, hk2, hk3, hk4]
    simp only [ntInitWeights_apply]; ring
  refine ⟨havg, ?_, ?_, ?_, ?_⟩ <;>
    rw [sigmaRicciFlowField_eq_mul_sigmaAvgCurvature, havg] <;>
    simp only [ntInitWeights_apply, hk1, hk2, hk3, hk4] <;> ring

end TransportHelpers

/-! ### 3. Exact Computations for Cases 1–4 (`t = 0`, `w₀ ≡ 1`, `σ = 4`) -/

section Case1Computations

/-- Uniform balancing factor `β ≡ 1/2` on `nonsymmetricTriangleDigraph`. -/
noncomputable def case1Beta : Fin 3 → ℝ := fun _ ↦ 1 / 2

@[simp]
theorem case1Beta_apply (x : Fin 3) : case1Beta x = 1 / 2 := by rfl

/-- `case1Beta` takes values in `[0, 1]`. -/
theorem case1Beta_mem_Icc (x : Fin 3) : case1Beta x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [case1Beta_apply]; constructor <;> norm_num

/-- Exact $W_1$ transport distances along all four edges of `nonsymmetricTriangleDigraph` for
`β ≡ 1/2`, `w₀ ≡ 1`, and `α ∈ [1/2, 1]`. -/
theorem case1_wasserstein {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ case1Beta
    probWassersteinDist ntUnitDist (μ 0 α) (μ 1 α) = α ∧
    probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) = α ∧
    probWassersteinDist ntUnitDist (μ 2 α) (μ 0 α) = α - 3 / 4 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 0 α) (μ 2 α) = α - 3 / 4 * (1 - α) := by
  intro W₀ μ
  have hprob := nt_isProbDist_init case1Beta case1Beta_mem_Icc ⟨by linarith [hα.1], hα.2⟩
  rcases nonsymmetricTriangle_lazyProbDist_init case1Beta α with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  simp only [case1Beta_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 1) ⟨h00, h01, h02⟩ ⟨h10, h11, h12⟩
      ((1 - α) / 2) (α - (1 - α) / 2) 0 0 ((1 - α) / 4) 0 0 ((1 - α) / 4) ((1 - α) / 2)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 1 (-1) ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 1) (hprob 2) ⟨h10, h11, h12⟩ ⟨h20, h21, h22⟩
      ((1 - α) / 2) 0 0 ((1 - α) / 4) ((1 - α) / 4) (α - (1 - α) / 2) 0 0 ((1 - α) / 2)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 (-1) 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 2) (hprob 0) ⟨h20, h21, h22⟩ ⟨h00, h01, h02⟩
      (3 / 4 * (1 - α)) 0 0 0 (1 / 4 * (1 - α)) 0 (α - 3 / 4 * (1 - α)) 0 (3 / 4 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 0 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 2) ⟨h00, h01, h02⟩ ⟨h20, h21, h22⟩
      (3 / 4 * (1 - α)) 0 (α - 3 / 4 * (1 - α)) 0 (1 / 4 * (1 - α)) 0 0 0 (3 / 4 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 0 1 ⟨by norm_num, by ring⟩

/-- Exact `α`-Ricci and Lin–Lu–Yau curvatures on `nonsymmetricTriangleDigraph` for `β ≡ 1/2`
and `w₀ ≡ 1`. -/
theorem case1_curvatures :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    (∀ α ∈ Set.Icc (1 / 2 : ℝ) 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 0 1 α = 1 - α ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 1 2 α = 1 - α ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 2 0 α =
        7 / 4 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 0 2 α =
        7 / 4 * (1 - α)) ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 0 1 = 1 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 1 2 = 1 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 2 0 = 7 / 4 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case1Beta ntUnitDist 0 2 = 7 / 4 ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist ntInitWeights ntEdge1 = 1 ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist ntInitWeights ntEdge2 = 1 ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist ntInitWeights ntEdge3 = 7 / 4 ∧
    edgeCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist ntInitWeights ntEdge4 =
      7 / 4 := by
  simpa only [one_mul] using
    nt_case_curvatures_of_wasserstein case1Beta case1Beta_mem_Icc (κ₁ := 1) (κ₂ := 1)
      (κ₃ := 7 / 4) (κ₄ := 7 / 4) (by norm_num) (by norm_num) fun α hα ↦ by
        rcases case1_wasserstein hα with ⟨w1, w2, w3, w4⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Average curvature `κ̄_σ = 11 / 8` and initial ODE vector field signs for `β ≡ 1/2`, `σ = 4`,
and `w₀ ≡ 1`. -/
theorem case1_sigmaAvgCurvature_and_signs :
    sigmaAvgCurvature nonsymmetricTriangleDigraph case1Beta ntUnitDist 4 ntInitWeights = 11 / 8 ∧
    0 < sigmaRicciFlowField nonsymmetricTriangleDigraph case1Beta ntUnitDist 4
      ntInitWeights ntEdge1 ∧
    0 < sigmaRicciFlowField nonsymmetricTriangleDigraph case1Beta ntUnitDist 4
      ntInitWeights ntEdge2 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case1Beta ntUnitDist 4
      ntInitWeights ntEdge3 < 0 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case1Beta ntUnitDist 4
      ntInitWeights ntEdge4 < 0 := by
  rcases case1_curvatures with ⟨_, _, _, _, _, hk1, hk2, hk3, hk4⟩
  rcases nt_sigmaAvgCurvature_eval case1Beta hk1 hk2 hk3 hk4 with ⟨havg, hf1, hf2, hf3, hf4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Case1Computations

section Case2Computations

/-- Total-incident-edge degree ratio balancing factor `deg^{out}_x / (deg^{out}_x + deg^{in}_x)`. -/
noncomputable def incidentDegRatioBalance {V : Type*} [Fintype V] (D : Digraph V) (x : V) : ℝ :=
  (D.outDegree x : ℝ) / ((D.outDegree x + D.inDegree x) : ℝ)

/-- Definitional unfolding of `incidentDegRatioBalance`. -/
theorem incidentDegRatioBalance_def {V : Type*} [Fintype V] (D : Digraph V) (x : V) :
    incidentDegRatioBalance D x =
      (D.outDegree x : ℝ) / ((D.outDegree x + D.inDegree x) : ℝ) := by rfl

/-- When in- and out-neighborhoods at `x` are disjoint, `incidentDegRatioBalance` coincides with
`degRatioBalance`. -/
theorem incidentDegRatioBalance_eq_degRatioBalance_of_disjoint {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] {x : V}
    (hdisj : Disjoint (inNeighbors D x) (outNeighbors D x)) :
    incidentDegRatioBalance D x = degRatioBalance D x := by
  classical
  have hcard : degree D x = D.outDegree x + D.inDegree x := by
    rw [degree_def, neighbors_eq_union D x, Finset.card_union_of_disjoint hdisj,
      card_inNeighbors_eq_inDegree, card_outNeighbors_eq_outDegree, add_comm]
  rw [incidentDegRatioBalance_def, degRatioBalance_def, hcard]
  push_cast
  rfl

/-- `incidentDegRatioBalance` always takes values in `[0, 1]`. -/
theorem incidentDegRatioBalance_mem_Icc {V : Type*} [Fintype V] (D : Digraph V) (x : V) :
    incidentDegRatioBalance D x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [incidentDegRatioBalance_def]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : ((D.outDegree x + D.inDegree x) : ℝ) = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))).2
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Evaluation of `incidentDegRatioBalance` on `nonsymmetricTriangleDigraph` yields
`(2/3, 1/2, 1/3)`. -/
theorem nonsymmetricTriangle_incidentDegRatioBalance :
    incidentDegRatioBalance nonsymmetricTriangleDigraph 0 = 2 / 3 ∧
    incidentDegRatioBalance nonsymmetricTriangleDigraph 1 = 1 / 2 ∧
    incidentDegRatioBalance nonsymmetricTriangleDigraph 2 = 1 / 3 := by
  have hout : ∀ x : Fin 3,
      nonsymmetricTriangleDigraph.outDegree x = if x = 0 then 2 else 1 := fun x ↦ by
    rw [nonsymmetricTriangleDigraph.outDegree_eq_card_filter x]
    fin_cases x <;> decide
  have hin : ∀ x : Fin 3,
      nonsymmetricTriangleDigraph.inDegree x = if x = 2 then 2 else 1 := fun x ↦ by
    rw [nonsymmetricTriangleDigraph.inDegree_eq_card_filter x]
    fin_cases x <;> decide
  simp only [incidentDegRatioBalance_def, hout 0, hin 0, hout 1, hin 1, hout 2, hin 2]
  norm_num

/-- Evaluation of `degRatioBalance` (using `degree = |inNeighbors ∪ outNeighbors|`) on
`nonsymmetricTriangleDigraph` yields `(1, 1/2, 1/2)`. -/
theorem nonsymmetricTriangle_degRatioBalance :
    degRatioBalance nonsymmetricTriangleDigraph 0 = 1 ∧
    degRatioBalance nonsymmetricTriangleDigraph 1 = 1 / 2 ∧
    degRatioBalance nonsymmetricTriangleDigraph 2 = 1 / 2 := by
  have hout : ∀ x : Fin 3,
      nonsymmetricTriangleDigraph.outDegree x = if x = 0 then 2 else 1 := fun x ↦ by
    rw [nonsymmetricTriangleDigraph.outDegree_eq_card_filter x]
    fin_cases x <;> decide
  have hdeg : ∀ x : Fin 3, degree nonsymmetricTriangleDigraph x = 2 := fun x ↦ by
    rw [degree_def, neighbors_def]
    fin_cases x <;> decide
  simp only [degRatioBalance_def, hout 0, hout 1, hout 2, hdeg 0, hdeg 1, hdeg 2]
  norm_num

/-- Degree-ratio balancing factor `β = (2/3, 1/2, 1/3)` on `nonsymmetricTriangleDigraph`. -/
noncomputable def case2Beta : Fin 3 → ℝ :=
  incidentDegRatioBalance nonsymmetricTriangleDigraph

/-- `case2Beta` takes values in `[0, 1]`. -/
theorem case2Beta_mem_Icc (x : Fin 3) : case2Beta x ∈ Set.Icc (0 : ℝ) 1 :=
  incidentDegRatioBalance_mem_Icc nonsymmetricTriangleDigraph x

/-- Exact $W_1$ transport distances along all four edges of `nonsymmetricTriangleDigraph` for
`β = (2/3, 1/2, 1/3)`, `w₀ ≡ 1`, and `α ∈ [1/2, 1]`. -/
theorem case2_wasserstein {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ case2Beta
    probWassersteinDist ntUnitDist (μ 0 α) (μ 1 α) = α - 1 / 6 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) = α - 1 / 6 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 2 α) (μ 0 α) = α - 2 / 3 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 0 α) (μ 2 α) = α - 2 / 3 * (1 - α) := by
  intro W₀ μ
  have hprob := nt_isProbDist_init case2Beta case2Beta_mem_Icc ⟨by linarith [hα.1], hα.2⟩
  rcases nonsymmetricTriangle_incidentDegRatioBalance with ⟨hb0, hb1, hb2⟩
  change case2Beta 0 = 2 / 3 at hb0; change case2Beta 1 = 1 / 2 at hb1
  change case2Beta 2 = 1 / 3 at hb2
  rcases nonsymmetricTriangle_lazyProbDist_init case2Beta α with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  rw [hb0] at h01 h02; rw [hb1] at h10 h12; rw [hb2] at h20 h21
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 1) ⟨h00, h01, h02⟩ ⟨h10, h11, h12⟩
      (1 / 2 * (1 - α)) (α - 1 / 2 * (1 - α)) 0 0 (1 / 3 * (1 - α)) 0 0 (1 / 6 * (1 - α))
      (1 / 2 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 1 (-1) ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 1) (hprob 2) ⟨h10, h11, h12⟩ ⟨h20, h21, h22⟩
      (1 / 2 * (1 - α)) 0 0 (1 / 6 * (1 - α)) (1 / 3 * (1 - α)) (α - 1 / 2 * (1 - α)) 0 0
      (1 / 2 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 (-1) 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 2) (hprob 0) ⟨h20, h21, h22⟩ ⟨h00, h01, h02⟩
      (2 / 3 * (1 - α)) 0 0 0 (1 / 3 * (1 - α)) 0 (α - 2 / 3 * (1 - α)) 0 (2 / 3 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 0 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 2) ⟨h00, h01, h02⟩ ⟨h20, h21, h22⟩
      (2 / 3 * (1 - α)) 0 (α - 2 / 3 * (1 - α)) 0 (1 / 3 * (1 - α)) 0 0 0 (2 / 3 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 0 1 ⟨by norm_num, by ring⟩

/-- Exact `α`-Ricci and Lin–Lu–Yau curvatures on `nonsymmetricTriangleDigraph` for
`β = (2/3, 1/2, 1/3)` and `w₀ ≡ 1`. -/
theorem case2_curvatures :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    (∀ α ∈ Set.Icc (1 / 2 : ℝ) 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 0 1 α =
        7 / 6 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 1 2 α =
        7 / 6 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 2 0 α =
        5 / 3 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 0 2 α =
        5 / 3 * (1 - α)) ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 0 1 = 7 / 6 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 1 2 = 7 / 6 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 2 0 = 5 / 3 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case2Beta ntUnitDist 0 2 = 5 / 3 ∧
    edgeCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist ntInitWeights ntEdge1 = 7 / 6 ∧
    edgeCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist ntInitWeights ntEdge2 = 7 / 6 ∧
    edgeCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist ntInitWeights ntEdge3 = 5 / 3 ∧
    edgeCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist ntInitWeights ntEdge4 =
      5 / 3 := by
  refine nt_case_curvatures_of_wasserstein case2Beta case2Beta_mem_Icc (κ₁ := 7 / 6) (κ₂ := 7 / 6)
    (κ₃ := 5 / 3) (κ₄ := 5 / 3) (by norm_num) (by norm_num) fun α hα ↦ ?_
  rcases case2_wasserstein hα with ⟨w1, w2, w3, w4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Repaired average curvature `κ̄_σ = 17 / 12` and initial ODE vector field signs for
`β = (2/3, 1/2, 1/3)`, `σ = 4`, and `w₀ ≡ 1`. -/
theorem case2_sigmaAvgCurvature_and_signs :
    sigmaAvgCurvature nonsymmetricTriangleDigraph case2Beta ntUnitDist 4 ntInitWeights = 17 / 12 ∧
    0 < sigmaRicciFlowField nonsymmetricTriangleDigraph case2Beta ntUnitDist 4
      ntInitWeights ntEdge1 ∧
    0 < sigmaRicciFlowField nonsymmetricTriangleDigraph case2Beta ntUnitDist 4
      ntInitWeights ntEdge2 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case2Beta ntUnitDist 4
      ntInitWeights ntEdge3 < 0 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case2Beta ntUnitDist 4
      ntInitWeights ntEdge4 < 0 := by
  rcases case2_curvatures with ⟨_, _, _, _, _, hk1, hk2, hk3, hk4⟩
  rcases nt_sigmaAvgCurvature_eval case2Beta hk1 hk2 hk3 hk4 with ⟨havg, hf1, hf2, hf3, hf4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Case2Computations

section Case3Computations

/-- Inflow-dominated balancing factor `β ≡ 1/5` on `nonsymmetricTriangleDigraph`. -/
noncomputable def case3Beta : Fin 3 → ℝ := fun _ ↦ 1 / 5

@[simp]
theorem case3Beta_apply (x : Fin 3) : case3Beta x = 1 / 5 := by rfl

/-- `case3Beta` takes values in `[0, 1]`. -/
theorem case3Beta_mem_Icc (x : Fin 3) : case3Beta x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [case3Beta_apply]; constructor <;> norm_num

/-- Exact $W_1$ transport distances along all four edges of `nonsymmetricTriangleDigraph` for
`β ≡ 1/5`, `w₀ ≡ 1`, and `α ∈ [1/2, 1]`. -/
theorem case3_wasserstein {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ case3Beta
    probWassersteinDist ntUnitDist (μ 0 α) (μ 1 α) = α + 3 / 5 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) = α - 1 / 5 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 2 α) (μ 0 α) = α - 3 / 10 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 0 α) (μ 2 α) = α - 3 / 5 * (1 - α) := by
  intro W₀ μ
  have hprob := nt_isProbDist_init case3Beta case3Beta_mem_Icc ⟨by linarith [hα.1], hα.2⟩
  rcases nonsymmetricTriangle_lazyProbDist_init case3Beta α with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  simp only [case3Beta_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 1) ⟨h00, h01, h02⟩ ⟨h10, h11, h12⟩
      (4 / 5 * (1 - α)) (α - 4 / 5 * (1 - α)) 0 0 (1 / 10 * (1 - α)) 0 0 (7 / 10 * (1 - α))
      (1 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 1 (-1) ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 1) (hprob 2) ⟨h10, h11, h12⟩ ⟨h20, h21, h22⟩
      (3 / 5 * (1 - α)) 0 (1 / 5 * (1 - α)) 0 (2 / 5 * (1 - α)) (α - 2 / 5 * (1 - α)) 0 0
      (1 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 0 1 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 2) (hprob 0) ⟨h20, h21, h22⟩ ⟨h00, h01, h02⟩
      (3 / 5 * (1 - α)) 0 0 (3 / 10 * (1 - α)) (1 / 10 * (1 - α)) 0 (α - 9 / 10 * (1 - α)) 0
      (9 / 10 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 (-1) 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 2) ⟨h00, h01, h02⟩ ⟨h20, h21, h22⟩
      (3 / 5 * (1 - α)) (3 / 10 * (1 - α)) (α - 9 / 10 * (1 - α)) 0 (1 / 10 * (1 - α)) 0 0 0
      (9 / 10 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 1 1 ⟨by norm_num, by ring⟩

/-- Exact `α`-Ricci and Lin–Lu–Yau curvatures on `nonsymmetricTriangleDigraph` for `β ≡ 1/5`
and `w₀ ≡ 1`. -/
theorem case3_curvatures :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    (∀ α ∈ Set.Icc (1 / 2 : ℝ) 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 0 1 α =
        2 / 5 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 1 2 α =
        6 / 5 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 2 0 α =
        13 / 10 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 0 2 α =
        8 / 5 * (1 - α)) ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 0 1 = 2 / 5 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 1 2 = 6 / 5 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 2 0 = 13 / 10 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case3Beta ntUnitDist 0 2 = 8 / 5 ∧
    edgeCurvature nonsymmetricTriangleDigraph case3Beta ntUnitDist ntInitWeights ntEdge1 = 2 / 5 ∧
    edgeCurvature nonsymmetricTriangleDigraph case3Beta ntUnitDist ntInitWeights ntEdge2 = 6 / 5 ∧
    edgeCurvature nonsymmetricTriangleDigraph case3Beta ntUnitDist ntInitWeights ntEdge3 =
      13 / 10 ∧
    edgeCurvature nonsymmetricTriangleDigraph case3Beta ntUnitDist ntInitWeights ntEdge4 =
      8 / 5 := by
  refine nt_case_curvatures_of_wasserstein case3Beta case3Beta_mem_Icc (κ₁ := 2 / 5) (κ₂ := 6 / 5)
    (κ₃ := 13 / 10) (κ₄ := 8 / 5) (by norm_num) (by norm_num) fun α hα ↦ ?_
  rcases case3_wasserstein hα with ⟨w1, w2, w3, w4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Average curvature `κ̄_σ = 9 / 8` and initial ODE vector field signs for `β ≡ 1/5`, `σ = 4`,
and `w₀ ≡ 1`. -/
theorem case3_sigmaAvgCurvature_and_signs :
    sigmaAvgCurvature nonsymmetricTriangleDigraph case3Beta ntUnitDist 4 ntInitWeights = 9 / 8 ∧
    0 < sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
      ntInitWeights ntEdge1 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
      ntInitWeights ntEdge2 < 0 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
      ntInitWeights ntEdge3 < 0 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
      ntInitWeights ntEdge4 < 0 := by
  rcases case3_curvatures with ⟨_, _, _, _, _, hk1, hk2, hk3, hk4⟩
  rcases nt_sigmaAvgCurvature_eval case3Beta hk1 hk2 hk3 hk4 with ⟨havg, hf1, hf2, hf3, hf4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Case3Computations

section Case4Computations

/-- Outflow-dominated balancing factor `β ≡ 4/5` on `nonsymmetricTriangleDigraph`. -/
noncomputable def case4Beta : Fin 3 → ℝ := fun _ ↦ 4 / 5

@[simp]
theorem case4Beta_apply (x : Fin 3) : case4Beta x = 4 / 5 := by rfl

/-- `case4Beta` takes values in `[0, 1]`. -/
theorem case4Beta_mem_Icc (x : Fin 3) : case4Beta x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [case4Beta_apply]; constructor <;> norm_num

/-- Exact $W_1$ transport distances along all four edges of `nonsymmetricTriangleDigraph` for
`β ≡ 4/5`, `w₀ ≡ 1`, and `α ∈ [1/2, 1]`. -/
theorem case4_wasserstein {α : ℝ} (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    let μ := lazyProbDist nonsymmetricTriangleDigraph W₀ case4Beta
    probWassersteinDist ntUnitDist (μ 0 α) (μ 1 α) = α - 1 / 5 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 1 α) (μ 2 α) = α + 3 / 5 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 2 α) (μ 0 α) = α - 3 / 10 * (1 - α) ∧
    probWassersteinDist ntUnitDist (μ 0 α) (μ 2 α) = α - 3 / 5 * (1 - α) := by
  intro W₀ μ
  have hprob := nt_isProbDist_init case4Beta case4Beta_mem_Icc ⟨by linarith [hα.1], hα.2⟩
  rcases nonsymmetricTriangle_lazyProbDist_init case4Beta α with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  simp only [case4Beta_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 1) ⟨h00, h01, h02⟩ ⟨h10, h11, h12⟩
      (1 / 5 * (1 - α)) (α - 2 / 5 * (1 - α)) (1 / 5 * (1 - α)) 0 (2 / 5 * (1 - α)) 0 0 0
      (3 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 1 1 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 1) (hprob 2) ⟨h10, h11, h12⟩ ⟨h20, h21, h22⟩
      (1 / 5 * (1 - α)) 0 0 (7 / 10 * (1 - α)) (1 / 10 * (1 - α)) (α - 4 / 5 * (1 - α)) 0 0
      (4 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 (-1) 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 2) (hprob 0) ⟨h20, h21, h22⟩ ⟨h00, h01, h02⟩
      (9 / 10 * (1 - α)) 0 0 0 (1 / 10 * (1 - α)) 0 (α - 9 / 10 * (1 - α)) (3 / 10 * (1 - α))
      (3 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 1 2 0 ⟨by norm_num, by ring⟩
  · refine nt_probWasserstein_of_entries (hprob 0) (hprob 2) ⟨h00, h01, h02⟩ ⟨h20, h21, h22⟩
      (9 / 10 * (1 - α)) 0 (α - 9 / 10 * (1 - α)) 0 (1 / 10 * (1 - α)) (3 / 10 * (1 - α)) 0 0
      (3 / 5 * (1 - α))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hα.1, hα.2])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring) 0 0 1 ⟨by norm_num, by ring⟩

/-- Exact `α`-Ricci and Lin–Lu–Yau curvatures on `nonsymmetricTriangleDigraph` for `β ≡ 4/5`
and `w₀ ≡ 1`. -/
theorem case4_curvatures :
    let W₀ := edgeWeightMatrix nonsymmetricTriangleDigraph ntInitWeights
    (∀ α ∈ Set.Icc (1 / 2 : ℝ) 1,
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 0 1 α =
        6 / 5 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 1 2 α =
        2 / 5 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 2 0 α =
        13 / 10 * (1 - α) ∧
      alphaRicciCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 0 2 α =
        8 / 5 * (1 - α)) ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 0 1 = 6 / 5 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 1 2 = 2 / 5 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 2 0 = 13 / 10 ∧
    llyCurvature nonsymmetricTriangleDigraph W₀ case4Beta ntUnitDist 0 2 = 8 / 5 ∧
    edgeCurvature nonsymmetricTriangleDigraph case4Beta ntUnitDist ntInitWeights ntEdge1 = 6 / 5 ∧
    edgeCurvature nonsymmetricTriangleDigraph case4Beta ntUnitDist ntInitWeights ntEdge2 = 2 / 5 ∧
    edgeCurvature nonsymmetricTriangleDigraph case4Beta ntUnitDist ntInitWeights ntEdge3 =
      13 / 10 ∧
    edgeCurvature nonsymmetricTriangleDigraph case4Beta ntUnitDist ntInitWeights ntEdge4 =
      8 / 5 := by
  refine nt_case_curvatures_of_wasserstein case4Beta case4Beta_mem_Icc (κ₁ := 6 / 5) (κ₂ := 2 / 5)
    (κ₃ := 13 / 10) (κ₄ := 8 / 5) (by norm_num) (by norm_num) fun α hα ↦ ?_
  rcases case4_wasserstein hα with ⟨w1, w2, w3, w4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Average curvature `κ̄_σ = 9 / 8` and initial ODE vector field signs for `β ≡ 4/5`, `σ = 4`,
and `w₀ ≡ 1`. -/
theorem case4_sigmaAvgCurvature_and_signs :
    sigmaAvgCurvature nonsymmetricTriangleDigraph case4Beta ntUnitDist 4 ntInitWeights = 9 / 8 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge1 < 0 ∧
    0 < sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge2 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge3 < 0 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge4 < 0 := by
  rcases case4_curvatures with ⟨_, _, _, _, _, hk1, hk2, hk3, hk4⟩
  rcases nt_sigmaAvgCurvature_eval case4Beta hk1 hk2 hk3 hk4 with ⟨havg, hf1, hf2, hf3, hf4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Complementary balancing symmetry (`1/5 + 4/5 = 1`) swaps the initial Ricci flow vector field
components on `e₁` and `e₂` while preserving `e₃`, `e₄`, and `σ`-average curvature. -/
theorem case3_case4_symmetry :
    sigmaAvgCurvature nonsymmetricTriangleDigraph case4Beta ntUnitDist 4 ntInitWeights =
      sigmaAvgCurvature nonsymmetricTriangleDigraph case3Beta ntUnitDist 4 ntInitWeights ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge1 =
      sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
        ntInitWeights ntEdge2 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge2 =
      sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
        ntInitWeights ntEdge1 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge3 =
      sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
        ntInitWeights ntEdge3 ∧
    sigmaRicciFlowField nonsymmetricTriangleDigraph case4Beta ntUnitDist 4
      ntInitWeights ntEdge4 =
      sigmaRicciFlowField nonsymmetricTriangleDigraph case3Beta ntUnitDist 4
        ntInitWeights ntEdge4 := by
  rcases case3_curvatures with ⟨_, _, _, _, _, h31, h32, h33, h34⟩
  rcases case4_curvatures with ⟨_, _, _, _, _, h41, h42, h43, h44⟩
  have havg3 := case3_sigmaAvgCurvature_and_signs.1
  have havg4 := case4_sigmaAvgCurvature_and_signs.1
  refine ⟨havg4.trans havg3.symm, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sigmaRicciFlowField_eq_mul_sigmaAvgCurvature, havg3, havg4, ntInitWeights_apply,
      h31, h32, h33, h34, h41, h42, h43, h44]

end Case4Computations

end Papers.arxiv_2509_19989
