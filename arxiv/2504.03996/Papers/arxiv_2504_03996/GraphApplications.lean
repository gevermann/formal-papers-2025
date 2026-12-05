module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2504_03996.CovarianceBounds
public import Papers.arxiv_2504_03996.DROTheorem

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Graph Laplacian Applications, QUBO Shift, and Block Separability

This module formalizes Section 5.4 (`main1.tex:1920–2071`, Examples `\label{exa:subquantile}` and
`\label{exa:energy}`), the `Table \ref{tab:complexity}` binary diagonal-shift footnote
(`main1.tex:165–166`), and Section 7 (`\label{sec:conclusion}`, `main1.tex:2690–2701`) of Burer,
Natarajan, and Willemsen (`arXiv:2504.03996v3`):

- **Graph and grounded Laplacian quadratic energy (`main1.tex:1920–1960`)**: `graphQuadEnergy`,
  `graphQuadEnergy_eq_sum_sq`, `graphQuadEnergy_nonneg`, `isSymm_graphLapMatrix`,
  `isSubmodularMatrix_graphLapMatrix`, `posSemidef_graphLapMatrix`, `lapMatrix_mulVec_const`,
  `graphQuadEnergy_const`, `groundedLapMatrix`, `groundedGraphQuadEnergy`,
  `groundedGraphQuadEnergy_eq_sum_sq`, `posSemidef_groundedLapMatrix`,
  `posDef_groundedLapMatrix_of_connected`, and `posDef_groundedLapMatrix_pathGraph_endpoints`.
- **Example 4 — Worst-case subquantile**: `subquantile`, `subquantile_zero_eq_expectation`,
  `worstCaseSubquantile`, `ambiguitySetR`, `groundedSubquantilePiecesA`, `subquantilePiecesA`,
  `groundedSubquantile_eq_neg_droInner`, `groundedSubquantile_eq_neg_delageYeInner`,
  `groundedSubquantile_lower_bound_P` (unconditional for all `n`),
  `groundedSubquantile_lower_bound_P_of_le_three`, `groundedSubquantile_P_eq_sdp_of_le_three`,
  `groundedSubquantile_lower_bound_Q`, and their ungrounded (`S = ∅`) specializations.
- **Example 5 — Minimum expected graph energy**: `diagMomentSet`,
  `minExpectedGraphEnergy`, `minExpectedGraphEnergy_eq_neg_covarianceProblem`,
  `minExpectedGraphEnergy_ge_neg_covarianceSDPOptVal` (unconditional for all `n`),
  `minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal`,
  `minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal_of_le_two`,
  `minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal_of_le_three`, and
  `bivariatePairwiseEnergyBound_le`.
- **Binary diagonal shift (`Table \ref{tab:complexity}` footnote, `main1.tex:165–166`) and
  Section 7 block separability (`\label{sec:conclusion}`, `main1.tex:2690–2701`)**:
  `qubo_convex_shift_eq`, `qubo_convex_shift_posSemidef`,
  `qubo_convex_shift_minEigenvalue_posSemidef`, `blockRLTUpperBound`, `qsmbBlockSDPFeasible`,
  and `qsmb_block_separable_eq` for arbitrary finite block partitions `P : Fin n → ι`.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped BigOperators Matrix

private lemma integrable_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) m) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) m) :
    (∫ x, ∑ i ∈ s, f i x ∂m) = ∑ i ∈ s, ∫ x, f i x ∂m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_eq s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]


section GraphLaplacianEnergy

/-- Quadratic energy `E(ξ) := ξᵀ L ξ` of a vertex potential `ξ : Fin n → ℝ` on a simple
graph `G` with Laplacian matrix `L = G.lapMatrix ℝ` (`main1.tex:1934`). -/
def graphQuadEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ξ : Fin n → ℝ) : ℝ :=
  quadFun (G.lapMatrix ℝ) 0 0 ξ

theorem graphQuadEnergy_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ξ : Fin n → ℝ) :
    graphQuadEnergy G ξ = quadFun (G.lapMatrix ℝ) 0 0 ξ :=
  rfl

/-- Edge-difference sum identity `E(ξ) = ∑_{i ~ j} (1/2) (ξ_i - ξ_j)^2` (`main1.tex:1934`). -/
theorem graphQuadEnergy_eq_sum_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ξ : Fin n → ℝ) :
    graphQuadEnergy G ξ =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 / 2 : ℝ) * (ξ i - ξ j) ^ 2 else 0 := by
  have hlap := G.lapMatrix_toLinearMap₂' ℝ ξ
  rw [Matrix.toLinearMap₂'_apply'] at hlap
  have hq : graphQuadEnergy G ξ = ξ ⬝ᵥ (G.lapMatrix ℝ *ᵥ ξ) := by
    simp [graphQuadEnergy, quadFun_def]
  rw [hq, hlap, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

theorem graphQuadEnergy_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ξ : Fin n → ℝ) :
    0 ≤ graphQuadEnergy G ξ := by
  rw [graphQuadEnergy_eq_sum_sq]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

theorem continuous_graphQuadEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Continuous (graphQuadEnergy G) :=
  continuous_quadFun (G.lapMatrix ℝ) 0 0

/-- Symmetry of the graph Laplacian `G.lapMatrix ℝ`. -/
theorem isSymm_graphLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsSymm :=
  G.isSymm_lapMatrix ℝ

/-- Submodularity of the graph Laplacian `G.lapMatrix ℝ`: off-diagonal entries are `-1 ≤ 0`
for adjacent vertices and `0 ≤ 0` otherwise (`main1.tex:1928`). -/
theorem isSubmodularMatrix_graphLapMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsSubmodularMatrix (G.lapMatrix ℝ) := by
  intro i j hij
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub]
  split_ifs <;> norm_num

/-- Positive semidefiniteness of the graph Laplacian `G.lapMatrix ℝ` (`main1.tex:1929`). -/
theorem posSemidef_graphLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).PosSemidef :=
  G.posSemidef_lapMatrix ℝ

/-- Grounded Laplacian matrix `L_S := L + Diag(χ_S)` for a subset `S` of grounded vertices
(`main1.tex:1950`). -/
def groundedLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.lapMatrix ℝ + Matrix.diagonal fun i ↦ if i ∈ S then (1 : ℝ) else 0

/-- Grounded quadratic energy `E_S(ξ) := ξᵀ L_S ξ` (`main1.tex:1948`). -/
def groundedGraphQuadEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (ξ : Fin n → ℝ) : ℝ :=
  quadFun (groundedLapMatrix G S) 0 0 ξ

@[simp]
theorem groundedLapMatrix_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    groundedLapMatrix G ∅ = G.lapMatrix ℝ := by
  ext i j
  simp [groundedLapMatrix]

@[simp]
theorem groundedGraphQuadEnergy_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ξ : Fin n → ℝ) :
    groundedGraphQuadEnergy G ∅ ξ = graphQuadEnergy G ξ := by
  simp [groundedGraphQuadEnergy, graphQuadEnergy]

/-- Grounded energy expansion `E_S(ξ) = ∑_{i ~ j} (1/2) (ξ_i - ξ_j)^2 + ∑_{i ∈ S} ξ_i^2`
(`main1.tex:1949`). -/
theorem groundedGraphQuadEnergy_eq_sum_sq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) (ξ : Fin n → ℝ) :
    groundedGraphQuadEnergy G S ξ =
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 / 2 : ℝ) * (ξ i - ξ j) ^ 2 else 0) +
        ∑ i ∈ S, ξ i ^ 2 := by
  have hsplit : groundedGraphQuadEnergy G S ξ =
      graphQuadEnergy G ξ +
        ξ ⬝ᵥ (Matrix.diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) *ᵥ ξ) := by
    simp only [groundedGraphQuadEnergy, groundedLapMatrix, graphQuadEnergy, quadFun_def,
      Matrix.add_mulVec, dotProduct_add, zero_dotProduct, add_zero]
  rw [hsplit, graphQuadEnergy_eq_sum_sq]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hrew : (∑ i : Fin n, ξ i * ((if i ∈ S then (1 : ℝ) else 0) * ξ i)) =
      ∑ i : Fin n, if i ∈ S then ξ i ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]

theorem groundedGraphQuadEnergy_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (ξ : Fin n → ℝ) :
    0 ≤ groundedGraphQuadEnergy G S ξ := by
  rw [groundedGraphQuadEnergy_eq_sum_sq]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  split_ifs <;> positivity

theorem continuous_groundedGraphQuadEnergy {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    Continuous (groundedGraphQuadEnergy G S) :=
  continuous_quadFun (groundedLapMatrix G S) 0 0

theorem isSymm_groundedLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (groundedLapMatrix G S).IsSymm :=
  (isSymm_graphLapMatrix G).add (Matrix.isSymm_diagonal _)

theorem isSubmodularMatrix_groundedLapMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    IsSubmodularMatrix (groundedLapMatrix G S) :=
  (isSubmodularMatrix_graphLapMatrix G).diag_add _

theorem posSemidef_groundedLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (groundedLapMatrix G S).PosSemidef :=
  (posSemidef_graphLapMatrix G).add (Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num)

/-- Singularity of the ungrounded Laplacian along constant vectors `ξ = t e`
(`main1.tex:1959–1960`). -/
theorem lapMatrix_mulVec_const {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    G.lapMatrix ℝ *ᵥ (fun _ ↦ t) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul]
  suffices hrow : (∑ j : Fin n, G.lapMatrix ℝ i j) = 0 by rw [hrow, zero_mul]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hdeg : (G.degree i : ℝ) = ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ by simp
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  linarith

/-- Constant potentials have zero ungrounded graph quadratic energy (`main1.tex:1959–1960`). -/
theorem graphQuadEnergy_const {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    graphQuadEnergy G (fun _ ↦ t) = 0 := by
  simp [graphQuadEnergy, quadFun_def, lapMatrix_mulVec_const]

private lemma eq_of_walk_of_adj_eq {V : Type*} {G : SimpleGraph V} {ξ : V → ℝ}
    (hadj : ∀ u v, G.Adj u v → ξ u = ξ v) :
    ∀ {u v : V}, G.Walk u v → ξ u = ξ v
  | _, _, .nil => rfl
  | _, _, .cons h p => (hadj _ _ h).trans (eq_of_walk_of_adj_eq hadj p)

/-- If `G` is connected and `S` is nonempty, the grounded Laplacian `L_S` is positive definite
(`main1.tex:1957–1959`). -/
theorem posDef_groundedLapMatrix_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {S : Finset (Fin n)} (hG : G.Connected) (hS : S.Nonempty) :
    (groundedLapMatrix G S).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_groundedLapMatrix G S, fun ξ hξ ↦ ?_⟩
  have hquad : star ξ ⬝ᵥ (groundedLapMatrix G S *ᵥ ξ) = groundedGraphQuadEnergy G S ξ := by
    simp [groundedGraphQuadEnergy, quadFun_def]
  rw [hquad]
  have hnn := groundedGraphQuadEnergy_nonneg G S ξ
  refine lt_of_le_of_ne hnn fun hzero ↦ hξ ?_
  have hsum := hzero.symm
  rw [groundedGraphQuadEnergy_eq_sum_sq] at hsum
  have hedge_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then (1 / 2 : ℝ) * (ξ i - ξ j) ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  have hground_nn : 0 ≤ ∑ i ∈ S, ξ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hedge_zero : (∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then (1 / 2 : ℝ) * (ξ i - ξ j) ^ 2 else 0) = 0 := by linarith
  have hground_zero : (∑ i ∈ S, ξ i ^ 2) = 0 := by linarith
  have hS_zero : ∀ i ∈ S, ξ i = 0 := fun i hi ↦ by
    have hsq : ξ i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (ξ j)).mp
      hground_zero i hi
    exact sq_eq_zero_iff.mp hsq
  have hadj_eq : ∀ i j : Fin n, G.Adj i j → ξ i = ξ j := fun i j hij ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp hedge_zero i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by split_ifs <;> positivity).mp
      hi j (Finset.mem_univ j)
    simp only [hij, ↓reduceIte, mul_eq_zero] at hj
    have hsub : (ξ i - ξ j) ^ 2 = 0 := hj.resolve_left (by norm_num)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  obtain ⟨s₀, hs₀⟩ := hS
  funext v
  obtain ⟨p⟩ := hG s₀ v
  have hv : ξ s₀ = ξ v := eq_of_walk_of_adj_eq hadj_eq p
  rw [← hv, hS_zero s₀ hs₀]
  rfl

/-- Endpoint-grounding witness (`Example 4`, `main1.tex:1998–2000`): for every `m : ℕ` (in
particular `m = 49` giving the `50`-vertex path graph with `S = {0, Fin.last 49}`), the path
graph `SimpleGraph.pathGraph (m + 1)` grounded at its two endpoints has a positive definite
grounded Laplacian. -/
theorem posDef_groundedLapMatrix_pathGraph_endpoints (m : ℕ)
    [DecidableRel (SimpleGraph.pathGraph (m + 1)).Adj] :
    (groundedLapMatrix (SimpleGraph.pathGraph (m + 1))
      ({0, Fin.last m} : Finset (Fin (m + 1)))).PosDef :=
  posDef_groundedLapMatrix_of_connected
    (SimpleGraph.connected_pathGraph.mpr (Nat.succ_ne_zero m))
    ⟨0, Finset.mem_insert_self _ _⟩

end GraphLaplacianEnergy

section SubquantileDRO

/-- Lower `(1 - α)`-subquantile `sup_x (x + (1 / (1 - α)) 𝔼_ℙ[min(0, f(ξ) - x)])` for
`α ∈ [0, 1)` (`Eq. \ref{equ:local}`, `main1.tex:1975`). -/
noncomputable def subquantile {n : ℕ} (α : ℝ) (ℙ : Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ)

private lemma integrable_of_continuous_unitBox {n : ℕ} {ℙ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure ℙ] (hnull : ℙ (unitBox n)ᶜ = 0) {g : (Fin n → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g ℙ := by
  have hrest : ℙ.restrict (unitBox n) = ℙ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  rw [← hrest]
  exact hg.continuousOn.integrableOn_compact (isCompact_unitBox n)

/-- At `α = 0`, the `(1 - α)`-subquantile equals the expectation `𝔼_ℙ[f(ξ)]`
(`main1.tex:1980`). -/
theorem subquantile_zero_eq_expectation {n : ℕ} {ℙ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure ℙ] (hnull : ℙ (unitBox n)ᶜ = 0)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    subquantile 0 ℙ f = ∫ ξ, f ξ ∂ℙ := by
  have hint_f : Integrable f ℙ := integrable_of_continuous_unitBox hnull hf
  have hle : ∀ x : ℝ, x + (1 / (1 - (0 : ℝ))) * ∫ ξ, min 0 (f ξ - x) ∂ℙ ≤ ∫ ξ, f ξ ∂ℙ := by
    intro x
    have hint_m : Integrable (fun ξ ↦ min 0 (f ξ - x)) ℙ :=
      integrable_of_continuous_unitBox hnull (continuous_const.min (hf.sub continuous_const))
    have hrew : x + (1 / (1 - (0 : ℝ))) * ∫ ξ, min 0 (f ξ - x) ∂ℙ =
        ∫ ξ, (x + min 0 (f ξ - x)) ∂ℙ := by
      simp only [sub_zero, div_one, one_mul]
      rw [integral_add (integrable_const x) hint_m, integral_const, probReal_univ, one_smul]
    rw [hrew]
    refine integral_mono_ae ((integrable_const x).add hint_m) hint_f ?_
    exact Filter.Eventually.of_forall fun ξ ↦ by linarith [min_le_right (0 : ℝ) (f ξ - x)]
  obtain ⟨ξ₀, _, hmax⟩ := (isCompact_unitBox n).exists_isMaxOn (nonempty_unitBox n) hf.continuousOn
  have hatt : f ξ₀ + (1 / (1 - (0 : ℝ))) * ∫ ξ, min 0 (f ξ - f ξ₀) ∂ℙ = ∫ ξ, f ξ ∂ℙ := by
    have hcongr : ∫ ξ, min 0 (f ξ - f ξ₀) ∂ℙ = ∫ ξ, (f ξ - f ξ₀) ∂ℙ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hnull] with ξ hξ
      have hle' : f ξ - f ξ₀ ≤ 0 := sub_nonpos.mpr (hmax hξ)
      exact min_eq_right hle'
    simp only [sub_zero, div_one, one_mul, hcongr]
    rw [integral_sub hint_f (integrable_const (f ξ₀)), integral_const, probReal_univ, one_smul]
    ring
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨x, rfl⟩; exact hle x
  · rw [← hatt]
    exact le_csSup ⟨∫ ξ, f ξ ∂ℙ, by rintro _ ⟨x, rfl⟩; exact hle x⟩ ⟨f ξ₀, rfl⟩

/-- Worst-case `(1 - α)`-subquantile over an ambiguity set `\mathcal{A}` (`Eq. \ref{equ:locala}`):
`sup_x inf_{ℙ ∈ \mathcal{A}} (x + (1 / (1 - α)) 𝔼_ℙ[min(0, f(ξ) - x)])`. -/
noncomputable def worstCaseSubquantile {n : ℕ} (α : ℝ) (𝒜 : Set (Measure (Fin n → ℝ)))
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦
    sInf ((fun ℙ : Measure (Fin n → ℝ) ↦ x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ) '' 𝒜))

/-- Exact first- and second-moment ambiguity set `\mathcal{R}` on `[0, 1]^n` (`Example 4`). -/
def ambiguitySetR (n : ℕ) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (Fin n → ℝ)) :=
  {ℙ | IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0 ∧
    (∀ i, ∫ ξ, ξ i ∂ℙ = μ i) ∧
    (∀ i j, ∫ ξ, ξ i * ξ j ∂ℙ = Sigma i j)}

/-- Grounded quadratic matrices `A_0 = 0` and `A_1 = -(1 / (1 - α)) L_S` for the
piecewise-quadratic reformulation of the `(1 - α)`-subquantile of grounded graph Laplacian
energy (`Example 4`, `main1.tex:2003–2015`). -/
noncomputable def groundedSubquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) (α : ℝ) : Fin 2 → Matrix (Fin n) (Fin n) ℝ :=
  fun k ↦ if k = 0 then 0 else (-(1 / (1 - α) : ℝ)) • groundedLapMatrix G S

/-- Ungrounded quadratic matrices `A_0 = 0` and `A_1 = -(1 / (1 - α)) L` (`S = ∅`). -/
noncomputable def subquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : ℝ) : Fin 2 → Matrix (Fin n) (Fin n) ℝ :=
  fun k ↦ if k = 0 then 0 else (-(1 / (1 - α) : ℝ)) • G.lapMatrix ℝ

@[simp]
theorem groundedSubquantilePiecesA_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : ℝ) :
    groundedSubquantilePiecesA G ∅ α = subquantilePiecesA G α := by
  funext k
  simp [groundedSubquantilePiecesA, subquantilePiecesA]

/-- Constant terms `c_0(t) = t` and `c_1(t) = -(α / (1 - α)) t` for the piecewise-quadratic
reformulation of the `(1 - α)`-subquantile of graph Laplacian energy (`Example 4`). -/
noncomputable def subquantilePiecesC (α t : ℝ) : Fin 2 → ℝ :=
  fun k ↦ if k = 0 then t else -(α / (1 - α)) * t

theorem isSymm_groundedSubquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (α : ℝ) (k : Fin 2) :
    (groundedSubquantilePiecesA G S α k).IsSymm := by
  dsimp [groundedSubquantilePiecesA]
  split_ifs
  · exact Matrix.isSymm_zero
  · exact (isSymm_groundedLapMatrix G S).smul _

theorem isSymm_subquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : ℝ) (k : Fin 2) :
    (subquantilePiecesA G α k).IsSymm := by
  simpa using isSymm_groundedSubquantilePiecesA G ∅ α k

theorem isSubmodularMatrix_neg_groundedSubquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1) (k : Fin 2) :
    IsSubmodularMatrix (-groundedSubquantilePiecesA G S α k) := by
  dsimp [groundedSubquantilePiecesA]
  split_ifs
  · intro i j _; simp
  · rw [← neg_smul, neg_neg]
    have hpos : 0 ≤ (1 / (1 - α) : ℝ) := div_nonneg zero_le_one (sub_nonneg.mpr hα.le)
    exact (isSubmodularMatrix_groundedLapMatrix G S).smul hpos

theorem isSubmodularMatrix_neg_subquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {α : ℝ} (hα : α < 1) (k : Fin 2) :
    IsSubmodularMatrix (-subquantilePiecesA G α k) := by
  simpa using isSubmodularMatrix_neg_groundedSubquantilePiecesA G ∅ hα k

private lemma posSemidef_smul_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨hM.1.smul (star_trivial c), fun v ↦ ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hM.2 v)

theorem posSemidef_neg_groundedSubquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1) (k : Fin 2) :
    (-groundedSubquantilePiecesA G S α k).PosSemidef := by
  dsimp [groundedSubquantilePiecesA]
  split_ifs
  · rw [neg_zero]; exact Matrix.PosSemidef.zero
  · rw [← neg_smul, neg_neg]
    have hpos : 0 ≤ (1 / (1 - α) : ℝ) := div_nonneg zero_le_one (sub_nonneg.mpr hα.le)
    exact posSemidef_smul_nonneg (posSemidef_groundedLapMatrix G S) hpos

theorem posSemidef_neg_subquantilePiecesA {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {α : ℝ} (hα : α < 1) (k : Fin 2) :
    (-subquantilePiecesA G α k).PosSemidef := by
  simpa using posSemidef_neg_groundedSubquantilePiecesA G ∅ hα k

private lemma groundedSubquantile_integrand_eq_neg_piecewiseQuadCost {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1)
    (t : ℝ) (ξ : Fin n → ℝ) :
    -t + (1 / (1 - α)) * min 0 (groundedGraphQuadEnergy G S ξ - -t) =
      -piecewiseQuadCost (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t) ξ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hinv_nn : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one h1α.le
  have hmax_eq : piecewiseQuadCost (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
      (subquantilePiecesC α t) ξ =
      max (quadFun (groundedSubquantilePiecesA G S α 0) 0 (subquantilePiecesC α t 0) ξ)
        (quadFun (groundedSubquantilePiecesA G S α 1) 0 (subquantilePiecesC α t 1) ξ) := by
    rw [piecewiseQuadCost_of_pos (by omega : 1 ≤ 2)]
    simp [Finset.univ_fin2, Finset.sup'_insert]
  have hq0 : quadFun (groundedSubquantilePiecesA G S α 0) 0 (subquantilePiecesC α t 0) ξ = t := by
    simp [groundedSubquantilePiecesA, subquantilePiecesC, quadFun_def]
  have hq1 : quadFun (groundedSubquantilePiecesA G S α 1) 0 (subquantilePiecesC α t 1) ξ =
      -(1 / (1 - α)) * groundedGraphQuadEnergy G S ξ - (α / (1 - α)) * t := by
    simp only [groundedSubquantilePiecesA, subquantilePiecesC, groundedGraphQuadEnergy,
      quadFun_def, one_ne_zero, ↓reduceIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      zero_dotProduct, add_zero]
    ring
  rw [hmax_eq, hq0, hq1]
  rcases le_total 0 (groundedGraphQuadEnergy G S ξ - -t) with h | h
  · rw [min_eq_left h]
    have hle : -(1 / (1 - α)) * groundedGraphQuadEnergy G S ξ - (α / (1 - α)) * t ≤ t := by
      have hdiff : t - (-(1 / (1 - α)) * groundedGraphQuadEnergy G S ξ - (α / (1 - α)) * t) =
          (1 / (1 - α)) * (groundedGraphQuadEnergy G S ξ + t) := by
        have hne : 1 - α ≠ 0 := h1α.ne'
        field_simp; ring
      have hnn : 0 ≤ (1 / (1 - α)) * (groundedGraphQuadEnergy G S ξ + t) :=
        mul_nonneg hinv_nn (by linarith)
      linarith
    rw [max_eq_left hle]
    ring
  · rw [min_eq_right h]
    have hge : t ≤ -(1 / (1 - α)) * groundedGraphQuadEnergy G S ξ - (α / (1 - α)) * t := by
      have hdiff : (-(1 / (1 - α)) * groundedGraphQuadEnergy G S ξ - (α / (1 - α)) * t) - t =
          (1 / (1 - α)) * (-(groundedGraphQuadEnergy G S ξ + t)) := by
        have hne : 1 - α ≠ 0 := h1α.ne'
        field_simp; ring
      have hnn : 0 ≤ (1 / (1 - α)) * (-(groundedGraphQuadEnergy G S ξ + t)) :=
        mul_nonneg hinv_nn (by linarith)
      linarith
    rw [max_eq_right hge]
    have hne : 1 - α ≠ 0 := h1α.ne'
    field_simp; ring

open scoped Pointwise in
private lemma sInf_neg_image {β : Type*} (f : β → ℝ) (S : Set β) :
    sInf ((fun b ↦ -f b) '' S) = -sSup (f '' S) := by
  have h : (fun b ↦ -f b) '' S = -(f '' S) := by
    ext r; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨b, hb, hr⟩ ↦ ⟨b, hb, by linarith⟩, fun ⟨b, hb, hr⟩ ↦ ⟨b, hb, by linarith⟩⟩
  rw [h, Real.sInf_neg]

open scoped Pointwise in
private lemma sSup_neg_range (g : ℝ → ℝ) :
    sSup (Set.range fun x : ℝ ↦ -g (-x)) = -sInf (Set.range g) := by
  have h : (Set.range fun x : ℝ ↦ -g (-x)) = -(Set.range g) := by
    ext r; simp only [Set.mem_range, Set.mem_neg]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simp; linarith⟩⟩
  rw [h, Real.sSup_neg]

private lemma bddBelow_subquantile_inner {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    {α : ℝ} (hα₁ : α < 1) {𝒜 : Set (Measure (Fin n → ℝ))}
    (h𝒜 : ∀ ℙ ∈ 𝒜, IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0) (x : ℝ) :
    BddBelow ((fun ℙ : Measure (Fin n → ℝ) ↦
      x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ) '' 𝒜) := by
  obtain ⟨ξ₀, _, hmin⟩ := (isCompact_unitBox n).exists_isMinOn (nonempty_unitBox n) hf.continuousOn
  refine ⟨x + (1 / (1 - α)) * min 0 (f ξ₀ - x), ?_⟩
  rintro _ ⟨ℙ, hℙ, rfl⟩
  have hprob : IsProbabilityMeasure ℙ := (h𝒜 ℙ hℙ).1
  have hnull : ℙ (unitBox n)ᶜ = 0 := (h𝒜 ℙ hℙ).2
  have hint_m : Integrable (fun ξ ↦ min 0 (f ξ - x)) ℙ :=
    integrable_of_continuous_unitBox hnull (continuous_const.min (hf.sub continuous_const))
  have hle_int : min 0 (f ξ₀ - x) ≤ ∫ ξ, min 0 (f ξ - x) ∂ℙ := by
    have hconst : min 0 (f ξ₀ - x) = ∫ _ : Fin n → ℝ, min 0 (f ξ₀ - x) ∂ℙ := by
      simp [integral_const]
    rw [hconst]
    refine integral_mono_ae (integrable_const _) hint_m ?_
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    exact min_le_min_left 0 (sub_le_sub_right (hmin hξ) x)
  have hpos : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one (sub_nonneg.mpr hα₁.le)
  linarith [mul_le_mul_of_nonneg_left hle_int hpos]

private lemma bddAbove_subquantile_outer {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {𝒜 : Set (Measure (Fin n → ℝ))}
    (h𝒜 : ∀ ℙ ∈ 𝒜, IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0) (hne : 𝒜.Nonempty) :
    BddAbove (Set.range fun x : ℝ ↦
      sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
        x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ) '' 𝒜)) := by
  obtain ⟨ℙ₀, hℙ₀⟩ := hne
  have hprob : IsProbabilityMeasure ℙ₀ := (h𝒜 ℙ₀ hℙ₀).1
  have hnull : ℙ₀ (unitBox n)ᶜ = 0 := (h𝒜 ℙ₀ hℙ₀).2
  have hint_f : Integrable f ℙ₀ := integrable_of_continuous_unitBox hnull hf
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hinv_ge : (1 : ℝ) ≤ 1 / (1 - α) := (one_le_div h1α).mpr (by linarith)
  refine ⟨∫ ξ, f ξ ∂ℙ₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle_inf : sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
      x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ) '' 𝒜) ≤
      x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ₀ :=
    csInf_le (bddBelow_subquantile_inner hf hα₁ h𝒜 x) ⟨ℙ₀, hℙ₀, rfl⟩
  have hint_m : Integrable (fun ξ ↦ min 0 (f ξ - x)) ℙ₀ :=
    integrable_of_continuous_unitBox hnull (continuous_const.min (hf.sub continuous_const))
  have hrew : x + (1 / (1 - α)) * ∫ ξ, min 0 (f ξ - x) ∂ℙ₀ =
      ∫ ξ, (x + (1 / (1 - α)) * min 0 (f ξ - x)) ∂ℙ₀ := by
    rw [integral_add (integrable_const x) (hint_m.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hle_f : ∫ ξ, (x + (1 / (1 - α)) * min 0 (f ξ - x)) ∂ℙ₀ ≤ ∫ ξ, f ξ ∂ℙ₀ := by
    refine integral_mono_ae ((integrable_const x).add (hint_m.const_mul _)) hint_f ?_
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hmin_np : min 0 (f ξ - x) ≤ 0 := min_le_left _ _
    have hmul : (1 / (1 - α)) * min 0 (f ξ - x) ≤ 1 * min 0 (f ξ - x) :=
      mul_le_mul_of_nonpos_right hinv_ge hmin_np
    linarith [min_le_right (0 : ℝ) (f ξ - x)]
  linarith

private lemma groundedSubquantile_inner_eq_neg_sSup {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1)
    {𝒜 : Set (Measure (Fin n → ℝ))} (h𝒜 : ∀ ℙ ∈ 𝒜, IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0)
    (x : ℝ) :
    sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
      x + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - x) ∂ℙ) '' 𝒜) =
      -sSup ((fun ℙ : Measure (Fin n → ℝ) ↦
        ∫ ξ, piecewiseQuadCost (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
          (subquantilePiecesC α (-x)) ξ ∂ℙ) '' 𝒜) := by
  have hfun : (fun ℙ : Measure (Fin n → ℝ) ↦
      x + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - x) ∂ℙ) '' 𝒜 =
      (fun ℙ : Measure (Fin n → ℝ) ↦
        -(∫ ξ, piecewiseQuadCost (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
          (subquantilePiecesC α (-x)) ξ ∂ℙ)) '' 𝒜 := by
    refine Set.image_congr fun ℙ hℙ ↦ ?_
    have hprob : IsProbabilityMeasure ℙ := (h𝒜 ℙ hℙ).1
    have hint_min : Integrable (fun ξ ↦ min 0 (groundedGraphQuadEnergy G S ξ - x)) ℙ :=
      integrable_of_continuous_unitBox (h𝒜 ℙ hℙ).2
        (continuous_const.min ((continuous_groundedGraphQuadEnergy G S).sub continuous_const))
    have heq_int : x + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - x) ∂ℙ =
        ∫ ξ, (x + (1 / (1 - α)) * min 0 (groundedGraphQuadEnergy G S ξ - x)) ∂ℙ := by
      rw [integral_add (integrable_const x) (hint_min.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [heq_int, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hsub := groundedSubquantile_integrand_eq_neg_piecewiseQuadCost G S hα (-x) ξ
    simpa only [neg_neg] using hsub
  rw [hfun, sInf_neg_image]

private lemma groundedSubquantile_eq_neg_sInf {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1)
    {𝒜 : Set (Measure (Fin n → ℝ))} (h𝒜 : ∀ ℙ ∈ 𝒜, IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0) :
    worstCaseSubquantile α 𝒜 (groundedGraphQuadEnergy G S) =
      -sInf (Set.range fun t : ℝ ↦
        sSup ((fun ℙ : Measure (Fin n → ℝ) ↦
          ∫ ξ, piecewiseQuadCost (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
            (subquantilePiecesC α t) ξ ∂ℙ) '' 𝒜)) := by
  simp only [worstCaseSubquantile]
  simp_rw [groundedSubquantile_inner_eq_neg_sSup G S hα h𝒜]
  exact sSup_neg_range fun t : ℝ ↦
    sSup ((fun ℙ : Measure (Fin n → ℝ) ↦
      ∫ ξ, piecewiseQuadCost (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t) ξ ∂ℙ) '' 𝒜)

/-- Reformulation of the worst-case `(1 - α)`-subquantile of grounded
energy `E_S` over `\mathcal{P}` as `-inf_t droInnerWorstCase ...`
(`Example 4`, `main1.tex:2003–2015`). -/
theorem groundedSubquantile_eq_neg_droInner {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1) (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    worstCaseSubquantile α (ambiguitySetP n μ Sigma) (groundedGraphQuadEnergy G S) =
      -sInf (Set.range fun t : ℝ ↦
        droInnerWorstCase μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
          (subquantilePiecesC α t)) :=
  groundedSubquantile_eq_neg_sInf G S hα fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩

/-- Ungrounded specialization (`S = ∅`) of `groundedSubquantile_eq_neg_droInner`. -/
theorem subquantile_eq_neg_droInner {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (hα : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    worstCaseSubquantile α (ambiguitySetP n μ Sigma) (graphQuadEnergy G) =
      -sInf (Set.range fun t : ℝ ↦
        droInnerWorstCase μ Sigma (subquantilePiecesA G α) (fun _ ↦ 0)
          (subquantilePiecesC α t)) := by
  have h := groundedSubquantile_eq_neg_droInner G ∅ hα μ Sigma
  rwa [show groundedGraphQuadEnergy G ∅ = graphQuadEnergy G from
    funext (groundedGraphQuadEnergy_empty G), groundedSubquantilePiecesA_empty] at h

/-- Reformulation of the worst-case `(1 - α)`-subquantile of grounded
energy `E_S` over the Delage–Ye ambiguity set `\mathcal{Q}` (`Example 4`). -/
theorem groundedSubquantile_eq_neg_delageYeInner {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {α : ℝ} (hα : α < 1) (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    worstCaseSubquantile α (delageYeAmbiguitySetQ n (unitBox n) μ Sigma)
        (groundedGraphQuadEnergy G S) =
      -sInf (Set.range fun t : ℝ ↦
        delageYeInnerWorstCase μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
          (subquantilePiecesC α t)) :=
  groundedSubquantile_eq_neg_sInf G S hα fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩

/-- Ungrounded specialization (`S = ∅`) of `groundedSubquantile_eq_neg_delageYeInner`. -/
theorem subquantile_eq_neg_delageYeInner {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (hα : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    worstCaseSubquantile α (delageYeAmbiguitySetQ n (unitBox n) μ Sigma) (graphQuadEnergy G) =
      -sInf (Set.range fun t : ℝ ↦
        delageYeInnerWorstCase μ Sigma (subquantilePiecesA G α) (fun _ ↦ 0)
          (subquantilePiecesC α t)) := by
  have h := groundedSubquantile_eq_neg_delageYeInner G ∅ hα μ Sigma
  rwa [show groundedGraphQuadEnergy G ∅ = graphQuadEnergy G from
    funext (groundedGraphQuadEnergy_empty G), groundedSubquantilePiecesA_empty] at h

private lemma ambiguitySetR_subset_ambiguitySetP {n : ℕ} (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    ambiguitySetR n μ Sigma ⊆ ambiguitySetP n μ Sigma := by
  rintro ℙ ⟨hprob, hnull, hmean, hmom⟩
  exact ⟨hprob, hnull, hmean, fun i ↦ hmom i i, fun i j ↦ (hmom i j).ge⟩

private lemma ambiguitySetR_subset_delageYeAmbiguitySetQ {n : ℕ} (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    ambiguitySetR n μ Sigma ⊆ delageYeAmbiguitySetQ n (unitBox n) μ Sigma := by
  rintro ℙ ⟨hprob, hnull, hmean, hmom⟩
  refine ⟨hprob, hnull, hmean, ?_⟩
  have hzero : (Sigma - Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂ℙ) = 0 := by
    ext i j; simp [hmom i j]
  rw [hzero]
  exact Matrix.PosSemidef.zero

private lemma nonempty_droInnerSDPSet_groundedSubquantile {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    {α : ℝ} (hα₁ : α < 1) (t : ℝ) :
    (droInnerSDPSet n 2 (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
      (subquantilePiecesC α t)).Nonempty := by
  let y₀ : ℝ := max (subquantilePiecesC α t 0) (subquantilePiecesC α t 1)
  refine ⟨((y₀, 0, 0), 0), Matrix.isSymm_zero, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
    fun k ↦ ?_⟩
  dsimp only [Pi.zero_apply]
  have hblk : droBlockMatrix y₀ 0 0 0 (groundedSubquantilePiecesA G S α k) 0
      (subquantilePiecesC α t k) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ y₀ - subquantilePiecesC α t k) 0 0
        (-groundedSubquantilePiecesA G S α k) := by
    change Matrix.fromBlocks _ _ _ _ = _
    ext p q
    rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;> simp
  rw [hblk, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hpsd := posSemidef_neg_groundedSubquantilePiecesA G S hα₁ k
  have hdiff : 0 ≤ y₀ - subquantilePiecesC α t k := by
    fin_cases k
    · exact sub_nonneg.mpr (le_max_left _ _)
    · exact sub_nonneg.mpr (le_max_right _ _)
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j
    · simp
    · simp
    · simp
    · simpa using hpsd.isHermitian.apply i j
  · set v₀ : ℝ := v (Sum.inl ())
    set u : Fin n → ℝ := fun i ↦ v (Sum.inr i)
    have hquad : star v ⬝ᵥ (Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ y₀ - subquantilePiecesC α t k) 0 0
        (-groundedSubquantilePiecesA G S α k) *ᵥ v) =
        (y₀ - subquantilePiecesC α t k) * v₀ ^ 2 +
          star u ⬝ᵥ ((-groundedSubquantilePiecesA G S α k) *ᵥ u) := by
      have hv0 : v (Sum.inl default) = v₀ := rfl
      have hu : ∀ i, v (Sum.inr i) = u i := fun _ ↦ rfl
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Finset.univ_unique, Finset.sum_singleton, hv0, hu,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
      ring
    rw [hquad]
    exact add_nonneg (mul_nonneg hdiff (sq_nonneg v₀)) (hpsd.dotProduct_mulVec_nonneg u)

/-- Unconditional tractable lower bound (`Example 4`, `main1.tex:2003–2015`) on the worst-case
`(1 - α)`-subquantile of grounded graph energy `E_S` over `\mathcal{R}` obtained by relaxing to
`\mathcal{P}` and its SDP, valid for all `n : ℕ`. -/
theorem groundedSubquantile_lower_bound_P {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (hR : (ambiguitySetR n μ Sigma).Nonempty) :
    -sInf (Set.range fun t : ℝ ↦
      droInnerSDPOptVal n 2 μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t)) ≤
      worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) := by
  have hP_ne : (ambiguitySetP n μ Sigma).Nonempty :=
    hR.mono (ambiguitySetR_subset_ambiguitySetP μ Sigma)
  have hbdd_R := bddAbove_subquantile_outer (continuous_groundedGraphQuadEnergy G S) hα₀ hα₁
    (𝒜 := ambiguitySetR n μ Sigma) (fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩) hR
  have hbdd_P : ∀ x : ℝ, BddBelow ((fun ℙ : Measure (Fin n → ℝ) ↦
      x + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - x) ∂ℙ) ''
        ambiguitySetP n μ Sigma) := fun x ↦
    bddBelow_subquantile_inner (continuous_groundedGraphQuadEnergy G S) hα₁
      (𝒜 := ambiguitySetP n μ Sigma) (fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩) x
  have hpoint : ∀ t : ℝ,
      -droInnerSDPOptVal n 2 μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t) ≤
        worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) := by
    intro t
    have hD_ne := nonempty_droInnerSDPSet_groundedSubquantile G S hα₁ t
    have hweak := dro_weak_duality (by omega : 1 ≤ 2) μ Sigma
      (groundedSubquantilePiecesA G S α) (fun _ ↦ 0) (subquantilePiecesC α t) hP_ne hD_ne
    have hinner_eq := groundedSubquantile_inner_eq_neg_sSup G S hα₁
      (𝒜 := ambiguitySetP n μ Sigma) (fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩) (-t)
    rw [neg_neg] at hinner_eq
    have hle_R : sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
        (-t) + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - (-t)) ∂ℙ) ''
          ambiguitySetP n μ Sigma) ≤
        sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
          (-t) + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - (-t)) ∂ℙ) ''
            ambiguitySetR n μ Sigma) :=
      csInf_le_csInf (hbdd_P (-t)) (hR.image _)
        (Set.image_mono (ambiguitySetR_subset_ambiguitySetP μ Sigma))
    have hle_sup : sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
        (-t) + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - (-t)) ∂ℙ) ''
          ambiguitySetR n μ Sigma) ≤
        worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) :=
      le_csSup hbdd_R ⟨-t, rfl⟩
    change _ = -droInnerWorstCase μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
      (subquantilePiecesC α t) at hinner_eq
    linarith
  rw [neg_le]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  rw [neg_le]
  exact hpoint t

/-- Immediate corollary for `n ≤ 3` of the unconditional grounded subquantile lower bound
`groundedSubquantile_lower_bound_P` (`Example 4` + Theorem 1 `\label{the:n=3}`). -/
theorem groundedSubquantile_lower_bound_P_of_le_three {n : ℕ} (_hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (hR : (ambiguitySetR n μ Sigma).Nonempty) :
    -sInf (Set.range fun t : ℝ ↦
      droInnerSDPOptVal n 2 μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t)) ≤
      worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) :=
  groundedSubquantile_lower_bound_P G S hα₀ hα₁ μ Sigma hR

/-- Exact SDP reformulation (`Example 4` + Proposition 4 `\label{pr:dro}`) of the worst-case
`(1 - α)`-subquantile of grounded graph energy `E_S` over `\mathcal{P}` when `n ≤ 3`. -/
theorem groundedSubquantile_P_eq_sdp_of_le_three {n : ℕ} (hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    {α : ℝ} (hα₁ : α < 1) (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.IsSymm) (hP : (ambiguitySetP n μ Sigma).Nonempty) :
    worstCaseSubquantile α (ambiguitySetP n μ Sigma) (groundedGraphQuadEnergy G S) =
      -sInf (Set.range fun t : ℝ ↦
        droInnerSDPOptVal n 2 μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
          (subquantilePiecesC α t)) := by
  rw [groundedSubquantile_eq_neg_droInner G S hα₁ μ Sigma]
  congr 2
  ext r
  simp only [Set.mem_range]
  constructor <;> rintro ⟨t, rfl⟩ <;> refine ⟨t, ?_⟩
  · exact (dro_inner_eq_sdpOptVal_of_le_three hn (by omega : 1 ≤ 2) μ hSigma hP
      (groundedSubquantilePiecesA G S α) (fun _ ↦ 0) (subquantilePiecesC α t)
      (isSymm_groundedSubquantilePiecesA G S α)
      (isSubmodularMatrix_neg_groundedSubquantilePiecesA G S hα₁)).symm
  · exact dro_inner_eq_sdpOptVal_of_le_three hn (by omega : 1 ≤ 2) μ hSigma hP
      (groundedSubquantilePiecesA G S α) (fun _ ↦ 0) (subquantilePiecesC α t)
      (isSymm_groundedSubquantilePiecesA G S α)
      (isSubmodularMatrix_neg_groundedSubquantilePiecesA G S hα₁)

/-- Tractable lower bound (`Example 4`, `main1.tex:2003–2015`) on the worst-case
`(1 - α)`-subquantile of grounded graph energy `E_S` over `\mathcal{R}` obtained by relaxing to
the Delage–Ye ambiguity set `\mathcal{Q}` and its SDP. -/
theorem groundedSubquantile_lower_bound_Q {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : Fin n → ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (hR : (ambiguitySetR n μ Sigma).Nonempty) :
    -sInf (Set.range fun t : ℝ ↦
      delageYeInnerSDPOptVal n 2 μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t)) ≤
      worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) := by
  have hQ_ne : (delageYeAmbiguitySetQ n (unitBox n) μ Sigma).Nonempty :=
    hR.mono (ambiguitySetR_subset_delageYeAmbiguitySetQ μ Sigma)
  have hbdd_R := bddAbove_subquantile_outer (continuous_groundedGraphQuadEnergy G S) hα₀ hα₁
    (𝒜 := ambiguitySetR n μ Sigma) (fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩) hR
  have hbdd_Q : ∀ x : ℝ, BddBelow ((fun ℙ : Measure (Fin n → ℝ) ↦
      x + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - x) ∂ℙ) ''
        delageYeAmbiguitySetQ n (unitBox n) μ Sigma) := fun x ↦
    bddBelow_subquantile_inner (continuous_groundedGraphQuadEnergy G S) hα₁
      (𝒜 := delageYeAmbiguitySetQ n (unitBox n) μ Sigma) (fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩) x
  have hpoint : ∀ t : ℝ,
      -delageYeInnerSDPOptVal n 2 μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
        (subquantilePiecesC α t) ≤
        worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) := by
    intro t
    have hweak := delageYe_dro_weak_duality (by omega : 1 ≤ 2) μ Sigma
      (groundedSubquantilePiecesA G S α) (fun _ ↦ 0) (subquantilePiecesC α t)
      (posSemidef_neg_groundedSubquantilePiecesA G S hα₁) hQ_ne
    have hinner_eq := groundedSubquantile_inner_eq_neg_sSup G S hα₁
      (𝒜 := delageYeAmbiguitySetQ n (unitBox n) μ Sigma) (fun _ hℙ ↦ ⟨hℙ.1, hℙ.2.1⟩) (-t)
    rw [neg_neg] at hinner_eq
    have hle_R : sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
        (-t) + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - (-t)) ∂ℙ) ''
          delageYeAmbiguitySetQ n (unitBox n) μ Sigma) ≤
        sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
          (-t) + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - (-t)) ∂ℙ) ''
            ambiguitySetR n μ Sigma) :=
      csInf_le_csInf (hbdd_Q (-t)) (hR.image _)
        (Set.image_mono (ambiguitySetR_subset_delageYeAmbiguitySetQ μ Sigma))
    have hle_sup : sInf ((fun ℙ : Measure (Fin n → ℝ) ↦
        (-t) + (1 / (1 - α)) * ∫ ξ, min 0 (groundedGraphQuadEnergy G S ξ - (-t)) ∂ℙ) ''
          ambiguitySetR n μ Sigma) ≤
        worstCaseSubquantile α (ambiguitySetR n μ Sigma) (groundedGraphQuadEnergy G S) :=
      le_csSup hbdd_R ⟨-t, rfl⟩
    change _ = -delageYeInnerWorstCase μ Sigma (groundedSubquantilePiecesA G S α) (fun _ ↦ 0)
      (subquantilePiecesC α t) at hinner_eq
    linarith
  rw [neg_le]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  rw [neg_le]
  exact hpoint t

/-- Ungrounded specialization (`S = ∅`) of `groundedSubquantile_lower_bound_P`. -/
theorem subquantile_lower_bound_P {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (hR : (ambiguitySetR n μ Sigma).Nonempty) :
    -sInf (Set.range fun t : ℝ ↦
      droInnerSDPOptVal n 2 μ Sigma (subquantilePiecesA G α) (fun _ ↦ 0)
        (subquantilePiecesC α t)) ≤
      worstCaseSubquantile α (ambiguitySetR n μ Sigma) (graphQuadEnergy G) := by
  have h := groundedSubquantile_lower_bound_P G ∅ hα₀ hα₁ μ Sigma hR
  rwa [show groundedGraphQuadEnergy G ∅ = graphQuadEnergy G from
    funext (groundedGraphQuadEnergy_empty G), groundedSubquantilePiecesA_empty] at h

/-- Immediate corollary for `n ≤ 3` of the unconditional ungrounded subquantile lower bound
`subquantile_lower_bound_P`. -/
theorem subquantile_lower_bound_P_of_le_three {n : ℕ} (_hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (hR : (ambiguitySetR n μ Sigma).Nonempty) :
    -sInf (Set.range fun t : ℝ ↦
      droInnerSDPOptVal n 2 μ Sigma (subquantilePiecesA G α) (fun _ ↦ 0)
        (subquantilePiecesC α t)) ≤
      worstCaseSubquantile α (ambiguitySetR n μ Sigma) (graphQuadEnergy G) :=
  subquantile_lower_bound_P G hα₀ hα₁ μ Sigma hR

/-- Ungrounded specialization (`S = ∅`) of `groundedSubquantile_P_eq_sdp_of_le_three`. -/
theorem subquantile_P_eq_sdp_of_le_three {n : ℕ} (hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (hα₁ : α < 1) (μ : Fin n → ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.IsSymm) (hP : (ambiguitySetP n μ Sigma).Nonempty) :
    worstCaseSubquantile α (ambiguitySetP n μ Sigma) (graphQuadEnergy G) =
      -sInf (Set.range fun t : ℝ ↦
        droInnerSDPOptVal n 2 μ Sigma (subquantilePiecesA G α) (fun _ ↦ 0)
          (subquantilePiecesC α t)) := by
  have h := groundedSubquantile_P_eq_sdp_of_le_three hn G ∅ hα₁ μ hSigma hP
  rwa [show groundedGraphQuadEnergy G ∅ = graphQuadEnergy G from
    funext (groundedGraphQuadEnergy_empty G), groundedSubquantilePiecesA_empty] at h

/-- Ungrounded specialization (`S = ∅`) of `groundedSubquantile_lower_bound_Q`. -/
theorem subquantile_lower_bound_Q {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : Fin n → ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (hR : (ambiguitySetR n μ Sigma).Nonempty) :
    -sInf (Set.range fun t : ℝ ↦
      delageYeInnerSDPOptVal n 2 μ Sigma (subquantilePiecesA G α) (fun _ ↦ 0)
        (subquantilePiecesC α t)) ≤
      worstCaseSubquantile α (ambiguitySetR n μ Sigma) (graphQuadEnergy G) := by
  have h := groundedSubquantile_lower_bound_Q G ∅ hα₀ hα₁ μ Sigma hR
  rwa [show groundedGraphQuadEnergy G ∅ = graphQuadEnergy G from
    funext (groundedGraphQuadEnergy_empty G), groundedSubquantilePiecesA_empty] at h

end SubquantileDRO

section MinimumExpectedEnergy

/-- Marginal-mean and variance ambiguity set on `[0, 1]^n` (`Eq. \ref{momb}`, `Example 5`). -/
def diagMomentSet (n : ℕ) (μ σ : Fin n → ℝ) : Set (Measure (Fin n → ℝ)) :=
  {ℙ | IsProbabilityMeasure ℙ ∧ ℙ (unitBox n)ᶜ = 0 ∧
    (∀ i, ∫ ξ, ξ i ∂ℙ = μ i) ∧
    (∀ i, ∫ ξ, ξ i * ξ i ∂ℙ = μ i ^ 2 + σ i ^ 2)}

/-- Minimum expected Laplacian quadratic energy `e^*` over distributions on `[0, 1]^n` with
given marginal means `μ` and standard deviations `σ` (`Example 5`, `main1.tex:2036–2048`). -/
noncomputable def minExpectedGraphEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ σ : Fin n → ℝ) : ℝ :=
  sInf ((fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, graphQuadEnergy G ξ ∂ℙ) ''
    diagMomentSet n μ σ)

/-- Equivalence between minimum expected graph energy `e^*` and the negated covariance-bound
problem with `A = -G.lapMatrix ℝ`, where `-A = G.lapMatrix ℝ` is submodular
so Proposition 9 applies (`Example 5`, `main1.tex:2048`). -/
theorem minExpectedGraphEnergy_eq_neg_covarianceProblem {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ σ : Fin n → ℝ) :
    minExpectedGraphEnergy G μ σ =
      -sSup ((fun ℙ : Measure (Fin n → ℝ) ↦
        ∫ ξ, quadFun (-G.lapMatrix ℝ) 0 0 ξ ∂ℙ) '' diagMomentSet n μ σ) := by
  dsimp [minExpectedGraphEnergy]
  have hfun : (fun ℙ : Measure (Fin n → ℝ) ↦ ∫ ξ, graphQuadEnergy G ξ ∂ℙ) ''
      diagMomentSet n μ σ =
      (fun ℙ : Measure (Fin n → ℝ) ↦ -(∫ ξ, quadFun (-G.lapMatrix ℝ) 0 0 ξ ∂ℙ)) ''
        diagMomentSet n μ σ := by
    refine Set.image_congr fun ℙ _ ↦ ?_
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [graphQuadEnergy, quadFun_def, Matrix.neg_mulVec]
  rw [hfun, sInf_neg_image]

private lemma diagMomentSet_eq_covarianceProblemFeasible {n : ℕ} {μ σ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) :
    diagMomentSet n μ σ = covarianceProblemFeasible n μ σ := by
  ext ℙ
  rw [mem_covarianceProblemFeasible_iff]
  simp only [diagMomentSet, sq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, hσ, h3, h4⟩,
    fun ⟨h1, h2, _, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Unconditional SDP lower bound on `minExpectedGraphEnergy` for all `n : ℕ` when
`0 ≤ σ i` and `σ i ^ 2 ≤ μ i * (1 - μ i)` for all `i` (`Example 5`, `main1.tex:2048`). -/
theorem minExpectedGraphEnergy_ge_neg_covarianceSDPOptVal {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {μ σ : Fin n → ℝ} (hfeas : ∀ i, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    -covarianceSDPOptVal n (-G.lapMatrix ℝ) μ σ ≤ minExpectedGraphEnergy G μ σ := by
  rw [minExpectedGraphEnergy_eq_neg_covarianceProblem,
    diagMomentSet_eq_covarianceProblemFeasible fun i ↦ (hfeas i).1]
  change -covarianceSDPOptVal n (-G.lapMatrix ℝ) μ σ ≤
    -covarianceProblemOptVal n (-G.lapMatrix ℝ) μ σ
  exact neg_le_neg (covarianceProblemOptVal_le_sdpOptVal (-G.lapMatrix ℝ)
    (nonempty_covarianceProblemFeasible_iff_sq.mpr hfeas))

/-- Direct reformulation of `minExpectedGraphEnergy` via `covarianceProblemOptVal` and
Proposition 9 (`covarianceProblemOptVal_eq_sdpOptVal`) when `0 ≤ σ i` and
`σ i ^ 2 ≤ μ i * (1 - μ i)` for all `i` (`Example 5`, `main1.tex:2048`). -/
theorem minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal {n : ℕ}
    (htight : QSMBSDPTightAt n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {μ σ : Fin n → ℝ} (hfeas : ∀ i, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    minExpectedGraphEnergy G μ σ = -covarianceSDPOptVal n (-G.lapMatrix ℝ) μ σ := by
  rw [minExpectedGraphEnergy_eq_neg_covarianceProblem,
    diagMomentSet_eq_covarianceProblemFeasible fun i ↦ (hfeas i).1]
  change -covarianceProblemOptVal n (-G.lapMatrix ℝ) μ σ =
    -covarianceSDPOptVal n (-G.lapMatrix ℝ) μ σ
  congr 1
  have hsub : IsSubmodularMatrix (-(-G.lapMatrix ℝ)) := by
    rw [neg_neg]
    exact isSubmodularMatrix_graphLapMatrix G
  exact covarianceProblemOptVal_eq_sdpOptVal htight (-G.lapMatrix ℝ) hfeas hsub

/-- Unconditional SDP reformulation of `minExpectedGraphEnergy` for graphs on `n ≤ 2` vertices. -/
theorem minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal_of_le_two {n : ℕ} (hn : n ≤ 2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {μ σ : Fin n → ℝ} (hfeas : ∀ i, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    minExpectedGraphEnergy G μ σ = -covarianceSDPOptVal n (-G.lapMatrix ℝ) μ σ :=
  minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal (qsmb_sdp_tight_of_le_two hn) G hfeas

/-- Unconditional SDP reformulation of `minExpectedGraphEnergy` for graphs on `n ≤ 3` vertices
via Theorem 1 and Proposition 9. -/
theorem minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal_of_le_three {n : ℕ} (hn : n ≤ 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {μ σ : Fin n → ℝ} (hfeas : ∀ i, 0 ≤ σ i ∧ σ i ^ 2 ≤ μ i * (1 - μ i)) :
    minExpectedGraphEnergy G μ σ = -covarianceSDPOptVal n (-G.lapMatrix ℝ) μ σ :=
  minExpectedGraphEnergy_eq_neg_covarianceProblemOptVal (qsmb_sdp_tight_of_le_three hn) G hfeas

private lemma expected_prod_le_bivariate_bound {n : ℕ} {μ σ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) {ℙ : Measure (Fin n → ℝ)} (hℙ : ℙ ∈ diagMomentSet n μ σ)
    (i j : Fin n) :
    ∫ ξ, ξ i * ξ j ∂ℙ ≤ min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)) := by
  obtain ⟨hprob, hnull, hmean, hvar⟩ := hℙ
  have hint_i : Integrable (fun ξ : Fin n → ℝ ↦ ξ i) ℙ :=
    integrable_of_continuous_unitBox hnull (continuous_apply i)
  have hint_j : Integrable (fun ξ : Fin n → ℝ ↦ ξ j) ℙ :=
    integrable_of_continuous_unitBox hnull (continuous_apply j)
  have hint_ij : Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ℙ :=
    integrable_of_continuous_unitBox hnull ((continuous_apply i).mul (continuous_apply j))
  have hint_ii : Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ i) ℙ :=
    integrable_of_continuous_unitBox hnull ((continuous_apply i).mul (continuous_apply i))
  have hint_jj : Integrable (fun ξ : Fin n → ℝ ↦ ξ j * ξ j) ℙ :=
    integrable_of_continuous_unitBox hnull ((continuous_apply j).mul (continuous_apply j))
  have hle_i : ∫ ξ, ξ i * ξ j ∂ℙ ≤ μ i := by
    rw [← hmean i]; refine integral_mono_ae hint_ij hint_i ?_
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    nlinarith [(mem_unitBox_iff.mp hξ i).1, (mem_unitBox_iff.mp hξ j).2]
  have hle_j : ∫ ξ, ξ i * ξ j ∂ℙ ≤ μ j := by
    rw [← hmean j]; refine integral_mono_ae hint_ij hint_j ?_
    filter_upwards [ae_iff.mpr hnull] with ξ hξ
    nlinarith [(mem_unitBox_iff.mp hξ i).2, (mem_unitBox_iff.mp hξ j).1]
  have hle_cs : ∫ ξ, ξ i * ξ j ∂ℙ ≤ μ i * μ j + σ i * σ j := by
    set Δ : ℝ := (∫ ξ, ξ i * ξ j ∂ℙ) - μ i * μ j
    have ht_ineq : ∀ t : ℝ, 2 * t * Δ ≤ t ^ 2 * σ i ^ 2 + σ j ^ 2 := by
      intro t
      have hsq_nn : 0 ≤ ∫ ξ, (t * (ξ i - μ i) - (ξ j - μ j)) ^ 2 ∂ℙ :=
        integral_nonneg fun ξ ↦ sq_nonneg _
      have hexp : (fun ξ : Fin n → ℝ ↦ (t * (ξ i - μ i) - (ξ j - μ j)) ^ 2) =
          fun ξ ↦ (t ^ 2 * (ξ i * ξ i) + (-2 * t ^ 2 * μ i + 2 * t * μ j) * ξ i) +
            ((ξ j * ξ j) + (-2 * μ j + 2 * t * μ i) * ξ j) +
            (-2 * t * (ξ i * ξ j) + (t * μ i - μ j) ^ 2) := by
        ext ξ; ring
      have h1 : Integrable (fun ξ : Fin n → ℝ ↦
          t ^ 2 * (ξ i * ξ i) + (-2 * t ^ 2 * μ i + 2 * t * μ j) * ξ i) ℙ :=
        (hint_ii.const_mul (t ^ 2)).add (hint_i.const_mul (-2 * t ^ 2 * μ i + 2 * t * μ j))
      have h2 : Integrable (fun ξ : Fin n → ℝ ↦
          (ξ j * ξ j) + (-2 * μ j + 2 * t * μ i) * ξ j) ℙ :=
        hint_jj.add (hint_j.const_mul (-2 * μ j + 2 * t * μ i))
      have h12 : Integrable (fun ξ : Fin n → ℝ ↦
          (t ^ 2 * (ξ i * ξ i) + (-2 * t ^ 2 * μ i + 2 * t * μ j) * ξ i) +
            ((ξ j * ξ j) + (-2 * μ j + 2 * t * μ i) * ξ j)) ℙ := h1.add h2
      have h3 : Integrable (fun ξ : Fin n → ℝ ↦
          -2 * t * (ξ i * ξ j) + (t * μ i - μ j) ^ 2) ℙ :=
        (hint_ij.const_mul (-2 * t)).add (integrable_const ((t * μ i - μ j) ^ 2))
      have hrew : ∫ ξ, (t * (ξ i - μ i) - (ξ j - μ j)) ^ 2 ∂ℙ =
          t ^ 2 * σ i ^ 2 + σ j ^ 2 - 2 * t * Δ := by
        rw [hexp, integral_add h12 h3, integral_add h1 h2,
          integral_add (hint_ii.const_mul _) (hint_i.const_mul _),
          integral_add hint_jj (hint_j.const_mul _),
          integral_add (hint_ij.const_mul _) (integrable_const _)]
        simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
          hvar i, hvar j, hmean i, hmean j, Δ]
        ring
      linarith
    have hΔ_le : Δ ≤ σ i * σ j := by
      rcases eq_or_lt_of_le (hσ i) with hσi0 | hσi_pos
      · rw [← hσi0, zero_mul]
        by_contra hpos; push Not at hpos
        have h := ht_ineq ((σ j ^ 2 + 1) / (2 * Δ))
        rw [← hσi0] at h
        have hmul : 2 * ((σ j ^ 2 + 1) / (2 * Δ)) * Δ = σ j ^ 2 + 1 := by
          have hne : 2 * Δ ≠ 0 := by linarith
          field_simp
        linarith
      · rcases eq_or_lt_of_le (hσ j) with hσj0 | hσj_pos
        · rw [← hσj0, mul_zero]
          by_contra hpos; push Not at hpos
          have h := ht_ineq (Δ / σ i ^ 2)
          rw [← hσj0] at h
          have hne : σ i ≠ 0 := hσi_pos.ne'
          have hsq : (Δ / σ i ^ 2) ^ 2 * σ i ^ 2 = Δ ^ 2 / σ i ^ 2 := by field_simp
          have hpos_q : 0 < Δ ^ 2 / σ i ^ 2 := div_pos (sq_pos_of_pos hpos) (sq_pos_of_pos hσi_pos)
          linarith [show 2 * (Δ / σ i ^ 2) * Δ = 2 * (Δ ^ 2 / σ i ^ 2) by ring]
        · have h := ht_ineq (σ j / σ i)
          have hne : σ i ≠ 0 := hσi_pos.ne'
          have h2 : (σ j / σ i) ^ 2 * σ i ^ 2 + σ j ^ 2 = 2 * σ j ^ 2 := by field_simp; ring
          rw [show 2 * (σ j / σ i) * Δ = (2 * σ j * Δ) / σ i by ring, h2] at h
          have h3 : 2 * σ j * Δ ≤ 2 * σ j ^ 2 * σ i := (div_le_iff₀ hσi_pos).mp h
          nlinarith
    dsimp [Δ] at hΔ_le
    linarith
  exact le_min hle_i (le_min hle_j hle_cs)

/-- Bivariate pairwise lower bound `\underline{e}^*` obtained by summing Proposition 10 over all
edges of `G` (`Example 5`, `main1.tex:2048`). -/
noncomputable def bivariatePairwiseEnergyBound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ σ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then
    (1 / 2 : ℝ) * ((μ i ^ 2 + σ i ^ 2) + (μ j ^ 2 + σ j ^ 2) -
      2 * min (μ i) (min (μ j) (μ i * μ j + σ i * σ j)))
  else 0

/-- Pairwise lower bound inequality `\underline{e}^* ≤ e^*` (`Example 5`, `main1.tex:2048`). -/
theorem bivariatePairwiseEnergyBound_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ σ : Fin n → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hfeas : (diagMomentSet n μ σ).Nonempty) :
    bivariatePairwiseEnergyBound G μ σ ≤ minExpectedGraphEnergy G μ σ := by
  refine le_csInf (hfeas.image _) ?_
  rintro _ ⟨ℙ, ⟨hprob, hnull, hmean, hvar⟩, rfl⟩
  have hint_sq : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i ^ 2) ℙ := fun i ↦
    integrable_of_continuous_unitBox hnull ((continuous_apply i).pow 2)
  have hint_ij : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) ℙ := fun i j ↦
    integrable_of_continuous_unitBox hnull ((continuous_apply i).mul (continuous_apply j))
  have hint_term : ∀ i j : Fin n, Integrable (fun ξ : Fin n → ℝ ↦
      if G.Adj i j then (1 / 2 : ℝ) * (ξ i ^ 2 + ξ j ^ 2 - 2 * (ξ i * ξ j)) else 0) ℙ :=
        fun i j ↦ by
    by_cases hadj : G.Adj i j <;> simp only [hadj, ↓reduceIte]
    · exact (((hint_sq i).add (hint_sq j)).sub ((hint_ij i j).const_mul 2)).const_mul _
    · exact integrable_const 0
  have hrew : (∫ ξ, graphQuadEnergy G ξ ∂ℙ) = ∫ ξ, ∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then (1 / 2 : ℝ) * (ξ i ^ 2 + ξ j ^ 2 - 2 * (ξ i * ξ j)) else 0 ∂ℙ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      rw [graphQuadEnergy_eq_sum_sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring)
  dsimp only
  rw [hrew, integral_finset_sum_eq _ fun i _ ↦
    integrable_finset_sum_eq _ fun j _ ↦ hint_term i j]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finset_sum_eq _ fun j _ ↦ hint_term i j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hadj : G.Adj i j <;> simp only [hadj, ↓reduceIte]
  · have h1 := integral_sub ((hint_sq i).add (hint_sq j)) ((hint_ij i j).const_mul 2)
    have h2 := integral_add (hint_sq i) (hint_sq j)
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul, h1, h2, integral_const_mul]
    have hvi : ∫ ξ, ξ i ^ 2 ∂ℙ = μ i ^ 2 + σ i ^ 2 := by simpa only [sq] using hvar i
    have hvj : ∫ ξ, ξ j ^ 2 ∂ℙ = μ j ^ 2 + σ j ^ 2 := by simpa only [sq] using hvar j
    linarith [expected_prod_le_bivariate_bound hσ ⟨hprob, hnull, hmean, hvar⟩ i j]
  · simp

end MinimumExpectedEnergy

section QUBOShiftAndBlockSeparability

/-- Binary diagonal-shift identity (`Table \ref{tab:complexity}` footnote, `main1.tex:165–166`):
for `x ∈ {0, 1}^n`, `xᵀ Q x + cᵀ x = xᵀ (Q - λ_min I) x + (c + λ_min e)ᵀ x`. -/
theorem qubo_convex_shift_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (lam_min : ℝ) {x : Fin n → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    quadFun Q c 0 x =
      quadFun (Q - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ)) (c + fun _ ↦ lam_min) 0 x := by
  simp only [quadFun_apply_sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, (lam_min * if i = j then (1 : ℝ) else 0) * x i * x j) =
      ∑ i : Fin n, lam_min * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (∑ j : Fin n, (lam_min * if i = j then (1 : ℝ) else 0) * x i * x j) =
        ∑ j : Fin n, if j = i then lam_min * (x i * x i) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : j = i
        · subst hij; simp; ring
        · simp [hij, Ne.symm hij]
    rw [heq, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rcases hx i with h | h <;> simp [h]
  linarith

/-- Positive semidefiniteness of the diagonal-shifted matrix `Q - λ_min I`
(`Table \ref{tab:complexity}` footnote, `main1.tex:165–166`): for any symmetric matrix `Q` and any
`lam_min` bounding every eigenvalue of `Q` from below, `Q - lam_min • I` is positive
semidefinite. -/
theorem qubo_convex_shift_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {lam_min : ℝ}
    (hlam : ∀ k : Fin n, lam_min ≤ (Matrix.isHermitian_iff_isSymm.mpr hQ).eigenvalues k) :
    (Q - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let hH : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hH.eigenvalues
  have hspec : Q = U * Matrix.diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag_lam : lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun _ ↦ lam_min) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hI : lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun _ ↦ lam_min) * Uᴴ := by
    rw [← hdiag_lam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hdiff : Q - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun k ↦ d k - lam_min) * Uᴴ := by
    rw [hspec, hI, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiff]
  exact (Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr (hlam k)).mul_mul_conjTranspose_same U

/-- Minimum-eigenvalue specialization of `qubo_convex_shift_posSemidef` for `0 < n`
(`Table \ref{tab:complexity}` footnote, `main1.tex:165–166`). -/
theorem qubo_convex_shift_minEigenvalue_posSemidef {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    let lam_min : ℝ :=
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (Matrix.isHermitian_iff_isSymm.mpr hQ).eigenvalues
    (Q - lam_min • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  intro lam_min
  exact qubo_convex_shift_posSemidef hQ fun k ↦
    Finset.inf'_le (Matrix.isHermitian_iff_isSymm.mpr hQ).eigenvalues (Finset.mem_univ k)

/-- Within-block RLT upper-bound inequalities `X i j ≤ x i` whenever `P i = P j`
(`Section 7`, `main1.tex:2690–2701`). -/
def blockRLTUpperBound {n : ℕ} {ι : Type*} (P : Fin n → ι) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, P i = P j → X i j ≤ x i

/-- Relaxed SDP feasible set retaining only within-block RLT bounds across the partition `P`
(`Section 7`, `main1.tex:2690–2701`). -/
def qsmbBlockSDPFeasible {n : ℕ} {ι : Type*} (P : Fin n → ι) :
    Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | blockRLTUpperBound P p.1 p.2 ∧ (borderedMatrix p.1 p.2).PosSemidef}

/-- Block-separable sparsity decomposition (`Section 7`, `main1.tex:2690–2701`): when `Q` has
zero cross-entries across an arbitrary finite partition `P : Fin n → ι`, both `qsmbOptVal` and
`qsmbSDPOptVal` decompose additively across the blocks `{i | P i = b}`, and dropping cross-block
RLT bounds preserves the SDP optimal value. -/
theorem qsmb_block_separable_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin n → ι) (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ)
    (hsep : ∀ i j, P i ≠ P j → Q i j = 0) :
    let S : ι → Finset (Fin n) := fun b ↦ Finset.univ.filter fun i : Fin n ↦ P i = b
    let e : ∀ b : ι, Fin (S b).card ↪o Fin n := fun b ↦ (S b).orderEmbOfFin rfl
    qsmbOptVal Q c κ =
        (∑ b : ι, qsmbOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0) + κ ∧
      qsmbSDPOptVal Q c κ =
        (∑ b : ι, qsmbSDPOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0) + κ ∧
      sInf (sdpObj Q c κ '' qsmbBlockSDPFeasible P) = qsmbSDPOptVal Q c κ := by
  intro S e
  have he : ∀ b a, P (e b a) = b := fun b a ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (S b) rfl a)).2
  have hbij : Function.Bijective (fun p : Σ b : ι, Fin (S b).card ↦ e p.1 p.2) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro ⟨b, a⟩ ⟨b', a'⟩ h
      have hbb : b = b' := (he b a).symm.trans ((congrArg P h).trans (he b' a'))
      subst hbb
      exact congrArg (Sigma.mk b) ((e b).injective h)
    · have hi : i ∈ (S (P i) : Set (Fin n)) := by simp [S]
      obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin (S (P i)) rfl).symm ▸ hi
      exact ⟨⟨P i, a⟩, ha⟩
  let φ : (Σ b : ι, Fin (S b).card) ≃ Fin n := Equiv.ofBijective _ hbij
  have hφ_apply : ∀ b a, φ ⟨b, a⟩ = e b a := fun _ _ ↦ rfl
  have hφ_symm_e : ∀ b a, φ.symm (e b a) = ⟨b, a⟩ := fun b a ↦ by
    rw [← hφ_apply b a, φ.symm_apply_apply]
  have hsum_split : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, f i) = ∑ b : ι, ∑ a : Fin (S b).card, f (e b a) := fun f ↦ by
    rw [← Equiv.sum_comp φ f, Fintype.sum_sigma]
    rfl
  have hQ_zero : ∀ {b b' : ι}, b ≠ b' → ∀ a a', Q (e b a) (e b' a') = 0 :=
    fun {b b'} hbb a a' ↦ hsep _ _ (by rw [he b a, he b' a']; exact hbb)
  have hsdp_split : ∀ p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ,
      sdpObj Q c κ p =
        (∑ b : ι, sdpObj (Q.submatrix (e b) (e b)) (c ∘ e b) 0
          (p.1 ∘ e b, p.2.submatrix (e b) (e b))) + κ := by
    rintro ⟨x, X⟩
    simp only [sdpObj_mk, frobInner_eq_sum, dotProduct, Matrix.submatrix_apply,
      Function.comp_apply, add_zero]
    rw [hsum_split (fun i ↦ ∑ j : Fin n, Q i j * X i j), hsum_split (fun i ↦ c i * x i)]
    have hq_diag : (∑ b : ι, ∑ a : Fin (S b).card, ∑ j : Fin n, Q (e b a) j * X (e b a) j) =
        ∑ b : ι, ∑ a : Fin (S b).card, ∑ a' : Fin (S b).card,
          Q (e b a) (e b a') * X (e b a) (e b a') := by
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hsum_split (fun j ↦ Q (e b a) j * X (e b a) j)]
      exact Finset.sum_eq_single b
        (fun b' _ hbb ↦ Finset.sum_eq_zero fun a' _ ↦ by
          rw [hQ_zero hbb.symm a a', zero_mul])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)
    rw [hq_diag, ← Finset.sum_add_distrib]
  have hquad_split : ∀ x : Fin n → ℝ,
      quadFun Q c κ x =
        (∑ b : ι, quadFun (Q.submatrix (e b) (e b)) (c ∘ e b) 0 (x ∘ e b)) + κ := fun x ↦ by
    have h := hsdp_split (x, Matrix.vecMulVec x x)
    have hsub : ∀ b : ι, (Matrix.vecMulVec x x).submatrix (e b) (e b) =
        Matrix.vecMulVec (x ∘ e b) (x ∘ e b) := fun _ ↦ rfl
    simpa only [hsub, sdpObj_vecMulVec] using h
  have hqsmb_eq : qsmbOptVal Q c κ =
      (∑ b : ι, qsmbOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0) + κ := by
    obtain ⟨x, hx⟩ := exists_isQSMBOptimal Q c κ
    choose xb hxb using fun b : ι ↦ exists_isQSMBOptimal (Q.submatrix (e b) (e b)) (c ∘ e b) 0
    refine le_antisymm ?_ ?_
    · let x' : Fin n → ℝ := fun i ↦ xb (φ.symm i).1 (φ.symm i).2
      have hx'_box : x' ∈ unitBox n := mem_unitBox_iff.mpr fun i ↦
        mem_unitBox_iff.mp (hxb (φ.symm i).1).1 (φ.symm i).2
      have hx'_comp : ∀ b : ι, x' ∘ e b = xb b := fun b ↦ funext fun a ↦ by
        dsimp only [Function.comp_apply, x']
        rw [hφ_symm_e]
      have hle := qsmbOptVal_le_of_mem Q c κ hx'_box
      rw [hquad_split] at hle
      simp only [hx'_comp, fun b ↦ (hxb b).qsmbOptVal_eq.symm] at hle
      exact hle
    · have hb_le : ∀ b : ι,
          qsmbOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0 ≤
            quadFun (Q.submatrix (e b) (e b)) (c ∘ e b) 0 (x ∘ e b) := fun b ↦
        qsmbOptVal_le_of_mem (Q.submatrix (e b) (e b)) (c ∘ e b) 0
          (mem_unitBox_iff.mpr fun a ↦ mem_unitBox_iff.mp hx.1 (e b a))
      have hsum_le := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hb_le b
      rw [hx.qsmbOptVal_eq, hquad_split x]
      linarith
  have hblock_lb : ∀ p ∈ qsmbBlockSDPFeasible P,
      (∑ b : ι, qsmbSDPOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0) + κ ≤ sdpObj Q c κ p := by
    rintro ⟨x, X⟩ ⟨hrlt, hpsd⟩
    have hsub_feas : ∀ b : ι, (x ∘ e b, X.submatrix (e b) (e b)) ∈ qsmbSDPFeasible (S b).card :=
      fun b ↦ by
        refine ⟨fun a a' ↦ hrlt (e b a) (e b a') (by rw [he b a, he b a']), ?_⟩
        have hsub : borderedMatrix (x ∘ e b) (X.submatrix (e b) (e b)) =
            (borderedMatrix x X).submatrix (Sum.map id (e b)) (Sum.map id (e b)) := by
          ext p q
          rcases p with ⟨⟩ | a <;> rcases q with ⟨⟩ | a' <;> simp
        rw [hsub]
        exact hpsd.submatrix (Sum.map id (e b))
    have hb_le : ∀ b : ι,
        qsmbSDPOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0 ≤
          sdpObj (Q.submatrix (e b) (e b)) (c ∘ e b) 0 (x ∘ e b, X.submatrix (e b) (e b)) :=
      fun b ↦ csInf_le
        (((isCompact_qsmbSDPFeasible _).image
          (continuous_sdpObj (Q.submatrix (e b) (e b)) (c ∘ e b) 0)).bddBelow)
        ⟨_, hsub_feas b, rfl⟩
    have hsum_le := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hb_le b
    rw [hsdp_split (x, X)]
    exact add_le_add hsum_le le_rfl
  have hsdp_ub : qsmbSDPOptVal Q c κ ≤
      (∑ b : ι, qsmbSDPOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0) + κ := by
    choose pb hpb using fun b : ι ↦
      exists_isQSMBSDPOptimal (Q.submatrix (e b) (e b)) (c ∘ e b) 0
    let x' : Fin n → ℝ := fun i ↦ (pb (φ.symm i).1).1 (φ.symm i).2
    let D : Matrix (Σ b : ι, Fin (S b).card) (Σ b : ι, Fin (S b).card) ℝ :=
      Matrix.blockDiagonal' fun b ↦ (pb b).2 - Matrix.vecMulVec (pb b).1 (pb b).1
    let X' : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec x' x' + D.submatrix φ.symm φ.symm
    have hx'b : ∀ b : ι, x' ∘ e b = (pb b).1 := fun b ↦ funext fun a ↦ by
      dsimp only [Function.comp_apply, x']
      rw [hφ_symm_e]
    have hX'b : ∀ b : ι, X'.submatrix (e b) (e b) = (pb b).2 := fun b ↦ by
      ext a a'
      simp only [X', Matrix.submatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, x', D]
      rw [hφ_symm_e, hφ_symm_e]
      simp only [Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq, Matrix.sub_apply,
        Matrix.vecMulVec_apply]
      ring
    have hfeas' : (x', X') ∈ qsmbSDPFeasible n := by
      refine ⟨fun i j ↦ ?_, borderedMatrix_posSemidef_iff_sub_vecMulVec.mpr ?_⟩
      · simp only [X', Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.submatrix_apply,
          x', D, Matrix.blockDiagonal'_apply]
        rcases hp : φ.symm i with ⟨b, a⟩
        rcases hq : φ.symm j with ⟨b', a'⟩
        have hbox1 := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox (hpb b).1) a
        have hbox2 := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox (hpb b').1) a'
        by_cases hbb : b = b'
        · subst hbb
          simp only [↓reduceDIte, cast_eq, Matrix.sub_apply, Matrix.vecMulVec_apply]
          have hrlt := (hpb b).1.1 a a'
          linarith
        · simp only [hbb, ↓reduceDIte, add_zero]
          nlinarith [hbox1.1, hbox2.2]
      · have hD_eq : X' - Matrix.vecMulVec x' x' = D.submatrix φ.symm φ.symm :=
          add_sub_cancel_left _ _
        have hD_psd : D.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun v ↦ ?_⟩
          · ext ⟨b, a⟩ ⟨b', a'⟩
            simp only [Matrix.conjTranspose_apply, star_trivial, D, Matrix.blockDiagonal'_apply]
            split_ifs with h1 h2 h2
            · rcases h1 with rfl
              have hs := (borderedMatrix_posSemidef_iff_sub_vecMulVec.mp (hpb b').1.2).isHermitian
              simpa using hs.apply a a'
            · exact absurd h1.symm h2
            · exact absurd h2.symm h1
            · rfl
          · have hq : star v ⬝ᵥ (D *ᵥ v) = ∑ b : ι,
                star (fun a ↦ v ⟨b, a⟩) ⬝ᵥ
                  (((pb b).2 - Matrix.vecMulVec (pb b).1 (pb b).1) *ᵥ (fun a ↦ v ⟨b, a⟩)) := by
              simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sigma, D,
                Matrix.blockDiagonal'_apply]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
              congr 1
              rw [Finset.sum_eq_single b]
              · simp
              · intro b' _ hbb
                refine Finset.sum_eq_zero fun a' _ ↦ ?_
                simp [Ne.symm hbb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            rw [hq]
            refine Finset.sum_nonneg fun b _ ↦ ?_
            exact (borderedMatrix_posSemidef_iff_sub_vecMulVec.mp
              (hpb b).1.2).dotProduct_mulVec_nonneg (fun a ↦ v ⟨b, a⟩)
        rw [hD_eq]
        exact hD_psd.submatrix φ.symm
    have hle := csInf_le (((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Q c κ)).bddBelow)
      ⟨(x', X'), hfeas', rfl⟩
    rw [hsdp_split (x', X')] at hle
    simp only [hx'b, hX'b, Prod.mk.eta, fun b ↦ (hpb b).qsmbSDPOptVal_eq.symm] at hle
    exact hle
  have hsub_feas : qsmbSDPFeasible n ⊆ qsmbBlockSDPFeasible P := fun _ hp ↦
    ⟨fun i j _ ↦ hp.1 i j, hp.2⟩
  have hblock_bdd : BddBelow (sdpObj Q c κ '' qsmbBlockSDPFeasible P) :=
    ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hblock_lb p hp⟩
  have hblock_ge : (∑ b : ι, qsmbSDPOptVal (Q.submatrix (e b) (e b)) (c ∘ e b) 0) + κ ≤
      sInf (sdpObj Q c κ '' qsmbBlockSDPFeasible P) :=
    le_csInf (((nonempty_qsmbSDPFeasible n).mono hsub_feas).image _) (by
      rintro _ ⟨p, hp, rfl⟩; exact hblock_lb p hp)
  have hblock_le : sInf (sdpObj Q c κ '' qsmbBlockSDPFeasible P) ≤ qsmbSDPOptVal Q c κ :=
    csInf_le_csInf hblock_bdd ((nonempty_qsmbSDPFeasible n).image _) (Set.image_mono hsub_feas)
  exact ⟨hqsmb_eq, le_antisymm hsdp_ub (le_trans hblock_ge hblock_le),
    le_antisymm hblock_le (le_trans hsdp_ub hblock_ge)⟩

end QUBOShiftAndBlockSeparability

end Papers.arxiv_2504_03996
