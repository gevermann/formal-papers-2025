
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacheng Shi, Daniel Zelazo, "Extending the
   Leader-First Follower Structure for Bearing-only Formation Control on Directed Graphs",
   arXiv:2501.12355, https://arxiv.org/abs/2501.12355, DOI:
   https://doi.org/10.1109/TCNS.2025.3626655. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12355.OneToManyStability
public import Papers.arxiv_2501_12355.OrderedLFF
public import Papers.arxiv_2501_12355.ProjectionAndBearing

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Concrete Sensing Graphs, Numerical Examples, and Source Discrepancy Counterexamples

This module formalizes the concrete digraphs and numerical configurations from Sections 1 and 4
of Shi and Zelazo (`arXiv:2501.12355v3`), together with compiling counterexamples on genuine
Euclidean formations for three mathematical discrepancies in Section 3:

1. **Introductory 6-agent sensing graphs (`tex/introduction.tex:9-77`)**:
   the two 11-edge sensing digraphs `fig1BadGraph` and `fig1GoodGraph` on `Fin 6`, proving that
   neither is an LFF or ordered LFF digraph and that `fig1GoodGraph` contains a directed 3-cycle.
2. **One-to-many 6-agent example (`tex/simulation.tex:18-95`)**:
   the 5-leader planar star formation with desired bearings `ex6DesiredBearing`, verifying the
   unique equilibrium `ex6TargetFollower = [1, 1]^T`, the symmetric unstable equilibrium
   `[-1, -1]^T` under negated leader positions (Proposition 2 and Lemma 6), and that `[1, 1]^T`
   is not an equilibrium for the negated leader positions.
3. **Eight-agent LFF, OLFF, and unordered graphs (`tex/simulation.tex:101-132`)**:
   the 13-edge LFF graph `ex8LFFGraph`, the 16-edge ordered LFF graph `ex8OLFFGraph`, and the
   17-edge non-acyclic graph `ex8UnorderedGraph` containing a directed 3-cycle `4 → 7 → 5 → 4`.
4. **Compiling counterexamples for `README.md#formalization-notes`**:
   - **Lemmas 2 & 4 (`tex/one-to-many.tex:110-112, 204-209`)**: for any realizable `g` on the
     1-to-many star graph (`2 ≤ n`), `-g` always lies in `\mathcal{Y}(G, g) \setminus \{g\}`
     (`neg_mem_inverseTargetBearingSet_oneToManyGraph`); moreover, on a 4-agent planar star graph
     with non-collinear target configuration `ce1Config`, there exists a distinct realizable unit
     bearing vector `gBar ≠ F_B(ce1Config)` in `\mathcal{Y}_{eq}(G, F_B(ce1Config))` when
     realizing configurations are not required to fix leader positions
     (`counterexample_lemma3_nonSingleton_Y`, aliased as `counterexample_lemma4_nonSingleton_Y`).
   - **Corollary 1 (`tex/one-to-many.tex:384-386`, 1-to-many rate monotonicity)**: on the 4-agent
     planar 1-to-many formation `ce1Config` satisfying Assumption 1 (`ce1_isOneToManyAssumption`),
     the two orthogonal leaders `{0, 1}` give state matrix `γ • I_2` with repeated minimum
     eigenvalue `γ`; strictly adding the third leader `2` with any nonnegative weight `w₂ ≥ 0`
     leaves the minimum eigenvalue equal to `γ` (`counterexample_cor1_oneToMany_minEigenvalue_eq`,
     `counterexample_cor1_oneToMany_not_strict`).
   - **Corollary 2 (`tex/extended-LFF.tex:243-245`, OLFF rate monotonicity)**: for ordered LFF
     graphs `ce2Graph1 ⊂ ce2Graph2` on `Fin 4` sharing a non-collinear target configuration
     `ce2SharedConfig` satisfying Assumption 2 on both graphs, the minimum eigenvalue of the
     subsystem Lyapunov matrix `M_3` is equal (`1 = 1`) rather than strictly larger
     (`ce2_shared_minEigenvalue_eq`); without bearing consistency across the two formations, `M_3`
     for `ce2ScaledConfig` (also satisfying full Assumption 2 on `ce2Graph2`) has strictly smaller
     minimum eigenvalue (`< 1`, `ce2_unconstrained_minEigenvalue_lt`).
-/

public section

namespace Papers.arxiv_2501_12355

open scoped InnerProductSpace RealInnerProductSpace Matrix

section DigraphHelpers

/-- Construct a finite digraph on `Fin n` from an explicit list of directed arcs `(i, j)`. -/
@[expose] def digraphOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) : Digraph (Fin n) where
  Adj i j := (i, j) ∈ edges

/-- Definitional unfolding of `digraphOfEdges`. -/
lemma digraphOfEdges_def {n : ℕ} (edges : List (Fin n × Fin n)) :
    digraphOfEdges edges = ⟨fun i j ↦ (i, j) ∈ edges⟩ := rfl

/-- Adjacency in `digraphOfEdges edges` is membership of `(i, j)` in `edges`. -/
@[simp]
theorem digraphOfEdges_adj {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    (digraphOfEdges edges).Adj i j ↔ (i, j) ∈ edges := .rfl

end DigraphHelpers

section Figure1Graphs

/-- Directed edge list of the introductory bad sensing graph (`v1..v6` indexed as `0..5`). -/
@[expose] def fig1BadEdges : List (Fin 6 × Fin 6) :=
  [(1, 0), (2, 0), (2, 1), (3, 1), (2, 3), (3, 5), (4, 2), (4, 3), (5, 0), (5, 2), (5, 4)]

/-- Definitional unfolding of `fig1BadEdges`. -/
lemma fig1BadEdges_def :
    fig1BadEdges =
      [(1, 0), (2, 0), (2, 1), (3, 1), (2, 3), (3, 5), (4, 2), (4, 3), (5, 0), (5, 2), (5, 4)] :=
  rfl

/-- Six-agent bad sensing graph failing to converge to the hexagonal target formation. -/
@[expose] def fig1BadGraph : Digraph (Fin 6) :=
  digraphOfEdges fig1BadEdges

/-- Definitional unfolding of `fig1BadGraph`. -/
lemma fig1BadGraph_def : fig1BadGraph = digraphOfEdges fig1BadEdges := rfl

/-- Directed edge list of the introductory good sensing graph (`v1..v6` indexed as `0..5`). -/
@[expose] def fig1GoodEdges : List (Fin 6 × Fin 6) :=
  [(1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (3, 5), (4, 2), (4, 3), (5, 0), (5, 2), (5, 4)]

/-- Definitional unfolding of `fig1GoodEdges`. -/
lemma fig1GoodEdges_def :
    fig1GoodEdges =
      [(1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (3, 5), (4, 2), (4, 3), (5, 0), (5, 2), (5, 4)] :=
  rfl

/-- Six-agent good sensing graph that solves bearing-only formation control despite not being
an LFF or ordered LFF graph. -/
@[expose] def fig1GoodGraph : Digraph (Fin 6) :=
  digraphOfEdges fig1GoodEdges

/-- Definitional unfolding of `fig1GoodGraph`. -/
lemma fig1GoodGraph_def : fig1GoodGraph = digraphOfEdges fig1GoodEdges := rfl

private instance instDecidableFig1BadAdj (i j : Fin 6) : Decidable (fig1BadGraph.Adj i j) :=
  decidable_of_iff ((i, j) ∈ fig1BadEdges) (by rw [fig1BadGraph_def, digraphOfEdges_adj])

private instance instDecidableFig1GoodAdj (i j : Fin 6) : Decidable (fig1GoodGraph.Adj i j) :=
  decidable_of_iff ((i, j) ∈ fig1GoodEdges) (by rw [fig1GoodGraph_def, digraphOfEdges_adj])

theorem not_isOrderedLFFGraph_fig1BadGraph : ¬ IsOrderedLFFGraph fig1BadGraph := by
  intro h
  have hlt := h.adj_lt (i := 3) (j := 5) (by decide)
  revert hlt
  decide

theorem not_isLFFGraph_fig1BadGraph : ¬ IsLFFGraph fig1BadGraph :=
  fun h ↦ not_isOrderedLFFGraph_fig1BadGraph h.isOrderedLFFGraph

theorem not_isOrderedLFFGraph_fig1GoodGraph : ¬ IsOrderedLFFGraph fig1GoodGraph := by
  intro h
  have hlt := h.adj_lt (i := 3) (j := 5) (by decide)
  revert hlt
  decide

theorem not_isLFFGraph_fig1GoodGraph : ¬ IsLFFGraph fig1GoodGraph :=
  fun h ↦ not_isOrderedLFFGraph_fig1GoodGraph h.isOrderedLFFGraph

theorem not_isAcyclic_fig1GoodGraph : ¬ fig1GoodGraph.IsAcyclic := by
  intro hacyc
  have h35 : fig1GoodGraph.Adj 3 5 := by decide
  have h54 : fig1GoodGraph.Adj 5 4 := by decide
  have h43 : fig1GoodGraph.Adj 4 3 := by decide
  have hcycle : Relation.TransGen fig1GoodGraph.Adj 3 3 :=
    ((Relation.TransGen.single h35).tail h54).tail h43
  exact hacyc 3 hcycle

end Figure1Graphs

section PlanarHelpers

/-- Construct a planar Euclidean vector `[x, y]^T` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `vec2`. -/
lemma vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := rfl

theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl

theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl

theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  simp only [vec2_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem vec2_ne_zero_of_sq_add_sq_ne_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    vec2 x y ≠ 0 := by
  intro hz
  have hnorm : ‖vec2 x y‖ ^ 2 = 0 := by simp [hz]
  rw [norm_sq_vec2] at hnorm
  exact h hnorm

theorem norm_vec2_eq_one_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖vec2 x y‖ = 1 := by
  have hsq : ‖vec2 x y‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_vec2, h, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem norm_vec2_sub_vec2_eq_one {x₁ y₁ x₂ y₂ : ℝ} (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 1) :
    ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ = 1 := by
  have heq : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
    ext k; fin_cases k <;> rfl
  rw [heq]
  exact norm_vec2_eq_one_of_sq_add_sq_eq_one h

theorem projMatrix_vec2 {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    projMatrix (vec2 x y) =
      !![y ^ 2 / (x ^ 2 + y ^ 2), -(x * y) / (x ^ 2 + y ^ 2);
        -(x * y) / (x ^ 2 + y ^ 2), x ^ 2 / (x ^ 2 + y ^ 2)] := by
  have hnorm_sq : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := norm_sq_vec2 x y
  have hinv_sq : (‖vec2 x y‖⁻¹) ^ 2 = (x ^ 2 + y ^ 2)⁻¹ := by
    rw [inv_pow, hnorm_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [projMatrix_def, unitVec_def, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte]
  · calc (1 : ℝ) - ‖vec2 x y‖⁻¹ * x * (‖vec2 x y‖⁻¹ * x)
        = 1 - (‖vec2 x y‖⁻¹) ^ 2 * x ^ 2 := by ring
      _ = 1 - (x ^ 2 + y ^ 2)⁻¹ * x ^ 2 := by rw [hinv_sq]
      _ = y ^ 2 / (x ^ 2 + y ^ 2) := by field_simp [h]; ring
  · calc (0 : ℝ) - ‖vec2 x y‖⁻¹ * x * (‖vec2 x y‖⁻¹ * y)
        = -((‖vec2 x y‖⁻¹) ^ 2 * (x * y)) := by ring
      _ = -((x ^ 2 + y ^ 2)⁻¹ * (x * y)) := by rw [hinv_sq]
      _ = -(x * y) / (x ^ 2 + y ^ 2) := by ring
  · calc (0 : ℝ) - ‖vec2 x y‖⁻¹ * y * (‖vec2 x y‖⁻¹ * x)
        = -((‖vec2 x y‖⁻¹) ^ 2 * (x * y)) := by ring
      _ = -((x ^ 2 + y ^ 2)⁻¹ * (x * y)) := by rw [hinv_sq]
      _ = -(x * y) / (x ^ 2 + y ^ 2) := by ring
  · calc (1 : ℝ) - ‖vec2 x y‖⁻¹ * y * (‖vec2 x y‖⁻¹ * y)
        = 1 - (‖vec2 x y‖⁻¹) ^ 2 * y ^ 2 := by ring
      _ = 1 - (x ^ 2 + y ^ 2)⁻¹ * y ^ 2 := by rw [hinv_sq]
      _ = x ^ 2 / (x ^ 2 + y ^ 2) := by field_simp [h]; ring

theorem areNonParallel_vec2 {x₁ y₁ x₂ y₂ : ℝ} (hdet : x₁ * y₂ - y₁ * x₂ ≠ 0) :
    AreNonParallel (vec2 x₁ y₁) (vec2 x₂ y₂) := by
  refine ⟨?_, ?_, fun c hc ↦ ?_⟩
  · intro h1
    apply hdet
    have hx : x₁ = 0 := by
      simpa [vec2_apply_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    have hy : y₁ = 0 := by
      simpa [vec2_apply_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h1
    simp [hx, hy]
  · intro h2
    apply hdet
    have hx : x₂ = 0 := by
      simpa [vec2_apply_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
    have hy : y₂ = 0 := by
      simpa [vec2_apply_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2
    simp [hx, hy]
  · have hx : x₂ = c * x₁ := by
      simpa [vec2_apply_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hy : y₂ = c * y₁ := by
      simpa [vec2_apply_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    apply hdet
    rw [hx, hy]
    ring

theorem areNonParallel_of_det_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) : AreNonParallel u v := by
  have hu : u = vec2 (u 0) (u 1) := by ext k; fin_cases k <;> rfl
  have hv : v = vec2 (v 0) (v 1) := by ext k; fin_cases k <;> rfl
  rw [hu, hv]
  exact areNonParallel_vec2 hdet

end PlanarHelpers

section SixAgentOneToManyExample

/-- One-to-many star digraph on `Fin n` with `n - 1` leaders `0, ..., n - 2` and single follower
`n - 1` observing every leader. -/
@[expose] def oneToManyStarGraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := i.val = n - 1 ∧ j.val < n - 1

/-- Definitional unfolding of `oneToManyStarGraph`. -/
lemma oneToManyStarGraph_def (n : ℕ) :
    oneToManyStarGraph n = ⟨fun i j ↦ i.val = n - 1 ∧ j.val < n - 1⟩ := rfl

@[simp]
theorem oneToManyStarGraph_adj (n : ℕ) (i j : Fin n) :
    (oneToManyStarGraph n).Adj i j ↔ i.val = n - 1 ∧ j.val < n - 1 := .rfl

/-- Desired planar bearing directions for the 6-agent, 5-leader one-to-many example. -/
@[expose] noncomputable def ex6DesiredBearing : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 (309 / 1000) (951 / 1000)
  | 1 => vec2 (-809 / 1000) (588 / 1000)
  | 2 => vec2 (-809 / 1000) (-588 / 1000)
  | 3 => vec2 (309 / 1000) (-951 / 1000)
  | 4 => vec2 1 0

/-- Definitional unfolding of `ex6DesiredBearing`. -/
lemma ex6DesiredBearing_def :
    ex6DesiredBearing = fun j : Fin 5 ↦ match j with
      | 0 => vec2 (309 / 1000) (951 / 1000)
      | 1 => vec2 (-809 / 1000) (588 / 1000)
      | 2 => vec2 (-809 / 1000) (-588 / 1000)
      | 3 => vec2 (309 / 1000) (-951 / 1000)
      | 4 => vec2 1 0 := by
  funext j
  fin_cases j <;> rfl

/-- Target equilibrium position `[1, 1]^T` of the follower agent in the 6-agent example. -/
@[expose] noncomputable def ex6TargetFollower : EuclideanSpace ℝ (Fin 2) :=
  vec2 1 1

/-- Definitional unfolding of `ex6TargetFollower`. -/
lemma ex6TargetFollower_def : ex6TargetFollower = vec2 1 1 := rfl

/-- Exact leader positions `p_j = p_6^* + d_j • g_{6j}` realizing the desired bearings from
`ex6TargetFollower = [1, 1]^T`. -/
@[expose] noncomputable def ex6Leaders (d : Fin 5 → ℝ) (j : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  ex6TargetFollower + d j • ex6DesiredBearing j

/-- Definitional unfolding of `ex6Leaders`. -/
lemma ex6Leaders_def (d : Fin 5 → ℝ) (j : Fin 5) :
    ex6Leaders d j = ex6TargetFollower + d j • ex6DesiredBearing j := rfl

theorem areNonParallel_ex6DesiredBearing {i j : Fin 5} (hij : i ≠ j) :
    AreNonParallel (ex6DesiredBearing i) (ex6DesiredBearing j) := by
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    exact areNonParallel_vec2 (by norm_num)

theorem isUnit_sum_projMatrix_ex6DesiredBearing :
    IsUnit (∑ j : Fin 5, projMatrix (ex6DesiredBearing j)) := by
  simpa only [one_smul] using
    isUnit_sum_projMatrix_of_exists_areNonParallel Finset.univ (fun _ _ ↦ zero_lt_one)
      ex6DesiredBearing
      ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, areNonParallel_ex6DesiredBearing (by decide)⟩

theorem ex6_equilibrium_eq_targetFollower (d : Fin 5 → ℝ) :
    (∑ j : Fin 5, projMatrix (ex6DesiredBearing j))⁻¹ *ᵥ
      (∑ j : Fin 5, projMatrix (ex6DesiredBearing j) *ᵥ (ex6Leaders d j).ofLp) =
      ex6TargetFollower.ofLp := by
  have hterm : ∀ j : Fin 5,
      projMatrix (ex6DesiredBearing j) *ᵥ (ex6Leaders d j).ofLp =
        projMatrix (ex6DesiredBearing j) *ᵥ ex6TargetFollower.ofLp := by
    intro j
    rw [ex6Leaders_def, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, projMatrix_mulVec_self, smul_zero, add_zero]
  have hsum : (∑ j : Fin 5, projMatrix (ex6DesiredBearing j) *ᵥ (ex6Leaders d j).ofLp) =
      (∑ j : Fin 5, projMatrix (ex6DesiredBearing j)) *ᵥ ex6TargetFollower.ofLp := by
    simp_rw [hterm]
    rw [Matrix.sum_mulVec]
  rw [hsum, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp isUnit_sum_projMatrix_ex6DesiredBearing),
    Matrix.one_mulVec]

theorem ex6_negatedLeaders_equilibrium_eq_neg_targetFollower (d : Fin 5 → ℝ) :
    (∑ j : Fin 5, projMatrix (ex6DesiredBearing j))⁻¹ *ᵥ
      (∑ j : Fin 5, projMatrix (ex6DesiredBearing j) *ᵥ (-ex6Leaders d j).ofLp) =
      (-ex6TargetFollower).ofLp := by
  have hneg : (∑ j : Fin 5, projMatrix (ex6DesiredBearing j) *ᵥ (-ex6Leaders d j).ofLp) =
      -(∑ j : Fin 5, projMatrix (ex6DesiredBearing j) *ᵥ (ex6Leaders d j).ofLp) := by
    simp only [WithLp.ofLp_neg, Matrix.mulVec_neg, Finset.sum_neg_distrib]
  rw [hneg, Matrix.mulVec_neg, ex6_equilibrium_eq_targetFollower d, WithLp.ofLp_neg]

theorem ex6_negatedLeaders_targetFollower_not_equilibrium (d : Fin 5 → ℝ) :
    (∑ j : Fin 5, projMatrix (ex6DesiredBearing j))⁻¹ *ᵥ
      (∑ j : Fin 5, projMatrix (ex6DesiredBearing j) *ᵥ (-ex6Leaders d j).ofLp) ≠
      ex6TargetFollower.ofLp := by
  rw [ex6_negatedLeaders_equilibrium_eq_neg_targetFollower d]
  intro heq
  have h0 : (-ex6TargetFollower).ofLp 0 = ex6TargetFollower.ofLp 0 := congrFun heq 0
  change -(1 : ℝ) = 1 at h0
  linarith

end SixAgentOneToManyExample

section EightAgentGraphs

/-- The 13 black directed edges of the 8-agent LFF graph (`v1..v8` indexed as `0..7`). -/
@[expose] def ex8BlackEdges : List (Fin 8 × Fin 8) :=
  [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1), (4, 2),
   (5, 1), (5, 3), (6, 4), (6, 5), (7, 5), (7, 6)]

/-- Definitional unfolding of `ex8BlackEdges`. -/
lemma ex8BlackEdges_def :
    ex8BlackEdges =
      [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1), (4, 2),
       (5, 1), (5, 3), (6, 4), (6, 5), (7, 5), (7, 6)] := rfl

/-- The 3 additional red forward edges `(4, 3), (5, 4), (6, 3)` forming the ordered LFF graph. -/
@[expose] def ex8RedEdges : List (Fin 8 × Fin 8) :=
  [(4, 3), (5, 4), (6, 3)]

/-- Definitional unfolding of `ex8RedEdges`. -/
lemma ex8RedEdges_def : ex8RedEdges = [(4, 3), (5, 4), (6, 3)] := rfl

/-- The additional orange backward edge `(4, 7)` breaking the forward ordering. -/
@[expose] def ex8OrangeEdges : List (Fin 8 × Fin 8) :=
  [(4, 7)]

/-- Definitional unfolding of `ex8OrangeEdges`. -/
lemma ex8OrangeEdges_def : ex8OrangeEdges = [(4, 7)] := rfl

/-- Eight-agent LFF graph with 13 black edges. -/
@[expose] def ex8LFFGraph : Digraph (Fin 8) :=
  digraphOfEdges ex8BlackEdges

/-- Definitional unfolding of `ex8LFFGraph`. -/
lemma ex8LFFGraph_def : ex8LFFGraph = digraphOfEdges ex8BlackEdges := rfl

/-- Eight-agent ordered LFF graph obtained by adding 3 forward red edges to `ex8LFFGraph`. -/
@[expose] def ex8OLFFGraph : Digraph (Fin 8) :=
  digraphOfEdges (ex8BlackEdges ++ ex8RedEdges)

/-- Definitional unfolding of `ex8OLFFGraph`. -/
lemma ex8OLFFGraph_def : ex8OLFFGraph = digraphOfEdges (ex8BlackEdges ++ ex8RedEdges) := rfl

/-- Eight-agent unordered graph obtained by adding the backward orange edge `(4, 7)`. -/
@[expose] def ex8UnorderedGraph : Digraph (Fin 8) :=
  digraphOfEdges (ex8BlackEdges ++ ex8RedEdges ++ ex8OrangeEdges)

/-- Definitional unfolding of `ex8UnorderedGraph`. -/
lemma ex8UnorderedGraph_def :
    ex8UnorderedGraph = digraphOfEdges (ex8BlackEdges ++ ex8RedEdges ++ ex8OrangeEdges) := rfl

private instance instDecidableEx8LFFAdj (i j : Fin 8) : Decidable (ex8LFFGraph.Adj i j) :=
  decidable_of_iff ((i, j) ∈ ex8BlackEdges) (by rw [ex8LFFGraph_def, digraphOfEdges_adj])

private instance instDecidableEx8OLFFAdj (i j : Fin 8) : Decidable (ex8OLFFGraph.Adj i j) :=
  decidable_of_iff ((i, j) ∈ ex8BlackEdges ++ ex8RedEdges)
    (by rw [ex8OLFFGraph_def, digraphOfEdges_adj])

private instance instDecidableEx8UnorderedAdj (i j : Fin 8) :
    Decidable (ex8UnorderedGraph.Adj i j) :=
  decidable_of_iff ((i, j) ∈ ex8BlackEdges ++ ex8RedEdges ++ ex8OrangeEdges)
    (by rw [ex8UnorderedGraph_def, digraphOfEdges_adj])

theorem isLFFGraph_ex8LFFGraph : IsLFFGraph ex8LFFGraph := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi
    fin_cases i <;> simp at hi
    · have hs : outNeighborsFinset ex8LFFGraph 2 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change (outNeighborsFinset ex8LFFGraph 2).card = 2; rw [hs]; decide
    · have hs : outNeighborsFinset ex8LFFGraph 3 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change (outNeighborsFinset ex8LFFGraph 3).card = 2; rw [hs]; decide
    · have hs : outNeighborsFinset ex8LFFGraph 4 = {1, 2} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change (outNeighborsFinset ex8LFFGraph 4).card = 2; rw [hs]; decide
    · have hs : outNeighborsFinset ex8LFFGraph 5 = {1, 3} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change (outNeighborsFinset ex8LFFGraph 5).card = 2; rw [hs]; decide
    · have hs : outNeighborsFinset ex8LFFGraph 6 = {4, 5} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change (outNeighborsFinset ex8LFFGraph 6).card = 2; rw [hs]; decide
    · have hs : outNeighborsFinset ex8LFFGraph 7 = {5, 6} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change (outNeighborsFinset ex8LFFGraph 7).card = 2; rw [hs]; decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide

theorem isOrderedLFFGraph_ex8OLFFGraph : IsOrderedLFFGraph ex8OLFFGraph := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi
    fin_cases i <;> simp at hi
    · have hs : outNeighborsFinset ex8OLFFGraph 2 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ex8OLFFGraph 2).card; rw [hs]; decide
    · have hs : outNeighborsFinset ex8OLFFGraph 3 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ex8OLFFGraph 3).card; rw [hs]; decide
    · have hs : outNeighborsFinset ex8OLFFGraph 4 = {1, 2, 3} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ex8OLFFGraph 4).card; rw [hs]; decide
    · have hs : outNeighborsFinset ex8OLFFGraph 5 = {1, 3, 4} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ex8OLFFGraph 5).card; rw [hs]; decide
    · have hs : outNeighborsFinset ex8OLFFGraph 6 = {3, 4, 5} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ex8OLFFGraph 6).card; rw [hs]; decide
    · have hs : outNeighborsFinset ex8OLFFGraph 7 = {5, 6} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ex8OLFFGraph 7).card; rw [hs]; decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide

theorem not_isLFFGraph_ex8OLFFGraph : ¬ IsLFFGraph ex8OLFFGraph := by
  rw [isLFFGraph_iff]
  intro ⟨_, _, _, hcard, _⟩
  have h4 := hcard 4 (by decide)
  have hs : outNeighborsFinset ex8OLFFGraph 4 = {1, 2, 3} := by
    ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases j <;> decide
  rw [hs] at h4
  revert h4
  decide

theorem not_isOrderedLFFGraph_ex8UnorderedGraph : ¬ IsOrderedLFFGraph ex8UnorderedGraph := by
  intro h
  have hlt := h.adj_lt (i := 4) (j := 7) (by decide)
  revert hlt
  decide

theorem not_isAcyclic_ex8UnorderedGraph : ¬ ex8UnorderedGraph.IsAcyclic := by
  intro hacyc
  have h47 : ex8UnorderedGraph.Adj 4 7 := by decide
  have h75 : ex8UnorderedGraph.Adj 7 5 := by decide
  have h54 : ex8UnorderedGraph.Adj 5 4 := by decide
  have hcycle : Relation.TransGen ex8UnorderedGraph.Adj 4 4 :=
    ((Relation.TransGen.single h47).tail h75).tail h54
  exact hacyc 4 hcycle

end EightAgentGraphs

section ErrataCounterexamples

/-- Equilibrium target-bearing predicate `κ(g, y) = 0`: given measured bearings `g`, every agent's
projected bearing sum `-\sum_{ij \in \mathcal{E}} P_{g_{ij}} y_{ij}` vanishes. -/
@[expose] def IsEquilibriumTargetBearing {n d : ℕ} (G : Digraph (Fin n))
    (g y : BearingVector G d) : Prop :=
  ∀ i : Fin n, (∑ j : Fin n,
    @dite _ (G.Adj i j) (Classical.propDecidable _)
      (fun h ↦ projOp (g ⟨(i, j), h⟩) (y ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0

/-- Definitional unfolding of `IsEquilibriumTargetBearing`. -/
lemma isEquilibriumTargetBearing_def {n d : ℕ} (G : Digraph (Fin n))
    (g y : BearingVector G d) :
    IsEquilibriumTargetBearing G g y =
      ∀ i : Fin n, (∑ j : Fin n,
        @dite _ (G.Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (g ⟨(i, j), h⟩) (y ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 := rfl

/-- Four-agent planar configuration for the 1-to-many star graph (`n = 4, d = 2`) with pairwise
non-collinear leaders `p_0 = (1, 0), p_1 = (0, 1), p_2 = (-3/5, -4/5)` around `p_3 = (0, 0)`. -/
@[expose] noncomputable def ce1Config : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 0 1
  | 2 => vec2 (-3 / 5) (-4 / 5)
  | 3 => vec2 0 0

/-- Definitional unfolding of `ce1Config`. -/
lemma ce1Config_def :
    ce1Config = fun i : Fin 4 ↦ match i with
      | 0 => vec2 1 0
      | 1 => vec2 0 1
      | 2 => vec2 (-3 / 5) (-4 / 5)
      | 3 => vec2 0 0 := by
  funext i
  fin_cases i <;> rfl

/-- Alternative four-agent planar configuration with `p̄_2 = (3/5, 4/5)` realizing a distinct
unit bearing vector in `\mathcal{Y}(G, F_B(ce1Config))`. -/
@[expose] noncomputable def ce1AltConfig : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 0 1
  | 2 => vec2 (3 / 5) (4 / 5)
  | 3 => vec2 0 0

/-- Definitional unfolding of `ce1AltConfig`. -/
lemma ce1AltConfig_def :
    ce1AltConfig = fun i : Fin 4 ↦ match i with
      | 0 => vec2 1 0
      | 1 => vec2 0 1
      | 2 => vec2 (3 / 5) (4 / 5)
      | 3 => vec2 0 0 := by
  funext i
  fin_cases i <;> rfl

theorem ce1Config_wellDefined : IsWellDefinedConfig (oneToManyStarGraph 4) ce1Config := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [ce1Config, vec2_apply_zero] at h0
  · intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp [ce1Config, vec2_apply_one] at h1
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [ce1Config, vec2_apply_zero] at h0; norm_num at h0

theorem ce1Config_nonCollinear {i j : Fin 3} (hij : i ≠ j) :
    AreNonParallel (ce1Config i.castSucc - ce1Config 3)
      (ce1Config j.castSucc - ce1Config 3) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact areNonParallel_of_det_ne_zero (by simp [ce1Config, vec2_apply_zero, vec2_apply_one])
  · exact areNonParallel_of_det_ne_zero (by simp [ce1Config, vec2_apply_zero, vec2_apply_one])
  · exact areNonParallel_of_det_ne_zero (by simp [ce1Config, vec2_apply_zero, vec2_apply_one])
  · exact areNonParallel_of_det_ne_zero (by simp [ce1Config, vec2_apply_zero, vec2_apply_one])
  · exact areNonParallel_of_det_ne_zero (by simp [ce1Config, vec2_apply_zero, vec2_apply_one])
  · exact areNonParallel_of_det_ne_zero (by simp [ce1Config, vec2_apply_zero, vec2_apply_one])

theorem ce1AltConfig_wellDefined : IsWellDefinedConfig (oneToManyStarGraph 4) ce1AltConfig := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [ce1AltConfig, vec2_apply_zero] at h0
  · intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp [ce1AltConfig, vec2_apply_one] at h1
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [ce1AltConfig, vec2_apply_zero] at h0; norm_num at h0

/-- Counterexample to unrestricted uniqueness of `\mathcal{Y}(G, F_B(p))` in Lemma 4
(`tex/one-to-many.tex:204-209`): when realizing configurations may move leader positions,
`\mathcal{Y}(G, F_B(ce1Config))` contains a distinct realizable unit bearing vector
`gBar ≠ F_B(ce1Config)`. -/
theorem counterexample_lemma3_nonSingleton_Y :
    ∃ (g gBar : BearingVector (oneToManyStarGraph 4) 2),
      IsRealizable (oneToManyStarGraph 4) g ∧
      IsEquilibriumTargetBearing (oneToManyStarGraph 4) g gBar ∧
      (∀ e, ‖gBar e‖ = 1) ∧
      IsRealizable (oneToManyStarGraph 4) gBar ∧
      gBar ≠ g := by
  let G := oneToManyStarGraph 4
  let g := bearingFunction G ce1Config
  let gBar := bearingFunction G ce1AltConfig
  have hadj0 : G.Adj 3 0 := by rw [oneToManyStarGraph_adj]; decide
  have hadj1 : G.Adj 3 1 := by rw [oneToManyStarGraph_adj]; decide
  have hadj2 : G.Adj 3 2 := by rw [oneToManyStarGraph_adj]; decide
  have hnad3 : ¬ G.Adj 3 3 := by rw [oneToManyStarGraph_adj]; decide
  refine ⟨g, gBar, ⟨ce1Config, ce1Config_wellDefined, rfl⟩, ?_,
    fun e ↦ norm_bearingFunction_eq_one ce1AltConfig_wellDefined e,
    ⟨ce1AltConfig, ce1AltConfig_wellDefined, rfl⟩, ?_⟩
  · intro i
    fin_cases i
    · simp
    · simp
    · simp
    · change (∑ j : Fin 4,
          @dite _ (G.Adj 3 j) (Classical.propDecidable _)
            (fun h ↦ projOp (g ⟨(3, j), h⟩) (gBar ⟨(3, j), h⟩)) (fun _ ↦ 0)) = 0
      rw [Fin.sum_univ_four]
      rw [dite_eq_left hadj0, dite_eq_left hadj1, dite_eq_left hadj2, dite_eq_right hnad3]
      have h0n : ‖ce1Config 0 - ce1Config 3‖ = 1 :=
        norm_vec2_sub_vec2_eq_one (by norm_num)
      have h1n : ‖ce1Config 1 - ce1Config 3‖ = 1 :=
        norm_vec2_sub_vec2_eq_one (by norm_num)
      have h2n : ‖ce1Config 2 - ce1Config 3‖ = 1 :=
        norm_vec2_sub_vec2_eq_one (by norm_num)
      have hb0n : ‖ce1AltConfig 0 - ce1AltConfig 3‖ = 1 :=
        norm_vec2_sub_vec2_eq_one (by norm_num)
      have hb1n : ‖ce1AltConfig 1 - ce1AltConfig 3‖ = 1 :=
        norm_vec2_sub_vec2_eq_one (by norm_num)
      have hb2n : ‖ce1AltConfig 2 - ce1AltConfig 3‖ = 1 :=
        norm_vec2_sub_vec2_eq_one (by norm_num)
      have hg0 : g ⟨(3, 0), hadj0⟩ = ce1Config 0 - ce1Config 3 := by
        simp [g, bearingFunction_apply, bearingVec_def, unitVec_def, h0n]
      have hg1 : g ⟨(3, 1), hadj1⟩ = ce1Config 1 - ce1Config 3 := by
        simp [g, bearingFunction_apply, bearingVec_def, unitVec_def, h1n]
      have hg2 : g ⟨(3, 2), hadj2⟩ = ce1Config 2 - ce1Config 3 := by
        simp [g, bearingFunction_apply, bearingVec_def, unitVec_def, h2n]
      have hbar0 : gBar ⟨(3, 0), hadj0⟩ = ce1Config 0 - ce1Config 3 := by
        simp only [gBar, bearingFunction_apply, bearingVec_def, unitVec_def, hb0n, inv_one,
          one_smul]
        ext k; fin_cases k <;> simp [ce1AltConfig, ce1Config]
      have hbar1 : gBar ⟨(3, 1), hadj1⟩ = ce1Config 1 - ce1Config 3 := by
        simp only [gBar, bearingFunction_apply, bearingVec_def, unitVec_def, hb1n, inv_one,
          one_smul]
        ext k; fin_cases k <;> simp [ce1AltConfig, ce1Config]
      have hbar2 : gBar ⟨(3, 2), hadj2⟩ = -(ce1Config 2 - ce1Config 3) := by
        simp only [gBar, bearingFunction_apply, bearingVec_def, unitVec_def, hb2n, inv_one,
          one_smul]
        ext k
        fin_cases k <;>
          simp [ce1AltConfig, ce1Config, vec2_apply_zero, vec2_apply_one] <;>
          ring
      rw [hg0, hg1, hg2, hbar0, hbar1, hbar2, map_neg, projOp_self, projOp_self, projOp_self,
        neg_zero, add_zero, add_zero, add_zero]
  · intro heq
    have h2 : gBar ⟨(3, 2), hadj2⟩ = g ⟨(3, 2), hadj2⟩ :=
      congrFun heq ⟨(3, 2), hadj2⟩
    have hb2n : ‖ce1AltConfig 2 - ce1AltConfig 3‖ = 1 :=
      norm_vec2_sub_vec2_eq_one (by norm_num)
    have h2n : ‖ce1Config 2 - ce1Config 3‖ = 1 :=
      norm_vec2_sub_vec2_eq_one (by norm_num)
    have h0 : gBar ⟨(3, 2), hadj2⟩ 0 = g ⟨(3, 2), hadj2⟩ 0 := congrArg (fun v ↦ v 0) h2
    simp only [gBar, g, bearingFunction_apply, bearingVec_def, unitVec_def, hb2n, h2n, inv_one,
      one_smul] at h0
    simp [ce1AltConfig, ce1Config, vec2_apply_zero] at h0
    linarith

/-- Alias for `counterexample_lemma3_nonSingleton_Y` matching the `arXiv:2501.12355v3` counter
(Lemma 4, `tex/one-to-many.tex:204-209`). -/
theorem counterexample_lemma4_nonSingleton_Y :
    ∃ (g gBar : BearingVector (oneToManyStarGraph 4) 2),
      IsRealizable (oneToManyStarGraph 4) g ∧
      IsEquilibriumTargetBearing (oneToManyStarGraph 4) g gBar ∧
      (∀ e, ‖gBar e‖ = 1) ∧
      IsRealizable (oneToManyStarGraph 4) gBar ∧
      gBar ≠ g :=
  counterexample_lemma3_nonSingleton_Y

/-- Universal non-singleton witness for unconstrained `\mathcal{Y}(oneToManyGraph n, g)`
(`tex/one-to-many.tex:110-112, 204-209`): for any `n ≥ 2` and any realizable bearing vector `g`,
its negation `-g` is realizable (via `-p`), satisfies the inverse-target equilibrium equation, and
is distinct from `g`. -/
theorem neg_mem_inverseTargetBearingSet_oneToManyGraph {n d : ℕ} (hn : 2 ≤ n)
    {g : BearingVector (oneToManyGraph n) d}
    (hg : IsRealizable (oneToManyGraph n) g) :
    -g ∈ inverseTargetBearingSet (oneToManyGraph n) g ∧ -g ≠ g := by
  have hreal : IsRealizable (oneToManyGraph n) (-g) := hg.neg
  refine ⟨⟨⟨?_, realizableBearingSet_subset_unitBearingSet _ hreal⟩, hreal⟩, ?_⟩
  · rw [mem_inverseTargetBearingSetEq_iff]
    intro i
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · simp only [Pi.neg_apply, map_neg, projOp_self, neg_zero]
    · rfl
  · intro heq
    let e₀ := oneToManyFollowerEdge (by omega : 1 ≤ n) ⟨⟨0, by omega⟩, by dsimp; omega⟩
    have hv : (-g) e₀ = g e₀ := congrFun heq e₀
    have hzero : g e₀ = 0 := by
      have h2 : (2 : ℝ) • g e₀ = 0 := by
        calc (2 : ℝ) • g e₀ = g e₀ + g e₀ := two_smul ℝ _
          _ = (-g) e₀ + g e₀ := by rw [hv]
          _ = -g e₀ + g e₀ := rfl
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hnorm : ‖g e₀‖ = 1 := hg.norm_eq_one e₀
    rw [hzero, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm

/-- Subsystem Lyapunov rate matrix `M_i(G, p)` summing `P_{p_j - p_i} / ‖p_j - p_i‖` over
out-neighbors `j` of `i`. -/
@[expose] noncomputable def subsystemLyapunovMatrix {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin n,
    @ite _ (G.Adj i j) (Classical.propDecidable _)
      (‖p j - p i‖⁻¹ • projMatrix (p j - p i)) 0

/-- Definitional unfolding of `subsystemLyapunovMatrix`. -/
lemma subsystemLyapunovMatrix_def {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    subsystemLyapunovMatrix G p i =
      ∑ j : Fin n,
        @ite _ (G.Adj i j) (Classical.propDecidable _)
          (‖p j - p i‖⁻¹ • projMatrix (p j - p i)) 0 := rfl

theorem subsystemLyapunovMatrix_isHermitian {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (subsystemLyapunovMatrix G p i).IsHermitian := by
  rw [subsystemLyapunovMatrix_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun j _ ↦ ?_
  split_ifs
  · exact ((projMatrix_posSemidef (p j - p i)).smul (inv_nonneg.mpr (norm_nonneg _))).isHermitian
  · exact Matrix.isHermitian_zero

theorem minEigenvalue_le_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {v : EuclideanSpace ℝ n} (hv0 : v ≠ 0) {c : ℝ}
    (hv : A *ᵥ v.ofLp = c • v.ofLp) :
    minEigenvalue hA ≤ c := by
  have hle := minEigenvalue_mul_norm_sq_le hA v
  have hdot : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
    rw [hv, dotProduct_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot] at hle
  exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hv0))

theorem le_minEigenvalue_of_mul_norm_sq_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ v : EuclideanSpace ℝ n, c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) :
    c ≤ minEigenvalue hA := by
  have hsym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hsym.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hnorm : ‖b idx‖ = 1 := b.orthonormal.1 idx
  have heig : A *ᵥ (b idx).ofLp = minEigenvalue hA • (b idx).ofLp := by
    have happ := hsym.apply_eigenvectorBasis finrank_euclideanSpace idx
    exact congrArg WithLp.ofLp happ
  have hself : (b idx).ofLp ⬝ᵥ (b idx).ofLp = ‖b idx‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hdot : (b idx).ofLp ⬝ᵥ (A *ᵥ (b idx).ofLp) = minEigenvalue hA := by
    rw [heig, dotProduct_smul, smul_eq_mul, hself, hnorm]
    ring
  have hle := h (b idx)
  rw [hnorm, hdot] at hle
  linarith

/-- Leader positions of the 4-agent planar 1-to-many formation `ce1Config`:
`p_0 = (1, 0)`, `p_1 = (0, 1)`, `p_2 = (-3/5, -4/5)`. -/
@[expose] noncomputable def ce1Leaders : LeaderIdx 4 → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ ce1Config j.1

/-- Definitional unfolding of `ce1Leaders`. -/
lemma ce1Leaders_def : ce1Leaders = fun j : LeaderIdx 4 ↦ ce1Config j.1 := rfl

/-- Subset of the first two orthogonal leaders `{0, 1}` in the 4-agent 1-to-many formation. -/
@[expose] def ce1TwoLeaders : Finset (LeaderIdx 4) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩}

/-- Definitional unfolding of `ce1TwoLeaders`. -/
lemma ce1TwoLeaders_def : ce1TwoLeaders = {⟨0, by decide⟩, ⟨1, by decide⟩} := rfl

/-- The 4-agent planar 1-to-many formation `(oneToManyGraph 4, F_B(ce1Config))` satisfies
Assumption 1 (`IsOneToManyAssumption`). -/
theorem ce1_isOneToManyAssumption :
    IsOneToManyAssumption (bearingFunction (oneToManyGraph 4) ce1Config) := by
  have hwd : IsWellDefinedConfig (oneToManyGraph 4) ce1Config := ce1Config_wellDefined
  refine ⟨by decide, ⟨ce1Config, hwd, rfl⟩, ce1Config, hwd, rfl, ?_⟩
  intro i j hi hj hij
  have hnp : AreNonParallel (ce1Config i - ce1Config 3) (ce1Config j - ce1Config 3) := by
    have hi' : (⟨i.val, hi⟩ : Fin 3).castSucc = i := by ext; rfl
    have hj' : (⟨j.val, hj⟩ : Fin 3).castSucc = j := by ext; rfl
    have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by
      intro heq
      exact hij (Fin.ext (Fin.mk.inj heq))
    simpa only [hi', hj'] using ce1Config_nonCollinear hne
  have hnc := areNonParallel_sub_iff_not_collinear.mp hnp
  have h3eq : (⟨4 - 1, by omega⟩ : Fin 4) = 3 := rfl
  rw [h3eq]
  have hset : ({ce1Config i, ce1Config j, ce1Config 3} : Set (EuclideanSpace ℝ (Fin 2))) =
      {ce1Config 3, ce1Config i, ce1Config j} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  exact hnc

theorem ce1TwoLeaders_ssubset_univ : ce1TwoLeaders ⊂ (Finset.univ : Finset (LeaderIdx 4)) := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
  have hmem : (⟨2, by decide⟩ : LeaderIdx 4) ∈ ce1TwoLeaders := h.symm ▸ Finset.mem_univ _
  rw [ce1TwoLeaders_def, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | h1
  · exact absurd (congrArg (fun x : LeaderIdx 4 ↦ x.1.val) h0) (by decide)
  · exact absurd (congrArg (fun x : LeaderIdx 4 ↦ x.1.val) h1) (by decide)

private lemma ce1_M2_eq (γ w₂ : ℝ) :
    weightedOneToManyStateMatrix ce1TwoLeaders
      (fun j : LeaderIdx 4 ↦ if j.1.val = 2 then w₂ else γ)
      ce1Leaders (ce1Config 3) = γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [weightedOneToManyStateMatrix_def, ce1TwoLeaders_def]
  have hne : (⟨0, by decide⟩ : LeaderIdx 4) ≠ ⟨1, by decide⟩ := by
    intro h
    exact absurd (congrArg (fun x : LeaderIdx 4 ↦ x.1.val) h) (by decide)
  rw [Finset.sum_pair hne]
  have h0 : ce1Leaders ⟨0, by decide⟩ - ce1Config 3 = vec2 1 0 := by
    ext k; fin_cases k <;> simp [ce1Leaders, ce1Config, vec2_apply_zero, vec2_apply_one]
  have h1 : ce1Leaders ⟨1, by decide⟩ - ce1Config 3 = vec2 0 1 := by
    ext k; fin_cases k <;> simp [ce1Leaders, ce1Config, vec2_apply_zero, vec2_apply_one]
  have hw0 : (if (⟨0, by decide⟩ : LeaderIdx 4).1.val = 2 then w₂ else γ) = γ := by simp
  have hw1 : (if (⟨1, by decide⟩ : LeaderIdx 4).1.val = 2 then w₂ else γ) = γ := by simp
  rw [hw0, hw1, h0, h1, projMatrix_vec2 (by norm_num), projMatrix_vec2 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma ce1_M3_eq (γ w₂ : ℝ) :
    weightedOneToManyStateMatrix Finset.univ
      (fun j : LeaderIdx 4 ↦ if j.1.val = 2 then w₂ else γ)
      ce1Leaders (ce1Config 3) =
      γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + w₂ • projMatrix (vec2 (-3 / 5) (-4 / 5)) := by
  have huniv : (Finset.univ : Finset (LeaderIdx 4)) =
      insert ⟨2, by decide⟩ ce1TwoLeaders := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_univ, true_iff, ce1TwoLeaders_def, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j
    · exact Or.inr (Or.inl (Subtype.ext (Fin.ext rfl)))
    · exact Or.inr (Or.inr (Subtype.ext (Fin.ext rfl)))
    · exact Or.inl (Subtype.ext (Fin.ext rfl))
    · exact absurd hj (by decide)
  have hnotmem : (⟨2, by decide⟩ : LeaderIdx 4) ∉ ce1TwoLeaders := by
    rw [ce1TwoLeaders_def, Finset.mem_insert, Finset.mem_singleton]
    rintro (h0 | h1)
    · exact absurd (congrArg (fun x : LeaderIdx 4 ↦ x.1.val) h0) (by decide)
    · exact absurd (congrArg (fun x : LeaderIdx 4 ↦ x.1.val) h1) (by decide)
  rw [weightedOneToManyStateMatrix_def, huniv, Finset.sum_insert hnotmem, add_comm]
  rw [← weightedOneToManyStateMatrix_def, ce1_M2_eq γ w₂]
  have h2 : ce1Leaders ⟨2, by decide⟩ - ce1Config 3 = vec2 (-3 / 5) (-4 / 5) := by
    ext k; fin_cases k <;> simp [ce1Leaders, ce1Config, vec2_apply_zero, vec2_apply_one]
  have hw2 : (if (⟨2, by decide⟩ : LeaderIdx 4).1.val = 2 then w₂ else γ) = w₂ := by simp
  rw [hw2, h2]

/-- Counterexample to strict convergence-rate increase in `arXiv:2501.12355v3` Corollary 1
(`tex/one-to-many.tex:384-386`): on the 4-agent planar 1-to-many formation `ce1Config` satisfying
Assumption 1 (`ce1_isOneToManyAssumption`), the first two orthogonal leaders yield state matrix
`M = γ • I_2` with repeated minimum eigenvalue `γ`. Adding the third non-parallel leader `2` with
any nonnegative weight `w₂ ≥ 0` produces `M' = γ • I_2 + w₂ • P_{g_{32}}`, whose minimum
eigenvalue remains equal to `γ`. -/
theorem counterexample_cor1_oneToMany_minEigenvalue_eq {γ w₂ : ℝ} (hw₂ : 0 ≤ w₂) :
    let w : LeaderIdx 4 → ℝ := fun j ↦ if j.1.val = 2 then w₂ else γ
    minEigenvalue (weightedOneToManyStateMatrix_isHermitian ce1TwoLeaders w ce1Leaders
        (ce1Config 3)) = γ ∧
    minEigenvalue (weightedOneToManyStateMatrix_isHermitian Finset.univ w ce1Leaders
        (ce1Config 3)) = γ := by
  intro w
  have hM2 : minEigenvalue (weightedOneToManyStateMatrix_isHermitian ce1TwoLeaders w ce1Leaders
      (ce1Config 3)) = γ := by
    apply le_antisymm
    · refine minEigenvalue_le_of_mulVec_eq _
        (vec2_ne_zero_of_sq_add_sq_ne_zero (x := 1) (y := 0) (by norm_num)) ?_
      rw [ce1_M2_eq γ w₂, Matrix.smul_mulVec, Matrix.one_mulVec]
    · refine le_minEigenvalue_of_mul_norm_sq_le _ fun v ↦ ?_
      have hv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [ce1_M2_eq γ w₂, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv]
  have hM3 : minEigenvalue (weightedOneToManyStateMatrix_isHermitian Finset.univ w ce1Leaders
      (ce1Config 3)) = γ := by
    apply le_antisymm
    · refine minEigenvalue_le_of_mulVec_eq _
        (vec2_ne_zero_of_sq_add_sq_ne_zero (x := -3 / 5) (y := -4 / 5) (by norm_num)) ?_
      rw [ce1_M3_eq γ w₂, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, projMatrix_mulVec_self, smul_zero, add_zero]
    · refine le_minEigenvalue_of_mul_norm_sq_le _ fun v ↦ ?_
      have hv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [ce1_M3_eq γ w₂, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_projMatrix_mulVec_eq_norm_sq]
      have hnn : 0 ≤ w₂ * ‖projOp (vec2 (-3 / 5) (-4 / 5)) v‖ ^ 2 := by positivity
      linarith
  exact ⟨hM2, hM3⟩

/-- Direct equality corollary refuting strict convergence-rate increase in `arXiv:2501.12355v3`
Corollary 1 (`tex/one-to-many.tex:384-386`): strictly adding leader `2`
(`ce1TwoLeaders ⊂ Finset.univ`) leaves `minEigenvalue` unchanged. -/
theorem counterexample_cor1_oneToMany_not_strict {γ w₂ : ℝ} (hw₂ : 0 ≤ w₂) :
    let w : LeaderIdx 4 → ℝ := fun j ↦ if j.1.val = 2 then w₂ else γ
    minEigenvalue (weightedOneToManyStateMatrix_isHermitian ce1TwoLeaders w ce1Leaders
        (ce1Config 3)) =
      minEigenvalue (weightedOneToManyStateMatrix_isHermitian Finset.univ w ce1Leaders
        (ce1Config 3)) := by
  intro w
  have ⟨h2, h3⟩ := counterexample_cor1_oneToMany_minEigenvalue_eq (γ := γ) hw₂
  exact h2.trans h3.symm

/-- Edge list of the four-agent ordered LFF graph `G₁`. -/
@[expose] def ce2Graph1Edges : List (Fin 4 × Fin 4) :=
  [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)]

/-- Definitional unfolding of `ce2Graph1Edges`. -/
lemma ce2Graph1Edges_def :
    ce2Graph1Edges = [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)] := rfl

/-- Edge list of the four-agent ordered LFF graph `G₂ ⊃ G₁` adding `(3, 2)`. -/
@[expose] def ce2Graph2Edges : List (Fin 4 × Fin 4) :=
  [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)]

/-- Definitional unfolding of `ce2Graph2Edges`. -/
lemma ce2Graph2Edges_def :
    ce2Graph2Edges = [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)] := rfl

/-- Four-agent ordered LFF graph `G₁` with edges `(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)`. -/
@[expose] def ce2Graph1 : Digraph (Fin 4) :=
  digraphOfEdges ce2Graph1Edges

/-- Definitional unfolding of `ce2Graph1`. -/
lemma ce2Graph1_def : ce2Graph1 = digraphOfEdges ce2Graph1Edges := rfl

/-- Four-agent ordered LFF graph `G₂ ⊃ G₁` obtained by adding the forward edge `(3, 2)`. -/
@[expose] def ce2Graph2 : Digraph (Fin 4) :=
  digraphOfEdges ce2Graph2Edges

/-- Definitional unfolding of `ce2Graph2`. -/
lemma ce2Graph2_def : ce2Graph2 = digraphOfEdges ce2Graph2Edges := rfl

private instance instDecidableCe2Graph1Adj (i j : Fin 4) : Decidable (ce2Graph1.Adj i j) :=
  decidable_of_iff ((i, j) ∈ ce2Graph1Edges) (by rw [ce2Graph1_def, digraphOfEdges_adj])

private instance instDecidableCe2Graph2Adj (i j : Fin 4) : Decidable (ce2Graph2.Adj i j) :=
  decidable_of_iff ((i, j) ∈ ce2Graph2Edges) (by rw [ce2Graph2_def, digraphOfEdges_adj])

theorem isOrderedLFFGraph_ce2Graph1 : IsOrderedLFFGraph ce2Graph1 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi
    fin_cases i <;> simp at hi
    · have hs : outNeighborsFinset ce2Graph1 2 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ce2Graph1 2).card; rw [hs]; decide
    · have hs : outNeighborsFinset ce2Graph1 3 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ce2Graph1 3).card; rw [hs]; decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide

theorem isOrderedLFFGraph_ce2Graph2 : IsOrderedLFFGraph ce2Graph2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi j; fin_cases i <;> simp at hi; fin_cases j <;> decide
  · intro i hi
    fin_cases i <;> simp at hi
    · have hs : outNeighborsFinset ce2Graph2 2 = {0, 1} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ce2Graph2 2).card; rw [hs]; decide
    · have hs : outNeighborsFinset ce2Graph2 3 = {0, 1, 2} := by
        ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j <;> decide
      change 2 ≤ (outNeighborsFinset ce2Graph2 3).card; rw [hs]; decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide

theorem ce2Graph1_le_ce2Graph2 ⦃i j : Fin 4⦄ (h : ce2Graph1.Adj i j) : ce2Graph2.Adj i j := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- Non-collinear planar unit-square configuration `p_0 = (1, 0), p_1 = (0, 1), p_2 = (0, 0),
p_3 = (1, 1)` shared by `ce2Graph1` and `ce2Graph2`. -/
@[expose] noncomputable def ce2SharedConfig : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 1 0
  | 1 => vec2 0 1
  | 2 => vec2 0 0
  | 3 => vec2 1 1

/-- Definitional unfolding of `ce2SharedConfig`. -/
lemma ce2SharedConfig_def :
    ce2SharedConfig = fun i : Fin 4 ↦ match i with
      | 0 => vec2 1 0
      | 1 => vec2 0 1
      | 2 => vec2 0 0
      | 3 => vec2 1 1 := by
  funext i
  fin_cases i <;> rfl

theorem ce2SharedConfig_wellDefined2 : IsWellDefinedConfig ce2Graph2 ce2SharedConfig := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> revert hij <;> intro h
  all_goals
    first
    | exact absurd h (by decide)
    | (intro heq
       have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
       have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
       simp [ce2SharedConfig, vec2_apply_zero, vec2_apply_one] at h0 h1)

theorem ce2SharedConfig_wellDefined1 : IsWellDefinedConfig ce2Graph1 ce2SharedConfig :=
  fun _ _ hij ↦ ce2SharedConfig_wellDefined2 (ce2Graph1_le_ce2Graph2 hij)

theorem ce2SharedConfig_nonCollinear {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    AreNonParallel (ce2SharedConfig j - ce2SharedConfig i)
      (ce2SharedConfig k - ce2SharedConfig i) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik
  all_goals
    exact areNonParallel_of_det_ne_zero
      (by simp [ce2SharedConfig, vec2_apply_zero, vec2_apply_one])

theorem ce2SharedConfig_isOrderedLFFAssumption1 :
    IsOrderedLFFAssumption ce2Graph1 (bearingFunction ce2Graph1 ce2SharedConfig) := by
  refine ⟨isOrderedLFFGraph_ce2Graph1, ⟨ce2SharedConfig, ce2SharedConfig_wellDefined1, rfl⟩,
    ce2SharedConfig, ce2SharedConfig_wellDefined1, rfl, fun i j k _ hij hik hjk ↦ ?_⟩
  have hij_ne : i ≠ j := fun h ↦ by subst h; exact isOrderedLFFGraph_ce2Graph1.isLoopless i hij
  have hik_ne : i ≠ k := fun h ↦ by subst h; exact isOrderedLFFGraph_ce2Graph1.isLoopless i hik
  exact areNonParallel_sub_iff_not_collinear.mp
    (ce2SharedConfig_nonCollinear hij_ne hjk hik_ne)

theorem ce2SharedConfig_isOrderedLFFAssumption2 :
    IsOrderedLFFAssumption ce2Graph2 (bearingFunction ce2Graph2 ce2SharedConfig) := by
  refine ⟨isOrderedLFFGraph_ce2Graph2, ⟨ce2SharedConfig, ce2SharedConfig_wellDefined2, rfl⟩,
    ce2SharedConfig, ce2SharedConfig_wellDefined2, rfl, fun i j k _ hij hik hjk ↦ ?_⟩
  have hij_ne : i ≠ j := fun h ↦ by subst h; exact isOrderedLFFGraph_ce2Graph2.isLoopless i hij
  have hik_ne : i ≠ k := fun h ↦ by subst h; exact isOrderedLFFGraph_ce2Graph2.isLoopless i hik
  exact areNonParallel_sub_iff_not_collinear.mp
    (ce2SharedConfig_nonCollinear hij_ne hjk hik_ne)

theorem ce2SharedConfig_bearing_agree
    (e : { e : Fin 4 × Fin 4 // ce2Graph1.Adj e.1 e.2 }) :
    bearingFunction ce2Graph2 ce2SharedConfig ⟨e.1, ce2Graph1_le_ce2Graph2 e.2⟩ =
      bearingFunction ce2Graph1 ce2SharedConfig e := rfl

private lemma ce2SharedConfig_M1_eq_one :
    subsystemLyapunovMatrix ce2Graph1 ce2SharedConfig 3 = 1 := by
  classical
  rw [subsystemLyapunovMatrix_def, Fin.sum_univ_four]
  have ha0 : ce2Graph1.Adj 3 0 := by decide
  have ha1 : ce2Graph1.Adj 3 1 := by decide
  have ha2 : ¬ ce2Graph1.Adj 3 2 := by decide
  have ha3 : ¬ ce2Graph1.Adj 3 3 := by decide
  simp only [ha0, ha1, ha2, ha3, ↓reduceIte, add_zero]
  have hd0 : ce2SharedConfig 0 - ce2SharedConfig 3 = vec2 0 (-1) := by
    ext k; fin_cases k <;> simp [ce2SharedConfig, vec2_apply_zero, vec2_apply_one]
  have hd1 : ce2SharedConfig 1 - ce2SharedConfig 3 = vec2 (-1) 0 := by
    ext k; fin_cases k <;> simp [ce2SharedConfig, vec2_apply_zero, vec2_apply_one]
  have hn0 : ‖vec2 0 (-1)‖ = 1 := norm_vec2_eq_one_of_sq_add_sq_eq_one (by norm_num)
  have hn1 : ‖vec2 (-1) 0‖ = 1 := norm_vec2_eq_one_of_sq_add_sq_eq_one (by norm_num)
  rw [hd0, hd1, hn0, hn1, inv_one, one_smul, one_smul,
    projMatrix_vec2 (by norm_num), projMatrix_vec2 (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma ce2SharedConfig_M2_eq :
    subsystemLyapunovMatrix ce2Graph2 ce2SharedConfig 3 =
      1 + ‖vec2 (-1) (-1)‖⁻¹ • !![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), (1 / 2)] := by
  classical
  have hsplit : subsystemLyapunovMatrix ce2Graph2 ce2SharedConfig 3 =
      subsystemLyapunovMatrix ce2Graph1 ce2SharedConfig 3 +
        ‖ce2SharedConfig 2 - ce2SharedConfig 3‖⁻¹ •
          projMatrix (ce2SharedConfig 2 - ce2SharedConfig 3) := by
    rw [subsystemLyapunovMatrix_def, subsystemLyapunovMatrix_def, Fin.sum_univ_four,
      Fin.sum_univ_four]
    have h10 : ce2Graph1.Adj 3 0 := by decide
    have h11 : ce2Graph1.Adj 3 1 := by decide
    have h12 : ¬ ce2Graph1.Adj 3 2 := by decide
    have h13 : ¬ ce2Graph1.Adj 3 3 := by decide
    have h20 : ce2Graph2.Adj 3 0 := by decide
    have h21 : ce2Graph2.Adj 3 1 := by decide
    have h22 : ce2Graph2.Adj 3 2 := by decide
    have h23 : ¬ ce2Graph2.Adj 3 3 := by decide
    simp only [h10, h11, h12, h13, h20, h21, h22, h23, ↓reduceIte, add_zero]
  have hd2 : ce2SharedConfig 2 - ce2SharedConfig 3 = vec2 (-1) (-1) := by
    ext k; fin_cases k <;> simp [ce2SharedConfig, vec2_apply_zero, vec2_apply_one]
  rw [hsplit, ce2SharedConfig_M1_eq_one, hd2, projMatrix_vec2 (by norm_num)]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Counterexample to strict convergence-rate increase in Section 3.2 Corollary 2: adding a
forward edge to an ordered LFF graph while preserving the exact target formation does not
strictly increase the convergence rate (`minEigenvalue`): both `ce2Graph1` and `ce2Graph2`
achieve minimum eigenvalue `1` at agent `3`. -/
theorem ce2_shared_minEigenvalue_eq :
    minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph1 ce2SharedConfig 3) =
      minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph2 ce2SharedConfig 3) := by
  have h1 :
      minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph1 ce2SharedConfig 3) = 1 := by
    apply le_antisymm
    · refine minEigenvalue_le_of_mulVec_eq _ (vec2_ne_zero_of_sq_add_sq_ne_zero (x := 1) (y := 0)
        (by norm_num)) ?_
      rw [ce2SharedConfig_M1_eq_one, Matrix.one_mulVec, one_smul]
    · refine le_minEigenvalue_of_mul_norm_sq_le _ fun v ↦ ?_
      rw [ce2SharedConfig_M1_eq_one, Matrix.one_mulVec, one_mul, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h2 :
      minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph2 ce2SharedConfig 3) = 1 := by
    apply le_antisymm
    · refine minEigenvalue_le_of_mulVec_eq _ (vec2_ne_zero_of_sq_add_sq_ne_zero (x := 1) (y := 1)
        (by norm_num)) ?_
      rw [ce2SharedConfig_M2_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, one_smul]
      have hzero : (!![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), (1 / 2)] *ᵥ (vec2 1 1).ofLp) = 0 := by
        ext k
        fin_cases k <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vec2_apply_zero, vec2_apply_one]
      rw [hzero, smul_zero, add_zero]
    · refine le_minEigenvalue_of_mul_norm_sq_le _ fun v ↦ ?_
      rw [ce2SharedConfig_M2_eq, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_mul, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hquad : v.ofLp ⬝ᵥ (!![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), (1 / 2)] *ᵥ v.ofLp) =
          (1 / 2 : ℝ) * (v 0 - v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.isValue]
        ring
      rw [hquad]
      have hnonneg : 0 ≤ ‖vec2 (-1) (-1)‖⁻¹ * ((1 / 2 : ℝ) * (v 0 - v 1) ^ 2) := by
        positivity
      linarith
  rw [h1, h2]

/-- Wider-scale non-collinear planar configuration `p_0 = (10, 0), p_1 = (0, 10),
p_2 = (-10, -1), p_3 = (0, 0)` for `ce2Graph2` whose target bearings differ from
`ce2SharedConfig` and which satisfies full Assumption 2. -/
@[expose] noncomputable def ce2ScaledConfig : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 10 0
  | 1 => vec2 0 10
  | 2 => vec2 (-10) (-1)
  | 3 => vec2 0 0

/-- Definitional unfolding of `ce2ScaledConfig`. -/
lemma ce2ScaledConfig_def :
    ce2ScaledConfig = fun i : Fin 4 ↦ match i with
      | 0 => vec2 10 0
      | 1 => vec2 0 10
      | 2 => vec2 (-10) (-1)
      | 3 => vec2 0 0 := by
  funext i
  fin_cases i <;> rfl

theorem ce2ScaledConfig_wellDefined2 : IsWellDefinedConfig ce2Graph2 ce2ScaledConfig := by
  intro i j hij heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd hij (by decide)
    | (simp only [ce2ScaledConfig, vec2_apply_zero] at h0
       simp only [ce2ScaledConfig, vec2_apply_one] at h1
       first
       | (have hfalse : False := by norm_num at h0
          exact hfalse)
       | (have hfalse : False := by norm_num at h1
          exact hfalse))

theorem ce2ScaledConfig_nonCollinear {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    AreNonParallel (ce2ScaledConfig j - ce2ScaledConfig i)
      (ce2ScaledConfig k - ce2ScaledConfig i) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik
  all_goals
    exact areNonParallel_of_det_ne_zero
      (by simp only [ce2ScaledConfig, vec2_apply_zero, vec2_apply_one, PiLp.sub_apply]; norm_num)

theorem ce2ScaledConfig_isOrderedLFFAssumption :
    IsOrderedLFFAssumption ce2Graph2 (bearingFunction ce2Graph2 ce2ScaledConfig) := by
  refine ⟨isOrderedLFFGraph_ce2Graph2, ⟨ce2ScaledConfig, ce2ScaledConfig_wellDefined2, rfl⟩,
    ce2ScaledConfig, ce2ScaledConfig_wellDefined2, rfl, fun i j k _ hij hik hjk ↦ ?_⟩
  have hij_ne : i ≠ j := fun h ↦ by subst h; exact isOrderedLFFGraph_ce2Graph2.isLoopless i hij
  have hik_ne : i ≠ k := fun h ↦ by subst h; exact isOrderedLFFGraph_ce2Graph2.isLoopless i hik
  exact areNonParallel_sub_iff_not_collinear.mp
    (ce2ScaledConfig_nonCollinear hij_ne hjk hik_ne)

theorem ce2ScaledConfig_nonCollinear_backbone :
    AreNonParallel (ce2ScaledConfig 0 - ce2ScaledConfig 2)
      (ce2ScaledConfig 1 - ce2ScaledConfig 2) ∧
    AreNonParallel (ce2ScaledConfig 0 - ce2ScaledConfig 3)
      (ce2ScaledConfig 1 - ce2ScaledConfig 3) :=
  ⟨ce2ScaledConfig_nonCollinear (by decide) (by decide) (by decide),
   ce2ScaledConfig_nonCollinear (by decide) (by decide) (by decide)⟩

/-- Counterexample to the unconstrained statement of Section 3.2 Corollary 2
(`tex/extended-LFF.tex:243-245`): comparing two ordered LFF formations `(G₁, g₁)` and
`(G₂, g₂)` with `G₁ ⊂ G₂` both satisfying Assumption 2 without requiring shared target
bearings/scale can yield a strictly smaller convergence rate for `(G₂, g₂)` (`< 1`). -/
theorem ce2_unconstrained_minEigenvalue_lt :
    minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph2 ce2ScaledConfig 3) <
      minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph1 ce2SharedConfig 3) := by
  have h1 :
      minEigenvalue (subsystemLyapunovMatrix_isHermitian ce2Graph1 ce2SharedConfig 3) = 1 := by
    apply le_antisymm
    · refine minEigenvalue_le_of_mulVec_eq _ (vec2_ne_zero_of_sq_add_sq_ne_zero (x := 1) (y := 0)
        (by norm_num)) ?_
      rw [ce2SharedConfig_M1_eq_one, Matrix.one_mulVec, one_smul]
    · refine le_minEigenvalue_of_mul_norm_sq_le _ fun v ↦ ?_
      rw [ce2SharedConfig_M1_eq_one, Matrix.one_mulVec, one_mul, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  let v : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_vec2]
    norm_num
  have hray := minEigenvalue_mul_norm_sq_le
    (subsystemLyapunovMatrix_isHermitian ce2Graph2 ce2ScaledConfig 3) v
  rw [hv_norm, mul_one] at hray
  have hsum : v.ofLp ⬝ᵥ (subsystemLyapunovMatrix ce2Graph2 ce2ScaledConfig 3 *ᵥ v.ofLp) =
      1 / 10 + ‖vec2 (-10) (-1)‖⁻¹ * (1 / 101) := by
    classical
    rw [subsystemLyapunovMatrix_def, Fin.sum_univ_four]
    have h20 : ce2Graph2.Adj 3 0 := by decide
    have h21 : ce2Graph2.Adj 3 1 := by decide
    have h22 : ce2Graph2.Adj 3 2 := by decide
    have h23 : ¬ ce2Graph2.Adj 3 3 := by decide
    simp only [h20, h21, h22, h23, ↓reduceIte, add_zero]
    have hd0 : ce2ScaledConfig 0 - ce2ScaledConfig 3 = vec2 10 0 := by
      ext k; fin_cases k <;> simp [ce2ScaledConfig, vec2_apply_zero, vec2_apply_one]
    have hd1 : ce2ScaledConfig 1 - ce2ScaledConfig 3 = vec2 0 10 := by
      ext k; fin_cases k <;> simp [ce2ScaledConfig, vec2_apply_zero, vec2_apply_one]
    have hd2 : ce2ScaledConfig 2 - ce2ScaledConfig 3 = vec2 (-10) (-1) := by
      ext k; fin_cases k <;> simp [ce2ScaledConfig, vec2_apply_zero, vec2_apply_one]
    have hn0 : ‖vec2 10 0‖ = 10 := by
      have hsq : ‖vec2 10 0‖ ^ 2 = 10 ^ 2 := by rw [norm_sq_vec2]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hn1 : ‖vec2 0 10‖ = 10 := by
      have hsq : ‖vec2 0 10‖ ^ 2 = 10 ^ 2 := by rw [norm_sq_vec2]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    rw [hd0, hd1, hd2, hn0, hn1, projMatrix_vec2 (by norm_num),
      projMatrix_vec2 (by norm_num), projMatrix_vec2 (by norm_num)]
    simp only [v, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, vec2_apply_zero, vec2_apply_one]
    norm_num
  have hnorm_ge : (1 : ℝ) ≤ ‖vec2 (-10) (-1)‖ := by
    have hsq : (1 : ℝ) ^ 2 ≤ ‖vec2 (-10) (-1)‖ ^ 2 := by
      rw [norm_sq_vec2]
      norm_num
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  have hinv_le : ‖vec2 (-10) (-1)‖⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hnorm_ge
  have hlt : 1 / 10 + ‖vec2 (-10) (-1)‖⁻¹ * (1 / 101) < 1 := by
    nlinarith
  linarith

end ErrataCounterexamples

attribute [nolint defsWithUnderscore]
  digraphOfEdges fig1BadEdges fig1BadGraph fig1GoodEdges fig1GoodGraph vec2
  oneToManyStarGraph ex6DesiredBearing ex6TargetFollower ex6Leaders ex8BlackEdges
  ex8RedEdges ex8OrangeEdges ex8LFFGraph ex8OLFFGraph ex8UnorderedGraph
  IsEquilibriumTargetBearing ce1Config ce1AltConfig subsystemLyapunovMatrix
  ce1Leaders ce1TwoLeaders ce2Graph1Edges ce2Graph2Edges ce2Graph1 ce2Graph2
  ce2SharedConfig ce2ScaledConfig

end Papers.arxiv_2501_12355
