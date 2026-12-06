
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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2501_12355.OneToManyEquilibria
public import Papers.arxiv_2501_12355.ProjectionAndBearing

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.ODE.Gronwall

/-!
# Ordered Leader-First Follower Equilibrium, First-Follower Convergence, and Weyl Rate Monotonicity

This module formalizes the equilibrium structure, first-follower global dynamics, and Weyl
eigenvalue monotonicity of directed bearing-only formation control (BOFC) on ordered leader-first
follower (OLFF) digraphs under standard Lean axioms:

1. **Non-collinearity assumption (`IsOrderedLFFAssumption`)**:
   realizability of `(G, gDes)` on an ordered LFF digraph `G` with a configuration in which no
   follower `i ≥ 2` is collinear with any two distinct out-neighbors, yielding pairwise
   non-parallelism of outgoing target bearings, positive definiteness and invertibility of the
   projection sum `\sum_{ij \in \mathcal E} P_{gDes_{ij}}`, and closure under bearing negation.
2. **Unique recursive target configuration (`orderedLFFTargetConfig`)**:
   explicit recursive formula from the leader position `p₀` and initial leader–first-follower
   distance `dist p₁ p₀`, uniqueness among realizing configurations
   (`orderedLFFTargetConfig_unique`), and realization by translation and uniform scaling
   (`orderedLFFTargetConfig_realizes`).
3. **Cascade structure, symmetric equilibria, and first-follower convergence**:
   cascade structure of `bofcAgentVel` on ordered LFF digraphs, exact characterization of the
   two symmetric collision-free equilibria `p_a` (realizing `gDes`) and `p_b` (realizing `-gDes`),
   and distance invariance and almost-global exponential convergence of the first follower outside
   the closed measure-zero unstable ray (`orderedLFF_firstFollower_exp_convergence`,
   `volume_unstableRay_eq_zero`).
4. **Repaired Weyl convergence-rate monotonicity**:
   monotonicity of the minimum eigenvalue of the agent state matrix `orderedLFFAgentStateMatrix`
   (`minEigenvalue_orderedLFFAgentStateMatrix_mono`) and of the worst-case follower minimum
   eigenvalue (`follower_minEigenvalue_inf'_mono`) under forward-edge inclusion `G₁ ≤ G₂`.

## Main declarations

- `Papers.arxiv_2501_12355.IsOrderedLFFAssumption`,
  `Papers.arxiv_2501_12355.IsOrderedLFFAssumption.areNonParallel_bearing`,
  `Papers.arxiv_2501_12355.IsOrderedLFFAssumption.isUnit_sum_projMatrix`,
  `Papers.arxiv_2501_12355.IsOrderedLFFAssumption.neg`
- `Papers.arxiv_2501_12355.orderedLFFTargetConfig`,
  `Papers.arxiv_2501_12355.orderedLFFTargetConfig_unique`,
  `Papers.arxiv_2501_12355.orderedLFFTargetConfig_realizes`
- `Papers.arxiv_2501_12355.bofcAgentVel_orderedLFF_zero`,
  `Papers.arxiv_2501_12355.bofcAgentVel_orderedLFF_one`,
  `Papers.arxiv_2501_12355.bofcAgentVel_orderedLFF_depends_lt`
- `Papers.arxiv_2501_12355.orderedLFFAntiTargetConfig`,
  `Papers.arxiv_2501_12355.orderedLFF_firstFollower_eq_zero_iff`,
  `Papers.arxiv_2501_12355.orderedLFF_symmetric_equilibria`,
  `Papers.arxiv_2501_12355.orderedLFF_firstFollower_dist_sq_hasDerivAt`,
  `Papers.arxiv_2501_12355.orderedLFF_firstFollower_dist_eq`,
  `Papers.arxiv_2501_12355.orderedLFF_firstFollower_exp_convergence`,
  `Papers.arxiv_2501_12355.isClosed_unstableRay`,
  `Papers.arxiv_2501_12355.volume_unstableRay_eq_zero`
- `Papers.arxiv_2501_12355.orderedLFFAgentStateMatrix`,
  `Papers.arxiv_2501_12355.minEigenvalue_orderedLFFAgentStateMatrix_mono`,
  `Papers.arxiv_2501_12355.follower_minEigenvalue_inf'_mono`

## Source correspondence

- `tex/extended-LFF.tex` (`arXiv:2501.12355v3`, Section 3.2):
  - Eq. (27) (`tex/extended-LFF.tex:50-56`): `bofcAgentVel_orderedLFF_zero`,
    `bofcAgentVel_orderedLFF_one`, `bofcAgentVel_orderedLFF_depends_lt`.
  - Assumption 2 (`tex/extended-LFF.tex:62-65`): `IsOrderedLFFAssumption`,
    `IsOrderedLFFAssumption.areNonParallel_bearing`,
    `IsOrderedLFFAssumption.isUnit_sum_projMatrix`, `IsOrderedLFFAssumption.neg`.
  - Lemma 7 (`tex/extended-LFF.tex:70-80`): `orderedLFFTargetConfig`,
    `orderedLFFTargetConfig_unique`, `orderedLFFTargetConfig_realizes`.
  - Theorem 2 (`tex/extended-LFF.tex:86-89`): `orderedLFFAntiTargetConfig`,
    `orderedLFF_firstFollower_eq_zero_iff`, `orderedLFF_symmetric_equilibria`,
    `orderedLFF_firstFollower_dist_sq_hasDerivAt`, `orderedLFF_firstFollower_dist_eq`,
    `orderedLFF_firstFollower_exp_convergence`, `isClosed_unstableRay`,
    `volume_unstableRay_eq_zero`.
  - Corollary 2 (Section 3.2, repaired by fixing a shared configuration `p` and proving non-strict
    monotonicity `≤` for `G₁ ≤ G₂`): `orderedLFFAgentStateMatrix`,
    `minEigenvalue_orderedLFFAgentStateMatrix_mono`, `follower_minEigenvalue_inf'_mono`.
-/

public section

namespace Papers.arxiv_2501_12355

open scoped InnerProductSpace RealInnerProductSpace Matrix

section AssumptionTwo

/-- Assumption 2 (`tex/extended-LFF.tex:62-65`): `G` is an ordered LFF digraph, `(G, gDes)` is
realizable, and there exists a well-defined realizing configuration `p` such that no follower
`i ≥ 2` is collinear with any two distinct out-neighbors `j ≠ k`. -/
@[expose] def IsOrderedLFFAssumption {n d : ℕ} (G : Digraph (Fin n))
    (gDes : BearingVector G d) : Prop :=
  IsOrderedLFFGraph G ∧ IsRealizable G gDes ∧
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
      IsWellDefinedConfig G p ∧
      bearingFunction G p = gDes ∧
      ∀ ⦃i j k : Fin n⦄, 2 ≤ i.val → G.Adj i j → G.Adj i k → j ≠ k →
        ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `IsOrderedLFFAssumption`. -/
lemma isOrderedLFFAssumption_def {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d) :
    IsOrderedLFFAssumption G gDes =
      (IsOrderedLFFGraph G ∧ IsRealizable G gDes ∧
        ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
          IsWellDefinedConfig G p ∧
          bearingFunction G p = gDes ∧
          ∀ ⦃i j k : Fin n⦄, 2 ≤ i.val → G.Adj i j → G.Adj i k → j ≠ k →
            ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin d)))) := rfl

/-- Characterization of `IsOrderedLFFAssumption`. -/
@[grind =]
theorem isOrderedLFFAssumption_iff {n d : ℕ} {G : Digraph (Fin n)} {gDes : BearingVector G d} :
    IsOrderedLFFAssumption G gDes ↔
      IsOrderedLFFGraph G ∧ IsRealizable G gDes ∧
        ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
          IsWellDefinedConfig G p ∧
          bearingFunction G p = gDes ∧
          ∀ ⦃i j k : Fin n⦄, 2 ≤ i.val → G.Adj i j → G.Adj i k → j ≠ k →
            ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin d))) := .rfl

theorem IsOrderedLFFAssumption.isOrderedLFFGraph {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes) : IsOrderedLFFGraph G := h.1

theorem IsOrderedLFFAssumption.isRealizable {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes) : IsRealizable G gDes := h.2.1

theorem IsOrderedLFFAssumption.two_le {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes) : 2 ≤ n :=
  h.isOrderedLFFGraph.two_le

/-- Under Assumption 2, any two distinct outgoing target bearings at follower `i ≥ 2` are
non-parallel. -/
theorem IsOrderedLFFAssumption.areNonParallel_bearing {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes)
    {i j k : Fin n} (hi : 2 ≤ i.val) (hij : G.Adj i j) (hik : G.Adj i k) (hjk : j ≠ k) :
    AreNonParallel (gDes ⟨(i, j), hij⟩) (gDes ⟨(i, k), hik⟩) := by
  obtain ⟨_, _, p, hp, hbp, hncol⟩ := h
  have hnp : AreNonParallel (p j - p i) (p k - p i) :=
    areNonParallel_sub_iff_not_collinear.mpr (hncol hi hij hik hjk)
  have hgj : gDes ⟨(i, j), hij⟩ = ‖p j - p i‖⁻¹ • (p j - p i) := by
    rw [← hbp]
    rfl
  have hgk : gDes ⟨(i, k), hik⟩ = ‖p k - p i‖⁻¹ • (p k - p i) := by
    rw [← hbp]
    rfl
  have hnormk : ‖p k - p i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp hik).symm)
  have hcj : 0 < ‖p j - p i‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hp hij).symm))
  have hck : 0 < ‖p k - p i‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hp hik).symm))
  rw [hgj, hgk, areNonParallel_iff]
  rw [areNonParallel_iff] at hnp
  refine ⟨smul_ne_zero hcj.ne' hnp.1, smul_ne_zero hck.ne' hnp.2.1, fun c heq ↦ ?_⟩
  have heq' : p k - p i = (‖p k - p i‖ * (c * ‖p j - p i‖⁻¹)) • (p j - p i) := by
    calc p k - p i
        = ‖p k - p i‖ • (‖p k - p i‖⁻¹ • (p k - p i)) := by
          rw [smul_smul, mul_inv_cancel₀ hnormk, one_smul]
      _ = ‖p k - p i‖ • (c • (‖p j - p i‖⁻¹ • (p j - p i))) := by rw [heq]
      _ = (‖p k - p i‖ * (c * ‖p j - p i‖⁻¹)) • (p j - p i) := by
          rw [smul_smul, smul_smul, mul_assoc]
  exact hnp.2.2 _ heq'

/-- Under Assumption 2, the sum of projection matrices over outgoing edges of follower `i ≥ 2` is
positive definite. -/
theorem IsOrderedLFFAssumption.posDef_sum_projMatrix {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes)
    {i : Fin n} (hi : 2 ≤ i.val) :
    (∑ j ∈ (outNeighborsFinset G i).attach,
      projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)).PosDef := by
  have hsum :
      (∑ j ∈ (outNeighborsFinset G i).attach,
        projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)) =
      ∑ j ∈ (outNeighborsFinset G i).attach,
        (1 : ℝ) • projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) := by
    simp
  rw [hsum]
  obtain ⟨j, k, hjk, hij, hik⟩ := h.isOrderedLFFGraph.exists_two_outNeighbors hi
  refine posDef_sum_projMatrix_of_exists_areNonParallel (outNeighborsFinset G i).attach
    (fun _ _ ↦ zero_lt_one)
    (fun j ↦ gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) ?_
  refine ⟨⟨j, mem_outNeighborsFinset.mpr hij⟩, Finset.mem_attach _ _,
    ⟨k, mem_outNeighborsFinset.mpr hik⟩, Finset.mem_attach _ _, ?_⟩
  exact h.areNonParallel_bearing hi hij hik hjk

/-- Under Assumption 2, the sum of projection matrices over outgoing edges of follower `i ≥ 2` is
invertible (`IsUnit`). -/
theorem IsOrderedLFFAssumption.isUnit_sum_projMatrix {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes)
    {i : Fin n} (hi : 2 ≤ i.val) :
    IsUnit (∑ j ∈ (outNeighborsFinset G i).attach,
      projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)) :=
  (h.posDef_sum_projMatrix hi).isUnit

/-- Assumption 2 is preserved under negating the target bearings `gDes ↦ -gDes`. -/
theorem IsOrderedLFFAssumption.neg {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (h : IsOrderedLFFAssumption G gDes) :
    IsOrderedLFFAssumption G (-gDes) := by
  obtain ⟨hG, hreal, p, hp, hbp, hncol⟩ := h
  refine ⟨hG, hreal.neg, -p, fun i j hij heq ↦ hp hij (neg_inj.mp heq), ?_, ?_⟩
  · funext e
    rw [Pi.neg_apply, bearingFunction_apply, ← hbp, bearingFunction_apply, bearingVec_def,
      bearingVec_def, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, unitVec_neg]
  · intro i j k hi hij hik hjk hcol
    apply hncol hi hij hik hjk
    rw [collinear_iff_of_mem (p₀ := p i) (by simp)]
    rw [collinear_iff_of_mem (p₀ := (-p) i) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    refine ⟨-v, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · obtain ⟨t, ht⟩ := hv ((-p) j) (by simp)
      simp only [Pi.neg_apply, vadd_eq_add] at ht
      refine ⟨t, ?_⟩
      have h1 : p j = -(-p j) := (neg_neg (p j)).symm
      rw [h1, ht]
      module
    · obtain ⟨t, ht⟩ := hv ((-p) k) (by simp)
      simp only [Pi.neg_apply, vadd_eq_add] at ht
      refine ⟨t, ?_⟩
      have h1 : p k = -(-p k) := (neg_neg (p k)).symm
      rw [h1, ht]
      module

end AssumptionTwo

section LemmaSeven

/-- Strong-recursion step function defining `orderedLFFTargetConfig`. -/
@[expose] noncomputable def orderedLFFTargetConfigStep {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (ih : ∀ k < m, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let : NeZero n := ⟨by have := hG.two_le; omega⟩
  match m with
  | 0 => p₀
  | 1 => p₀ - dist p₁ p₀ • gDes ⟨(1, 0), hG.adj_one_zero⟩
  | k + 2 =>
    if hm : k + 2 < n then
      let i : Fin n := ⟨k + 2, hm⟩
      let M : Matrix (Fin d) (Fin d) ℝ :=
        ∑ j ∈ (outNeighborsFinset G i).attach,
          projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)
      let rhs : Fin d → ℝ :=
        ∑ j ∈ (outNeighborsFinset G i).attach,
          projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) *ᵥ
            (ih j.1.val (hG.adj_lt (mem_outNeighborsFinset.mp j.2))).ofLp
      WithLp.toLp 2 (M⁻¹ *ᵥ rhs)
    else 0

/-- Recursive target configuration (`tex/extended-LFF.tex:70-80`) determined by leader position
`p₀` and leader–first-follower distance `dist p₁ p₀`. -/
@[expose] noncomputable def orderedLFFTargetConfig {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WellFounded.fix Nat.lt_wfRel.wf (orderedLFFTargetConfigStep hG gDes p₀ p₁) i.val

/-- Definitional unfolding of `orderedLFFTargetConfig`. -/
lemma orderedLFFTargetConfig_def {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    orderedLFFTargetConfig hG gDes p₀ p₁ i =
      WellFounded.fix Nat.lt_wfRel.wf (orderedLFFTargetConfigStep hG gDes p₀ p₁) i.val := rfl

@[simp]
theorem orderedLFFTargetConfig_zero {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) :
    orderedLFFTargetConfig hG gDes p₀ p₁ 0 = p₀ := by
  rw [orderedLFFTargetConfig_def, WellFounded.fix_eq]
  rfl

@[simp]
theorem orderedLFFTargetConfig_one {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) :
    orderedLFFTargetConfig hG gDes p₀ p₁ 1 =
      p₀ - dist p₁ p₀ • gDes ⟨(1, 0), hG.adj_one_zero⟩ := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by have := hG.two_le; omega)
  rw [orderedLFFTargetConfig_def, h1, WellFounded.fix_eq]
  rfl

theorem orderedLFFTargetConfig_of_two_le {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) {i : Fin n} (hi : 2 ≤ i.val) :
    orderedLFFTargetConfig hG gDes p₀ p₁ i =
      WithLp.toLp 2
        ((∑ j ∈ (outNeighborsFinset G i).attach,
            projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩))⁻¹ *ᵥ
          (∑ j ∈ (outNeighborsFinset G i).attach,
            projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) *ᵥ
              (orderedLFFTargetConfig hG gDes p₀ p₁ j.1).ofLp)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  have hm : k + 2 < n := by have := i.isLt; omega
  have hi_eq : i = ⟨k + 2, hm⟩ := Fin.ext (by dsimp; omega)
  subst hi_eq
  rw [orderedLFFTargetConfig_def, WellFounded.fix_eq]
  simp only [orderedLFFTargetConfigStep, dite_eq_left hm, orderedLFFTargetConfig_def]

/-- Lemma 7 (`tex/extended-LFF.tex:70-80`): any configuration realizing `gDes` with leader position
`p₀` and leader–first-follower distance `dist p₁ p₀` coincides with `orderedLFFTargetConfig`. -/
theorem orderedLFFTargetConfig_unique {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p₀ p₁ : EuclideanSpace ℝ (Fin d)} {q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbq : bearingFunction G q = gDes)
    (hq0 : q 0 = p₀) (hq1 : dist (q 1) (q 0) = dist p₁ p₀) :
    q = orderedLFFTargetConfig hasp.isOrderedLFFGraph gDes p₀ p₁ := by
  have hG := hasp.isOrderedLFFGraph
  have hall : ∀ m : ℕ, ∀ hm : m < n,
      q ⟨m, hm⟩ = orderedLFFTargetConfig hG gDes p₀ p₁ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      match m with
      | 0 =>
        have hzero : (⟨0, hm⟩ : Fin n) = 0 := Fin.ext rfl
        rw [hzero, hq0, orderedLFFTargetConfig_zero]
      | 1 =>
        have hone : (⟨1, hm⟩ : Fin n) = 1 := Fin.ext (by
          rw [Fin.val_one']
          exact (Nat.mod_eq_of_lt (by have := hG.two_le; omega)).symm)
        rw [hone, orderedLFFTargetConfig_one]
        have hgf : gDes ⟨(1, 0), hG.adj_one_zero⟩ = bearingVec (q 1) (q 0) := by
          rw [← hbq]
          rfl
        have hsub : q 0 - q 1 = dist p₁ p₀ • gDes ⟨(1, 0), hG.adj_one_zero⟩ := by
          rw [hgf, ← hq1]
          exact sub_eq_dist_smul_bearingVec (q 1) (q 0)
        calc q 1 = q 0 - (q 0 - q 1) := by abel
          _ = p₀ - dist p₁ p₀ • gDes ⟨(1, 0), hG.adj_one_zero⟩ := by rw [hsub, hq0]
      | k + 2 =>
        let i : Fin n := ⟨k + 2, hm⟩
        have hi : 2 ≤ i.val := by dsimp [i]; omega
        rw [orderedLFFTargetConfig_of_two_le hG gDes p₀ p₁ hi]
        have hterm : ∀ j ∈ (outNeighborsFinset G i).attach,
            projOp (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) (q i) =
              projOp (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)
                (orderedLFFTargetConfig hG gDes p₀ p₁ j.1) := by
          intro j _
          have hij : G.Adj i j.1 := mem_outNeighborsFinset.mp j.2
          have hgf : gDes ⟨(i, j.1), hij⟩ = bearingVec (q i) (q j.1) := by
            rw [← hbq]
            rfl
          have h0 : projOp (gDes ⟨(i, j.1), hij⟩) (q j.1 - q i) = 0 := by
            rw [hgf, bearingVec_def, projOp_def, projMatrix_unitVec, ← projOp_def, projOp_self]
          rw [map_sub, sub_eq_zero] at h0
          rw [← h0, ih j.1.val (hG.adj_lt hij) j.1.isLt]
        have hsum :
            (∑ j ∈ (outNeighborsFinset G i).attach,
              projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)) *ᵥ (q i).ofLp =
            ∑ j ∈ (outNeighborsFinset G i).attach,
              projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) *ᵥ
                (orderedLFFTargetConfig hG gDes p₀ p₁ j.1).ofLp := by
          have hvec :
              (∑ j ∈ (outNeighborsFinset G i).attach,
                projOp (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) (q i)).ofLp =
              (∑ j ∈ (outNeighborsFinset G i).attach,
                projOp (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)
                  (orderedLFFTargetConfig hG gDes p₀ p₁ j.1)).ofLp := by
            congr 1
            exact Finset.sum_congr rfl hterm
          simp only [WithLp.ofLp_sum, projOp_def, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
            ← Matrix.sum_mulVec] at hvec
          exact hvec
        let M : Matrix (Fin d) (Fin d) ℝ :=
          ∑ j ∈ (outNeighborsFinset G i).attach,
            projMatrix (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)
        have hdet : IsUnit M.det :=
          (Matrix.isUnit_iff_isUnit_det M).mp (hasp.isUnit_sum_projMatrix hi)
        apply WithLp.ofLp_injective 2
        change (q i).ofLp = M⁻¹ *ᵥ _
        rw [← hsum, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  funext i
  exact hall i.val i.isLt

/-- Whenever `p₁ ≠ p₀`, `orderedLFFTargetConfig` is collision-free and realizes `gDes`. -/
theorem orderedLFFTargetConfig_realizes {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p₀ p₁ : EuclideanSpace ℝ (Fin d)} (hp10 : p₁ ≠ p₀) :
    IsWellDefinedConfig G (orderedLFFTargetConfig hasp.isOrderedLFFGraph gDes p₀ p₁) ∧
      bearingFunction G (orderedLFFTargetConfig hasp.isOrderedLFFGraph gDes p₀ p₁) = gDes := by
  have hG := hasp.isOrderedLFFGraph
  obtain ⟨pStar, hpStar, hbpStar⟩ := hasp.isRealizable
  have hpStar10 : pStar 1 ≠ pStar 0 := hpStar hG.adj_one_zero
  have hdStar : 0 < dist (pStar 1) (pStar 0) := dist_pos.mpr hpStar10
  have hd0 : 0 < dist p₁ p₀ := dist_pos.mpr hp10
  let α : ℝ := dist p₁ p₀ / dist (pStar 1) (pStar 0)
  have hα : 0 < α := div_pos hd0 hdStar
  let q : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ p₀ + α • (pStar i - pStar 0)
  have hq_diff : ∀ i j : Fin n, q j - q i = α • (pStar j - pStar i) := by
    intro i j
    dsimp only [q]
    module
  have hq_wd : IsWellDefinedConfig G q := by
    intro i j hij heq
    apply hpStar hij
    have h0 : q j - q i = 0 := sub_eq_zero.mpr heq.symm
    rw [hq_diff, smul_eq_zero] at h0
    exact (sub_eq_zero.mp (h0.resolve_left hα.ne')).symm
  have hq_bf : bearingFunction G q = gDes := by
    funext e
    rw [bearingFunction_apply, ← hbpStar, bearingFunction_apply]
    exact bearingVec_eq_bearingVec_of_pos_smul hα (hq_diff e.1.1 e.1.2)
  have hq0 : q 0 = p₀ := by
    simp [q]
  have hq1 : dist (q 1) (q 0) = dist p₁ p₀ := by
    rw [dist_eq_norm, hq_diff 0 1, norm_smul, Real.norm_of_nonneg hα.le, ← dist_eq_norm]
    dsimp only [α]
    exact div_mul_cancel₀ _ hdStar.ne'
  have hq_eq : q = orderedLFFTargetConfig hG gDes p₀ p₁ :=
    orderedLFFTargetConfig_unique hasp hq_bf hq0 hq1
  rw [← hq_eq]
  exact ⟨hq_wd, hq_bf⟩

end LemmaSeven

section CascadeDynamicsAndSymmetry

/-- On an ordered LFF digraph, the leader `0` has zero BOFC velocity
(Eq. (27), `tex/extended-LFF.tex:50-56`). -/
theorem bofcAgentVel_orderedLFF_zero {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    bofcAgentVel G gDes p 0 = 0 := by
  rw [bofcAgentVel_eq_neg_sum_outNeighborsFinset, neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ ↦ (hG.not_adj_zero j.1 (mem_outNeighborsFinset.mp j.2)).elim

/-- On an ordered LFF digraph, the first follower `1` obeys
`\dot p₁ = - P_{p₀ - p₁} gDes_{10}` (Eq. (27), `tex/extended-LFF.tex:50-56`). -/
theorem bofcAgentVel_orderedLFF_one {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    bofcAgentVel G gDes p 1 = - projOp (p 0 - p 1) (gDes ⟨(1, 0), hG.adj_one_zero⟩) := by
  rw [bofcAgentVel_eq_neg_sum_outNeighborsFinset]
  have hsum :
      (∑ j ∈ (outNeighborsFinset G 1).attach,
        projOp (p j.1 - p 1) (gDes ⟨(1, j.1), mem_outNeighborsFinset.mp j.2⟩)) =
      projOp (p 0 - p 1) (gDes ⟨(1, 0), hG.adj_one_zero⟩) := by
    have hattach : (outNeighborsFinset G 1).attach =
        {⟨0, by rw [hG.outNeighborsFinset_one]; simp⟩} := by
      ext ⟨j, hj⟩
      rw [hG.outNeighborsFinset_one, Finset.mem_singleton] at hj
      simp [hj]
    rw [hattach, Finset.sum_singleton]
  rw [hsum]

/-- Cascade locality (Eq. (27), `tex/extended-LFF.tex:50-56`): on an ordered LFF digraph,
`bofcAgentVel G gDes p i` depends only on positions `p j` with `j.val ≤ i.val`. -/
theorem bofcAgentVel_orderedLFF_depends_lt {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    {p q : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n}
    (hpq : ∀ j : Fin n, j.val ≤ i.val → p j = q j) :
    bofcAgentVel G gDes p i = bofcAgentVel G gDes q i := by
  rw [bofcAgentVel_eq_neg_sum_outNeighborsFinset, bofcAgentVel_eq_neg_sum_outNeighborsFinset]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1.val ≤ i.val := (hG.adj_lt (mem_outNeighborsFinset.mp j.2)).le
  rw [hpq j.1 hj, hpq i le_rfl]

/-- Symmetric anti-target configuration `p_b i = 2 • p₀ - p_a i` across the leader `p₀`. -/
@[expose] noncomputable def orderedLFFAntiTargetConfig {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • p₀ - orderedLFFTargetConfig hG gDes p₀ p₁ i

/-- Definitional unfolding of `orderedLFFAntiTargetConfig`. -/
lemma orderedLFFAntiTargetConfig_def {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    orderedLFFAntiTargetConfig hG gDes p₀ p₁ i =
      (2 : ℝ) • p₀ - orderedLFFTargetConfig hG gDes p₀ p₁ i := rfl

@[simp]
theorem orderedLFFAntiTargetConfig_apply {n d : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    orderedLFFAntiTargetConfig hG gDes p₀ p₁ i =
      (2 : ℝ) • p₀ - orderedLFFTargetConfig hG gDes p₀ p₁ i := rfl

theorem orderedLFFAntiTargetConfig_zero {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) :
    orderedLFFAntiTargetConfig hG gDes p₀ p₁ 0 = p₀ := by
  simp only [orderedLFFAntiTargetConfig_apply, orderedLFFTargetConfig_zero]
  module

theorem orderedLFFAntiTargetConfig_one {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (gDes : BearingVector G d)
    (p₀ p₁ : EuclideanSpace ℝ (Fin d)) :
    orderedLFFAntiTargetConfig hG gDes p₀ p₁ 1 =
      p₀ + dist p₁ p₀ • gDes ⟨(1, 0), hG.adj_one_zero⟩ := by
  simp only [orderedLFFAntiTargetConfig_apply, orderedLFFTargetConfig_one]
  module

/-- With leader fixed at `p₀` and `dist (p 1) p₀ = r > 0`, the first follower has exactly two
equilibrium positions `p₀ ± r • gDes_{10}`. -/
theorem orderedLFF_firstFollower_eq_zero_iff {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) {gDes : BearingVector G d}
    (hg : ‖gDes ⟨(1, 0), hG.adj_one_zero⟩‖ = 1)
    {p : Fin n → EuclideanSpace ℝ (Fin d)} {p₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hp0 : p 0 = p₀) (hp1 : dist (p 1) p₀ = r) :
    bofcAgentVel G gDes p 1 = 0 ↔
      p 1 = p₀ - r • gDes ⟨(1, 0), hG.adj_one_zero⟩ ∨
        p 1 = p₀ + r • gDes ⟨(1, 0), hG.adj_one_zero⟩ := by
  let g₁₀ := gDes ⟨(1, 0), hG.adj_one_zero⟩
  rw [bofcAgentVel_orderedLFF_one hG, neg_eq_zero, projOp_eq_zero_iff]
  change (∃ c : ℝ, g₁₀ = c • (p 0 - p 1)) ↔ p 1 = p₀ - r • g₁₀ ∨ p 1 = p₀ + r • g₁₀
  constructor
  · rintro ⟨c, hc⟩
    have hnorm : 1 = |c| * r := by
      calc 1 = ‖g₁₀‖ := hg.symm
        _ = ‖c • (p 0 - p 1)‖ := by rw [hc]
        _ = |c| * ‖p 0 - p 1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |c| * r := by rw [← dist_eq_norm, dist_comm, hp0, hp1]
    have habs : |c| = r⁻¹ := by
      calc |c| = (|c| * r) * r⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
        _ = 1 * r⁻¹ := by rw [← hnorm]
        _ = r⁻¹ := one_mul _
    rcases abs_eq (inv_nonneg.mpr hr.le) |>.mp habs with rfl | rfl
    · left
      have hsub : p₀ - p 1 = r • g₁₀ := by
        rw [← hp0, hc, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      calc p 1 = p₀ - (p₀ - p 1) := by abel
        _ = p₀ - r • g₁₀ := by rw [hsub]
    · right
      have hsub : p₀ - p 1 = -(r • g₁₀) := by
        rw [← hp0, hc, neg_smul, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      calc p 1 = p₀ - (p₀ - p 1) := by abel
        _ = p₀ + r • g₁₀ := by rw [hsub, sub_neg_eq_add]
  · rintro (h1 | h1)
    · refine ⟨r⁻¹, ?_⟩
      rw [hp0, h1, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · refine ⟨-r⁻¹, ?_⟩
      have hsub : p 0 - p 1 = -(r • g₁₀) := by rw [hp0, h1]; abel
      rw [hsub, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private lemma bofcAgentVel_eq_zero_of_bearingFunction_eq_pm {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} {q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbq : bearingFunction G q = gDes ∨ bearingFunction G q = -gDes) (i : Fin n) :
    bofcAgentVel G gDes q i = 0 := by
  rw [bofcAgentVel_eq_neg_sum_outNeighborsFinset, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hij : G.Adj i j.1 := mem_outNeighborsFinset.mp j.2
  rcases hbq with hpos | hneg
  · have hgf : gDes ⟨(i, j.1), hij⟩ = bearingVec (q i) (q j.1) := by rw [← hpos]; rfl
    rw [hgf, bearingVec_def, projOp_unitVec]
  · have hgf : gDes ⟨(i, j.1), hij⟩ = -bearingVec (q i) (q j.1) := by
      have he := congrFun hneg ⟨(i, j.1), hij⟩
      rw [Pi.neg_apply, bearingFunction_apply] at he
      exact neg_eq_iff_eq_neg.mp he.symm
    rw [hgf, map_neg, bearingVec_def, projOp_unitVec, neg_zero]

/-- On an ordered LFF digraph satisfying Assumption 2, `p_a = orderedLFFTargetConfig` and
`p_b = orderedLFFAntiTargetConfig` form a symmetric pair of collision-free equilibria with leader
`p₀` and `dist (q 1) (q 0) = dist p₁ p₀`, realizing `gDes` and `-gDes` respectively. -/
theorem orderedLFF_symmetric_equilibria {n d : ℕ} [NeZero n] {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hasp : IsOrderedLFFAssumption G gDes)
    {p₀ p₁ : EuclideanSpace ℝ (Fin d)} (hp10 : p₁ ≠ p₀) :
    let hG := hasp.isOrderedLFFGraph
    let p_a := orderedLFFTargetConfig hG gDes p₀ p₁
    let p_b := orderedLFFAntiTargetConfig hG gDes p₀ p₁
    AreSymmetricConfigs p₀ p_a p_b ∧
      (IsWellDefinedConfig G p_a ∧ bearingFunction G p_a = gDes ∧
        ∀ i : Fin n, bofcAgentVel G gDes p_a i = 0) ∧
      (IsWellDefinedConfig G p_b ∧ bearingFunction G p_b = -gDes ∧
        ∀ i : Fin n, bofcAgentVel G gDes p_b i = 0) := by
  intro hG p_a p_b
  have hsym : AreSymmetricConfigs p₀ p_a p_b := by
    intro i
    dsimp only [p_b, orderedLFFAntiTargetConfig_apply]
    module
  obtain ⟨hwd_a, hbf_a⟩ := orderedLFFTargetConfig_realizes hasp hp10
  obtain ⟨hwd_b, hbf_b⟩ := hsym.bearingFunction_eq_neg hwd_a hbf_a
  refine ⟨hsym, ⟨hwd_a, hbf_a, bofcAgentVel_eq_zero_of_bearingFunction_eq_pm (Or.inl hbf_a)⟩,
    ⟨hwd_b, hbf_b, bofcAgentVel_eq_zero_of_bearingFunction_eq_pm (Or.inr hbf_b)⟩⟩

end CascadeDynamicsAndSymmetry

section FirstFollowerDynamics

/-- Along `\dot p₁ = - projOp (p₀ - p₁(t)) g`, the squared distance `‖p₁ t - p₀‖ ^ 2` has zero
derivative. -/
theorem orderedLFF_firstFollower_dist_sq_hasDerivAt {d : ℕ}
    {p₀ g : EuclideanSpace ℝ (Fin d)} {p₁ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp₁ : HasDerivAt p₁ (-projOp (p₀ - p₁ t) g) t) :
    HasDerivAt (fun s ↦ ‖p₁ s - p₀‖ ^ 2) 0 t := by
  have hx : HasDerivAt (fun s ↦ p₁ s - p₀) (-projOp (p₁ t - p₀) g) t := by
    have hneg : projOp (p₀ - p₁ t) g = projOp (p₁ t - p₀) g := by
      have hsub : p₀ - p₁ t = -(p₁ t - p₀) := by abel
      rw [hsub, projOp_def, projMatrix_neg, ← projOp_def]
    simpa only [hneg] using hp₁.sub_const p₀
  have hinner := hx.inner ℝ hx
  have horth : ⟪p₁ t - p₀, projOp (p₁ t - p₀) g⟫_ℝ = 0 := by
    let x := p₁ t - p₀
    change ⟪x, projOp x g⟫_ℝ = 0
    simp only [projOp_apply, inner_sub_right, inner_smul_right, unitVec_def, inner_smul_left,
      conj_trivial, real_inner_self_eq_norm_sq]
    rcases eq_or_ne x 0 with hx0 | hx0
    · simp [hx0]
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      calc ⟪x, g⟫_ℝ - ‖x‖⁻¹ * ⟪x, g⟫_ℝ * (‖x‖⁻¹ * ‖x‖ ^ 2)
          = ⟪x, g⟫_ℝ - (‖x‖⁻¹ * ‖x‖) * (‖x‖⁻¹ * ‖x‖) * ⟪x, g⟫_ℝ := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hn]; ring
  have hzero : ⟪p₁ t - p₀, -projOp (p₁ t - p₀) g⟫_ℝ +
      ⟪-projOp (p₁ t - p₀) g, p₁ t - p₀⟫_ℝ = 0 := by
    rw [real_inner_comm] at horth
    rw [inner_neg_left, inner_neg_right, horth, neg_zero, add_zero, real_inner_comm, horth,
      neg_zero]
  rw [hzero] at hinner
  simpa only [real_inner_self_eq_norm_sq] using hinner

/-- Along `\dot p₁ = - projOp (p₀ - p₁(t)) g` for `t ≥ 0`, the distance `‖p₁ t - p₀‖` is
constant and equal to `‖p₁ 0 - p₀‖`. -/
theorem orderedLFF_firstFollower_dist_eq {d : ℕ}
    {p₀ g : EuclideanSpace ℝ (Fin d)} {p₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp₁ : ∀ t ≥ 0, HasDerivAt p₁ (-projOp (p₀ - p₁ t) g) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖p₁ t - p₀‖ = ‖p₁ 0 - p₀‖ := by
  let V : ℝ → ℝ := fun s ↦ ‖p₁ s - p₀‖ ^ 2
  have hV : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V 0 s :=
    fun s hs ↦ orderedLFF_firstFollower_dist_sq_hasDerivAt (hp₁ s hs)
  have hle1 : V t ≤ V 0 := by
    have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul (lam := 0) hV
      (fun s _ ↦ by simp) ht
    simpa using h
  have hle2 : -V t ≤ -V 0 := by
    have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul (g := fun s ↦ -V s) (lam := 0)
      (fun s hs ↦ by convert (hV s hs).neg using 1) (fun s _ ↦ by simp) ht
    simpa using h
  have hsq : ‖p₁ t - p₀‖ ^ 2 = ‖p₁ 0 - p₀‖ ^ 2 := le_antisymm hle1 (neg_le_neg_iff.mp hle2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Almost-global exponential convergence of the first follower: for any unit desired bearing `g`
and any initial condition `p₁ 0` not lying on the unstable ray `p₀ + ℝ≥0 • g`, the solution of
`\dot p₁ = - projOp (p₀ - p₁(t)) g` converges exponentially to `p₀ - ‖p₁ 0 - p₀‖ • g`. -/
theorem orderedLFF_firstFollower_exp_convergence {d : ℕ}
    {p₀ g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1)
    {p₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp₁ : ∀ t ≥ 0, HasDerivAt p₁ (-projOp (p₀ - p₁ t) g) t)
    (hray : ∀ c : ℝ, 0 ≤ c → p₁ 0 - p₀ ≠ c • g) :
    ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0,
      ‖p₁ t - (p₀ - ‖p₁ 0 - p₀‖ • g)‖ ≤ C * Real.exp (-lam * t) := by
  let r : ℝ := ‖p₁ 0 - p₀‖
  have hx0_ne : p₁ 0 - p₀ ≠ 0 := by
    intro h0
    exact hray 0 le_rfl (by simpa using h0)
  have hr : 0 < r := norm_pos_iff.mpr hx0_ne
  let s : ℝ → ℝ := fun t ↦ ⟪p₁ t - p₀, g⟫_ℝ
  have hs_le_r : ∀ t ≥ 0, |s t| ≤ r := by
    intro t ht
    calc |s t| ≤ ‖p₁ t - p₀‖ * ‖g‖ := abs_real_inner_le_norm _ _
      _ = r := by rw [orderedLFF_firstFollower_dist_eq hp₁ ht, hg, mul_one]
  have hs0_lt : s 0 < r := by
    refine lt_of_le_of_ne (le_of_abs_le (hs_le_r 0 le_rfl)) fun hseq ↦ ?_
    let x0 := p₁ 0 - p₀
    have hnorm0 : ‖x0 - r • g‖ ^ 2 = 0 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, conj_trivial]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg, real_inner_comm _ g]
      change r ^ 2 - r * s 0 - r * (s 0 - r * 1 ^ 2) = 0
      rw [hseq]
      ring
    have heq0 : p₁ 0 - p₀ = r • g := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    exact hray r hr.le heq0
  have hs_deriv : ∀ t ≥ 0, HasDerivAt s (-((r ^ 2 - s t ^ 2) / r ^ 2)) t := by
    intro t ht
    have hx : HasDerivAt (fun τ ↦ p₁ τ - p₀) (-projOp (p₁ t - p₀) g) t := by
      have hneg : projOp (p₀ - p₁ t) g = projOp (p₁ t - p₀) g := by
        have hsub : p₀ - p₁ t = -(p₁ t - p₀) := by abel
        rw [hsub, projOp_def, projMatrix_neg, ← projOp_def]
      simpa only [hneg] using (hp₁ t ht).sub_const p₀
    have hinner := hx.inner ℝ (hasDerivAt_const t g)
    have hdist : ‖p₁ t - p₀‖ = r := orderedLFF_firstFollower_dist_eq hp₁ ht
    let xt := p₁ t - p₀
    have hval : ⟪xt, 0⟫_ℝ + ⟪-projOp xt g, g⟫_ℝ = -((r ^ 2 - s t ^ 2) / r ^ 2) := by
      have hnxt : ‖xt‖ = r := hdist
      simp only [inner_zero_right, zero_add, inner_neg_left, projOp_apply, inner_sub_left,
        inner_smul_left, conj_trivial, unitVec_def, real_inner_self_eq_norm_sq, hg, hnxt]
      change -(1 ^ 2 - r⁻¹ * s t * (r⁻¹ * s t)) = -((r ^ 2 - s t ^ 2) / r ^ 2)
      field_simp [hr.ne']
    rwa [hval] at hinner
  have hs_anti : ∀ t ≥ 0, s t ≤ s 0 := by
    intro t ht
    have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul (g := s) (lam := 0)
      (fun τ hτ ↦ hs_deriv τ hτ) (fun τ hτ ↦ by
        have habs := abs_le.mp (hs_le_r τ hτ)
        have hsq : s τ ^ 2 ≤ r ^ 2 := by nlinarith [habs.1, habs.2]
        have hnonneg : 0 ≤ (r ^ 2 - s τ ^ 2) / r ^ 2 := div_nonneg (by linarith) (sq_nonneg r)
        linarith) ht
    simpa using h
  let μ : ℝ := (r - s 0) / r ^ 2
  have hμ : 0 < μ := div_pos (sub_pos.mpr hs0_lt) (sq_pos_of_pos hr)
  let W : ℝ → ℝ := fun t ↦ r + s t
  have hW_deriv : ∀ t ≥ 0, HasDerivAt W (-((r ^ 2 - s t ^ 2) / r ^ 2)) t :=
    fun t ht ↦ (hs_deriv t ht).const_add r
  have hW_ineq : ∀ t ≥ 0, -((r ^ 2 - s t ^ 2) / r ^ 2) ≤ -μ * W t := by
    intro t ht
    have hW_nonneg : 0 ≤ W t := by
      have := (abs_le.mp (hs_le_r t ht)).1
      dsimp only [W]
      linarith
    have hgap : μ ≤ (r - s t) / r ^ 2 :=
      div_le_div_of_nonneg_right (sub_le_sub_left (hs_anti t ht) r) (sq_nonneg r)
    have hfac : -((r ^ 2 - s t ^ 2) / r ^ 2) = -(((r - s t) / r ^ 2) * W t) := by
      dsimp only [W]
      ring
    rw [hfac]
    nlinarith
  have hW_decay : ∀ t ≥ 0, W t ≤ W 0 * Real.exp (-μ * t) := by
    intro t ht
    have h := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (fun τ hτ ↦ hW_deriv τ hτ) (fun τ hτ ↦ hW_ineq τ hτ) ht
    simpa using h
  refine ⟨Real.sqrt (2 * r * |W 0|) + 1, by positivity, μ / 2, half_pos hμ, fun t ht ↦ ?_⟩
  have hnorm_sq : ‖p₁ t - (p₀ - r • g)‖ ^ 2 = 2 * r * W t := by
    let xt := p₁ t - p₀
    have hsplit : p₁ t - (p₀ - r • g) = xt + r • g := by dsimp only [xt]; abel
    have hdist : ‖xt‖ = r := orderedLFF_firstFollower_dist_eq hp₁ ht
    rw [hsplit]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hdist, hg, real_inner_comm _ g]
    change r ^ 2 + r * s t + r * (s t + r * 1 ^ 2) = 2 * r * (r + s t)
    ring
  have hW0_le : W 0 ≤ |W 0| := le_abs_self _
  have hsq_le : ‖p₁ t - (p₀ - r • g)‖ ^ 2 ≤
      ((Real.sqrt (2 * r * |W 0|) + 1) * Real.exp (-(μ / 2) * t)) ^ 2 := by
    have h1 : ‖p₁ t - (p₀ - r • g)‖ ^ 2 ≤ (2 * r * |W 0|) * Real.exp (-μ * t) := by
      rw [hnorm_sq]
      calc 2 * r * W t ≤ 2 * r * (W 0 * Real.exp (-μ * t)) := by gcongr; exact hW_decay t ht
        _ ≤ 2 * r * (|W 0| * Real.exp (-μ * t)) := by gcongr
        _ = (2 * r * |W 0|) * Real.exp (-μ * t) := by ring
    have hsqrt_sq : Real.sqrt (2 * r * |W 0|) ^ 2 = 2 * r * |W 0| :=
      Real.sq_sqrt (by positivity)
    have hexp_sq : Real.exp (-(μ / 2) * t) ^ 2 = Real.exp (-μ * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h2 : (2 * r * |W 0|) * Real.exp (-μ * t) ≤
        ((Real.sqrt (2 * r * |W 0|) + 1) * Real.exp (-(μ / 2) * t)) ^ 2 := by
      rw [mul_pow, hexp_sq]
      have hpos : 0 ≤ Real.exp (-μ * t) := Real.exp_nonneg _
      have hsq1 : 2 * r * |W 0| ≤ (Real.sqrt (2 * r * |W 0|) + 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * r * |W 0|), hsqrt_sq]
      exact mul_le_mul_of_nonneg_right hsq1 hpos
    exact h1.trans h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- The unstable ray `{ x | ∃ c ≥ 0, x = c • g }` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unstableRay {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    IsClosed { x : EuclideanSpace ℝ (Fin d) | ∃ c : ℝ, 0 ≤ c ∧ x = c • g } := by
  rcases eq_or_ne g 0 with rfl | hg
  · have hset : { x : EuclideanSpace ℝ (Fin d) | ∃ c : ℝ, 0 ≤ c ∧ x = c • (0 : _) } = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, smul_zero, exists_and_right, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, le_rfl⟩, h⟩⟩
    rw [hset]
    exact isClosed_singleton
  · have hset : { x : EuclideanSpace ℝ (Fin d) | ∃ c : ℝ, 0 ≤ c ∧ x = c • g } =
        { x | 0 ≤ ⟪x, g⟫_ℝ } ∩ { x | projOp g x = 0 } := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, projOp_eq_zero_iff]
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, ⟨c, rfl⟩⟩
        rw [inner_smul_left, conj_trivial]
        exact mul_nonneg hc real_inner_self_nonneg
      · rintro ⟨hinn, c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hinn
        exact nonneg_of_mul_nonneg_left hinn (sq_pos_of_pos (norm_pos_iff.mpr hg))
    rw [hset]
    exact (isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
      (isClosed_eq (projOp g).continuous_of_finiteDimensional continuous_const)

/-- For `2 ≤ d`, the unstable ray `{ x | ∃ c ≥ 0, x = c • g }` has Lebesgue measure zero. -/
theorem volume_unstableRay_eq_zero {d : ℕ} (hd : 2 ≤ d) (g : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.volume
      { x : EuclideanSpace ℝ (Fin d) | ∃ c : ℝ, 0 ≤ c ∧ x = c • g } = 0 := by
  have hsub : { x : EuclideanSpace ℝ (Fin d) | ∃ c : ℝ, 0 ≤ c ∧ x = c • g } ⊆
      (Submodule.span ℝ ({g} : Set (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    rintro x ⟨c, _, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have hne_top : Submodule.span ℝ ({g} : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro htop
    have hfr1 : Module.finrank ℝ (Submodule.span ℝ ({g} : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1 :=
      (finrank_span_le_card ({g} : Set (EuclideanSpace ℝ (Fin d)))).trans (by simp)
    have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({g} : Set (EuclideanSpace ℝ (Fin d)))) = d := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne_top)

end FirstFollowerDynamics

section CorollaryTwo

/-- Agent state matrix `M_i(p) = \sum_{ij \in \mathcal E} \|p_j - p_i\|^{-1} P_{p_j - p_i}`
governing the exponential convergence rate of follower `i` on an ordered LFF digraph. -/
@[expose] noncomputable def orderedLFFAgentStateMatrix {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ (outNeighborsFinset G i).attach,
    ‖p j.1 - p i‖⁻¹ • projMatrix (p j.1 - p i)

/-- Definitional unfolding of `orderedLFFAgentStateMatrix`. -/
lemma orderedLFFAgentStateMatrix_def {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    orderedLFFAgentStateMatrix G p i =
      ∑ j ∈ (outNeighborsFinset G i).attach,
        ‖p j.1 - p i‖⁻¹ • projMatrix (p j.1 - p i) := rfl

theorem orderedLFFAgentStateMatrix_eq_sum_outNeighborsFinset {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    orderedLFFAgentStateMatrix G p i =
      ∑ j ∈ outNeighborsFinset G i, ‖p j - p i‖⁻¹ • projMatrix (p j - p i) := by
  rw [orderedLFFAgentStateMatrix_def]
  exact Finset.sum_attach (outNeighborsFinset G i)
    (fun j ↦ ‖p j - p i‖⁻¹ • projMatrix (p j - p i))

theorem orderedLFFAgentStateMatrix_posSemidef {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (orderedLFFAgentStateMatrix G p i).PosSemidef := by
  rw [orderedLFFAgentStateMatrix_eq_sum_outNeighborsFinset]
  exact posSemidef_sum_projMatrix (outNeighborsFinset G i)
    (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) (fun j ↦ p j - p i)

theorem orderedLFFAgentStateMatrix_isHermitian {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (orderedLFFAgentStateMatrix G p i).IsHermitian :=
  (orderedLFFAgentStateMatrix_posSemidef G p i).isHermitian

/-- Repaired Corollary 2 (Section 3.2): for two digraphs `G₁ ≤ G₂` evaluated at the same
configuration `p`, adding edges does not decrease the minimum eigenvalue of
`orderedLFFAgentStateMatrix` at every vertex `i`. -/
theorem minEigenvalue_orderedLFFAgentStateMatrix_mono {n d : ℕ} [NeZero d]
    {G₁ G₂ : Digraph (Fin n)} (hle : ∀ a b : Fin n, G₁.Adj a b → G₂.Adj a b)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (h1 : (orderedLFFAgentStateMatrix G₁ p i).IsHermitian)
    (h2 : (orderedLFFAgentStateMatrix G₂ p i).IsHermitian) :
    minEigenvalue h1 ≤ minEigenvalue h2 := by
  let s₁ := outNeighborsFinset G₁ i
  let s₂ := outNeighborsFinset G₂ i
  have hsub : s₁ ⊆ s₂ := fun j hj ↦
    mem_outNeighborsFinset.mpr (hle i j (mem_outNeighborsFinset.mp hj))
  let B : Matrix (Fin d) (Fin d) ℝ :=
    ∑ j ∈ s₂ \ s₁, ‖p j - p i‖⁻¹ • projMatrix (p j - p i)
  have hB : B.PosSemidef :=
    posSemidef_sum_projMatrix (s₂ \ s₁) (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (fun j ↦ p j - p i)
  have hadd : orderedLFFAgentStateMatrix G₂ p i = orderedLFFAgentStateMatrix G₁ p i + B := by
    rw [orderedLFFAgentStateMatrix_eq_sum_outNeighborsFinset,
      orderedLFFAgentStateMatrix_eq_sum_outNeighborsFinset]
    change ∑ j ∈ s₂, _ = (∑ j ∈ s₁, _) + ∑ j ∈ s₂ \ s₁, _
    rw [add_comm, Finset.sum_sdiff hsub]
  have hweyl := minEigenvalue_le_add_of_posSemidef h1 hB
  have heq : minEigenvalue (h1.add hB.isHermitian) = minEigenvalue h2 := by
    simp only [minEigenvalue_def]
    congr 1
    exact hadd.symm
  exact hweyl.trans_eq heq

/-- Network-wide Corollary 2 (Section 3.2): for two ordered LFF graphs `G₁ ≤ G₂` with `3 ≤ n`
evaluated at a shared configuration `p`, the minimum follower state-matrix eigenvalue across all
followers `i ≥ 2` is non-decreasing from `G₁` to `G₂`. -/
theorem follower_minEigenvalue_inf'_mono {n d : ℕ} [NeZero d]
    {G₁ G₂ : Digraph (Fin n)} (hG₁ : IsOrderedLFFGraph G₁) (hG₂ : IsOrderedLFFGraph G₂)
    (hn : 3 ≤ n) (hle : ∀ a b : Fin n, G₁.Adj a b → G₂.Adj a b)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    let followers : Finset (Fin n) := by
      classical exact Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val
    have hne : followers.Nonempty := by
      refine ⟨⟨2, by have := hG₁.two_le; have := hG₂.two_le; omega⟩, ?_⟩
      simp [followers]
    followers.inf' hne
        (fun i ↦ minEigenvalue (orderedLFFAgentStateMatrix_isHermitian G₁ p i)) ≤
      followers.inf' hne
        (fun i ↦ minEigenvalue (orderedLFFAgentStateMatrix_isHermitian G₂ p i)) := by
  intro followers hne
  rw [Finset.le_inf'_iff]
  intro i hi
  exact (Finset.inf'_le
    (fun j ↦ minEigenvalue (orderedLFFAgentStateMatrix_isHermitian G₁ p j)) hi).trans
    (minEigenvalue_orderedLFFAgentStateMatrix_mono hle p i _ _)

end CorollaryTwo

attribute [nolint defsWithUnderscore]
  IsOrderedLFFAssumption orderedLFFTargetConfigStep orderedLFFTargetConfig
  orderedLFFAntiTargetConfig orderedLFFAgentStateMatrix

end Papers.arxiv_2501_12355
