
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
public import Papers.arxiv_2501_12355.ProjectionAndBearing

/-!
# Equilibria and Uniqueness for 1-to-Many Bearing-Only Formation Control

This module formalizes the static and algebraic equilibrium characterization for the 1-to-many
directed star topology (`n - 1` stationary leaders and one follower):

1. **1-to-many directed star graph**: `oneToManyGraph`, failure of `IsLFFGraph` for `n ≥ 3`,
   and explicit agent velocities `bofcAgentVel_oneToManyGraph`.
2. **Non-collinearity assumption**: `IsOneToManyAssumption` and pairwise non-parallelism of
   target bearings `IsOneToManyAssumption.areNonParallel_bearing`.
3. **Equilibrium and inverse-target bearing sets**: `unitBearingSet`, `realizableBearingSet`,
   `fixedLeaderRealizableBearingSet`, `equilibriumBearingSetEq`, `equilibriumBearingSet`,
   `fixedLeaderEquilibriumBearingSet`, `inverseTargetBearingSetEq`, `inverseTargetBearingSet`,
   and `fixedLeaderInverseTargetBearingSet`, plus self-membership (`mem_equilibriumBearingSet_self`,
   `mem_inverseTargetBearingSet_self`).
4. **Block orthogonal decomposition of `\tilde P`**: `tildeP`, `blockBearingDiag`,
   `orthoFrameMap`, `blockOrthoDiag`, `tildeP_mul_blockBearingDiag_eq_zero`,
   `tildeP_mul_blockOrthoDiag`, orthogonal direct-sum decomposition `exists_block_decomp`,
   kernel characterization `tildeP_mulVec_eq_zero_iff`, and Pythagorean norm identity
   `norm_sq_smul_add_orthoFrameMap`.
5. **Fixed-leader realizability and uniqueness**: displacement inner-product argument
   `fixedLeader_inverseTarget_orth_eq_zero`, singleton inverse-target characterization
   `fixedLeaderInverseTargetBearingSet_eq_singleton`, and singleton equilibrium characterization
   `fixedLeaderEquilibriumBearingSet_eq_singleton`.
6. **Unique equilibrium position and symmetric unstable equilibrium**: `oneToManyEquilibriumPos`,
   invertibility `isUnit_sum_projMatrix_oneToManyGraph`, realization recovery
   `oneToManyEquilibriumPos_eq_of_realizes`, equilibrium verification and uniqueness
   `bofcAgentVel_oneToManyEquilibriumPos_eq_zero` and
   `eq_oneToManyEquilibriumPos_of_bofcAgentVel_eq_zero`, symmetric configurations
   `AreSymmetricConfigs` with `AreSymmetricConfigs.bearingFunction_eq_neg`, and uniqueness of the
   anti-target equilibrium `oneToManyUnstableEquilibriumPos_unique`.

## Main declarations

- `Papers.arxiv_2501_12355.oneToManyGraph`, `not_isLFFGraph_oneToManyGraph`,
  `bofcAgentVel_oneToManyGraph`
- `Papers.arxiv_2501_12355.IsOneToManyAssumption`,
  `IsOneToManyAssumption.areNonParallel_bearing`
- `Papers.arxiv_2501_12355.unitBearingSet`, `realizableBearingSet`,
  `fixedLeaderRealizableBearingSet`, `equilibriumBearingSetEq`, `equilibriumBearingSet`,
  `fixedLeaderEquilibriumBearingSet`, `inverseTargetBearingSetEq`, `inverseTargetBearingSet`,
  `fixedLeaderInverseTargetBearingSet`, `mem_equilibriumBearingSet_self`,
  `mem_inverseTargetBearingSet_self`
- `Papers.arxiv_2501_12355.tildeP`, `blockBearingDiag`, `blockOrthoDiag`,
  `tildeP_mul_blockBearingDiag_eq_zero`, `tildeP_mul_blockOrthoDiag`, `exists_block_decomp`,
  `tildeP_mulVec_eq_zero_iff`, `norm_sq_smul_add_orthoFrameMap`
- `Papers.arxiv_2501_12355.fixedLeader_inverseTarget_orth_eq_zero`,
  `fixedLeaderInverseTargetBearingSet_eq_singleton`,
  `fixedLeaderEquilibriumBearingSet_eq_singleton`
- `Papers.arxiv_2501_12355.oneToManyEquilibriumPos`, `oneToManyEquilibriumPos_eq_of_realizes`,
  `bofcAgentVel_oneToManyEquilibriumPos_eq_zero`,
  `eq_oneToManyEquilibriumPos_of_bofcAgentVel_eq_zero`, `AreSymmetricConfigs`,
  `AreSymmetricConfigs.bearingFunction_eq_neg`, `oneToManyUnstableEquilibriumPos_unique`

## Source correspondence

- `tex/one-to-many.tex`, `tex/Lemma-for-symmetric-IC.tex`, and `tex/special-1-to-many.tex`
  (`arXiv:2501.12355v3`, Section 3.1):
  - Eq. (10) (`tex/one-to-many.tex:36-42`): `oneToManyGraph`, `bofcAgentVel_oneToManyGraph`.
  - Assumption 1 (`tex/one-to-many.tex:47-51`): `IsOneToManyAssumption`,
    `IsOneToManyAssumption.areNonParallel_bearing`.
  - Eqs. (11)–(15) (`tex/one-to-many.tex:59-86`): `unitBearingSet`, `realizableBearingSet`,
    `fixedLeaderRealizableBearingSet`, `equilibriumBearingSetEq`, `equilibriumBearingSet`,
    `inverseTargetBearingSetEq`, `inverseTargetBearingSet`, `fixedLeaderInverseTargetBearingSet`.
  - Lemma 1 (`tex/one-to-many.tex:94-102`): `mem_equilibriumBearingSet_self`,
    `mem_inverseTargetBearingSet_self`.
  - Lemma 2 (`tex/one-to-many.tex:110-112`): `fixedLeaderEquilibriumBearingSet_eq_singleton`.
  - Lemma 3 (`tex/one-to-many.tex:144-151`): `tildeP`, `blockBearingDiag`, `blockOrthoDiag`,
    `tildeP_mul_blockBearingDiag_eq_zero`, `tildeP_mul_blockOrthoDiag`, `exists_block_decomp`,
    `tildeP_mulVec_eq_zero_iff`, `norm_sq_smul_add_orthoFrameMap`.
  - Lemma 4 (`tex/one-to-many.tex:204-209`): `fixedLeader_inverseTarget_orth_eq_zero`,
    `fixedLeaderInverseTargetBearingSet_eq_singleton`.
  - Proposition 1 (`tex/one-to-many.tex:267-274`): `oneToManyEquilibriumPos`,
    `oneToManyEquilibriumPos_eq_of_realizes`, `bofcAgentVel_oneToManyEquilibriumPos_eq_zero`,
    `eq_oneToManyEquilibriumPos_of_bofcAgentVel_eq_zero`.
  - Definition 3 (`tex/Lemma-for-symmetric-IC.tex:4-7`): `AreSymmetricConfigs`.
  - Proposition 2 (`tex/Lemma-for-symmetric-IC.tex:9-11`):
    `AreSymmetricConfigs.bearingFunction_eq_neg`.
  - Lemma 6 (`tex/special-1-to-many.tex:8-14`): `oneToManyUnstableEquilibriumPos_unique`.
-/

public section

namespace Papers.arxiv_2501_12355

open scoped InnerProductSpace RealInnerProductSpace Matrix

section OneToManyGraph

/-- Subtype of leader vertex indices `0, ..., n - 2` in an `n`-agent 1-to-many formation. -/
abbrev LeaderIdx (n : ℕ) : Type :=
  { j : Fin n // j.val < n - 1 }

/-- The 1-to-many directed star graph on `Fin n`: vertices `0, ..., n - 2` are leaders with no
outgoing edges, and vertex `n - 1` is the single follower with outgoing edges `(n - 1, j)` to all
leaders `j.val < n - 1`. -/
@[expose] def oneToManyGraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := i.val = n - 1 ∧ j.val < n - 1

theorem oneToManyGraph_def (n : ℕ) :
    oneToManyGraph n = ⟨fun i j ↦ i.val = n - 1 ∧ j.val < n - 1⟩ := rfl

@[simp, grind =]
theorem oneToManyGraph_adj_iff {n : ℕ} {i j : Fin n} :
    (oneToManyGraph n).Adj i j ↔ i.val = n - 1 ∧ j.val < n - 1 := .rfl

/-- Follower vertex `n - 1` in `Fin n` when `1 ≤ n`. -/
@[expose] def oneToManyFollower {n : ℕ} (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn one_pos⟩

theorem oneToManyFollower_def {n : ℕ} (hn : 1 ≤ n) :
    oneToManyFollower hn = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := rfl

/-- Directed edge `(n - 1, j)` from the follower to leader `j` in `oneToManyGraph n`. -/
@[expose] def oneToManyFollowerEdge {n : ℕ} (hn : 1 ≤ n) (j : LeaderIdx n) :
    { e : Fin n × Fin n // (oneToManyGraph n).Adj e.1 e.2 } :=
  ⟨(oneToManyFollower hn, j.1), ⟨rfl, j.2⟩⟩

theorem oneToManyFollowerEdge_def {n : ℕ} (hn : 1 ≤ n) (j : LeaderIdx n) :
    oneToManyFollowerEdge hn j = ⟨(oneToManyFollower hn, j.1), ⟨rfl, j.2⟩⟩ := rfl

theorem oneToManyGraph_not_adj_leader {n : ℕ} {i : Fin n} (hi : i.val < n - 1) (j : Fin n) :
    ¬ (oneToManyGraph n).Adj i j := by
  rw [oneToManyGraph_adj_iff]
  omega

private lemma sum_oneToManyFollower {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (φ : ∀ j : Fin n, (oneToManyGraph n).Adj (oneToManyFollower hn) j → M) :
    (∑ j : Fin n, @dite _ ((oneToManyGraph n).Adj (oneToManyFollower hn) j)
      (Classical.propDecidable _) (φ j) (fun _ ↦ 0)) =
      ∑ j : LeaderIdx n, φ j.1 ⟨rfl, j.2⟩ := by
  classical
  let eEquiv : LeaderIdx n ≃ { j : Fin n // (oneToManyGraph n).Adj (oneToManyFollower hn) j } :=
    { toFun := fun j ↦ ⟨j.1, ⟨rfl, j.2⟩⟩
      invFun := fun j ↦ ⟨j.1, j.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (∑ j : LeaderIdx n, φ j.1 ⟨rfl, j.2⟩) =
      ∑ j : { j : Fin n // (oneToManyGraph n).Adj (oneToManyFollower hn) j }, φ j.1 j.2 :=
    Fintype.sum_equiv eEquiv _ _ fun _ ↦ rfl
  rw [h1]
  let S : Finset (Fin n) :=
    Finset.univ.filter fun j ↦ (oneToManyGraph n).Adj (oneToManyFollower hn) j
  have h2 : (∑ j : { j : Fin n // (oneToManyGraph n).Adj (oneToManyFollower hn) j }, φ j.1 j.2) =
      ∑ j ∈ S, @dite _ ((oneToManyGraph n).Adj (oneToManyFollower hn) j)
        (Classical.propDecidable _) (φ j) (fun _ ↦ 0) := by
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by rw [dite_eq_left j.2])
  rw [h2]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  exact dite_eq_right_iff.mpr fun h ↦ (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim

/-- For `n ≥ 3`, the 1-to-many star graph is not a leader-first follower (LFF) graph, since
vertex `1` is a leader with no outgoing edge to vertex `0`. -/
theorem not_isLFFGraph_oneToManyGraph {n : ℕ} (hn : 3 ≤ n) : ¬ IsLFFGraph (oneToManyGraph n) := by
  intro hLFF
  rw [isLFFGraph_iff] at hLFF
  have h10 : (oneToManyGraph n).Adj ⟨1, by omega⟩ ⟨0, by omega⟩ :=
    (hLFF.2.2.1 ⟨1, by omega⟩ rfl ⟨0, by omega⟩).mpr rfl
  rw [oneToManyGraph_adj_iff] at h10
  dsimp at h10
  omega

/-- Every leader vertex `i.val < n - 1` has zero BOFC velocity in `oneToManyGraph n`. -/
theorem bofcAgentVel_oneToManyGraph_leader {n d : ℕ} (gDes : BearingVector (oneToManyGraph n) d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) {i : Fin n} (hi : i.val < n - 1) :
    bofcAgentVel (oneToManyGraph n) gDes p i = 0 := by
  classical
  rw [bofcAgentVel_def]
  have hzero : ∀ j : Fin n,
      @dite _ ((oneToManyGraph n).Adj i j) (Classical.propDecidable _)
        (fun h ↦ projOp (p j - p i) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0) = 0 := fun j ↦
    dite_eq_right_iff.mpr fun h ↦ (oneToManyGraph_not_adj_leader hi j h).elim
  simp_rw [hzero]
  simp

/-- Follower BOFC velocity in `oneToManyGraph n` sums over all `n - 1` leaders. -/
theorem bofcAgentVel_oneToManyGraph_follower {n d : ℕ} (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d) (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    bofcAgentVel (oneToManyGraph n) gDes p (oneToManyFollower hn) =
      - ∑ j : LeaderIdx n,
        projOp (p j.1 - p (oneToManyFollower hn)) (gDes (oneToManyFollowerEdge hn j)) := by
  rw [bofcAgentVel_def, sum_oneToManyFollower hn]
  rfl

/-- Closed-form BOFC velocity law for every agent in the 1-to-many star graph. -/
theorem bofcAgentVel_oneToManyGraph {n d : ℕ} (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    bofcAgentVel (oneToManyGraph n) gDes p i =
      if i.val = n - 1 then
        - ∑ j : LeaderIdx n,
          projOp (p j.1 - p (oneToManyFollower hn)) (gDes (oneToManyFollowerEdge hn j))
      else 0 := by
  split_ifs with hi
  · have heq : i = oneToManyFollower hn := Fin.ext hi
    subst heq
    exact bofcAgentVel_oneToManyGraph_follower hn gDes p
  · exact bofcAgentVel_oneToManyGraph_leader gDes p (by omega)

end OneToManyGraph

section AssumptionOne

/-- Assumption 1 (`tex/one-to-many.tex:47-51`): `n ≥ 3`, the target bearing formation
`(oneToManyGraph n, gDes)` is realizable, and there exists a realizing configuration `p` in which no
two distinct leaders are collinear with the follower `n - 1`. -/
@[expose] def IsOneToManyAssumption {n d : ℕ} (gDes : BearingVector (oneToManyGraph n) d) : Prop :=
  ∃ (h3 : 3 ≤ n), IsRealizable (oneToManyGraph n) gDes ∧
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
      IsWellDefinedConfig (oneToManyGraph n) p ∧
      bearingFunction (oneToManyGraph n) p = gDes ∧
      ∀ ⦃i j : Fin n⦄, i.val < n - 1 → j.val < n - 1 → i ≠ j →
        ¬ Collinear ℝ ({p i, p j, p ⟨n - 1, by omega⟩} : Set (EuclideanSpace ℝ (Fin d)))

theorem isOneToManyAssumption_def {n d : ℕ} (gDes : BearingVector (oneToManyGraph n) d) :
    IsOneToManyAssumption gDes =
      (∃ (h3 : 3 ≤ n), IsRealizable (oneToManyGraph n) gDes ∧
        ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
          IsWellDefinedConfig (oneToManyGraph n) p ∧
          bearingFunction (oneToManyGraph n) p = gDes ∧
          ∀ ⦃i j : Fin n⦄, i.val < n - 1 → j.val < n - 1 → i ≠ j →
            ¬ Collinear ℝ ({p i, p j, p ⟨n - 1, by omega⟩} : Set (EuclideanSpace ℝ (Fin d)))) :=
  rfl

@[grind =]
theorem isOneToManyAssumption_iff {n d : ℕ} {gDes : BearingVector (oneToManyGraph n) d} :
    IsOneToManyAssumption gDes ↔
      ∃ (h3 : 3 ≤ n), IsRealizable (oneToManyGraph n) gDes ∧
        ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
          IsWellDefinedConfig (oneToManyGraph n) p ∧
          bearingFunction (oneToManyGraph n) p = gDes ∧
          ∀ ⦃i j : Fin n⦄, i.val < n - 1 → j.val < n - 1 → i ≠ j →
            ¬ Collinear ℝ ({p i, p j, p ⟨n - 1, by omega⟩} : Set (EuclideanSpace ℝ (Fin d))) :=
  .rfl

theorem IsOneToManyAssumption.three_le {n d : ℕ} {gDes : BearingVector (oneToManyGraph n) d}
    (h : IsOneToManyAssumption gDes) : 3 ≤ n := h.1

theorem IsOneToManyAssumption.isRealizable {n d : ℕ} {gDes : BearingVector (oneToManyGraph n) d}
    (h : IsOneToManyAssumption gDes) : IsRealizable (oneToManyGraph n) gDes := h.2.1

/-- Under Assumption 1, any two distinct target bearings `gDes e_i` and `gDes e_j` are
non-parallel. -/
theorem IsOneToManyAssumption.areNonParallel_bearing {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (h : IsOneToManyAssumption gDes)
    {i j : LeaderIdx n} (hij : i ≠ j) :
    AreNonParallel
      (gDes (oneToManyFollowerEdge (by have := h.three_le; omega) i))
      (gDes (oneToManyFollowerEdge (by have := h.three_le; omega) j)) := by
  have hn : 1 ≤ n := by have := h.three_le; omega
  obtain ⟨h3, _, p, hp, hbp, hncol⟩ := h
  have hval_ne : i.1 ≠ j.1 := fun heq ↦ hij (Subtype.ext heq)
  have hset : ({p (oneToManyFollower hn), p i.1, p j.1} : Set (EuclideanSpace ℝ (Fin d))) =
      {p i.1, p j.1, p ⟨n - 1, by omega⟩} := by
    ext z
    simp only [oneToManyFollower_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hnp : AreNonParallel (p i.1 - p (oneToManyFollower hn)) (p j.1 - p (oneToManyFollower hn)) :=
    areNonParallel_sub_iff_not_collinear.mpr (hset ▸ hncol i.2 j.2 hval_ne)
  have hgi : gDes (oneToManyFollowerEdge hn i) =
      ‖p i.1 - p (oneToManyFollower hn)‖⁻¹ • (p i.1 - p (oneToManyFollower hn)) := by
    rw [← hbp]
    rfl
  have hgj : gDes (oneToManyFollowerEdge hn j) =
      ‖p j.1 - p (oneToManyFollower hn)‖⁻¹ • (p j.1 - p (oneToManyFollower hn)) := by
    rw [← hbp]
    rfl
  have hnormj : ‖p j.1 - p (oneToManyFollower hn)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp (oneToManyFollowerEdge hn j).2).symm)
  have hci : 0 < ‖p i.1 - p (oneToManyFollower hn)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hp (oneToManyFollowerEdge hn i).2).symm))
  have hcj : 0 < ‖p j.1 - p (oneToManyFollower hn)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr
    (sub_ne_zero.mpr (hp (oneToManyFollowerEdge hn j).2).symm))
  rw [hgi, hgj]
  rw [areNonParallel_iff] at hnp ⊢
  refine ⟨smul_ne_zero hci.ne' hnp.1, smul_ne_zero hcj.ne' hnp.2.1, fun c heq ↦ ?_⟩
  have heq' : p j.1 - p (oneToManyFollower hn) =
      (‖p j.1 - p (oneToManyFollower hn)‖ * (c * ‖p i.1 - p (oneToManyFollower hn)‖⁻¹)) •
        (p i.1 - p (oneToManyFollower hn)) := by
    calc p j.1 - p (oneToManyFollower hn)
        = ‖p j.1 - p (oneToManyFollower hn)‖ •
            (‖p j.1 - p (oneToManyFollower hn)‖⁻¹ • (p j.1 - p (oneToManyFollower hn))) := by
          rw [smul_smul, mul_inv_cancel₀ hnormj, one_smul]
      _ = ‖p j.1 - p (oneToManyFollower hn)‖ •
            (c • (‖p i.1 - p (oneToManyFollower hn)‖⁻¹ • (p i.1 - p (oneToManyFollower hn)))) := by
          rw [heq]
      _ = (‖p j.1 - p (oneToManyFollower hn)‖ * (c * ‖p i.1 - p (oneToManyFollower hn)‖⁻¹)) •
            (p i.1 - p (oneToManyFollower hn)) := by
          rw [smul_smul, smul_smul, mul_assoc]
  exact hnp.2.2 _ heq'

/-- Assumption 1 is preserved under negating the target bearings `gDes ↦ -gDes`. -/
theorem IsOneToManyAssumption.neg {n d : ℕ} {gDes : BearingVector (oneToManyGraph n) d}
    (h : IsOneToManyAssumption gDes) : IsOneToManyAssumption (-gDes) := by
  obtain ⟨h3, hreal, p, hp, hbp, hncol⟩ := h
  refine ⟨h3, hreal.neg, -p, fun i j hij heq ↦ hp hij (neg_inj.mp heq), ?_, ?_⟩
  · funext e
    rw [Pi.neg_apply, bearingFunction_apply, ← hbp, bearingFunction_apply, bearingVec_def,
      bearingVec_def, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, unitVec_neg]
  · intro i j hi hj hij hcol
    apply hncol hi hj hij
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
    · obtain ⟨t, ht⟩ := hv ((-p) ⟨n - 1, by omega⟩) (by simp)
      simp only [Pi.neg_apply, vadd_eq_add] at ht
      refine ⟨t, ?_⟩
      have h1 : p ⟨n - 1, by omega⟩ = -(-p ⟨n - 1, by omega⟩) :=
        (neg_neg (p ⟨n - 1, by omega⟩)).symm
      rw [h1, ht]
      module

end AssumptionOne

section EquilibriumAndInverseTargetSets

/-- Unit-norm bearing vector set `\mathcal C_1`. -/
@[expose] def unitBearingSet {n d : ℕ} (G : Digraph (Fin n)) : Set (BearingVector G d) :=
  { g | ∀ e, ‖g e‖ = 1 }

theorem unitBearingSet_def {n d : ℕ} (G : Digraph (Fin n)) :
    unitBearingSet G = ({ g | ∀ e, ‖g e‖ = 1 } : Set (BearingVector G d)) := rfl

@[simp, grind =]
theorem mem_unitBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)} {g : BearingVector G d} :
    g ∈ unitBearingSet G ↔ ∀ e, ‖g e‖ = 1 := .rfl

/-- Realizable bearing vector set `\mathcal C_{F_B}(\mathcal G)`. -/
@[expose] def realizableBearingSet {n d : ℕ} (G : Digraph (Fin n)) : Set (BearingVector G d) :=
  { g | IsRealizable G g }

theorem realizableBearingSet_def {n d : ℕ} (G : Digraph (Fin n)) :
    realizableBearingSet G = ({ g | IsRealizable G g } : Set (BearingVector G d)) := rfl

@[simp, grind =]
theorem mem_realizableBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)} {g : BearingVector G d} :
    g ∈ realizableBearingSet G ↔ IsRealizable G g := .rfl

theorem realizableBearingSet_subset_unitBearingSet {n d : ℕ} (G : Digraph (Fin n)) :
    (realizableBearingSet G : Set (BearingVector G d)) ⊆ unitBearingSet G :=
  fun _ hg e ↦ hg.norm_eq_one e

/-- Fixed-leader realizable bearing vector set `\mathcal C_{F_B}^{\mathrm{fix}}`: bearings
realized by configurations agreeing with `pLead` on all leader indices `i.val < n - 1`. -/
@[expose] def fixedLeaderRealizableBearingSet {n d : ℕ} (G : Digraph (Fin n))
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) : Set (BearingVector G d) :=
  { g | ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
    (∀ i : LeaderIdx n, p i.1 = pLead i) ∧ IsWellDefinedConfig G p ∧ bearingFunction G p = g }

theorem fixedLeaderRealizableBearingSet_def {n d : ℕ} (G : Digraph (Fin n))
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    fixedLeaderRealizableBearingSet G pLead =
      { g | ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ i : LeaderIdx n, p i.1 = pLead i) ∧
          IsWellDefinedConfig G p ∧ bearingFunction G p = g } := rfl

@[simp, grind =]
theorem mem_fixedLeaderRealizableBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)} {g : BearingVector G d} :
    g ∈ fixedLeaderRealizableBearingSet G pLead ↔
      ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ i : LeaderIdx n, p i.1 = pLead i) ∧ IsWellDefinedConfig G p ∧ bearingFunction G p = g :=
  .rfl

theorem fixedLeaderRealizableBearingSet_subset_realizableBearingSet {n d : ℕ}
    (G : Digraph (Fin n)) (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    fixedLeaderRealizableBearingSet G pLead ⊆ realizableBearingSet G := by
  rintro g ⟨p, _, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

/-- Algebraic equilibrium bearing set `\mathcal X_{eq}(\mathcal G, gDes)` of edge-indexed vectors
`x` satisfying `-\sum_{ij \in \mathcal E} P_{x_{ij}} gDes_{ij} = 0` at every agent `i`. -/
@[expose] def equilibriumBearingSetEq {n d : ℕ} (G : Digraph (Fin n))
    (gDes : BearingVector G d) : Set (BearingVector G d) :=
  { x | ∀ i : Fin n,
    (- ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _)
      (fun h ↦ projOp (x ⟨(i, j), h⟩) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 }

theorem equilibriumBearingSetEq_def {n d : ℕ} (G : Digraph (Fin n))
    (gDes : BearingVector G d) :
    equilibriumBearingSetEq G gDes =
      { x | ∀ i : Fin n,
        (- ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (x ⟨(i, j), h⟩) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 } := rfl

@[simp, grind =]
theorem mem_equilibriumBearingSetEq_iff {n d : ℕ} {G : Digraph (Fin n)}
    {gDes x : BearingVector G d} :
    x ∈ equilibriumBearingSetEq G gDes ↔
      ∀ i : Fin n,
        (- ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (x ⟨(i, j), h⟩) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 := .rfl

/-- Realizable equilibrium bearing set `\mathcal X(\mathcal G, gDes) = \mathcal X_{eq} \cap
\mathcal C_1 \cap \mathcal C_{F_B}`. -/
@[expose] def equilibriumBearingSet {n d : ℕ} (G : Digraph (Fin n))
    (gDes : BearingVector G d) : Set (BearingVector G d) :=
  equilibriumBearingSetEq G gDes ∩ unitBearingSet G ∩ realizableBearingSet G

theorem equilibriumBearingSet_def {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d) :
    equilibriumBearingSet G gDes =
      equilibriumBearingSetEq G gDes ∩ unitBearingSet G ∩ realizableBearingSet G := rfl

@[simp, grind =]
theorem mem_equilibriumBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)}
    {gDes x : BearingVector G d} :
    x ∈ equilibriumBearingSet G gDes ↔
      x ∈ equilibriumBearingSetEq G gDes ∧ x ∈ unitBearingSet G ∧
        x ∈ realizableBearingSet G := by
  rw [equilibriumBearingSet_def, Set.mem_inter_iff, Set.mem_inter_iff, and_assoc]

/-- Fixed-leader equilibrium bearing set `\mathcal X^{\mathrm{fix}}(\mathcal G, pLead, gDes)`. -/
@[expose] def fixedLeaderEquilibriumBearingSet {n d : ℕ} (G : Digraph (Fin n))
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (gDes : BearingVector G d) : Set (BearingVector G d) :=
  equilibriumBearingSetEq G gDes ∩ unitBearingSet G ∩ fixedLeaderRealizableBearingSet G pLead

theorem fixedLeaderEquilibriumBearingSet_def {n d : ℕ} (G : Digraph (Fin n))
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) (gDes : BearingVector G d) :
    fixedLeaderEquilibriumBearingSet G pLead gDes =
      equilibriumBearingSetEq G gDes ∩ unitBearingSet G ∩
        fixedLeaderRealizableBearingSet G pLead := rfl

@[simp, grind =]
theorem mem_fixedLeaderEquilibriumBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)} {gDes x : BearingVector G d} :
    x ∈ fixedLeaderEquilibriumBearingSet G pLead gDes ↔
      x ∈ equilibriumBearingSetEq G gDes ∧ x ∈ unitBearingSet G ∧
        x ∈ fixedLeaderRealizableBearingSet G pLead := by
  rw [fixedLeaderEquilibriumBearingSet_def, Set.mem_inter_iff, Set.mem_inter_iff, and_assoc]

/-- Algebraic inverse-target bearing set `\mathcal Y_{eq}(\mathcal G, g)` of vectors `y`
satisfying `-\sum_{ij \in \mathcal E} P_{g_{ij}} y_{ij} = 0` at every agent `i`. -/
@[expose] def inverseTargetBearingSetEq {n d : ℕ} (G : Digraph (Fin n))
    (g : BearingVector G d) : Set (BearingVector G d) :=
  { y | ∀ i : Fin n,
    (- ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _)
      (fun h ↦ projOp (g ⟨(i, j), h⟩) (y ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 }

theorem inverseTargetBearingSetEq_def {n d : ℕ} (G : Digraph (Fin n)) (g : BearingVector G d) :
    inverseTargetBearingSetEq G g =
      { y | ∀ i : Fin n,
        (- ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (g ⟨(i, j), h⟩) (y ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 } := rfl

@[simp, grind =]
theorem mem_inverseTargetBearingSetEq_iff {n d : ℕ} {G : Digraph (Fin n)}
    {g y : BearingVector G d} :
    y ∈ inverseTargetBearingSetEq G g ↔
      ∀ i : Fin n,
        (- ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (g ⟨(i, j), h⟩) (y ⟨(i, j), h⟩)) (fun _ ↦ 0)) = 0 := .rfl

theorem mem_equilibriumBearingSetEq_iff_mem_inverseTargetBearingSetEq {n d : ℕ}
    {G : Digraph (Fin n)} {x y : BearingVector G d} :
    x ∈ equilibriumBearingSetEq G y ↔ y ∈ inverseTargetBearingSetEq G x := .rfl

/-- Realizable inverse-target bearing set `\mathcal Y(\mathcal G, g) = \mathcal Y_{eq} \cap
\mathcal C_1 \cap \mathcal C_{F_B}`. -/
@[expose] def inverseTargetBearingSet {n d : ℕ} (G : Digraph (Fin n))
    (g : BearingVector G d) : Set (BearingVector G d) :=
  inverseTargetBearingSetEq G g ∩ unitBearingSet G ∩ realizableBearingSet G

theorem inverseTargetBearingSet_def {n d : ℕ} (G : Digraph (Fin n)) (g : BearingVector G d) :
    inverseTargetBearingSet G g =
      inverseTargetBearingSetEq G g ∩ unitBearingSet G ∩ realizableBearingSet G := rfl

@[simp, grind =]
theorem mem_inverseTargetBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)}
    {g y : BearingVector G d} :
    y ∈ inverseTargetBearingSet G g ↔
      y ∈ inverseTargetBearingSetEq G g ∧ y ∈ unitBearingSet G ∧
        y ∈ realizableBearingSet G := by
  rw [inverseTargetBearingSet_def, Set.mem_inter_iff, Set.mem_inter_iff, and_assoc]

/-- Fixed-leader inverse-target bearing set `\mathcal Y^{\mathrm{fix}}(\mathcal G, pLead, g)`. -/
@[expose] def fixedLeaderInverseTargetBearingSet {n d : ℕ} (G : Digraph (Fin n))
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (g : BearingVector G d) : Set (BearingVector G d) :=
  inverseTargetBearingSetEq G g ∩ unitBearingSet G ∩ fixedLeaderRealizableBearingSet G pLead

theorem fixedLeaderInverseTargetBearingSet_def {n d : ℕ} (G : Digraph (Fin n))
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) (g : BearingVector G d) :
    fixedLeaderInverseTargetBearingSet G pLead g =
      inverseTargetBearingSetEq G g ∩ unitBearingSet G ∩
        fixedLeaderRealizableBearingSet G pLead := rfl

@[simp, grind =]
theorem mem_fixedLeaderInverseTargetBearingSet_iff {n d : ℕ} {G : Digraph (Fin n)}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)} {g y : BearingVector G d} :
    y ∈ fixedLeaderInverseTargetBearingSet G pLead g ↔
      y ∈ inverseTargetBearingSetEq G g ∧ y ∈ unitBearingSet G ∧
        y ∈ fixedLeaderRealizableBearingSet G pLead := by
  rw [fixedLeaderInverseTargetBearingSet_def, Set.mem_inter_iff, Set.mem_inter_iff, and_assoc]

/-- In `oneToManyGraph n` (`1 ≤ n`), membership in `inverseTargetBearingSetEq` reduces to the
single follower equation `\sum_{j < n - 1} P_{g_{nj}} y_{nj} = 0`. -/
theorem mem_inverseTargetBearingSetEq_oneToManyGraph_iff {n d : ℕ} (hn : 1 ≤ n)
    {g y : BearingVector (oneToManyGraph n) d} :
    y ∈ inverseTargetBearingSetEq (oneToManyGraph n) g ↔
      (∑ j : LeaderIdx n,
        projOp (g (oneToManyFollowerEdge hn j)) (y (oneToManyFollowerEdge hn j))) = 0 := by
  classical
  rw [mem_inverseTargetBearingSetEq_iff]
  constructor
  · intro h
    have hf := h (oneToManyFollower hn)
    rw [sum_oneToManyFollower hn, neg_eq_zero] at hf
    exact hf
  · intro hsum i
    by_cases hi : i.val = n - 1
    · have heq : i = oneToManyFollower hn := Fin.ext hi
      subst heq
      rw [sum_oneToManyFollower hn, neg_eq_zero]
      exact hsum
    · have hzero : ∀ j : Fin n,
          @dite _ ((oneToManyGraph n).Adj i j) (Classical.propDecidable _)
            (fun h' ↦ projOp (g ⟨(i, j), h'⟩) (y ⟨(i, j), h'⟩)) (fun _ ↦ 0) = 0 := fun j ↦
        dite_eq_right_iff.mpr fun h' ↦ (oneToManyGraph_not_adj_leader (by omega) j h').elim
      simp_rw [hzero]
      simp

/-- Lemma 1 (`tex/one-to-many.tex:94-102`): every realizable target bearing `gDes` lies in
`\mathcal X(\mathcal G, gDes)`. -/
theorem mem_equilibriumBearingSet_self {n d : ℕ} {G : Digraph (Fin n)}
    {gDes : BearingVector G d} (hg : IsRealizable G gDes) :
    gDes ∈ equilibriumBearingSet G gDes := by
  classical
  rw [mem_equilibriumBearingSet_iff]
  refine ⟨fun i ↦ ?_, fun e ↦ hg.norm_eq_one e, hg⟩
  have hzero : ∀ j : Fin n,
      @dite _ (G.Adj i j) (Classical.propDecidable _)
        (fun h ↦ projOp (gDes ⟨(i, j), h⟩) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0) = 0 := by
    intro j
    split_ifs with h
    · exact projOp_self _
    · rfl
  simp_rw [hzero]
  simp

/-- Lemma 1 (`tex/one-to-many.tex:94-102`): every realizable bearing `g` lies in
`\mathcal Y(\mathcal G, g)`. -/
theorem mem_inverseTargetBearingSet_self {n d : ℕ} {G : Digraph (Fin n)}
    {g : BearingVector G d} (hg : IsRealizable G g) :
    g ∈ inverseTargetBearingSet G g := by
  have h := mem_equilibriumBearingSet_self hg
  rw [mem_equilibriumBearingSet_iff] at h
  rw [mem_inverseTargetBearingSet_iff]
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_fixedLeaderEquilibriumBearingSet_self {n d : ℕ} {G : Digraph (Fin n)}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)} {gDes : BearingVector G d}
    (hg : gDes ∈ fixedLeaderRealizableBearingSet G pLead) :
    gDes ∈ fixedLeaderEquilibriumBearingSet G pLead gDes := by
  have h := mem_equilibriumBearingSet_self
    (fixedLeaderRealizableBearingSet_subset_realizableBearingSet G pLead hg)
  rw [mem_equilibriumBearingSet_iff] at h
  rw [mem_fixedLeaderEquilibriumBearingSet_iff]
  exact ⟨h.1, h.2.1, hg⟩

theorem mem_fixedLeaderInverseTargetBearingSet_self {n d : ℕ} {G : Digraph (Fin n)}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)} {g : BearingVector G d}
    (hg : g ∈ fixedLeaderRealizableBearingSet G pLead) :
    g ∈ fixedLeaderInverseTargetBearingSet G pLead g := by
  have h := mem_fixedLeaderEquilibriumBearingSet_self hg
  rw [mem_fixedLeaderEquilibriumBearingSet_iff] at h
  rw [mem_fixedLeaderInverseTargetBearingSet_iff]
  exact ⟨h.1, h.2.1, hg⟩

end EquilibriumAndInverseTargetSets

section BlockOrthogonalDecomposition

/-- Block row matrix `\tilde P = [P_{g_{n1}} \cdots P_{g_{n(n-1)}}]` of orthogonal projections
for the 1-to-many star graph. -/
@[expose] noncomputable def tildeP {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (LeaderIdx n × Fin d) ℝ :=
  Matrix.of fun α ⟨i, β⟩ ↦ projMatrix (g i) α β

theorem tildeP_def {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    tildeP g = Matrix.of fun α ⟨i, β⟩ ↦ projMatrix (g i) α β := rfl

@[simp]
theorem tildeP_apply {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (α : Fin d) (p : LeaderIdx n × Fin d) :
    tildeP g α p = projMatrix (g p.1) α p.2 := rfl

/-- Action of `\tilde P` on a flattened family of leader vectors `y`. -/
theorem tildeP_mulVec {n d : ℕ} (g y : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    tildeP g *ᵥ flattenVec y = (∑ i : LeaderIdx n, projOp (g i) (y i)).ofLp := by
  ext α
  simp only [Matrix.mulVec, dotProduct, tildeP_apply, Fintype.sum_prod_type,
    WithLp.ofLp_sum, Finset.sum_apply, projOp_def, Matrix.toLpLin_apply]
  rfl

/-- Block diagonal matrix `G = \mathrm{diag}(g_{ni})` mapping leader scalars `a` to
`i ↦ a_i • g_{ni}`. -/
@[expose] def blockBearingDiag {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    Matrix (LeaderIdx n × Fin d) (LeaderIdx n) ℝ :=
  Matrix.of fun ⟨i, α⟩ j ↦ if i = j then g i α else 0

theorem blockBearingDiag_def {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    blockBearingDiag g = Matrix.of fun ⟨i, α⟩ j ↦ if i = j then g i α else 0 := rfl

@[simp]
theorem blockBearingDiag_apply {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (p : LeaderIdx n × Fin d) (j : LeaderIdx n) :
    blockBearingDiag g p j = if p.1 = j then g p.1 p.2 else 0 := rfl

theorem blockBearingDiag_mulVec {n d : ℕ} (g : LeaderIdx n → EuclideanSpace ℝ (Fin d))
    (a : LeaderIdx n → ℝ) :
    blockBearingDiag g *ᵥ a = flattenVec (fun i ↦ a i • g i) := by
  ext ⟨i, α⟩
  simp only [Matrix.mulVec, dotProduct, blockBearingDiag_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change g i α * a i = (a i • g i) α
  simp [PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Linear combination of an orthogonal-complement frame `gPerp : Fin (d - 1) → ℝ^d` weighted by
`w : EuclideanSpace ℝ (Fin (d - 1))`. -/
@[expose] def orthoFrameMap {d : ℕ} (gPerp : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin (d - 1), w k • gPerp k

theorem orthoFrameMap_def {d : ℕ} (gPerp : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d - 1))) :
    orthoFrameMap gPerp w = ∑ k : Fin (d - 1), w k • gPerp k := rfl

@[simp]
theorem orthoFrameMap_apply {d : ℕ} (gPerp : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d - 1))) (α : Fin d) :
    orthoFrameMap gPerp w α = ∑ k : Fin (d - 1), w k * gPerp k α := by
  rw [orthoFrameMap_def, WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.smul_apply, smul_eq_mul]

/-- Block diagonal orthogonal-complement matrix `G^\perp = \mathrm{diag}(g_{ni}^\perp)`. -/
@[expose] def blockOrthoDiag {n d : ℕ}
    (gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (LeaderIdx n × Fin d) (LeaderIdx n × Fin (d - 1)) ℝ :=
  Matrix.of fun ⟨i, α⟩ ⟨j, k⟩ ↦ if i = j then gPerp i k α else 0

theorem blockOrthoDiag_def {n d : ℕ}
    (gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    blockOrthoDiag gPerp =
      Matrix.of fun ⟨i, α⟩ ⟨j, k⟩ ↦ if i = j then gPerp i k α else 0 := rfl

@[simp]
theorem blockOrthoDiag_apply {n d : ℕ}
    (gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (p : LeaderIdx n × Fin d) (q : LeaderIdx n × Fin (d - 1)) :
    blockOrthoDiag gPerp p q = if p.1 = q.1 then gPerp p.1 q.2 p.2 else 0 := rfl

theorem blockOrthoDiag_mulVec {n d : ℕ}
    (gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (w : LeaderIdx n → EuclideanSpace ℝ (Fin (d - 1))) :
    blockOrthoDiag gPerp *ᵥ flattenVec w =
      flattenVec (fun i ↦ orthoFrameMap (gPerp i) (w i)) := by
  ext ⟨i, α⟩
  simp only [Matrix.mulVec, dotProduct, blockOrthoDiag_apply, Fintype.sum_prod_type]
  have hrow : ∀ j : LeaderIdx n,
      (∑ k : Fin (d - 1), (if i = j then gPerp i k α else 0) * flattenVec w (j, k)) =
        if i = j then ∑ k : Fin (d - 1), w i k * gPerp i k α else 0 := fun j ↦ by
    split_ifs with hij
    · subst hij
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change gPerp i k α * w i k = w i k * gPerp i k α
      ring
    · simp
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change _ = orthoFrameMap (gPerp i) (w i) α
  rw [orthoFrameMap_apply]

/-- Lemma 3(i) (`tex/one-to-many.tex:144-151`): `\tilde P G = 0`. -/
theorem tildeP_mul_blockBearingDiag_eq_zero {n d : ℕ}
    (g : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    tildeP g * blockBearingDiag g = 0 := by
  ext α j
  simp only [Matrix.mul_apply, tildeP_apply, blockBearingDiag_apply, Fintype.sum_prod_type,
    Matrix.zero_apply]
  have hrow : ∀ i : LeaderIdx n,
      (∑ β : Fin d, projMatrix (g i) α β * if i = j then g i β else 0) =
        if i = j then (projMatrix (g i) *ᵥ (g i).ofLp) α else 0 := fun i ↦ by
    split_ifs with hij
    · rfl
    · simp
  simp_rw [hrow]
  simp [projMatrix_mulVec_self]

/-- Lemma 3(ii) (`tex/one-to-many.tex:144-151`):
`\tilde P G^\perp = [g_{n1}^\perp \cdots g_{n(n-1)}^\perp]`. -/
theorem tildeP_mul_blockOrthoDiag {n d : ℕ}
    {g : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (horth : ∀ (i : LeaderIdx n) (k : Fin (d - 1)), ⟪g i, gPerp i k⟫_ℝ = 0) :
    tildeP g * blockOrthoDiag gPerp =
      Matrix.of fun (α : Fin d) (q : LeaderIdx n × Fin (d - 1)) ↦ gPerp q.1 q.2 α := by
  ext α ⟨j, k⟩
  simp only [Matrix.mul_apply, tildeP_apply, blockOrthoDiag_apply, Fintype.sum_prod_type,
    Matrix.of_apply]
  have hrow : ∀ i : LeaderIdx n,
      (∑ β : Fin d, projMatrix (g i) α β * if i = j then gPerp i k β else 0) =
        if i = j then (projMatrix (g i) *ᵥ (gPerp i k).ofLp) α else 0 := fun i ↦ by
    split_ifs with hij
    · rfl
    · simp
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, projMatrix_mulVec]
  have hinner : ⟪unitVec (g j), gPerp j k⟫_ℝ = 0 := by
    rw [unitVec_def, inner_smul_left, RCLike.conj_to_real, horth j k, mul_zero]
  simp [hinner]

/-- Existence of an orthonormal complement frame `gPerp` for any family of unit vectors `g`. -/
theorem exists_orthonormal_orthogonal_frame {n d : ℕ}
    {g : LeaderIdx n → EuclideanSpace ℝ (Fin d)} (hg : ∀ i, ‖g i‖ = 1) :
    ∃ gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, Orthonormal ℝ (gPerp i)) ∧ (∀ i k, ⟪g i, gPerp i k⟫_ℝ = 0) := by
  have hex : ∀ i : LeaderIdx n, ∃ fi : Fin (d - 1) → EuclideanSpace ℝ (Fin d),
      Orthonormal ℝ fi ∧ ∀ k, ⟪g i, fi k⟫_ℝ = 0 := by
    intro i
    have hne : g i ≠ 0 := by
      intro h0
      have := hg i
      rw [h0, norm_zero] at this
      norm_num at this
    have hd1 : 1 ≤ d := by
      by_contra hlt
      have hd0 : d = 0 := by omega
      subst hd0
      exact hne (Subsingleton.elim _ _)
    have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
      ⟨by simp; omega⟩
    let b : OrthonormalBasis (Fin (d - 1)) ℝ (ℝ ∙ g i)ᗮ :=
      OrthonormalBasis.fromOrthogonalSpanSingleton (d - 1) hne
    refine ⟨fun k ↦ (b k : EuclideanSpace ℝ (Fin d)), ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro k₁ k₂
      change ⟪b k₁, b k₂⟫_ℝ = if k₁ = k₂ then 1 else 0
      exact orthonormal_iff_ite.mp b.orthonormal k₁ k₂
    · intro k
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' (ℝ ∙ g i) (b k)).mp (b k).2 (g i)
        (Submodule.subset_span (Set.mem_singleton (g i)))
  choose f hf using hex
  exact ⟨f, fun i ↦ (hf i).1, fun i k ↦ (hf i).2 k⟩

private noncomputable def unitAndPerpBasis {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {f : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hf : Orthonormal ℝ f)
    (horth : ∀ k, ⟪v, f k⟫_ℝ = 0) :
    OrthonormalBasis (Unit ⊕ Fin (d - 1)) ℝ (EuclideanSpace ℝ (Fin d)) := by
  let fam : Unit ⊕ Fin (d - 1) → EuclideanSpace ℝ (Fin d) := Sum.elim (fun _ ↦ v) f
  have hfam : Orthonormal ℝ fam := by
    rw [orthonormal_iff_ite]
    intro a b
    rcases a with ⟨⟩ | ka <;> rcases b with ⟨⟩ | kb
    · simp [fam, hv]
    · simp [fam, horth kb]
    · simp [fam, real_inner_comm, horth ka]
    · simp [fam, orthonormal_iff_ite.mp hf ka kb]
  have hcard : Fintype.card (Unit ⊕ Fin (d - 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp
    omega
  exact (basisOfOrthonormalOfCardEqFinrank hfam hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

/-- Orthogonal direct-sum decomposition of any vector `y` into `G a + G^\perp w`. -/
theorem exists_block_decomp {n d : ℕ}
    {g : LeaderIdx n → EuclideanSpace ℝ (Fin d)} (hg : ∀ i, ‖g i‖ = 1)
    {gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hortho : ∀ i, Orthonormal ℝ (gPerp i)) (horth : ∀ i k, ⟪g i, gPerp i k⟫_ℝ = 0)
    (y : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    ∃ (a : LeaderIdx n → ℝ) (w : LeaderIdx n → EuclideanSpace ℝ (Fin (d - 1))),
      (∀ i, y i = a i • g i + orthoFrameMap (gPerp i) (w i)) ∧
      flattenVec y = blockBearingDiag g *ᵥ a + blockOrthoDiag gPerp *ᵥ flattenVec w := by
  have hy_eq : ∀ i, y i = (⟪g i, y i⟫_ℝ : ℝ) • g i +
      orthoFrameMap (gPerp i) (WithLp.toLp 2 fun k ↦ (⟪gPerp i k, y i⟫_ℝ : ℝ)) := by
    intro i
    have hd1 : 1 ≤ d := by
      by_contra hlt
      have hd0 : d = 0 := by omega
      subst hd0
      have := hg i
      rw [Subsingleton.elim (g i) 0, norm_zero] at this
      norm_num at this
    let b := unitAndPerpBasis hd1 (hg i) (hortho i) (horth i)
    have hrepr := b.sum_repr' (y i)
    rw [Fintype.sum_sum_type] at hrepr
    have hb0 : ∀ u : Unit, b (Sum.inl u) = g i := fun _ ↦ by
      dsimp only [b, unitAndPerpBasis]
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      rfl
    have hb1 : ∀ k : Fin (d - 1), b (Sum.inr k) = gPerp i k := fun k ↦ by
      dsimp only [b, unitAndPerpBasis]
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      rfl
    simp only [Fintype.sum_unique, hb0, hb1] at hrepr
    rw [orthoFrameMap_def]
    exact hrepr.symm
  refine ⟨fun i ↦ (⟪g i, y i⟫_ℝ : ℝ),
    fun i ↦ WithLp.toLp 2 fun k ↦ (⟪gPerp i k, y i⟫_ℝ : ℝ), hy_eq, ?_⟩
  rw [blockBearingDiag_mulVec, blockOrthoDiag_mulVec]
  ext ⟨i, α⟩
  have hcomp : y i α = ((⟪g i, y i⟫_ℝ : ℝ) • g i +
      orthoFrameMap (gPerp i) (WithLp.toLp 2 fun k ↦ (⟪gPerp i k, y i⟫_ℝ : ℝ))) α :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (hy_eq i)
  exact hcomp

/-- Kernel characterization
`\tilde P y = 0 ↔ ∃ a w, y = G a + G^\perp w ∧ \tilde P (G^\perp w) = 0`. -/
theorem tildeP_mulVec_eq_zero_iff {n d : ℕ}
    {g : LeaderIdx n → EuclideanSpace ℝ (Fin d)} (hg : ∀ i, ‖g i‖ = 1)
    {gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hortho : ∀ i, Orthonormal ℝ (gPerp i)) (horth : ∀ i k, ⟪g i, gPerp i k⟫_ℝ = 0)
    (y : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    tildeP g *ᵥ flattenVec y = 0 ↔
      ∃ (a : LeaderIdx n → ℝ) (w : LeaderIdx n → EuclideanSpace ℝ (Fin (d - 1))),
        flattenVec y = blockBearingDiag g *ᵥ a + blockOrthoDiag gPerp *ᵥ flattenVec w ∧
        tildeP g *ᵥ (blockOrthoDiag gPerp *ᵥ flattenVec w) = 0 := by
  constructor
  · intro hy
    obtain ⟨a, w, _, hflat⟩ := exists_block_decomp hg hortho horth y
    refine ⟨a, w, hflat, ?_⟩
    have hzero : tildeP g *ᵥ (blockBearingDiag g *ᵥ a) = 0 := by
      rw [Matrix.mulVec_mulVec, tildeP_mul_blockBearingDiag_eq_zero, Matrix.zero_mulVec]
    rw [hflat, Matrix.mulVec_add, hzero, zero_add] at hy
    exact hy
  · rintro ⟨a, w, hflat, hw⟩
    have hzero : tildeP g *ᵥ (blockBearingDiag g *ᵥ a) = 0 := by
      rw [Matrix.mulVec_mulVec, tildeP_mul_blockBearingDiag_eq_zero, Matrix.zero_mulVec]
    rw [hflat, Matrix.mulVec_add, hzero, zero_add, hw]

/-- Pythagorean norm identity `‖a_i • g_{ni} + g_{ni}^\perp w_i‖^2 = a_i^2 + ‖w_i‖^2`. -/
theorem norm_sq_smul_add_orthoFrameMap {d : ℕ}
    {gi : EuclideanSpace ℝ (Fin d)} (hgi : ‖gi‖ = 1)
    {gPerp_i : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hortho : Orthonormal ℝ gPerp_i)
    (horth : ∀ k, ⟪gi, gPerp_i k⟫_ℝ = 0)
    (ai : ℝ) (wi : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖ai • gi + orthoFrameMap gPerp_i wi‖ ^ 2 = ai ^ 2 + ‖wi‖ ^ 2 := by
  have hinner0 : ⟪ai • gi, orthoFrameMap gPerp_i wi⟫_ℝ = 0 := by
    rw [orthoFrameMap_def, inner_smul_left, RCLike.conj_to_real, inner_sum]
    simp [inner_smul_right, horth]
  rw [norm_add_sq_real, hinner0, mul_zero, add_zero]
  have h1 : ‖ai • gi‖ ^ 2 = ai ^ 2 := by
    rw [norm_smul, hgi, mul_one, Real.norm_eq_abs, sq_abs]
  have h2 : ‖orthoFrameMap gPerp_i wi‖ ^ 2 = ‖wi‖ ^ 2 := by
    rw [orthoFrameMap_def, ← real_inner_self_eq_norm_sq, inner_sum]
    have hterm : ∀ k : Fin (d - 1),
        ⟪wi k • gPerp_i k, ∑ l : Fin (d - 1), wi l • gPerp_i l⟫_ℝ = wi k ^ 2 := fun k ↦ by
      rw [inner_sum]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        orthonormal_iff_ite.mp hortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sq]
    rw [Finset.sum_congr rfl fun k _ ↦ (real_inner_comm _ _).trans (hterm k),
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

end BlockOrthogonalDecomposition

section FixedLeaderUniqueness

/-- Core displacement inner-product argument of Lemma 4 (`tex/one-to-many.tex:204-209`):
if `p` and `pBar` share fixed leader positions (`pBar i = p i` for `i < n - 1`), neither collides
with the leaders, and `gBar = F_B(pBar) \in \mathcal Y_{eq}(oneToManyGraph n, F_B(p))`, then the
orthogonal-complement coordinates `w_i` vanish for all leaders `i < n - 1`. If in addition two
target bearings are non-parallel (as under Assumption 1), then `pBar_{n-1} = p_{n-1}` and
`a_i = 1` for all `i < n - 1`. -/
theorem fixedLeader_inverseTarget_orth_eq_zero {n d : ℕ} (hn : 1 ≤ n)
    {p pBar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hlead : ∀ i : LeaderIdx n, pBar i.1 = p i.1)
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hpBar : IsWellDefinedConfig (oneToManyGraph n) pBar)
    (heq : bearingFunction (oneToManyGraph n) pBar ∈
      inverseTargetBearingSetEq (oneToManyGraph n) (bearingFunction (oneToManyGraph n) p))
    {gPerp : LeaderIdx n → Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hortho : ∀ i, Orthonormal ℝ (gPerp i))
    (horth : ∀ i k, ⟪bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i),
      gPerp i k⟫_ℝ = 0)
    {a : LeaderIdx n → ℝ} {w : LeaderIdx n → EuclideanSpace ℝ (Fin (d - 1))}
    (hdecomp : ∀ i : LeaderIdx n,
      bearingFunction (oneToManyGraph n) pBar (oneToManyFollowerEdge hn i) =
        a i • bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i) +
          orthoFrameMap (gPerp i) (w i)) :
    (∀ i : LeaderIdx n, w i = 0) ∧
      ((∃ i j : LeaderIdx n, AreNonParallel
        (bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i))
        (bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn j))) →
        pBar (oneToManyFollower hn) = p (oneToManyFollower hn) ∧ ∀ i : LeaderIdx n, a i = 1) := by
  let g : LeaderIdx n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i)
  let gBar : LeaderIdx n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ bearingFunction (oneToManyGraph n) pBar (oneToManyFollowerEdge hn i)
  let u : LeaderIdx n → EuclideanSpace ℝ (Fin d) := fun i ↦ orthoFrameMap (gPerp i) (w i)
  have hproj_u : ∀ i : LeaderIdx n, projOp (g i) (gBar i) = u i := fun i ↦ by
    have hgi : g i = bearingVec (p (oneToManyFollower hn)) (p i.1) := rfl
    have hdi : gBar i = a i • g i + u i := hdecomp i
    rw [hdi, map_add, map_smul, hgi, bearingVec_def, projOp_self, smul_zero, zero_add]
    dsimp only [u]
    rw [projOp_apply, orthoFrameMap_def, inner_sum]
    have h0 : (∑ k : Fin (d - 1), ⟪unitVec (unitVec (p i.1 - p (oneToManyFollower hn))),
        w i k • gPerp i k⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : ⟪unitVec (p i.1 - p (oneToManyFollower hn)), gPerp i k⟫_ℝ = 0 := horth i k
      rw [unitVec_unitVec, inner_smul_right, hk0, mul_zero]
    rw [h0, zero_smul, sub_zero]
  have hsum_u : ∑ i : LeaderIdx n, u i = 0 := by
    rw [mem_inverseTargetBearingSetEq_oneToManyGraph_iff hn] at heq
    change ∑ i : LeaderIdx n, projOp (g i) (gBar i) = 0 at heq
    simpa only [hproj_u] using heq
  let z : EuclideanSpace ℝ (Fin d) := p (oneToManyFollower hn) - pBar (oneToManyFollower hn)
  have hz_eq : ∀ i : LeaderIdx n,
      z = (dist (pBar (oneToManyFollower hn)) (p i.1) * a i -
        dist (p (oneToManyFollower hn)) (p i.1)) • g i +
        dist (pBar (oneToManyFollower hn)) (p i.1) • u i := fun i ↦ by
    have hp_i : p i.1 - p (oneToManyFollower hn) =
        dist (p (oneToManyFollower hn)) (p i.1) • g i :=
      sub_eq_dist_smul_bearingVec _ _
    have hpBar_i : p i.1 - pBar (oneToManyFollower hn) =
        dist (pBar (oneToManyFollower hn)) (p i.1) • gBar i := by
      rw [← hlead i]
      exact sub_eq_dist_smul_bearingVec (pBar (oneToManyFollower hn)) (pBar i.1)
    have hdi : gBar i = a i • g i + u i := hdecomp i
    calc z = (p i.1 - pBar (oneToManyFollower hn)) - (p i.1 - p (oneToManyFollower hn)) := by
          dsimp only [z]; abel
      _ = dist (pBar (oneToManyFollower hn)) (p i.1) • gBar i -
            dist (p (oneToManyFollower hn)) (p i.1) • g i := by rw [hpBar_i, hp_i]
      _ = dist (pBar (oneToManyFollower hn)) (p i.1) • (a i • g i + u i) -
            dist (p (oneToManyFollower hn)) (p i.1) • g i := by rw [hdi]
      _ = (dist (pBar (oneToManyFollower hn)) (p i.1) * a i -
            dist (p (oneToManyFollower hn)) (p i.1)) • g i +
            dist (pBar (oneToManyFollower hn)) (p i.1) • u i := by module
  have hinner_zu : ∀ i : LeaderIdx n,
      ⟪z, u i⟫_ℝ = dist (pBar (oneToManyFollower hn)) (p i.1) * ‖u i‖ ^ 2 := fun i ↦ by
    have hgu : ⟪g i, u i⟫_ℝ = 0 := by
      dsimp only [u]
      rw [orthoFrameMap_def, inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [inner_smul_right, horth i k, mul_zero]
    rw [hz_eq i, inner_add_left, inner_smul_left, RCLike.conj_to_real, hgu, mul_zero, zero_add,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hsum_nn : ∑ i : LeaderIdx n,
      dist (pBar (oneToManyFollower hn)) (p i.1) * ‖u i‖ ^ 2 = 0 := by
    simp_rw [← hinner_zu, ← inner_sum, hsum_u, inner_zero_right]
  have hu0 : ∀ i : LeaderIdx n, u i = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg dist_nonneg (sq_nonneg _)).mp hsum_nn
    intro i
    have hd_pos : 0 < dist (pBar (oneToManyFollower hn)) (p i.1) := by
      rw [dist_pos, ← hlead i]
      exact hpBar (oneToManyFollowerEdge hn i).2
    have hnorm0 : ‖u i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left hd_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hw0 : ∀ i : LeaderIdx n, w i = 0 := by
    intro i
    ext k
    have hinner_k : ⟪gPerp i k, u i⟫_ℝ = 0 := by rw [hu0 i, inner_zero_right]
    dsimp only [u] at hinner_k
    rw [orthoFrameMap_def, inner_sum] at hinner_k
    have hterm : ∀ l : Fin (d - 1),
        ⟪gPerp i k, w i l • gPerp i l⟫_ℝ = if k = l then w i l else 0 := fun l ↦ by
      rw [inner_smul_right, orthonormal_iff_ite.mp (hortho i) k l]
      split_ifs <;> ring
    simp_rw [hterm] at hinner_k
    simpa using hinner_k
  refine ⟨hw0, ?_⟩
  rintro ⟨i, j, hnp⟩
  have hzi : z = (dist (pBar (oneToManyFollower hn)) (p i.1) * a i -
      dist (p (oneToManyFollower hn)) (p i.1)) • g i := by
    simpa [hu0 i] using hz_eq i
  have hzj : z = (dist (pBar (oneToManyFollower hn)) (p j.1) * a j -
      dist (p (oneToManyFollower hn)) (p j.1)) • g j := by
    simpa [hu0 j] using hz_eq j
  have hz0 : z = 0 := by
    by_contra hzne
    have hcj : dist (pBar (oneToManyFollower hn)) (p j.1) * a j -
        dist (p (oneToManyFollower hn)) (p j.1) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hzj
      exact hzne hzj
    have hpar : g j =
        ((dist (pBar (oneToManyFollower hn)) (p j.1) * a j -
          dist (p (oneToManyFollower hn)) (p j.1))⁻¹ *
          (dist (pBar (oneToManyFollower hn)) (p i.1) * a i -
          dist (p (oneToManyFollower hn)) (p i.1))) • g i := by
      calc g j = (dist (pBar (oneToManyFollower hn)) (p j.1) * a j -
              dist (p (oneToManyFollower hn)) (p j.1))⁻¹ • z := by
            rw [hzj, inv_smul_smul₀ hcj]
        _ = _ := by rw [hzi, smul_smul]
    exact hnp.2.2 _ hpar
  have hpBar_fn : pBar (oneToManyFollower hn) = p (oneToManyFollower hn) :=
    (sub_eq_zero.mp hz0).symm
  refine ⟨hpBar_fn, fun k ↦ ?_⟩
  have hgk : gBar k = g k := by
    dsimp only [gBar, g]
    rw [bearingFunction_apply, bearingFunction_apply, oneToManyFollowerEdge_def, hlead k, hpBar_fn]
  have hak : a k • g k = (1 : ℝ) • g k := by
    have hk : gBar k = a k • g k + u k := hdecomp k
    rw [hgk, hu0 k, add_zero] at hk
    exact hk.symm.trans (one_smul ℝ (g k)).symm
  have hgk_ne : g k ≠ 0 := bearingVec_ne_zero (hp (oneToManyFollowerEdge hn k).2)
  exact smul_left_injective ℝ hgk_ne hak

/-- Lemma 4 (`tex/one-to-many.tex:204-209`): under Assumption 1, the fixed-leader inverse-target
bearing set is a singleton `\mathcal Y^{\mathrm{fix}}(oneToManyGraph n, pLead, g) = {g}`. -/
theorem fixedLeaderInverseTargetBearingSet_eq_singleton {n d : ℕ}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {g : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption g)
    (hg : g ∈ fixedLeaderRealizableBearingSet (oneToManyGraph n) pLead) :
    fixedLeaderInverseTargetBearingSet (oneToManyGraph n) pLead g = {g} := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  ext gBar
  rw [Set.mem_singleton_iff]
  constructor
  · intro hgBar
    rw [mem_fixedLeaderInverseTargetBearingSet_iff] at hgBar
    obtain ⟨p, hpLead, hp, hbp⟩ := hg
    obtain ⟨pBar, hpBarLead, hpBar, hbpBar⟩ := hgBar.2.2
    let gFam : LeaderIdx n → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ g (oneToManyFollowerEdge hn i)
    have hgNorm : ∀ i : LeaderIdx n, ‖gFam i‖ = 1 := fun i ↦
      hasp.isRealizable.norm_eq_one (oneToManyFollowerEdge hn i)
    obtain ⟨gPerp, hortho, horth⟩ := exists_orthonormal_orthogonal_frame hgNorm
    let yFam : LeaderIdx n → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ gBar (oneToManyFollowerEdge hn i)
    obtain ⟨a, w, hdecomp, _⟩ := exists_block_decomp hgNorm hortho horth yFam
    have hhorth' : ∀ i k,
        ⟪bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i), gPerp i k⟫_ℝ = 0 := by
      intro i k
      rw [hbp]
      exact horth i k
    have hdecomp' : ∀ i : LeaderIdx n,
        bearingFunction (oneToManyGraph n) pBar (oneToManyFollowerEdge hn i) =
          a i • bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i) +
            orthoFrameMap (gPerp i) (w i) := by
      intro i
      rw [hbp, hbpBar]
      exact hdecomp i
    have hnp : ∃ i j : LeaderIdx n, AreNonParallel
        (bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn i))
        (bearingFunction (oneToManyGraph n) p (oneToManyFollowerEdge hn j)) := by
      refine ⟨⟨⟨0, by omega⟩, by dsimp; omega⟩, ⟨⟨1, by omega⟩, by dsimp; omega⟩, ?_⟩
      rw [hbp]
      refine hasp.areNonParallel_bearing fun heq ↦ ?_
      have := congrArg (fun x : LeaderIdx n ↦ x.1.1) heq
      dsimp at this
      omega
    have heq' : bearingFunction (oneToManyGraph n) pBar ∈
        inverseTargetBearingSetEq (oneToManyGraph n) (bearingFunction (oneToManyGraph n) p) := by
      rw [hbp, hbpBar]
      exact hgBar.1
    have hpBar_fn := ((fixedLeader_inverseTarget_orth_eq_zero hn
      (fun i ↦ (hpBarLead i).trans (hpLead i).symm) hp hpBar heq'
      hortho hhorth' hdecomp').2 hnp).1
    have hp_eq : pBar = p := by
      funext k
      by_cases hk : k.val < n - 1
      · exact (hpBarLead ⟨k, hk⟩).trans (hpLead ⟨k, hk⟩).symm
      · have hfn : k = oneToManyFollower hn := Fin.ext (by dsimp [oneToManyFollower]; omega)
        subst hfn
        exact hpBar_fn
    rw [← hbpBar, hp_eq, hbp]
  · rintro rfl
    exact mem_fixedLeaderInverseTargetBearingSet_self hg

/-- Lemma 2 (`tex/one-to-many.tex:110-112`): if
`\mathcal Y^{\mathrm{fix}}(\mathcal G, pLead, \bar g) = {\bar g}` for every fixed-leader
realizable `\bar g`, then `\mathcal X^{\mathrm{fix}}(\mathcal G, pLead, gDes) = {gDes}`. -/
theorem fixedLeaderEquilibriumBearingSet_eq_singleton {n d : ℕ} {G : Digraph (Fin n)}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)} {gDes : BearingVector G d}
    (hgDes : gDes ∈ fixedLeaderRealizableBearingSet G pLead)
    (hY : ∀ gBar ∈ fixedLeaderRealizableBearingSet G pLead,
      fixedLeaderInverseTargetBearingSet G pLead gBar = {gBar}) :
    fixedLeaderEquilibriumBearingSet G pLead gDes = {gDes} := by
  ext gBar
  rw [Set.mem_singleton_iff]
  constructor
  · intro hgBar
    rw [mem_fixedLeaderEquilibriumBearingSet_iff] at hgBar
    have hgDes_in : gDes ∈ fixedLeaderInverseTargetBearingSet G pLead gBar := by
      rw [mem_fixedLeaderInverseTargetBearingSet_iff]
      exact ⟨hgBar.1, realizableBearingSet_subset_unitBearingSet G
        (fixedLeaderRealizableBearingSet_subset_realizableBearingSet G pLead hgDes), hgDes⟩
    rw [hY gBar hgBar.2.2, Set.mem_singleton_iff] at hgDes_in
    exact hgDes_in.symm
  · rintro rfl
    exact mem_fixedLeaderEquilibriumBearingSet_self hgDes

end FixedLeaderUniqueness

section EquilibriumPositionAndSymmetry

/-- Unique follower equilibrium position
`p_n^* = (\sum_{j < n-1} P_{gDes_{nj}})^{-1} (\sum_{j < n-1} P_{gDes_{nj}} p_j)`
for the 1-to-many star graph (Eq. (23), `tex/one-to-many.tex:269`). -/
@[expose] noncomputable def oneToManyEquilibriumPos {n d : ℕ} (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    ((∑ j : LeaderIdx n, projMatrix (gDes (oneToManyFollowerEdge hn j)))⁻¹ *ᵥ
      (∑ j : LeaderIdx n, projOp (gDes (oneToManyFollowerEdge hn j)) (pLead j)).ofLp)

theorem oneToManyEquilibriumPos_def {n d : ℕ} (hn : 1 ≤ n)
    (gDes : BearingVector (oneToManyGraph n) d)
    (pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)) :
    oneToManyEquilibriumPos hn gDes pLead =
      WithLp.toLp 2
        ((∑ j : LeaderIdx n, projMatrix (gDes (oneToManyFollowerEdge hn j)))⁻¹ *ᵥ
          (∑ j : LeaderIdx n, projOp (gDes (oneToManyFollowerEdge hn j)) (pLead j)).ofLp) := rfl

/-- Under Assumption 1, `\sum_{j < n-1} P_{gDes_{nj}}` is invertible
(Lemma 5, `tex/one-to-many.tex:276-278`). -/
theorem isUnit_sum_projMatrix_oneToManyGraph {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes) :
    IsUnit (∑ j : LeaderIdx n,
      projMatrix (gDes (oneToManyFollowerEdge (by have := hasp.three_le; omega) j))) := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  have hsum : (∑ j : LeaderIdx n, projMatrix (gDes (oneToManyFollowerEdge hn j))) =
      ∑ j ∈ (Finset.univ : Finset (LeaderIdx n)),
        (1 : ℝ) • projMatrix (gDes (oneToManyFollowerEdge hn j)) := by
    simp
  rw [hsum]
  refine isUnit_sum_projMatrix_of_exists_areNonParallel Finset.univ (fun _ _ ↦ zero_lt_one)
    (fun j ↦ gDes (oneToManyFollowerEdge hn j)) ?_
  refine ⟨⟨⟨0, by omega⟩, by dsimp; omega⟩, Finset.mem_univ _,
    ⟨⟨1, by omega⟩, by dsimp; omega⟩, Finset.mem_univ _, ?_⟩
  refine hasp.areNonParallel_bearing fun heq ↦ ?_
  have := congrArg (fun x : LeaderIdx n ↦ x.1.1) heq
  dsimp at this
  omega

/-- Proposition 1 (`tex/one-to-many.tex:267-274`): if `p` realizes `gDes` with leader positions
`pLead`, then `oneToManyEquilibriumPos` equals the follower position `p (n - 1)`. -/
theorem oneToManyEquilibriumPos_eq_of_realizes {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j) :
    oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead =
      p (oneToManyFollower (by have := hasp.three_le; omega)) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  let fn := oneToManyFollower hn
  have hterm : ∀ j : LeaderIdx n,
      projOp (gDes (oneToManyFollowerEdge hn j)) (p fn) =
        projOp (gDes (oneToManyFollowerEdge hn j)) (pLead j) := fun j ↦ by
    have hgf : gDes (oneToManyFollowerEdge hn j) = bearingVec (p fn) (p j.1) := by
      rw [← hbp]
      rfl
    have h0 : projOp (gDes (oneToManyFollowerEdge hn j)) (p j.1 - p fn) = 0 := by
      rw [hgf, bearingVec_def, projOp_def, projMatrix_unitVec, ← projOp_def, projOp_self]
    rw [map_sub, sub_eq_zero, hlead j] at h0
    exact h0.symm
  have hsum : (∑ j : LeaderIdx n, projMatrix (gDes (oneToManyFollowerEdge hn j))) *ᵥ (p fn).ofLp =
      (∑ j : LeaderIdx n, projOp (gDes (oneToManyFollowerEdge hn j)) (pLead j)).ofLp := by
    have hvec : (∑ j : LeaderIdx n, projOp (gDes (oneToManyFollowerEdge hn j)) (p fn)).ofLp =
        (∑ j : LeaderIdx n, projOp (gDes (oneToManyFollowerEdge hn j)) (pLead j)).ofLp := by
      simp_rw [hterm]
    rw [← hvec, WithLp.ofLp_sum, Matrix.sum_mulVec]
    rfl
  let M : Matrix (Fin d) (Fin d) ℝ :=
    ∑ j : LeaderIdx n, projMatrix (gDes (oneToManyFollowerEdge hn j))
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_sum_projMatrix_oneToManyGraph hasp)
  apply WithLp.ofLp_injective 2
  rw [oneToManyEquilibriumPos_def]
  change M⁻¹ *ᵥ (∑ j : LeaderIdx n, projOp (gDes (oneToManyFollowerEdge hn j)) (pLead j)).ofLp =
    (p fn).ofLp
  rw [← hsum, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- The configuration placing leaders at `pLead` and the follower at `oneToManyEquilibriumPos` is
an equilibrium of the 1-to-many BOFC dynamics (Proposition 1, `tex/one-to-many.tex:267-274`). -/
theorem bofcAgentVel_oneToManyEquilibriumPos_eq_zero {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hqLead : ∀ j : LeaderIdx n, q j.1 = pLead j)
    (hqFn : q (oneToManyFollower (by have := hasp.three_le; omega)) =
      oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead) :
    ∀ i : Fin n, bofcAgentVel (oneToManyGraph n) gDes q i = 0 := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  have hqp : q = p := by
    funext k
    by_cases hk : k.val < n - 1
    · exact (hqLead ⟨k, hk⟩).trans (hlead ⟨k, hk⟩).symm
    · have hfn : k = oneToManyFollower hn := Fin.ext (by dsimp [oneToManyFollower]; omega)
      subst hfn
      exact hqFn.trans (oneToManyEquilibriumPos_eq_of_realizes hasp hbp hlead)
  subst q
  intro i
  rw [bofcAgentVel_oneToManyGraph hn]
  split_ifs with hi
  · rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hgf : gDes (oneToManyFollowerEdge hn j) =
        bearingVec (p (oneToManyFollower hn)) (p j.1) := by
      rw [← hbp]
      rfl
    rw [hgf, bearingVec_def, projOp_unitVec]
  · rfl

/-- Uniqueness of the collision-free equilibrium position for fixed leaders `pLead`
(Proposition 1, `tex/one-to-many.tex:267-274`). -/
theorem eq_oneToManyEquilibriumPos_of_bofcAgentVel_eq_zero {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hp : IsWellDefinedConfig (oneToManyGraph n) p)
    (hbp : bearingFunction (oneToManyGraph n) p = gDes)
    (hlead : ∀ j : LeaderIdx n, p j.1 = pLead j)
    {q : Fin n → EuclideanSpace ℝ (Fin d)}
    (hqLead : ∀ j : LeaderIdx n, q j.1 = pLead j)
    (hvel : bofcAgentVel (oneToManyGraph n) gDes q
      (oneToManyFollower (by have := hasp.three_le; omega)) = 0) :
    q (oneToManyFollower (by have := hasp.three_le; omega)) =
      oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLead := by
  have h3 := hasp.three_le
  have hn : 1 ≤ n := by omega
  let fn := oneToManyFollower hn
  rw [oneToManyEquilibriumPos_eq_of_realizes hasp hbp hlead]
  rw [bofcAgentVel_oneToManyGraph_follower hn, neg_eq_zero] at hvel
  change ∑ j : LeaderIdx n, projOp (q j.1 - q fn) (gDes (oneToManyFollowerEdge hn j)) = 0 at hvel
  let dVec : LeaderIdx n → ℝ := fun j ↦ dist (p fn) (p j.1)
  have hd_pos : ∀ j : LeaderIdx n, 0 < dVec j := fun j ↦
    dist_pos.mpr (hp (oneToManyFollowerEdge hn j).2)
  have hterm : ∀ j : LeaderIdx n,
      projOp (q j.1 - q fn) (gDes (oneToManyFollowerEdge hn j)) =
        (dVec j)⁻¹ • projOp (q j.1 - q fn) (q fn - p fn) := fun j ↦ by
    have hsplit : p j.1 - p fn = (q j.1 - q fn) + (q fn - p fn) := by
      rw [hqLead j, hlead j]
      abel
    have hgf : gDes (oneToManyFollowerEdge hn j) = bearingVec (p fn) (p j.1) := by
      rw [← hbp]
      rfl
    have hbearing : p j.1 - p fn = dVec j • gDes (oneToManyFollowerEdge hn j) := by
      rw [hgf]
      exact sub_eq_dist_smul_bearingVec (p fn) (p j.1)
    have hg_eq : gDes (oneToManyFollowerEdge hn j) = (dVec j)⁻¹ • (p j.1 - p fn) := by
      rw [hbearing, smul_smul, inv_mul_cancel₀ (hd_pos j).ne', one_smul]
    rw [hg_eq, map_smul, hsplit, map_add, projOp_self, zero_add]
  simp_rw [hterm] at hvel
  have hinner_sum : ∑ j : LeaderIdx n,
      (dVec j)⁻¹ * ‖projOp (q j.1 - q fn) (q fn - p fn)‖ ^ 2 = 0 := by
    have h0 : ⟪q fn - p fn, ∑ j : LeaderIdx n,
        (dVec j)⁻¹ • projOp (q j.1 - q fn) (q fn - p fn)⟫_ℝ = 0 := by
      rw [hvel, inner_zero_right]
    rw [inner_sum] at h0
    have hterm_inner : ∀ j : LeaderIdx n,
        ⟪q fn - p fn, (dVec j)⁻¹ • projOp (q j.1 - q fn) (q fn - p fn)⟫_ℝ =
          (dVec j)⁻¹ * ‖projOp (q j.1 - q fn) (q fn - p fn)‖ ^ 2 := fun j ↦ by
      rw [inner_smul_right, ← dotProduct_projMatrix_mulVec_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, projOp_def,
        Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp_rw [hterm_inner] at h0
    exact h0
  have hproj0 : ∀ j : LeaderIdx n, projOp (q j.1 - q fn) (q fn - p fn) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (hd_pos j).le) (sq_nonneg _)).mp hinner_sum
    intro j
    have hnorm0 : ‖projOp (q j.1 - q fn) (q fn - p fn)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_left (inv_ne_zero (hd_pos j).ne')
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  by_contra hq_ne
  have hdiff_ne : q fn - p fn ≠ 0 := sub_ne_zero.mpr hq_ne
  choose c hc using fun j : LeaderIdx n ↦ projOp_eq_zero_iff.mp (hproj0 j)
  have hpar_all : ∀ j : LeaderIdx n,
      p j.1 - p fn = ((c j)⁻¹ + 1) • (q fn - p fn) := fun j ↦ by
    have hcj : c j ≠ 0 := by
      intro hcj0
      have h0 := hc j
      rw [hcj0, zero_smul] at h0
      exact hdiff_ne h0
    have hqj : q j.1 - q fn = (c j)⁻¹ • (q fn - p fn) := by
      rw [hc j, inv_smul_smul₀ hcj]
    calc p j.1 - p fn = (q j.1 - q fn) + (q fn - p fn) := by
          rw [hqLead j, hlead j]; abel
      _ = (c j)⁻¹ • (q fn - p fn) + (1 : ℝ) • (q fn - p fn) := by rw [hqj, one_smul]
      _ = ((c j)⁻¹ + 1) • (q fn - p fn) := by rw [add_smul]
  let i₀ : LeaderIdx n := ⟨⟨0, by omega⟩, by dsimp; omega⟩
  let i₁ : LeaderIdx n := ⟨⟨1, by omega⟩, by dsimp; omega⟩
  have hnp : AreNonParallel
      (gDes (oneToManyFollowerEdge hn i₀)) (gDes (oneToManyFollowerEdge hn i₁)) := by
    refine hasp.areNonParallel_bearing fun heq ↦ ?_
    have := congrArg (fun x : LeaderIdx n ↦ x.1.1) heq
    dsimp only [i₀, i₁] at this
    omega
  have hgi0 : gDes (oneToManyFollowerEdge hn i₀) =
      (dVec i₀)⁻¹ • (p i₀.1 - p fn) := by
    have hgf : gDes (oneToManyFollowerEdge hn i₀) = bearingVec (p fn) (p i₀.1) := by
      rw [← hbp]
      rfl
    dsimp only [dVec]
    rw [hgf, bearingVec_def, unitVec_def, dist_comm, dist_eq_norm]
  have hgi1 : gDes (oneToManyFollowerEdge hn i₁) =
      (dVec i₁)⁻¹ • (p i₁.1 - p fn) := by
    have hgf : gDes (oneToManyFollowerEdge hn i₁) = bearingVec (p fn) (p i₁.1) := by
      rw [← hbp]
      rfl
    dsimp only [dVec]
    rw [hgf, bearingVec_def, unitVec_def, dist_comm, dist_eq_norm]
  have hcol0 : gDes (oneToManyFollowerEdge hn i₀) =
      ((dVec i₀)⁻¹ * ((c i₀)⁻¹ + 1)) • (q fn - p fn) := by
    rw [hgi0, hpar_all i₀, smul_smul]
  have hcol1 : gDes (oneToManyFollowerEdge hn i₁) =
      ((dVec i₁)⁻¹ * ((c i₁)⁻¹ + 1)) • (q fn - p fn) := by
    rw [hgi1, hpar_all i₁, smul_smul]
  have hk0 : (dVec i₀)⁻¹ * ((c i₀)⁻¹ + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hcol0
    exact hnp.1 hcol0
  exact hnp.2.2 (((dVec i₁)⁻¹ * ((c i₁)⁻¹ + 1)) * ((dVec i₀)⁻¹ * ((c i₀)⁻¹ + 1))⁻¹)
    (by rw [hcol0, hcol1, smul_smul, mul_assoc, inv_mul_cancel₀ hk0, mul_one])

/-- Fixed-leader equilibrium bearing set is a singleton `\mathcal X^{\mathrm{fix}}(oneToManyGraph n,
pLead, gDes) = {gDes}` under Assumption 1. -/
theorem fixedLeaderEquilibriumBearingSet_oneToManyGraph_eq_singleton {n d : ℕ}
    {pLead : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    (hgDes : gDes ∈ fixedLeaderRealizableBearingSet (oneToManyGraph n) pLead) :
    fixedLeaderEquilibriumBearingSet (oneToManyGraph n) pLead gDes = {gDes} := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  obtain ⟨p, hpLead, hp, hbp⟩ := hgDes
  ext gBar
  rw [Set.mem_singleton_iff]
  constructor
  · intro hgBar
    rw [mem_fixedLeaderEquilibriumBearingSet_iff] at hgBar
    obtain ⟨q, hqLead, _, hbq⟩ := hgBar.2.2
    have hvel : bofcAgentVel (oneToManyGraph n) gDes q (oneToManyFollower hn) = 0 := by
      rw [bofcAgentVel_oneToManyGraph_follower hn, neg_eq_zero]
      have hf := hgBar.1 (oneToManyFollower hn)
      rw [sum_oneToManyFollower hn, neg_eq_zero] at hf
      have hproj_eq : ∀ j : LeaderIdx n,
          projOp (q j.1 - q (oneToManyFollower hn)) (gDes (oneToManyFollowerEdge hn j)) =
            projOp (gBar (oneToManyFollowerEdge hn j)) (gDes (oneToManyFollowerEdge hn j)) :=
        fun j ↦ by
          have hgf : gBar (oneToManyFollowerEdge hn j) =
              bearingVec (q (oneToManyFollower hn)) (q j.1) := by
            rw [← hbq]
            rfl
          nth_rw 2 [projOp_def]
          rw [hgf, bearingVec_def, projMatrix_unitVec]
          rfl
      simp_rw [hproj_eq]
      exact hf
    have hqFn := eq_oneToManyEquilibriumPos_of_bofcAgentVel_eq_zero hasp hp hbp hpLead hqLead hvel
    have hpFn := oneToManyEquilibriumPos_eq_of_realizes hasp hbp hpLead
    have hqp : q = p := by
      funext k
      by_cases hk : k.val < n - 1
      · exact (hqLead ⟨k, hk⟩).trans (hpLead ⟨k, hk⟩).symm
      · have hfn : k = oneToManyFollower hn := Fin.ext (by dsimp [oneToManyFollower]; omega)
        subst hfn
        exact hqFn.trans hpFn
    rw [← hbq, hqp, hbp]
  · rintro rfl
    exact mem_fixedLeaderEquilibriumBearingSet_self ⟨p, hpLead, hp, hbp⟩

/-- Definition 3 (`tex/Lemma-for-symmetric-IC.tex:4-7`): two configurations `p` and `q` are
symmetric with respect to `c` if `p i - c = c - q i` for every agent `i`. -/
@[expose] def AreSymmetricConfigs {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (p q : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n, p i - c = c - q i

theorem areSymmetricConfigs_def {n d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (p q : Fin n → EuclideanSpace ℝ (Fin d)) :
    AreSymmetricConfigs c p q = ∀ i : Fin n, p i - c = c - q i := rfl

@[simp, grind =]
theorem areSymmetricConfigs_iff {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {p q : Fin n → EuclideanSpace ℝ (Fin d)} :
    AreSymmetricConfigs c p q ↔ ∀ i : Fin n, p i - c = c - q i := .rfl

theorem AreSymmetricConfigs.sub_eq_neg_sub {n d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {p q : Fin n → EuclideanSpace ℝ (Fin d)} (hsym : AreSymmetricConfigs c p q) (i j : Fin n) :
    q j - q i = -(p j - p i) := by
  have hi := hsym i
  have hj := hsym j
  have hdiff : (p j - c) - (p i - c) = (c - q j) - (c - q i) := by rw [hj, hi]
  calc q j - q i = -((c - q j) - (c - q i)) := by abel
    _ = -((p j - c) - (p i - c)) := by rw [hdiff]
    _ = -(p j - p i) := by abel

/-- Proposition 2 (`tex/Lemma-for-symmetric-IC.tex:9-11`): if `p` and `q` are symmetric with
respect to `c` and `p` realizes `g`, then `q` is well-defined and realizes `-g`. -/
theorem AreSymmetricConfigs.bearingFunction_eq_neg {n d : ℕ} {G : Digraph (Fin n)}
    {c : EuclideanSpace ℝ (Fin d)} {p q : Fin n → EuclideanSpace ℝ (Fin d)}
    {g : BearingVector G d} (hsym : AreSymmetricConfigs c p q)
    (hp : IsWellDefinedConfig G p) (hbp : bearingFunction G p = g) :
    IsWellDefinedConfig G q ∧ bearingFunction G q = -g := by
  refine ⟨fun i j hij hqij ↦ hp hij ?_, ?_⟩
  · have hdiff := hsym.sub_eq_neg_sub i j
    rw [hqij, sub_self, eq_comm, neg_eq_zero, sub_eq_zero] at hdiff
    exact hdiff.symm
  · funext e
    rw [Pi.neg_apply, ← hbp, bearingFunction_apply, bearingFunction_apply, bearingVec_def,
      bearingVec_def, hsym.sub_eq_neg_sub e.1.1 e.1.2, unitVec_neg]

/-- Algebraic equilibrium uniqueness of Lemma 6 (`tex/special-1-to-many.tex:8-14`): when leader
initial positions `pLeadBar` come from a configuration `pBar` realizing `-gDes`, the anti-target
follower position `p_n^* = (\sum_{j < n-1} P_{gDes_{nj}})^{-1} (\sum_{j < n-1} P_{gDes_{nj}}
\bar p_j)` equals `pBar_{n-1}` and is the unique collision-free equilibrium of the 1-to-many BOFC
dynamics. -/
theorem oneToManyUnstableEquilibriumPos_unique {n d : ℕ}
    {gDes : BearingVector (oneToManyGraph n) d} (hasp : IsOneToManyAssumption gDes)
    {pLeadBar : LeaderIdx n → EuclideanSpace ℝ (Fin d)}
    {pBar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hpBar : IsWellDefinedConfig (oneToManyGraph n) pBar)
    (hbpBar : bearingFunction (oneToManyGraph n) pBar = -gDes)
    (hleadBar : ∀ j : LeaderIdx n, pBar j.1 = pLeadBar j) :
    pBar (oneToManyFollower (by have := hasp.three_le; omega)) =
      oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLeadBar ∧
    (∀ i : Fin n, bofcAgentVel (oneToManyGraph n) gDes pBar i = 0) ∧
    (∀ q : Fin n → EuclideanSpace ℝ (Fin d),
      IsWellDefinedConfig (oneToManyGraph n) q →
      (∀ j : LeaderIdx n, q j.1 = pLeadBar j) →
      bofcAgentVel (oneToManyGraph n) gDes q
        (oneToManyFollower (by have := hasp.three_le; omega)) = 0 →
      q (oneToManyFollower (by have := hasp.three_le; omega)) =
        oneToManyEquilibriumPos (by have := hasp.three_le; omega) gDes pLeadBar) := by
  have hn : 1 ≤ n := by have := hasp.three_le; omega
  have heq_pos : oneToManyEquilibriumPos hn (-gDes) pLeadBar =
      oneToManyEquilibriumPos hn gDes pLeadBar := by
    simp only [oneToManyEquilibriumPos_def, Pi.neg_apply, projMatrix_neg, projOp_def]
  have hvel_neg : ∀ (q : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n),
      bofcAgentVel (oneToManyGraph n) gDes q i =
        -bofcAgentVel (oneToManyGraph n) (-gDes) q i := by
    intro q i
    classical
    simp only [bofcAgentVel_def, Pi.neg_apply, map_neg, neg_neg]
    have hterm : ∀ j : Fin n,
        @dite _ ((oneToManyGraph n).Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (q j - q i) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0) =
        - @dite _ ((oneToManyGraph n).Adj i j) (Classical.propDecidable _)
          (fun h ↦ - projOp (q j - q i) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0) := fun j ↦ by
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
  have hpBar_eq : pBar (oneToManyFollower hn) = oneToManyEquilibriumPos hn gDes pLeadBar :=
    (oneToManyEquilibriumPos_eq_of_realizes hasp.neg hbpBar hleadBar).symm.trans heq_pos
  refine ⟨hpBar_eq, ?_, ?_⟩
  · intro i
    rw [hvel_neg pBar i]
    have h0 := bofcAgentVel_oneToManyEquilibriumPos_eq_zero hasp.neg hbpBar hleadBar hleadBar
      (oneToManyEquilibriumPos_eq_of_realizes hasp.neg hbpBar hleadBar).symm i
    rw [h0, neg_zero]
  · intro q _ hqLead hvel
    rw [hvel_neg q (oneToManyFollower hn), neg_eq_zero] at hvel
    exact (eq_oneToManyEquilibriumPos_of_bofcAgentVel_eq_zero hasp.neg hpBar hbpBar hleadBar
      hqLead hvel).trans heq_pos

end EquilibriumPositionAndSymmetry

attribute [nolint defsWithUnderscore] LeaderIdx oneToManyGraph oneToManyFollower tildeP
  oneToManyFollowerEdge IsOneToManyAssumption unitBearingSet realizableBearingSet blockOrthoDiag
  fixedLeaderRealizableBearingSet equilibriumBearingSetEq equilibriumBearingSet blockBearingDiag
  fixedLeaderEquilibriumBearingSet inverseTargetBearingSetEq inverseTargetBearingSet orthoFrameMap
  fixedLeaderInverseTargetBearingSet oneToManyEquilibriumPos AreSymmetricConfigs
end Papers.arxiv_2501_12355
