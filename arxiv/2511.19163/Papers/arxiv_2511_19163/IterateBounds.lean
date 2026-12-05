module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19163.Stationarity

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Iterate Bounds, Asymptotic Step Regularity, and Composite Optimality Extraction

This module formalizes the first half of Section 4 of Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin
Sun, *"A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
models"*, `arXiv:2511.19163v1`, under standard Lean axioms: iterate feasibility, relaxed radius
bounds, and tolerance decay (`IsGirRun.xSeq_mem_feasibleSet`, `IsGirRun.girSigma_pos`,
`IsGirRun.girSigma_le_sigma`, `IsGirRun.xSeq_succ_mem_girSubFeasibleSet`,
`IsGirRun.tendsto_εSeq_zero`, `IsGirRun.uTilde_mem_girBall`, `norm_uTildeSeq_succ_le`),
Proposition 1 (`groupPenaltyObj_xSeq_succ_sub_le`, `exists_tendsto_groupPenaltyObj_xSeq`,
`isBounded_groupNormVec_xSeq`, `isBounded_xSeq`, `isBounded_xTildeSeq`,
`isBounded_groupNormVec_xTildeSeq`, `norm_xSeq_sub_xTildeSeq_le`,
`exists_pos_norm_xSeq_sub_xTildeSeq_le`, `tendsto_norm_xSeq_sub_xTildeSeq_zero`,
`tendsto_norm_groupNormVec_xTilde_sub_xSeq`), Remark 4 auxiliary sequence bounds
(`isBounded_girOmega`, `isBounded_girMatrix_apply`, `isBounded_matVecLp_girMatrix`,
`isBounded_girRhs`, `isBounded_girSigma`, `isBounded_matVecLp_girMatrix_xTildeSeq`), and
closedness and composite optimality multiplier extraction eqs. (20)–(24)
(`isCompact_weightedGroupSubdiff`, `isClosed_girOptimalitySet`, `girVTildeSeq`,
`norm_girVTildeSeq_succ_le`, `tendsto_girVTildeSeq_succ_zero`, `girSubproblemStrongConvex_le`,
`isMinOn_girSubproblemAugmented`, `girXiSeq`, `girLamTildeSeq`,
`tendsto_norm_zero_of_bregmanDivergence_le_εSeq`, `girXiSeq_girLamTildeSeq_spec`,
`exists_girSubproblemMultipliers`).

## Source correspondence

- Section 3 iterate feasibility, relaxed radii, and stopping tolerances (`\label{algorithm1}`,
  `main.tex:482-553`):
  `IsGirRun.xSeq_mem_feasibleSet`, `IsGirRun.girSigma_pos`, `IsGirRun.girSigma_le_sigma`,
  `IsGirRun.xSeq_succ_mem_girSubFeasibleSet`, `IsGirRun.tendsto_εSeq_zero`,
  `IsGirRun.uTilde_mem_girBall`, `norm_uTildeSeq_succ_le`.
- Proposition 1(i)–(iii) (`\label{proposition}`, `main.tex:769-793`):
  `groupPenaltyObj_xSeq_succ_sub_le`, `exists_tendsto_groupPenaltyObj_xSeq`,
  `isBounded_groupNormVec_xSeq`, `isBounded_xSeq`, `isBounded_xTildeSeq`,
  `isBounded_groupNormVec_xTildeSeq`, `norm_xSeq_sub_xTildeSeq_le`,
  `exists_pos_norm_xSeq_sub_xTildeSeq_le`, `tendsto_norm_xSeq_sub_xTildeSeq_zero`,
  `tendsto_norm_groupNormVec_xTilde_sub_xSeq`.
- Remark 4 (`\label{boundedness}`, `main.tex:970-973`):
  `isBounded_girOmega`, `isBounded_girMatrix_apply`, `isBounded_matVecLp_girMatrix`,
  `isBounded_girRhs`, `isBounded_girSigma`, `isBounded_matVecLp_girMatrix_xTildeSeq`.
- Section 4 composite optimality and strong convexity extraction eqs. (20)–(24)
  (`\label{xi2}`,
  `main.tex:975-1012`): `isCompact_weightedGroupSubdiff`, `isClosed_girOptimalitySet`,
  `girVTildeSeq`, `norm_girVTildeSeq_succ_le`, `tendsto_girVTildeSeq_succ_zero`,
  `girSubproblemStrongConvex_le`, `isMinOn_girSubproblemAugmented`, `girXiSeq`, `girLamTildeSeq`,
  `tendsto_norm_zero_of_bregmanDivergence_le_εSeq`, `girXiSeq_girLamTildeSeq_spec`,
  `exists_girSubproblemMultipliers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

private lemma tendsto_sum_finset {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {g : ι → M} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_strictMono_of_forall_freq {P : ℕ → ℕ → Prop} (h : ∀ t N, ∃ k ≥ N, P t k) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ t, P t (κ t) := by
  let s : ℕ → ℕ := fun t ↦ Nat.recOn t (h 0 0).choose fun r p ↦ (h (r + 1) (p + 1)).choose
  refine ⟨s, strictMono_nat_of_lt_succ fun t ↦ (h (t + 1) (s t + 1)).choose_spec.1, ?_⟩
  rintro (_ | r); exacts [(h 0 0).choose_spec.2, (h (r + 1) (s r + 1)).choose_spec.2]

private lemma isBounded_range_of_norm_le {E : Type*} [SeminormedAddCommGroup E] (u : ℕ → E)
    (C : ℝ) (hC : ∀ k, ‖u k‖ ≤ C) : Bornology.IsBounded (Set.range u) :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨C, fun _ ⟨k, hk⟩ ↦ hk ▸ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC k⟩

private lemma exists_norm_bound_of_isBounded {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (hb : Bornology.IsBounded (Set.range u)) : ∃ C ≥ 0, ∀ k, ‖u k‖ ≤ C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  have hle : ∀ k, ‖u k‖ ≤ R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨k, rfl⟩
  exact ⟨R, (norm_nonneg (u 0)).trans (hle 0), hle⟩

private lemma squeeze_norm_zero {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ k, ‖u k‖ ≤ g k) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ ↦ norm_nonneg _) hle)

private lemma conv_comb_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (u v : E) :
    c • u + (1 - c) • v - u = (1 - c) • (v - u) := by
  rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel

section GirIterateBounds

variable {m n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {τSeq μSeq εSeq : ℕ → ℝ}
  {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)}
  {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)}

/-- Nonnegativity of every coordinate of the outer group-weight vector `girOmega ψ 𝒢 x`. -/
theorem girOmega_nonneg (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin q) : 0 ≤ girOmega ψ 𝒢 x i := by
  rw [girOmega_apply]; exact (hψ.derivWithin_pos (norm_nonneg _)).le

/-! ### Iterate feasibility, relaxed radii, vanishing tolerances, and slack membership -/

/-- Every outer iterate `xSeq k` of an `IsGirRun` belongs to `feasibleSet φ A b σ`. -/
theorem IsGirRun.xSeq_mem_feasibleSet
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (h : IsModelAssumption ψ φ A b σ) : ∀ k : ℕ, xSeq k ∈ feasibleSet φ A b σ
  | 0 => by rw [(isGirRun_iff.mp hrun).2.2.2.2.1]; exact pinvVec_mem_feasibleSet h
  | k + 1 => by
      rw [((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.2.2]
      exact girRetract_mem_feasibleSet h (hrun.xSeq_mem_feasibleSet h k) (xTildeSeq (k + 1))

/-- Strict positivity of the relaxed radius `girSigma φ A b σ (xSeq k)` along any `IsGirRun`. -/
theorem IsGirRun.girSigma_pos
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    0 < girSigma φ A b σ (xSeq k) :=
  lt_of_lt_of_le ((isGirRun_iff.mp hrun).2.2.2.2.2 k).1
    (le_trans ((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.1 (min_le_left _ _))

/-- Upper bound `girSigma φ A b σ (xSeq k) ≤ σ` along any `IsGirRun` under `IsModelAssumption`. -/
theorem IsGirRun.girSigma_le_sigma
    (_hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (h : IsModelAssumption ψ φ A b σ) (k : ℕ) : girSigma φ A b σ (xSeq k) ≤ σ :=
  Papers.arxiv_2511_19163.girSigma_le_sigma h (xSeq k)

/-- Every retracted iterate `xSeq (k + 1)` belongs to `girSubFeasibleSet φ A b σ (xSeq k)`. -/
theorem IsGirRun.xSeq_succ_mem_girSubFeasibleSet
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (h : IsModelAssumption ψ φ A b σ) (k : ℕ) :
    xSeq (k + 1) ∈ girSubFeasibleSet φ A b σ (xSeq k) := by
  rw [((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.2.2]
  exact girRetract_mem_girSubFeasibleSet h.2.2.1 (hrun.girSigma_pos k).le (xTildeSeq (k + 1))

/-- The inner stopping tolerances `εSeq k` converge to `0` as `k → ∞`. -/
theorem IsGirRun.tendsto_εSeq_zero
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto εSeq atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (isGirRun_iff.mp hrun).2.1
    (fun k ↦ ((isGirRun_iff.mp hrun).2.2.2.2.2 k).1.le) fun k ↦
      ((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.1.trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Every approximate slack iterate `uTildeSeq (k + 1)` belongs to `girBall φ A b σ (xSeq k)`. -/
theorem IsGirRun.uTilde_mem_girBall
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    uTildeSeq (k + 1) ∈ girBall φ A b σ (xSeq k) := by
  have hbreg := (isGirSubproblemApprox_iff.mp ((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.2.1).1
  have hne : (girOptimalitySet ψ φ 𝒢 A b σ (xSeq k) (xTildeSeq (k + 1))
      (uTildeSeq (k + 1))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, bregmanSetDist_empty, top_le_iff] at hbreg
    exact EReal.coe_ne_top (εSeq k) hbreg
  obtain ⟨_, hξ⟩ := hne; rw [girOptimalitySet_def, Set.mem_add] at hξ
  obtain ⟨_, _, _, ⟨_, hv, _⟩, _⟩ := hξ
  exact (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1

/-- Uniform norm bound `‖uTildeSeq (k + 1)‖ ≤ √σ` on the approximate slack iterates. -/
theorem norm_uTildeSeq_succ_le (h : IsModelAssumption ψ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    ‖uTildeSeq (k + 1)‖ ≤ Real.sqrt σ :=
  Real.le_sqrt_of_sq_le
    ((mem_girBall_iff.mp (hrun.uTilde_mem_girBall k)).trans (hrun.girSigma_le_sigma h k))

/-! ### Objective convergence, iterate boundedness, retraction step bound, and regularity -/

/-- One-step approximate descent bound
`groupPenaltyObj ψ 𝒢 (xSeq (k + 1)) - groupPenaltyObj ψ 𝒢 (xSeq k) ≤ μSeq k`. -/
theorem groupPenaltyObj_xSeq_succ_sub_le (h : IsModelAssumption ψ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    groupPenaltyObj ψ 𝒢 (xSeq (k + 1)) - groupPenaltyObj ψ 𝒢 (xSeq k) ≤ μSeq k := by
  have hk := (isGirRun_iff.mp hrun).2.2.2.2.2 k
  have hdesc := (isGirSubproblemApprox_iff.mp hk.2.2.1).2.2; rw [← hk.2.2.2] at hdesc
  linarith [groupPenaltyObj_le_add_weightedGroupL1_sub h.1 𝒢 (xSeq k) (xSeq (k + 1))]

private lemma antitone_groupPenaltyObj_sub_partialSum (h : IsModelAssumption ψ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Antitone (fun k ↦ groupPenaltyObj ψ 𝒢 (xSeq k) - ∑ j ∈ Finset.range k, μSeq j) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Finset.sum_range_succ]; linarith [groupPenaltyObj_xSeq_succ_sub_le h hrun k]

/-- Convergence of the outer objective values `{groupPenaltyObj ψ 𝒢 (xSeq k)}_{k ∈ ℕ}`. -/
theorem exists_tendsto_groupPenaltyObj_xSeq (h : IsModelAssumption ψ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    ∃ L : ℝ, Tendsto (fun k ↦ groupPenaltyObj ψ 𝒢 (xSeq k)) atTop (𝓝 L) := by
  have hr := isGirRun_iff.mp hrun
  let sSeq := fun k ↦ groupPenaltyObj ψ 𝒢 (xSeq k) - ∑ j ∈ Finset.range k, μSeq j
  have hbdd : BddBelow (Set.range sSeq) := by
    refine ⟨-∑' j, μSeq j, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩; dsimp [sSeq]
    have hnn : 0 ≤ groupPenaltyObj ψ 𝒢 (xSeq k) := by
      rw [groupPenaltyObj_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ h.1.nonneg (norm_nonneg (groupBlock 𝒢 i (xSeq k)))
    linarith [hr.2.2.2.1.sum_le_tsum (Finset.range k) fun j _ ↦ (hr.2.2.1 j).le]
  refine ⟨(⨅ k, sSeq k) + ∑' j, μSeq j, ?_⟩
  rw [show (fun k ↦ groupPenaltyObj ψ 𝒢 (xSeq k)) = fun k ↦ sSeq k + ∑ j ∈ Finset.range k, μSeq j
    by ext k; dsimp [sSeq]; ring]
  exact (tendsto_atTop_ciInf (antitone_groupPenaltyObj_sub_partialSum h hrun) hbdd).add
    hr.2.2.2.1.hasSum.tendsto_sum_nat

/-- Boundedness of the group-norm sequence `{groupNormVec 𝒢 (xSeq k)}_{k ∈ ℕ}`. -/
theorem isBounded_groupNormVec_xSeq (h : IsModelAssumption ψ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range (fun k ↦ groupNormVec 𝒢 (xSeq k))) := by
  have hr := isGirRun_iff.mp hrun
  let R := groupPenaltyObj ψ 𝒢 (xSeq 0) + ∑' j, μSeq j
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp h.1.2.2.2.1 (R + 1); let M := max 0 B
  refine isBounded_range_of_norm_le _ (Real.sqrt ((q : ℝ) * M ^ 2)) fun k ↦
    Real.le_sqrt_of_sq_le ?_
  have hobj_le : groupPenaltyObj ψ 𝒢 (xSeq k) ≤ R := by
    have hs := antitone_groupPenaltyObj_sub_partialSum h hrun (Nat.zero_le k)
    dsimp only at hs
    rw [Finset.sum_range_zero, sub_zero] at hs
    linarith [hr.2.2.2.1.sum_le_tsum (Finset.range k) fun j _ ↦ (hr.2.2.1 j).le]
  rw [EuclideanSpace.norm_sq_eq]
  have hblk : ∀ i : Fin q, ‖groupBlock 𝒢 i (xSeq k)‖ ≤ M := fun i ↦ by
    by_contra hgt
    have := hB _ ((le_max_right 0 B).trans (le_of_not_ge hgt))
    have hle : ψ ‖groupBlock 𝒢 i (xSeq k)‖ ≤ groupPenaltyObj ψ 𝒢 (xSeq k) := by
      rw [groupPenaltyObj_eq_sum]
      exact Finset.single_le_sum
        (fun j _ ↦ h.1.nonneg (norm_nonneg (groupBlock 𝒢 j (xSeq k)))) (Finset.mem_univ i)
    linarith
  calc ∑ i : Fin q, ‖groupNormVec 𝒢 (xSeq k) i‖ ^ 2 ≤ ∑ _i : Fin q, M ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [groupNormVec_apply, Real.norm_of_nonneg (norm_nonneg _)]
        nlinarith [hblk i, norm_nonneg (groupBlock 𝒢 i (xSeq k)), le_max_left 0 B]
    _ = (q : ℝ) * M ^ 2 := by simp [nsmul_eq_mul]

/-- Boundedness of the outer iterate sequence `{xSeq k}_{k ∈ ℕ}`. -/
theorem isBounded_xSeq (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range xSeq) := by
  obtain ⟨R, _, hR⟩ := exists_norm_bound_of_isBounded (isBounded_groupNormVec_xSeq h hrun)
  exact isBounded_range_of_norm_le xSeq R fun k ↦ by rw [← norm_groupNormVec_eq h𝒢]; exact hR k

private lemma girRetract_case_bounds
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    let r := ‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k)‖
    let σk := girSigma φ A b σ (xSeq k)
    xSeq (k + 1) = xTildeSeq (k + 1) ∨
      (Real.sqrt σk < r ∧ r ≤ 2 * Real.sqrt σk ∧ r - Real.sqrt σk ≤ εSeq k ∧
        xSeq (k + 1) = (1 - Real.sqrt σk / r) • pinvVec A b +
          (Real.sqrt σk / r) • xTildeSeq (k + 1)) := by
  intro r σk; have hk := (isGirRun_iff.mp hrun).2.2.2.2.2 k
  have hx := hk.2.2.2; rw [girRetract_def] at hx
  change xSeq (k + 1) = if r ^ 2 ≤ σk then xTildeSeq (k + 1) else _ at hx
  split_ifs at hx with hle
  · exact Or.inl hx
  · let w := matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k)
    have hσk := hrun.girSigma_pos k
    have hlt : Real.sqrt σk < r := by
      have : (Real.sqrt σk) ^ 2 < r ^ 2 := by rw [Real.sq_sqrt hσk.le]; exact not_le.mp hle
      nlinarith [norm_nonneg w, Real.sqrt_pos.mpr hσk]
    have hε := hk.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : ‖w - uTildeSeq (k + 1)‖ ≤ εSeq k := (isGirSubproblemApprox_iff.mp hk.2.2.1).2.1
    have h2 : ‖uTildeSeq (k + 1)‖ ≤ Real.sqrt σk :=
      Real.le_sqrt_of_sq_le (mem_girBall_iff.mp (hrun.uTilde_mem_girBall k))
    have htri : r ≤ ‖w - uTildeSeq (k + 1)‖ + ‖uTildeSeq (k + 1)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - uTildeSeq (k + 1)) (uTildeSeq (k + 1))
    exact Or.inr ⟨hlt, by linarith, by linarith, hx⟩

/-- Boundedness of the approximate subproblem sequence `{xTildeSeq k}_{k ∈ ℕ}`. -/
theorem isBounded_xTildeSeq (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range xTildeSeq) := by
  obtain ⟨Cx, _, hCx⟩ := exists_norm_bound_of_isBounded (isBounded_xSeq h h𝒢 hrun)
  refine isBounded_range_of_norm_le xTildeSeq (max ‖xTildeSeq 0‖ (2 * Cx + ‖pinvVec A b‖)) ?_
  rintro (_ | k); · exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  rcases girRetract_case_bounds hrun k with heq | ⟨hlt, hr2, _, hx⟩
  · rw [← heq]; linarith [hCx (k + 1), norm_nonneg (xSeq (k + 1)), norm_nonneg (pinvVec A b)]
  · set r := ‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k)‖
    set σk := girSigma φ A b σ (xSeq k); let θ := Real.sqrt σk / r
    have hr : 0 < r := (Real.sqrt_pos.mpr (hrun.girSigma_pos k)).trans hlt
    have hθ : 1 / 2 ≤ θ := by dsimp [θ]; rw [le_div_iff₀ hr]; linarith
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_lt_one hr).mpr hlt).le
    have hnorm : θ * ‖xTildeSeq (k + 1)‖ ≤ ‖xSeq (k + 1)‖ + (1 - θ) * ‖pinvVec A b‖ :=
      calc θ * ‖xTildeSeq (k + 1)‖ = ‖θ • xTildeSeq (k + 1)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ = ‖xSeq (k + 1) - (1 - θ) • pinvVec A b‖ := by rw [hx, add_sub_cancel_left]
        _ ≤ ‖xSeq (k + 1)‖ + (1 - θ) * ‖pinvVec A b‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg h1θ])
    nlinarith [hCx (k + 1), norm_nonneg (xTildeSeq (k + 1)), norm_nonneg (pinvVec A b)]

/-- Boundedness of `{groupNormVec 𝒢 (xTildeSeq k)}_{k ∈ ℕ}`. -/
theorem isBounded_groupNormVec_xTildeSeq (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range (fun k ↦ groupNormVec 𝒢 (xTildeSeq k))) := by
  obtain ⟨R, _, hR⟩ := exists_norm_bound_of_isBounded (isBounded_xTildeSeq h h𝒢 hrun)
  exact isBounded_range_of_norm_le _ R fun k ↦ by rw [norm_groupNormVec_eq h𝒢]; exact hR k

/-- Pointwise retraction displacement bound
`‖xSeq (k + 1) - xTildeSeq (k + 1)‖ ≤ (εSeq k / √σ_k) * ‖pinvVec A b - xTildeSeq (k + 1)‖`. -/
theorem norm_xSeq_sub_xTildeSeq_le
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    ‖xSeq (k + 1) - xTildeSeq (k + 1)‖ ≤
      (εSeq k / Real.sqrt (girSigma φ A b σ (xSeq k))) * ‖pinvVec A b - xTildeSeq (k + 1)‖ := by
  have hε : 0 < εSeq k := ((isGirRun_iff.mp hrun).2.2.2.2.2 k).1
  have hsp := Real.sqrt_pos.mpr (hrun.girSigma_pos k)
  rcases girRetract_case_bounds hrun k with heq | ⟨hlt, _, hsub, hx_eq⟩
  · rw [heq, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hε.le hsp.le) (norm_nonneg _)
  · set r := ‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k)‖
    set σk := girSigma φ A b σ (xSeq k)
    have hr : 0 < r := hsp.trans hlt; let θ : ℝ := Real.sqrt σk / r
    have hdiff : xSeq (k + 1) - xTildeSeq (k + 1) = (1 - θ) • (pinvVec A b - xTildeSeq (k + 1)) :=
      by rw [hx_eq, add_comm]; exact conv_comb_sub_left θ (xTildeSeq (k + 1)) (pinvVec A b)
    have hθ : 1 - θ ≤ εSeq k / Real.sqrt σk :=
      calc 1 - θ = (r - Real.sqrt σk) / r := by dsimp [θ]; field_simp [hr.ne']
        _ ≤ εSeq k / r := div_le_div_of_nonneg_right hsub hr.le
        _ ≤ εSeq k / Real.sqrt σk := div_le_div_of_nonneg_left hε.le hsp hlt.le
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_lt_one hr).mpr hlt).le)]
    exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)

/-- Ratio bound `εSeq k / √(girSigma φ A b σ (xSeq k)) ≤ √(εSeq k)` along an `IsGirRun`. -/
theorem div_sqrt_girSigma_le_sqrt_εSeq
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    εSeq k / Real.sqrt (girSigma φ A b σ (xSeq k)) ≤ Real.sqrt (εSeq k) := by
  have hk := (isGirRun_iff.mp hrun).2.2.2.2.2 k
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (hrun.girSigma_pos k))]
  calc εSeq k = Real.sqrt (εSeq k) * Real.sqrt (εSeq k) := (Real.mul_self_sqrt hk.1.le).symm
    _ ≤ Real.sqrt (εSeq k) * Real.sqrt (girSigma φ A b σ (xSeq k)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hk.2.1.trans (min_le_left _ _)))
        (Real.sqrt_nonneg _)

/-- Uniform `O(√ε_k)` bound on the retraction step `xSeq (k + 1) - xTildeSeq (k + 1)` and its
group-norm differences. -/
theorem exists_pos_norm_xSeq_sub_xTildeSeq_le (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    ∃ M > 0, ∀ k : ℕ,
      ‖groupNormVec 𝒢 (xSeq (k + 1)) - groupNormVec 𝒢 (xTildeSeq (k + 1))‖ ≤
        ‖groupNormVec 𝒢 (xSeq (k + 1) - xTildeSeq (k + 1))‖ ∧
      ‖groupNormVec 𝒢 (xSeq (k + 1) - xTildeSeq (k + 1))‖ = ‖xSeq (k + 1) - xTildeSeq (k + 1)‖ ∧
      ‖xSeq (k + 1) - xTildeSeq (k + 1)‖ ≤ Real.sqrt (εSeq k) * M := by
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_bound_of_isBounded (isBounded_xTildeSeq h h𝒢 hrun)
  let M : ℝ := ‖pinvVec A b‖ + C + 1
  refine ⟨M, by positivity, fun k ↦ ⟨norm_groupNormVec_sub_le_groupNormVec_sub 𝒢 _ _,
    norm_groupNormVec_eq h𝒢 _, (norm_xSeq_sub_xTildeSeq_le hrun k).trans
      ((mul_le_mul_of_nonneg_right (div_sqrt_girSigma_le_sqrt_εSeq hrun k) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by dsimp [M]; linarith [hC (k + 1)]))
          (Real.sqrt_nonneg _)))⟩⟩

/-- The retraction displacement `‖xSeq (k + 1) - xTildeSeq (k + 1)‖` tends to `0` as `k → ∞`. -/
theorem tendsto_norm_xSeq_sub_xTildeSeq_zero (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto (fun k ↦ ‖xSeq (k + 1) - xTildeSeq (k + 1)‖) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_pos_norm_xSeq_sub_xTildeSeq_le h h𝒢 hrun
  have hbound : Tendsto (fun k ↦ Real.sqrt (εSeq k) * M) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hrun.tendsto_εSeq_zero).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ norm_nonneg _) fun k ↦ (hM k).2.2

private lemma tendsto_penaltyPsiSum_of_nonneg (hψ : IsPenaltyPsi ψ)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin q)} {u : EuclideanSpace ℝ (Fin q)}
    (huSeq : ∀ t i, 0 ≤ uSeq t i) (hu : ∀ i, 0 ≤ u i) (hl : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun t ↦ penaltyPsiSum ψ (uSeq t)) atTop (𝓝 (penaltyPsiSum ψ u)) := by
  simp_rw [penaltyPsiSum_def]
  exact tendsto_sum_finset _ fun i _ ↦ (hψ.1 (u i) (hu i)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((PiLp.continuous_apply 2 _ i).tendsto u).comp hl) (Eventually.of_forall fun t ↦ huSeq t i))

private lemma tendsto_penaltyPsiRightDerivVec (hψ : IsPenaltyPsi ψ)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin q)}
    (hzSeq : ∀ t i, 0 ≤ zSeq t i) (hz : ∀ i, 0 ≤ z i) (hl : Tendsto zSeq atTop (𝓝 z)) :
    Tendsto (fun t ↦ penaltyPsiRightDerivVec ψ (zSeq t)) atTop
      (𝓝 (penaltyPsiRightDerivVec ψ z)) := by
  simp_rw [penaltyPsiRightDerivVec_def]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).tendsto _).comp
    (tendsto_pi_nhds.mpr fun i ↦ (hψ.continuousOn_derivWithin (z i) (hz i)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((PiLp.continuous_apply 2 _ i).tendsto z).comp hl)
        (Eventually.of_forall fun t ↦ hzSeq t i)))

/-- Continuity of the outer group-weight map `girOmega ψ 𝒢` along convergent sequences. -/
theorem tendsto_girOmega (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hl : Tendsto ySeq atTop (𝓝 y)) :
    Tendsto (fun t ↦ girOmega ψ 𝒢 (ySeq t)) atTop
      (𝓝 (penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 y))) := by
  simp_rw [girOmega_def]
  exact tendsto_penaltyPsiRightDerivVec hψ (fun _ i ↦ groupNormVec_nonneg 𝒢 _ i)
    (fun i ↦ groupNormVec_nonneg 𝒢 _ i) (((continuous_groupNormVec 𝒢).tendsto y).comp hl)

/-- Uniform Euclidean norm bound `‖girOmega ψ 𝒢 x‖ ≤ √q * ψ'_+(0)`. -/
theorem norm_girOmega_le (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖girOmega ψ 𝒢 x‖ ≤ Real.sqrt q * derivWithin ψ (Set.Ici 0) 0 := by
  have hsq : ‖girOmega ψ 𝒢 x‖ ^ 2 ≤ (Real.sqrt q * derivWithin ψ (Set.Ici 0) 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    calc ∑ i : Fin q, ‖girOmega ψ 𝒢 x i‖ ^ 2 ≤ ∑ _i : Fin q, (derivWithin ψ (Set.Ici 0) 0) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hpos := girOmega_nonneg hψ 𝒢 x i
          have hle := hψ.antitoneOn_derivWithin (Set.mem_Ici.mpr le_rfl)
            (norm_nonneg (groupBlock 𝒢 i x)) (norm_nonneg _)
          rw [Real.norm_of_nonneg hpos]
          rw [girOmega_apply] at hpos ⊢
          nlinarith
      _ = (q : ℝ) * (derivWithin ψ (Set.Ici 0) 0) ^ 2 := by simp [nsmul_eq_mul]
  nlinarith [norm_nonneg (girOmega ψ 𝒢 x),
    mul_nonneg (Real.sqrt_nonneg q) hψ.derivWithin_zero_pos.le]

/-- Asymptotic group-norm step regularity
`lim_{k → ∞} ‖groupNormVec 𝒢 (xTildeSeq (k + 1)) - groupNormVec 𝒢 (xSeq k)‖ = 0`. -/
theorem tendsto_norm_groupNormVec_xTilde_sub_xSeq (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto (fun k ↦ ‖groupNormVec 𝒢 (xTildeSeq (k + 1)) - groupNormVec 𝒢 (xSeq k)‖)
      atTop (𝓝 0) := by
  let g := groupNormVec 𝒢
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  obtain ⟨κ₀, hκ₀, hκ₀_ge⟩ := exists_strictMono_of_forall_freq
    (P := fun _ k ↦ δ ≤ ‖g (xTildeSeq (k + 1)) - g (xSeq k)‖) fun _ ↦ Filter.frequently_atTop.mp
      (hfreq.mono fun k hk ↦ by rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hk)
  obtain ⟨zStar, _, φ₁, hφ₁, hzStar⟩ :=
    tendsto_subseq_of_bounded (isBounded_groupNormVec_xSeq h hrun) fun t ↦ ⟨κ₀ t, rfl⟩
  obtain ⟨zBar, _, φ₂, hφ₂, hzTilde⟩ :=
    tendsto_subseq_of_bounded (isBounded_groupNormVec_xTildeSeq h h𝒢 hrun)
      fun t ↦ ⟨κ₀ (φ₁ t) + 1, rfl⟩
  let κ := fun t ↦ κ₀ (φ₁ (φ₂ t)); have hκ : StrictMono κ := hκ₀.comp (hφ₁.comp hφ₂)
  have hzSeq : Tendsto (fun t ↦ g (xSeq (κ t))) atTop (𝓝 zStar) := hzStar.comp hφ₂.tendsto_atTop
  have hzTilde' : Tendsto (fun t ↦ g (xTildeSeq (κ t + 1))) atTop (𝓝 zBar) := hzTilde
  have hz_ne : zBar ≠ zStar := fun heq ↦ by
    have hδ := ge_of_tendsto (hzTilde'.sub hzSeq).norm (Eventually.of_forall fun t ↦
      hκ₀_ge (φ₁ (φ₂ t)))
    rw [heq, sub_self, norm_zero] at hδ; linarith
  have hzNext_sub := squeeze_norm_zero
    ((tendsto_norm_xSeq_sub_xTildeSeq_zero h h𝒢 hrun).comp hκ.tendsto_atTop)
    (u := fun t ↦ g (xSeq (κ t + 1)) - g (xTildeSeq (κ t + 1)))
    fun _ ↦ norm_groupNormVec_sub_le h𝒢 _ _
  have hzNext : Tendsto (fun t ↦ g (xSeq (κ t + 1))) atTop (𝓝 zBar) := by
    simpa only [add_sub_cancel, add_zero] using hzTilde'.add hzNext_sub
  have hzStar_nn : ∀ i : Fin q, 0 ≤ zStar i := fun i ↦ ge_of_tendsto
    (((PiLp.continuous_apply 2 _ i).tendsto zStar).comp hzSeq)
    (Eventually.of_forall fun _ ↦ groupNormVec_nonneg 𝒢 _ i)
  have hzBar_nn : ∀ i : Fin q, 0 ≤ zBar i := fun i ↦ ge_of_tendsto
    (((PiLp.continuous_apply 2 _ i).tendsto zBar).comp hzTilde')
    (Eventually.of_forall fun _ ↦ groupNormVec_nonneg 𝒢 _ i)
  obtain ⟨L, hL⟩ := exists_tendsto_groupPenaltyObj_xSeq h hrun
  have hL_star : penaltyPsiSum ψ zStar = L := tendsto_nhds_unique
    (tendsto_penaltyPsiSum_of_nonneg h.1 (fun _ i ↦ groupNormVec_nonneg 𝒢 _ i) hzStar_nn hzSeq)
    (by simpa only [Function.comp_def, groupPenaltyObj_def] using hL.comp hκ.tendsto_atTop)
  have hκ_succ : StrictMono (fun t ↦ κ t + 1) := fun _ _ hst ↦ Nat.add_lt_add_right (hκ hst) 1
  have hL_bar : penaltyPsiSum ψ zBar = L := tendsto_nhds_unique
    (tendsto_penaltyPsiSum_of_nonneg h.1 (fun _ i ↦ groupNormVec_nonneg 𝒢 _ i) hzBar_nn hzNext)
    (by simpa only [Function.comp_def, groupPenaltyObj_def] using hL.comp hκ_succ.tendsto_atTop)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin q, zBar i ≠ zStar i := by
    by_contra! hall; exact hz_ne (by ext i; exact hall i)
  have hrhs_eq : penaltyPsiSum ψ zStar + ⟪penaltyPsiRightDerivVec ψ zStar, zBar - zStar⟫_ℝ =
      ∑ i : Fin q, (ψ (zStar i) + derivWithin ψ (Set.Ici 0) (zStar i) * (zBar i - zStar i)) := by
    rw [penaltyPsiSum_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [penaltyPsiRightDerivVec_apply, mul_comm]
  have hstrict : penaltyPsiSum ψ zBar <
      penaltyPsiSum ψ zStar + ⟪penaltyPsiRightDerivVec ψ zStar, zBar - zStar⟫_ℝ := by
    rw [penaltyPsiSum_def, hrhs_eq]
    exact Finset.sum_lt_sum (fun i _ ↦ h.1.apply_le_add_derivWithin_mul (hzBar_nn i) (hzStar_nn i))
      ⟨i₀, Finset.mem_univ i₀, h.1.apply_lt_add_derivWithin_mul (hzBar_nn i₀) (hzStar_nn i₀) hi₀⟩
  have hω_lim : Tendsto (fun t ↦ girOmega ψ 𝒢 (xSeq (κ t))) atTop
      (𝓝 (penaltyPsiRightDerivVec ψ zStar)) := by
    simp_rw [girOmega_def]
    exact tendsto_penaltyPsiRightDerivVec h.1 (fun _ i ↦ groupNormVec_nonneg 𝒢 _ i) hzStar_nn hzSeq
  let Cω := Real.sqrt q * derivWithin ψ (Set.Ici 0) 0
  have hS : ∀ t, ⟪girOmega ψ 𝒢 (xSeq (κ t)), g (xTildeSeq (κ t + 1)) - g (xSeq (κ t))⟫_ℝ ≤
      Cω * ‖g (xTildeSeq (κ t + 1)) - g (xSeq (κ t + 1))‖ + μSeq (κ t) := fun t ↦ by
    let ωt := girOmega ψ 𝒢 (xSeq (κ t)); have hω_nn := girOmega_nonneg h.1 𝒢 (xSeq (κ t))
    have hsplit : ⟪ωt, g (xTildeSeq (κ t + 1)) - g (xSeq (κ t))⟫_ℝ =
        ⟪ωt, g (xTildeSeq (κ t + 1)) - g (xSeq (κ t + 1))⟫_ℝ +
        (weightedGroupL1 ωt 𝒢 (xSeq (κ t + 1)) - weightedGroupL1 ωt 𝒢 (xSeq (κ t))) := by
      rw [weightedGroupL1_eq_inner_of_nonneg hω_nn, weightedGroupL1_eq_inner_of_nonneg hω_nn,
        ← inner_sub_right, ← inner_add_right]; congr 1; abel
    have h1 := (real_inner_le_norm ωt (g (xTildeSeq (κ t + 1)) - g (xSeq (κ t + 1)))).trans
      (mul_le_mul_of_nonneg_right (norm_girOmega_le h.1 𝒢 _) (norm_nonneg _))
    have hk := (isGirRun_iff.mp hrun).2.2.2.2.2 (κ t)
    have hdesc := (isGirSubproblemApprox_iff.mp hk.2.2.1).2.2; rw [← hk.2.2.2] at hdesc; linarith
  have hrhs : Tendsto (fun t ↦ Cω * ‖g (xTildeSeq (κ t + 1)) - g (xSeq (κ t + 1))‖ + μSeq (κ t))
      atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (hzNext_sub.neg.norm.const_mul Cω).add
      ((isGirRun_iff.mp hrun).2.2.2.1.tendsto_atTop_zero.comp hκ.tendsto_atTop)
  have hsum_np := le_of_tendsto_of_tendsto (hω_lim.inner (hzTilde'.sub hzSeq)) hrhs
    (Eventually.of_forall hS)
  linarith [hL_star, hL_bar]

/-! ### Auxiliary boundedness, closed composite optimality set, and multiplier extraction -/

/-- Nonnegativity and uniform upper bound `0 ≤ girUpsilon φ A b x i ≤ √(φ'_+(0))`. -/
theorem girUpsilon_apply_le (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    0 ≤ girUpsilon φ A b x i ∧ girUpsilon φ A b x i ≤ Real.sqrt (derivWithin φ (Set.Ici 0) 0) := by
  rw [girUpsilon_apply]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt
    (hφ.antitoneOn_derivWithin (Set.mem_Ici.mpr le_rfl) (sq_nonneg _) (sq_nonneg _))⟩

private lemma norm_hadamard_upsilon_le (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖hadamard (girUpsilon φ A b xk) y‖ ≤ Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖y‖ := by
  have hsq : ‖hadamard (girUpsilon φ A b xk) y‖ ^ 2 ≤
      (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hφ.derivWithin_zero_pos.le,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hadamard_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hub := girUpsilon_apply_le hφ A b xk i
    have h1 : (girUpsilon φ A b xk i) ^ 2 ≤ derivWithin φ (Set.Ici 0) 0 := by
      have := mul_le_mul hub.2 hub.2 hub.1 (Real.sqrt_nonneg _)
      rwa [← sq, Real.mul_self_sqrt hφ.derivWithin_zero_pos.le] at this
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  nlinarith [norm_nonneg (hadamard (girUpsilon φ A b xk) y),
    mul_nonneg (Real.sqrt_nonneg (derivWithin φ (Set.Ici 0) 0)) (norm_nonneg y)]

/-- Uniform operator-norm bound `‖matVecLp (girMatrix φ A b xk)‖ ≤ √(φ'_+(0)) * ‖matVecLp A‖`. -/
theorem opNorm_matVecLp_girMatrix_le (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    ‖matVecLp (girMatrix φ A b xk)‖ ≤ Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [show matVecLp (girMatrix φ A b xk) x = hadamard (girUpsilon φ A b xk) (matVecLp A x) by
    ext i
    rw [matVecLp_apply, rowVec_girMatrix, real_inner_smul_left, hadamard_apply, matVecLp_apply],
    mul_assoc]
  exact (norm_hadamard_upsilon_le hφ A b xk _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (matVecLp A) x) (Real.sqrt_nonneg _))

/-- Uniform operator-norm bound `‖matVecLp (girMatrix φ A b xk)ᵀ‖ ≤ √(φ'_+(0)) * ‖matVecLp A‖`. -/
theorem opNorm_matVecLp_girMatrix_transpose_le (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    ‖matVecLp (girMatrix φ A b xk)ᵀ‖ ≤ Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖ := by
  rw [← matVecLp_adjoint, LinearIsometryEquiv.norm_map]
  exact opNorm_matVecLp_girMatrix_le hφ A b xk

/-- Boundedness of `{girOmega ψ 𝒢 (xSeq k)}_{k ∈ ℕ}`. -/
theorem isBounded_girOmega (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Set.range (fun k ↦ girOmega ψ 𝒢 (xSeq k))) :=
  isBounded_range_of_norm_le _ _ fun k ↦ norm_girOmega_le hψ 𝒢 (xSeq k)

/-- Entrywise boundedness of `{girMatrix φ A b (xSeq k)}_{k ∈ ℕ}`. -/
theorem isBounded_girMatrix_apply (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    Bornology.IsBounded (Set.range (fun k ↦ girMatrix φ A b (xSeq k) i j)) :=
  isBounded_range_of_norm_le _ (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * |A i j|) fun k ↦ by
    rw [Real.norm_eq_abs, girMatrix_apply, abs_mul,
      abs_of_nonneg (girUpsilon_apply_le hφ A b (xSeq k) i).1]
    exact mul_le_mul_of_nonneg_right (girUpsilon_apply_le hφ A b (xSeq k) i).2 (abs_nonneg _)

/-- Operator-norm boundedness of `{matVecLp (girMatrix φ A b (xSeq k))}_{k ∈ ℕ}`. -/
theorem isBounded_matVecLp_girMatrix (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Set.range (fun k ↦ matVecLp (girMatrix φ A b (xSeq k)))) :=
  isBounded_range_of_norm_le _ _ fun k ↦ opNorm_matVecLp_girMatrix_le hφ A b (xSeq k)

/-- Boundedness of `{girRhs φ A b (xSeq k)}_{k ∈ ℕ}`. -/
theorem isBounded_girRhs (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Set.range (fun k ↦ girRhs φ A b (xSeq k))) :=
  isBounded_range_of_norm_le _ _ fun k ↦ by
    rw [girRhs_def]; exact norm_hadamard_upsilon_le hφ A b (xSeq k) b

/-- Boundedness of `{girSigma φ A b σ (xSeq k)}_{k ∈ ℕ}` along an `IsGirRun`. -/
theorem isBounded_girSigma (h : IsModelAssumption ψ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range (fun k ↦ girSigma φ A b σ (xSeq k))) :=
  isBounded_range_of_norm_le _ σ fun k ↦ by
    rw [Real.norm_of_nonneg (hrun.girSigma_pos k).le]; exact hrun.girSigma_le_sigma h k

/-- Boundedness of `{matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1))}_{k ∈ ℕ}`. -/
theorem isBounded_matVecLp_girMatrix_xTildeSeq (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded
      (Set.range (fun k ↦ matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)))) := by
  obtain ⟨Cx, _, hCx⟩ := exists_norm_bound_of_isBounded (isBounded_xTildeSeq h h𝒢 hrun)
  exact isBounded_range_of_norm_le _ (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖ * Cx)
    fun k ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (opNorm_matVecLp_girMatrix_le h.2.1 A b _) (hCx (k + 1)) (norm_nonneg _)
        (by positivity))

/-- Norm bound `‖ξ‖ ≤ ‖ω‖` for every subgradient `ξ ∈ weightedGroupSubdiff ω 𝒢 x` under a group
partition and nonnegative weights. -/
theorem norm_le_of_mem_weightedGroupSubdiff (h𝒢 : IsGroupPartition 𝒢)
    {ω : EuclideanSpace ℝ (Fin q)} (hω : ∀ i, 0 ≤ ω i)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ weightedGroupSubdiff ω 𝒢 x) : ‖ξ‖ ≤ ‖ω‖ := by
  have hblock := (mem_weightedGroupSubdiff_iff h𝒢 hω x ξ).mp hξ
  have hsq : ‖ξ‖ ^ 2 ≤ ‖ω‖ ^ 2 := by
    rw [← sum_norm_groupBlock_sq_eq h𝒢 ξ, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Real.norm_of_nonneg (hω i)]
    have hbi : ‖groupBlock 𝒢 i ξ‖ ≤ ω i := by
      by_cases hx0 : groupBlock 𝒢 i x = 0
      · exact (hblock i).2 hx0
      · have hp := norm_pos_iff.mpr hx0
        rw [(hblock i).1 hx0, norm_smul, Real.norm_of_nonneg (div_nonneg (hω i) hp.le),
          div_mul_cancel₀ _ hp.ne']
    nlinarith [norm_nonneg (groupBlock 𝒢 i ξ), hω i]
  nlinarith [norm_nonneg ξ, norm_nonneg ω]

/-- Compactness of `weightedGroupSubdiff ω 𝒢 x` under a group partition and nonnegative weights. -/
theorem isCompact_weightedGroupSubdiff (h𝒢 : IsGroupPartition 𝒢)
    {ω : EuclideanSpace ℝ (Fin q)} (hω : ∀ i, 0 ≤ ω i) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (weightedGroupSubdiff ω 𝒢 x) := by
  have hcl : IsClosed (weightedGroupSubdiff ω 𝒢 x) := by
    rw [show weightedGroupSubdiff ω 𝒢 x = ⋂ u : EuclideanSpace ℝ (Fin n),
        {ξ | (∑ i : Fin q, ω i * ‖groupBlock 𝒢 i x‖) + ⟪u - x, ξ⟫_ℝ ≤
          ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖} by
      ext ξ; simp [mem_weightedGroupSubdiff_iff_forall_le]]
    exact isClosed_iInter fun _ ↦
      isClosed_le (continuous_const.add (continuous_const.inner continuous_id)) continuous_const
  exact Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨‖ω‖, fun _ hξ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_weightedGroupSubdiff h𝒢 hω hξ⟩)

private lemma isClosed_nonneg_smul_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) : IsClosed {z : E | ∃ lam : ℝ, 0 ≤ lam ∧ z = lam • w} := by
  rcases eq_or_ne w 0 with rfl | hw
  · convert isClosed_singleton (x := (0 : E)) using 1
    ext z; simp only [smul_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ ⟨0, le_rfl, hz⟩⟩
  · have hwp : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
    rw [show {z : E | ∃ lam : ℝ, 0 ≤ lam ∧ z = lam • w} =
        {z : E | 0 ≤ ⟪w, z⟫_ℝ} ∩ {z : E | z = (⟪w, z⟫_ℝ / ‖w‖ ^ 2) • w} by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun ⟨lam, hlam, h⟩ ↦ ?_, fun ⟨hinn, hz⟩ ↦ ⟨_, div_nonneg hinn hwp.le, hz⟩⟩
      rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hwp.ne']
      exact ⟨mul_nonneg hlam hwp.le, rfl⟩]
    exact (isClosed_le continuous_const (continuous_const.inner continuous_id)).inter
      (isClosed_eq continuous_id
        (((continuous_const.inner continuous_id).div_const (‖w‖ ^ 2)).smul continuous_const))

private lemma isClosed_add_of_isCompact_of_isClosed {E : Type*} [NormedAddCommGroup E]
    {K C : Set E} (hK : IsCompact K) (hC : IsClosed C) : IsClosed (K + C) := by
  rw [← isSeqClosed_iff_isClosed]; intro zSeq z hz_mem hz_lim
  have hex : ∀ t, ∃ p : E × E, p.1 ∈ K ∧ p.2 ∈ C ∧ p.1 + p.2 = zSeq t := fun t ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp (hz_mem t); exact ⟨(x, y), hx, hy, hxy⟩
  choose p hpK hpC hp_add using hex
  obtain ⟨x, hxK, κ, hκ, hx_lim⟩ := hK.tendsto_subseq hpK
  have hy_lim : Tendsto (fun t ↦ (p (κ t)).2) atTop (𝓝 (z - x)) := by
    rw [show (fun t ↦ (p (κ t)).2) = fun t ↦ zSeq (κ t) - (p (κ t)).1 by
      ext t; rw [← hp_add (κ t), add_sub_cancel_left]]
    exact (hz_lim.comp hκ.tendsto_atTop).sub hx_lim
  exact Set.mem_add.mpr ⟨x, hxK, z - x,
    hC.mem_of_tendsto hy_lim (Eventually.of_forall fun t ↦ hpC (κ t)), add_sub_cancel x z⟩

/-- Closedness of `girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde` whenever `0 < girSigma`. -/
theorem isClosed_girOptimalitySet (hψ : IsPenaltyPsi ψ) (h𝒢 : IsGroupPartition 𝒢)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} (hσk : 0 < girSigma φ A b σ xk)
    (xTilde : EuclideanSpace ℝ (Fin n)) (uTilde : EuclideanSpace ℝ (Fin m)) :
    IsClosed (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) := by
  rw [girOptimalitySet_def]
  by_cases hu : uTilde ∈ girBall φ A b σ xk
  · refine isClosed_add_of_isCompact_of_isClosed
      (isCompact_weightedGroupSubdiff h𝒢 (girOmega_nonneg hψ 𝒢 xk) xTilde) ?_
    by_cases hbd : ‖uTilde‖ ^ 2 - girSigma φ A b σ xk = 0
    · convert isClosed_nonneg_smul_ray (matVecLp (girMatrix φ A b xk)ᵀ uTilde) using 1
      ext z; simp only [Set.mem_image, mem_convexNormalCone_girBall_iff hσk hu, hbd, mul_zero,
        and_true, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨lam, hlam, rfl⟩, hz⟩ ↦ ⟨lam, hlam, hz ▸ map_smul _ lam uTilde⟩,
        fun ⟨lam, hlam, hz⟩ ↦ ⟨lam • uTilde, ⟨lam, hlam, rfl⟩, hz ▸ map_smul _ lam uTilde⟩⟩
    · convert isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin n))) using 1
      ext z; simp only [Set.mem_image, mem_convexNormalCone_girBall_iff hσk hu,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨_, ⟨lam, _, rfl, hcomp⟩, hvz⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨0, ⟨0, le_rfl, (zero_smul ℝ uTilde).symm, zero_mul _⟩, map_zero _⟩⟩
      rw [← hvz, (mul_eq_zero.mp hcomp).resolve_right hbd, zero_smul, map_zero]
  · rw [show VariationalAnalysis.convexNormalCone (girBall φ A b σ xk) uTilde = ∅ by
      ext v; simp only [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_empty_iff_false,
        iff_false, not_and]; exact fun hu' ↦ absurd hu' hu, Set.image_empty, Set.add_empty]
    exact isClosed_empty

/-- Slack residual sequence `ṽ^{k+1} = A_k x̃^{k+1} - b^k - ũ^{k+1}` (with `ṽ^0 = 0`). -/
def girVTildeSeq (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => 0
  | k + 1 => matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) -
      girRhs φ A b (xSeq k) - uTildeSeq (k + 1)

theorem girVTildeSeq_def (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq = fun idx ↦
      match idx with
      | 0 => 0
      | k + 1 => matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) -
          girRhs φ A b (xSeq k) - uTildeSeq (k + 1) := by rfl

@[simp] theorem girVTildeSeq_zero (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq 0 = 0 := by rfl

@[simp, grind =] theorem girVTildeSeq_succ (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1) =
      matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) -
        girRhs φ A b (xSeq k) - uTildeSeq (k + 1) := by rfl

/-- Bound `‖girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)‖ ≤ εSeq k` along an `IsGirRun`. -/
theorem norm_girVTildeSeq_succ_le
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    ‖girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)‖ ≤ εSeq k := by
  rw [girVTildeSeq_succ]
  exact (isGirSubproblemApprox_iff.mp ((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.2.1).2.1

/-- Convergence `girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1) → 0` as `k → ∞`. -/
theorem tendsto_girVTildeSeq_succ_zero
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto (fun k ↦ girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)) atTop (𝓝 0) :=
  squeeze_norm_zero hrun.tendsto_εSeq_zero (norm_girVTildeSeq_succ_le hrun)

private lemma sub_mem_of_mem_add_singleton {E : Type*} [AddCommGroup E] {S : Set E} {a b : E}
    (h : a ∈ S + {b}) : a - b ∈ S := by
  obtain ⟨g, hg, _, rfl, heq⟩ := Set.mem_add.mp h; rwa [← eq_sub_of_add_eq heq]

/-- Strong quadratic optimality inequality for `xTilde` when
`ξ ∈ weightedGroupSubdiff ω 𝒢 xTilde + {lam • matVecLp Akᵀ uTilde}`. -/
theorem girSubproblemStrongConvex_le {ω : EuclideanSpace ℝ (Fin q)} (hω : ∀ i, 0 ≤ ω i)
    (𝒢 : Fin q → Finset (Fin n)) (Ak : Matrix (Fin m) (Fin n) ℝ)
    (bk uTilde : EuclideanSpace ℝ (Fin m)) (xTilde ξ : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hopt : ξ ∈ weightedGroupSubdiff ω 𝒢 xTilde + {lam • matVecLp Akᵀ uTilde})
    (x : EuclideanSpace ℝ (Fin n)) :
    let vTilde := matVecLp Ak xTilde - bk - uTilde
    weightedGroupL1 ω 𝒢 xTilde - ⟪ξ, xTilde⟫_ℝ +
        (1 / 2 : ℝ) * lam * ‖matVecLp Ak xTilde - bk - vTilde‖ ^ 2 ≤
      weightedGroupL1 ω 𝒢 x - ⟪ξ, x⟫_ℝ +
        (1 / 2 : ℝ) * lam * ‖matVecLp Ak x - bk - vTilde‖ ^ 2 -
        (1 / 2 : ℝ) * lam * ‖matVecLp Ak xTilde - matVecLp Ak x‖ ^ 2 := by
  intro vTilde; have hu : matVecLp Ak xTilde - bk - vTilde = uTilde := sub_sub_self _ _
  have hsub := (mem_weightedGroupSubdiff_iff_forall_le ω 𝒢 xTilde _).mp
    (sub_mem_of_mem_add_singleton hopt) x
  rw [← weightedGroupL1_eq_sum_of_nonneg hω 𝒢 xTilde, ← weightedGroupL1_eq_sum_of_nonneg hω 𝒢 x,
    inner_sub_right, real_inner_smul_right, real_inner_comm (matVecLp Akᵀ uTilde) (x - xTilde),
    ← matVecLp_adjoint, ContinuousLinearMap.adjoint_inner_left, map_sub,
    real_inner_comm ξ (x - xTilde), inner_sub_right] at hsub
  have hpol : ‖matVecLp Ak x - bk - vTilde‖ ^ 2 = ‖uTilde‖ ^ 2 +
      2 * ⟪uTilde, matVecLp Ak x - matVecLp Ak xTilde⟫_ℝ +
        ‖matVecLp Ak xTilde - matVecLp Ak x‖ ^ 2 := by
    rw [show matVecLp Ak x - bk - vTilde = uTilde + (matVecLp Ak x - matVecLp Ak xTilde) by
      rw [← hu]; abel, norm_add_sq_real, norm_sub_rev (matVecLp Ak x) (matVecLp Ak xTilde)]
  rw [hu, hpol]; linarith

/-- Global minimization characterization of `xTilde` for the perturbed quadratic-penalized
subproblem objective when `0 ≤ lam`. -/
theorem isMinOn_girSubproblemAugmented {ω : EuclideanSpace ℝ (Fin q)} (hω : ∀ i, 0 ≤ ω i)
    (𝒢 : Fin q → Finset (Fin n)) (Ak : Matrix (Fin m) (Fin n) ℝ)
    (bk uTilde : EuclideanSpace ℝ (Fin m)) (xTilde ξ : EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    (hlam : 0 ≤ lam) (hopt : ξ ∈ weightedGroupSubdiff ω 𝒢 xTilde + {lam • matVecLp Akᵀ uTilde}) :
    let vTilde := matVecLp Ak xTilde - bk - uTilde
    IsMinOn (fun x ↦ weightedGroupL1 ω 𝒢 x - ⟪ξ, x⟫_ℝ +
        (1 / 2 : ℝ) * lam * ‖matVecLp Ak x - bk - vTilde‖ ^ 2) Set.univ xTilde := by
  intro vTilde
  rw [isMinOn_iff]
  intro x _
  have hsc := girSubproblemStrongConvex_le hω 𝒢 Ak bk uTilde xTilde ξ lam hopt x
  dsimp only [vTilde] at hsc ⊢
  have hnn : 0 ≤ (1 / 2 : ℝ) * lam * ‖matVecLp Ak xTilde - matVecLp Ak x‖ ^ 2 := by positivity
  linarith

private abbrev IsGirStepMultiplier (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ φ : ℝ → ℝ)
    (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (εk : ℝ) (xTilde : EuclideanSpace ℝ (Fin n))
    (uTilde : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  bregmanDivergence f ξ 0 ≤ εk ∧ 0 ≤ lam ∧
    ξ ∈ weightedGroupSubdiff (girOmega ψ 𝒢 xk) 𝒢 xTilde +
      {lam • matVecLp (girMatrix φ A b xk)ᵀ uTilde} ∧
    lam * (‖uTilde‖ ^ 2 - girSigma φ A b σ xk) = 0

private lemma exists_isGirStepMultiplier (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (k : ℕ) :
    ∃ p : EuclideanSpace ℝ (Fin n) × ℝ,
      IsGirStepMultiplier f ψ φ 𝒢 A b σ (xSeq k) (εSeq k)
        (xTildeSeq (k + 1)) (uTildeSeq (k + 1)) p.1 p.2 := by
  obtain ⟨ξ, hξ_mem, hξ_le⟩ := hf.exists_mem_bregmanDivergence_le_of_isClosed
    (isClosed_girOptimalitySet h.1 h𝒢 A b σ (hrun.girSigma_pos k) _ _)
    (isGirSubproblemApprox_iff.mp ((isGirRun_iff.mp hrun).2.2.2.2.2 k).2.2.1).1
  rw [girOptimalitySet_def, Set.mem_add] at hξ_mem
  obtain ⟨g, hg, _, ⟨v, hv, rfl⟩, hgw⟩ := hξ_mem
  rw [mem_convexNormalCone_girBall_iff (hrun.girSigma_pos k) (hrun.uTilde_mem_girBall k)] at hv
  obtain ⟨lam, hlam_nn, rfl, hcomp⟩ := hv
  exact ⟨(ξ, lam), hξ_le, hlam_nn, Set.mem_add.mpr ⟨g, hg,
    lam • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1)), rfl, by rwa [← map_smul]⟩,
    hcomp⟩

/-- Canonical subgradient residual sequence `ξ^k` extracted from composite optimality. -/
def girXiSeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (εSeq : ℕ → ℝ)
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (Classical.epsilon fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    IsGirStepMultiplier f ψ φ 𝒢 A b σ (xSeq k) (εSeq k)
      (xTildeSeq (k + 1)) (uTildeSeq (k + 1)) p.1 p.2).1

theorem girXiSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (εSeq : ℕ → ℝ)
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    girXiSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k =
      (Classical.epsilon fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        bregmanDivergence f p.1 0 ≤ εSeq k ∧ 0 ≤ p.2 ∧
          p.1 ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
            {p.2 • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))} ∧
          p.2 * (‖uTildeSeq (k + 1)‖ ^ 2 - girSigma φ A b σ (xSeq k)) = 0).1 := by rfl

/-- Canonical normal-cone multiplier sequence `λ̃_k ≥ 0` extracted from composite optimality. -/
def girLamTildeSeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ φ : ℝ → ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (εSeq : ℕ → ℝ)
    (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)) (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) : ℝ :=
  (Classical.epsilon fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
    IsGirStepMultiplier f ψ φ 𝒢 A b σ (xSeq k) (εSeq k)
      (xTildeSeq (k + 1)) (uTildeSeq (k + 1)) p.1 p.2).2

theorem girLamTildeSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ φ : ℝ → ℝ)
    (𝒢 : Fin q → Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k =
      (Classical.epsilon fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        bregmanDivergence f p.1 0 ≤ εSeq k ∧ 0 ≤ p.2 ∧
          p.1 ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
            {p.2 • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))} ∧
          p.2 * (‖uTildeSeq (k + 1)‖ ^ 2 - girSigma φ A b σ (xSeq k)) = 0).2 := by rfl

/-- If `∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k` along an `IsGirRun`, then `‖ξSeq k‖ → 0`. -/
theorem tendsto_norm_zero_of_bregmanDivergence_le_εSeq {ξSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hξ : ∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) :
    Tendsto (fun k ↦ ‖ξSeq k‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_tendsto_bregmanDivergence_zero hf
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrun.tendsto_εSeq_zero
      (fun k ↦ hf.bregmanDivergence_nonneg (ξSeq k) 0) hξ))

/-- Full optimality, vanishing-residual, complementary-slackness, and global minimization
properties of the canonical witness sequences `(girXiSeq, girLamTildeSeq)`. -/
theorem girXiSeq_girLamTildeSeq_spec (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    let ξSeq := girXiSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq
    let lamTildeSeq := girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq
    (∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) ∧
      Tendsto (fun k ↦ ‖ξSeq k‖) atTop (𝓝 0) ∧
      (∀ k, 0 ≤ lamTildeSeq k) ∧
      (∀ k, ξSeq k ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
        {lamTildeSeq k • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))}) ∧
      (∀ k, lamTildeSeq k * (‖uTildeSeq (k + 1)‖ ^ 2 - girSigma φ A b σ (xSeq k)) = 0) ∧
      (∀ k, lamTildeSeq k *
        (‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k) -
            girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)‖ ^ 2 -
          girSigma φ A b σ (xSeq k)) = 0) ∧
      (∀ k, IsMinOn (fun x ↦ weightedGroupL1 (girOmega ψ 𝒢 (xSeq k)) 𝒢 x - ⟪ξSeq k, x⟫_ℝ +
          (1 / 2 : ℝ) * lamTildeSeq k * ‖matVecLp (girMatrix φ A b (xSeq k)) x -
            girRhs φ A b (xSeq k) - girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)‖ ^ 2)
        Set.univ (xTildeSeq (k + 1))) := by
  have hstep : ∀ k, IsGirStepMultiplier f ψ φ 𝒢 A b σ (xSeq k) (εSeq k) (xTildeSeq (k + 1))
      (uTildeSeq (k + 1)) (girXiSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k)
      (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k) := fun k ↦
    Classical.epsilon_spec (exists_isGirStepMultiplier h h𝒢 hf hrun k)
  refine ⟨fun k ↦ (hstep k).1,
    tendsto_norm_zero_of_bregmanDivergence_le_εSeq hf hrun fun k ↦ (hstep k).1,
    fun k ↦ (hstep k).2.1, fun k ↦ (hstep k).2.2.1, fun k ↦ (hstep k).2.2.2,
    fun k ↦ by rw [girVTildeSeq_succ, sub_sub_self]; exact (hstep k).2.2.2, fun k ↦ ?_⟩
  rw [girVTildeSeq_succ]
  exact isMinOn_girSubproblemAugmented (girOmega_nonneg h.1 𝒢 _) 𝒢 _ _ _ _ _
    (hstep k).2.1 (hstep k).2.2.1

/-- Existence of subproblem residual and multiplier sequences `(ξSeq, lamTildeSeq)` satisfying
all composite optimality and variational characterizations along an `IsGirRun`. -/
theorem exists_girSubproblemMultipliers (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    ∃ (ξSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamTildeSeq : ℕ → ℝ),
      (∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) ∧
      Tendsto (fun k ↦ ‖ξSeq k‖) atTop (𝓝 0) ∧
      (∀ k, 0 ≤ lamTildeSeq k) ∧
      (∀ k, ξSeq k ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
        {lamTildeSeq k • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))}) ∧
      (∀ k, lamTildeSeq k * (‖uTildeSeq (k + 1)‖ ^ 2 - girSigma φ A b σ (xSeq k)) = 0) ∧
      (∀ k, IsMinOn (fun x ↦ weightedGroupL1 (girOmega ψ 𝒢 (xSeq k)) 𝒢 x - ⟪ξSeq k, x⟫_ℝ +
          (1 / 2 : ℝ) * lamTildeSeq k * ‖matVecLp (girMatrix φ A b (xSeq k)) x -
            girRhs φ A b (xSeq k) - girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)‖ ^ 2)
        Set.univ (xTildeSeq (k + 1))) := by
  have hs := girXiSeq_girLamTildeSeq_spec h h𝒢 hf hrun
  exact ⟨_, _, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩

end GirIterateBounds

end

end Papers.arxiv_2511_19163
