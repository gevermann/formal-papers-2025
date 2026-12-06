module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Lucian Toma, and Ion Necoara,
"Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to
power flow analysis", arXiv:2504.00783 (v1), https://arxiv.org/abs/2504.00783 (DOI:
10.23919/ECC57647.2023.10178179). Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2504_00783.Preliminaries

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Modified Projected Gauss–Newton Method and Global Convergence Analysis

Regularized linearized least-squares subproblem model $\Psi_M(y; x)$, the Modified Projected
Gauss–Newton (`MPG-N`) step operator $T_M(x)$, constant-schedule and adaptive doubling line-search
iterate generation, strong minimax projection duality for the subproblem, sufficient-descent
telescoping, Moreau-envelope proximal stationarity bounds, and $O(k^{-1/2})$ global proximal
subgradient convergence with limit-point Mordukhovich stationarity for `arXiv:2504.00783v1`.

## Main declarations

- `Papers.arxiv_2504_00783.mpgnModel`, `Papers.arxiv_2504_00783.mpgnModel_self`,
  `Papers.arxiv_2504_00783.convexOn_mpgnModel`,
  `Papers.arxiv_2504_00783.strongConvexOn_mpgnModel`,
  `Papers.arxiv_2504_00783.strictConvexOn_mpgnModel`,
  `Papers.arxiv_2504_00783.existsUnique_isMinOn_mpgnModel`, `Papers.arxiv_2504_00783.mpgnStep`,
  `Papers.arxiv_2504_00783.mpgnStep_mem`, `Papers.arxiv_2504_00783.isMinOn_mpgnModel_mpgnStep`,
  `Papers.arxiv_2504_00783.eq_mpgnStep_iff_isMinOn`,
  `Papers.arxiv_2504_00783.mpgnModel_mpgnStep_add_sq_le`,
  `Papers.arxiv_2504_00783.isMinOn_mpgnModel_zero_iff_eq_newtonRaphsonStep`.
- `Papers.arxiv_2504_00783.SatisfiesMPGNDescent`, `Papers.arxiv_2504_00783.IsMPGNSequence`,
  `Papers.arxiv_2504_00783.satisfiesMPGNDescent_of_sub_ge`, `Papers.arxiv_2504_00783.mpgnConstSeq`,
  `Papers.arxiv_2504_00783.isMPGNSequence_const`,
  `Papers.arxiv_2504_00783.exists_pow_two_mul_satisfiesMPGNDescent`,
  `Papers.arxiv_2504_00783.mpgnLineSearchStep`, `Papers.arxiv_2504_00783.mpgnLineSearchSeq`,
  `Papers.arxiv_2504_00783.isMPGNSequence_mpgnLineSearchSeq`,
  `Papers.arxiv_2504_00783.isMPGNSequence_mpgnLineSearchSeq_of_dyadic_mem`,
  `Papers.arxiv_2504_00783.lineSearch_overshoot_two_mul_counterexample`.
- `Papers.arxiv_2504_00783.mpgnDualObjective`, `Papers.arxiv_2504_00783.isMinOn_saddle_mpgn`,
  `Papers.arxiv_2504_00783.sInf_saddle_eq_mpgnDualObjective`,
  `Papers.arxiv_2504_00783.mpgnDualObjective_le_mpgnModel`,
  `Papers.arxiv_2504_00783.exists_mem_closedBall_mpgnDualObjective_eq`,
  `Papers.arxiv_2504_00783.mpgnModel_mpgnStep_eq_sSup_mpgnDualObjective`,
  `Papers.arxiv_2504_00783.erratum_subproblem_dual_counterexample`.
- `Papers.arxiv_2504_00783.mpgn_descent_step`, `Papers.arxiv_2504_00783.antitone_norm_mpgn`,
  `Papers.arxiv_2504_00783.sum_norm_sub_sq_mpgn_le`,
  `Papers.arxiv_2504_00783.summable_norm_sub_sq_mpgn`,
  `tendsto_norm_sub_sq_mpgn`, `tendsto_norm_sub_mpgn`,
  `Papers.arxiv_2504_00783.exists_tendsto_norm_mpgn`.
- `Papers.arxiv_2504_00783.one_div_mem_Ioo_iff_three_mul_lt`,
  `Papers.arxiv_2504_00783.norm_mpgn_succ_le_proxMu_add`,
  `Papers.arxiv_2504_00783.norm_proxMu_sub_mpgn_sq_le`,
  `Papers.arxiv_2504_00783.neg_smul_proxMu_sub_mem_hilbertFrechetSubdiff`,
  `Papers.arxiv_2504_00783.neg_smul_proxMu_sub_mem_hilbertLimitingSubdiff`,
  `Papers.arxiv_2504_00783.nonempty_hilbertLimitingSubdiff_proxMu`,
  `Papers.arxiv_2504_00783.subdiffDistZero_proxMu_le`,
  `Papers.arxiv_2504_00783.subdiffSlope_proxMu_le`,
  `Papers.arxiv_2504_00783.min_subdiffDistZero_proxMu_le`,
  `Papers.arxiv_2504_00783.isBigO_min_subdiffDistZero_proxMu`,
  `Papers.arxiv_2504_00783.zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq`,
  `Papers.arxiv_2504_00783.zero_mem_hilbertLimitingSubdiff_of_mapClusterPt`.

## Source correspondence

Anchored to `arXiv:2504.00783v1` (`main.tex`): Section I (Eq. (3), lines 88–95, 107–109),
Section III (Eq. (8), Eq. (9), Lemma 1, lines 212–282), and Section III-A (Lemma 2 with Eq. (10),
Lemma 4 with Eqs. (11)–(13), Theorem 1, lines 286–386).
-/

public section

open Filter Set Topology VariationalAnalysis Optimization
open scoped ENNReal NNReal InnerProductSpace Asymptotics
namespace Papers.arxiv_2504_00783

section SubproblemAndAlgorithmDefs
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Quadratically regularized linearized Gauss–Newton model $\Psi_M(y; x)$. -/
@[expose] noncomputable def mpgnModel (F : E → W) (M : ℝ) (x y : E) : ℝ :=
  ‖F x + fderiv ℝ F x (y - x)‖ + (M / 2) * ‖y - x‖ ^ 2
theorem mpgnModel_def (F : E → W) (M : ℝ) (x y : E) :
    mpgnModel F M x y = ‖F x + fderiv ℝ F x (y - x)‖ + (M / 2) * ‖y - x‖ ^ 2 := rfl
@[simp, grind =] theorem mpgnModel_self (F : E → W) (M : ℝ) (x : E) :
    mpgnModel F M x x = ‖F x‖ := by simp [mpgnModel_def]
/-- For `0 ≤ M`, `mpgnModel F M x` is everywhere nonnegative. -/
theorem mpgnModel_nonneg {M : ℝ} (hM : 0 ≤ M) (F : E → W) (x y : E) : 0 ≤ mpgnModel F M x y := by
  rw [mpgnModel_def]; positivity
/-- Continuity of `y ↦ mpgnModel F M x y` for any basepoint `x` and parameter `M`. -/
theorem continuous_mpgnModel (F : E → W) (M : ℝ) (x : E) : Continuous (mpgnModel F M x) :=
  (continuous_norm.comp (continuous_const.add ((fderiv ℝ F x).continuous.comp
    (continuous_id.sub continuous_const)))).add
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))
/-- Convexity of `mpgnModel F M x` on any convex set `C` when `0 ≤ M`. -/
theorem convexOn_mpgnModel {C : Set E} (hconv : Convex ℝ C) {M : ℝ} (hM : 0 ≤ M) (F : E → W)
    (x : E) : ConvexOn ℝ C (mpgnModel F M x) := by
  refine ⟨hconv, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [mpgnModel_def, smul_eq_mul]; let J := fderiv ℝ F x
  have hdiff : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
    rw [show (a • y₁ + b • y₂) - x = (a • y₁ + b • y₂) - (a + b) • x by rw [hab, one_smul]]; module
  have hlin : F x + J ((a • y₁ + b • y₂) - x) =
      a • (F x + J (y₁ - x)) + b • (F x + J (y₂ - x)) := by
    rw [hdiff, map_add, map_smul, map_smul, show F x + (a • J (y₁ - x) + b • J (y₂ - x)) =
      (a + b) • F x + (a • J (y₁ - x) + b • J (y₂ - x)) by rw [hab, one_smul]]; module
  have hnorm_lin := hlin ▸ (norm_add_le (a • (F x + J (y₁ - x))) (b • (F x + J (y₂ - x)))).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hnorm_sub := hdiff ▸ (norm_add_le (a • (y₁ - x)) (b • (y₂ - x))).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖(a • y₁ + b • y₂) - x‖ ^ 2 ≤ a * ‖y₁ - x‖ ^ 2 + b * ‖y₂ - x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2
    have h2 : a * ‖y₁ - x‖ ^ 2 + b * ‖y₂ - x‖ ^ 2 - (a * ‖y₁ - x‖ + b * ‖y₂ - x‖) ^ 2 =
        a * b * (‖y₁ - x‖ - ‖y₂ - x‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖y₁ - x‖ ^ 2), ← mul_one (b * ‖y₂ - x‖ ^ 2), ← hab]
      ring
    nlinarith [sq_nonneg (‖y₁ - x‖ - ‖y₂ - x‖), mul_nonneg ha hb]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ M / 2)]
/-- **Unconstrained zero-regularization recovery of the Newton–Raphson step**. -/
theorem isMinOn_mpgnModel_zero_iff_eq_newtonRaphsonStep {F : E → W} {x y : E} {J : E ≃L[ℝ] W}
    (hf : HasFDerivAt F (J : E →L[ℝ] W) x) :
    IsMinOn (mpgnModel F 0 x) Set.univ y ↔ y = newtonRaphsonStep F x J := by
  have hval (z : E) : mpgnModel F 0 x z = ‖F x + J (z - x)‖ := by simp [mpgnModel_def, hf.fderiv]
  have hnr : mpgnModel F 0 x (newtonRaphsonStep F x J) = 0 := by
    rw [hval, newtonRaphsonStep_def, sub_sub_cancel_left, map_neg, J.apply_symm_apply,
      add_neg_cancel, norm_zero]
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun hy z ↦ by rw [hy, hnr, hval]; exact norm_nonneg _⟩
  have hle0 : ‖F x + J (y - x)‖ ≤ 0 := by
    simpa only [hval y, hnr] using hmin (newtonRaphsonStep F x J)
  have hyx : y - x = -J.symm (F x) := by
    simpa [map_neg] using congrArg J.symm
      (eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (le_antisymm hle0 (norm_nonneg _))))
  rw [newtonRaphsonStep_def, ← sub_add_cancel y x, hyx]; abel
private lemma satisfiesMPGNAssumption_linearized {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (F : E → W) (x : E) :
    SatisfiesMPGNAssumption 0 (fun y ↦ F x + fderiv ℝ F x (y - x)) C := by
  let J := fderiv ℝ F x
  have hderiv (y : E) : HasFDerivAt (fun z ↦ F x + J (z - x)) J y := by
    simpa using (J.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add (F x)
  refine satisfiesMPGNAssumption_iff_nonempty.2 ⟨hclosed, hconv, ⟨le_rfl,
    fun y ↦ (hderiv y).differentiableAt, fun y₁ _ y₂ _ ↦ ?_⟩, hne⟩
  rw [(hderiv y₁).fderiv, (hderiv y₂).fderiv, sub_self, norm_zero, zero_mul]
private lemma mem_moreauResolventMu_linearized_iff {C : Set E} (hne : C.Nonempty) {M : ℝ}
    (hM : 0 < M) (F : E → W) (x y : E) :
    y ∈ moreauResolventMu M (constrainedLSObjective (fun z ↦ F x + fderiv ℝ F x (z - x)) C) x ↔
      y ∈ C ∧ IsMinOn (mpgnModel F M x) C y := by
  rw [mem_moreauResolventMu_iff hM, isMinOn_iff]; refine ⟨fun h ↦ ?_, fun ⟨hy, hmin⟩ z ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hne
    have hy : y ∈ C := by
      by_contra hnot; have h0 := h z₀
      rw [constrainedLSObjective_of_notMem hnot, constrainedLSObjective_of_mem hz₀,
        EReal.top_add_coe, ← EReal.coe_add] at h0
      exact not_le_of_gt (EReal.coe_lt_top _) h0
    refine ⟨hy, fun z hz ↦ ?_⟩; have hz_le := h z
    rwa [constrainedLSObjective_of_mem hy, constrainedLSObjective_of_mem hz, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff, ← mpgnModel_def, ← mpgnModel_def] at hz_le
  · by_cases hz : z ∈ C
    · rw [constrainedLSObjective_of_mem hy, constrainedLSObjective_of_mem hz, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff, ← mpgnModel_def, ← mpgnModel_def]
      exact hmin z hz
    · rw [constrainedLSObjective_of_notMem hz, EReal.top_add_coe]; exact le_top
/-- The Modified Projected Gauss–Newton (`MPG-N`) step operator $T_M(x)$. -/
@[expose] noncomputable def mpgnStep (F : E → W) (C : Set E) (M : ℝ) (x : E) : E :=
  proxMu M (constrainedLSObjective (fun y ↦ F x + fderiv ℝ F x (y - x)) C) x
theorem mpgnStep_def (F : E → W) (C : Set E) (M : ℝ) (x : E) : mpgnStep F C M x =
    proxMu M (constrainedLSObjective (fun y ↦ F x + fderiv ℝ F x (y - x)) C) x := rfl
/-- Sufficient-descent acceptance condition at `x` with parameter `M` and margin `δ`. -/
@[expose] def SatisfiesMPGNDescent (F : E → W) (C : Set E) (δ M : ℝ) (x : E) : Prop :=
  (δ / 2) * ‖mpgnStep F C M x - x‖ ^ 2 ≤
    mpgnModel F M x (mpgnStep F C M x) - ‖F (mpgnStep F C M x)‖
theorem satisfiesMPGNDescent_def (F : E → W) (C : Set E) (δ M : ℝ) (x : E) :
    SatisfiesMPGNDescent F C δ M x = ((δ / 2) * ‖mpgnStep F C M x - x‖ ^ 2 ≤
      mpgnModel F M x (mpgnStep F C M x) - ‖F (mpgnStep F C M x)‖) := rfl
@[simp, grind =] theorem satisfiesMPGNDescent_iff {F : E → W} {C : Set E} {δ M : ℝ} {x : E} :
    SatisfiesMPGNDescent F C δ M x ↔ (δ / 2) * ‖mpgnStep F C M x - x‖ ^ 2 ≤
      mpgnModel F M x (mpgnStep F C M x) - ‖F (mpgnStep F C M x)‖ := Iff.rfl
/-- Equivalence of `SatisfiesMPGNDescent` with `(constrainedLSObjective F C _).toReal` on `C`. -/
theorem satisfiesMPGNDescent_iff_toReal_constrainedLSObjective {F : E → W} {C : Set E} {δ M : ℝ}
    {x : E} (hmem : mpgnStep F C M x ∈ C) : SatisfiesMPGNDescent F C δ M x ↔
      (δ / 2) * ‖mpgnStep F C M x - x‖ ^ 2 ≤ mpgnModel F M x (mpgnStep F C M x) -
        (constrainedLSObjective F C (mpgnStep F C M x)).toReal := by
  rw [satisfiesMPGNDescent_iff, toReal_constrainedLSObjective_of_mem hmem]
/-- Trajectory `(x, M)` generated by the Modified Projected Gauss–Newton (`MPG-N`) algorithm. -/
@[expose] def IsMPGNSequence (F : E → W) (C : Set E) (L_F L₀ δ : ℝ) (x : ℕ → E)
    (M : ℕ → ℝ) : Prop :=
  0 < L₀ ∧ 0 < δ ∧ x 0 ∈ C ∧ ∀ k, L₀ ≤ M k ∧ M k ≤ 2 * L_F ∧
    SatisfiesMPGNDescent F C δ (M k) (x k) ∧ x (k + 1) = mpgnStep F C (M k) (x k)
theorem isMPGNSequence_def (F : E → W) (C : Set E) (L_F L₀ δ : ℝ) (x : ℕ → E) (M : ℕ → ℝ) :
    IsMPGNSequence F C L_F L₀ δ x M = (0 < L₀ ∧ 0 < δ ∧ x 0 ∈ C ∧
      ∀ k, L₀ ≤ M k ∧ M k ≤ 2 * L_F ∧ SatisfiesMPGNDescent F C δ (M k) (x k) ∧
        x (k + 1) = mpgnStep F C (M k) (x k)) := rfl
section SeqProjections
variable {F : E → W} {C : Set E} {L_F L₀ δ : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
@[simp, grind =] theorem isMPGNSequence_iff : IsMPGNSequence F C L_F L₀ δ x M ↔
    0 < L₀ ∧ 0 < δ ∧ x 0 ∈ C ∧ ∀ k, L₀ ≤ M k ∧ M k ≤ 2 * L_F ∧
      SatisfiesMPGNDescent F C δ (M k) (x k) ∧ x (k + 1) = mpgnStep F C (M k) (x k) := Iff.rfl
theorem IsMPGNSequence.L₀_pos (h : IsMPGNSequence F C L_F L₀ δ x M) : 0 < L₀ := h.1
theorem IsMPGNSequence.δ_pos (h : IsMPGNSequence F C L_F L₀ δ x M) : 0 < δ := h.2.1
theorem IsMPGNSequence.init_mem (h : IsMPGNSequence F C L_F L₀ δ x M) : x 0 ∈ C := h.2.2.1
theorem IsMPGNSequence.L₀_le (h : IsMPGNSequence F C L_F L₀ δ x M) (k : ℕ) : L₀ ≤ M k :=
  (h.2.2.2 k).1
theorem IsMPGNSequence.M_pos (h : IsMPGNSequence F C L_F L₀ δ x M) (k : ℕ) : 0 < M k :=
  lt_of_lt_of_le h.L₀_pos (h.L₀_le k)
theorem IsMPGNSequence.le_two_mul (h : IsMPGNSequence F C L_F L₀ δ x M) (k : ℕ) : M k ≤ 2 * L_F :=
  (h.2.2.2 k).2.1
theorem IsMPGNSequence.descent (h : IsMPGNSequence F C L_F L₀ δ x M) (k : ℕ) :
    SatisfiesMPGNDescent F C δ (M k) (x k) := (h.2.2.2 k).2.2.1
theorem IsMPGNSequence.succ_eq (h : IsMPGNSequence F C L_F L₀ δ x M) (k : ℕ) :
    x (k + 1) = mpgnStep F C (M k) (x k) := (h.2.2.2 k).2.2.2
end SeqProjections
/-- Constant-regularization MPG-N iterate sequence starting from `x₀` with fixed parameter `M`. -/
@[expose] noncomputable def mpgnConstSeq (F : E → W) (C : Set E) (M : ℝ) (x₀ : E) (k : ℕ) : E :=
  Nat.rec x₀ (fun _ y ↦ mpgnStep F C M y) k
theorem mpgnConstSeq_def (F : E → W) (C : Set E) (M : ℝ) (x₀ : E) (k : ℕ) :
    mpgnConstSeq F C M x₀ k = Nat.rec x₀ (fun _ y ↦ mpgnStep F C M y) k := rfl
@[simp, grind =] theorem mpgnConstSeq_zero (F : E → W) (C : Set E) (M : ℝ) (x₀ : E) :
    mpgnConstSeq F C M x₀ 0 = x₀ := rfl
@[simp, grind =] theorem mpgnConstSeq_succ (F : E → W) (C : Set E) (M : ℝ) (x₀ : E) (k : ℕ) :
    mpgnConstSeq F C M x₀ (k + 1) = mpgnStep F C M (mpgnConstSeq F C M x₀ k) := rfl
/-- Adaptive doubling line-search regularization parameter selected at `x`. -/
@[expose] noncomputable def mpgnLineSearchStep (F : E → W) (C : Set E) (δ M_init : ℝ) (x : E) : ℝ :=
  @dite ℝ (∃ j : ℕ, SatisfiesMPGNDescent F C δ ((2 : ℝ) ^ j * M_init) x)
    (Classical.propDecidable _)
    (fun hex ↦ (2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hex) * M_init) (fun _ ↦ M_init)
theorem mpgnLineSearchStep_def (F : E → W) (C : Set E) (δ M_init : ℝ) (x : E) :
    mpgnLineSearchStep F C δ M_init x =
      @dite ℝ (∃ j : ℕ, SatisfiesMPGNDescent F C δ ((2 : ℝ) ^ j * M_init) x)
        (Classical.propDecidable _)
        (fun hex ↦ (2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hex) * M_init)
        (fun _ ↦ M_init) := rfl
/-- Coupled state `(x_k, M_trial_k)` of the adaptive doubling line-search MPG-N method. -/
@[expose] noncomputable def mpgnLineSearchState (F : E → W) (C : Set E) (L₀ δ M_init : ℝ) (x₀ : E) :
    ℕ → E × ℝ
  | 0 => (x₀, M_init)
  | k + 1 =>
    let cur := mpgnLineSearchState F C L₀ δ M_init x₀ k
    let Mk := mpgnLineSearchStep F C δ cur.2 cur.1; (mpgnStep F C Mk cur.1, max (Mk / 2) L₀)
/-- Adaptive doubling line-search iterate sequence `x_k` generated from `(x₀, M_init)`. -/
@[expose] noncomputable def mpgnLineSearchSeq (F : E → W) (C : Set E) (L₀ δ M_init : ℝ)
    (x₀ : E) (k : ℕ) : E := (mpgnLineSearchState F C L₀ δ M_init x₀ k).1
theorem mpgnLineSearchSeq_def (F : E → W) (C : Set E) (L₀ δ M_init : ℝ) (x₀ : E) (k : ℕ) :
    mpgnLineSearchSeq F C L₀ δ M_init x₀ k = (mpgnLineSearchState F C L₀ δ M_init x₀ k).1 := rfl
/-- Adaptive doubling line-search regularization sequence `M_k` along `mpgnLineSearchSeq`. -/
@[expose] noncomputable def mpgnLineSearchReg (F : E → W) (C : Set E) (L₀ δ M_init : ℝ)
    (x₀ : E) (k : ℕ) : ℝ := mpgnLineSearchStep F C δ
      (mpgnLineSearchState F C L₀ δ M_init x₀ k).2
      (mpgnLineSearchState F C L₀ δ M_init x₀ k).1
theorem mpgnLineSearchReg_def (F : E → W) (C : Set E) (L₀ δ M_init : ℝ) (x₀ : E) (k : ℕ) :
    mpgnLineSearchReg F C L₀ δ M_init x₀ k = mpgnLineSearchStep F C δ
      (mpgnLineSearchState F C L₀ δ M_init x₀ k).2
      (mpgnLineSearchState F C L₀ δ M_init x₀ k).1 := rfl
end SubproblemAndAlgorithmDefs

section SubproblemModelInner
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- Strong convexity of `mpgnModel F M x` with modulus `M` on any convex set `C`. -/
theorem strongConvexOn_mpgnModel {C : Set E} (hconv : Convex ℝ C) (F : E → W) (M : ℝ) (x : E) :
    StrongConvexOn C M (mpgnModel F M x) := by
  rw [strongConvexOn_iff_convex]
  have hdecomp : (fun y : E ↦ mpgnModel F M x y - M / 2 * ‖y‖ ^ 2) =
      fun y ↦ mpgnModel F 0 x y + (-M * ⟪x, y⟫_ℝ + (M / 2) * ‖x‖ ^ 2) := by
    ext y; simp only [mpgnModel_def, zero_div, zero_mul, add_zero]
    rw [norm_sub_sq_real, real_inner_comm y x]; ring
  rw [hdecomp]
  refine (convexOn_mpgnModel hconv le_rfl F x).add ⟨hconv, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  obtain rfl := eq_sub_of_add_eq hab; exact le_of_eq (by ring)
/-- Strict convexity of `mpgnModel F M x` on any convex set `C` when `0 < M`. -/
theorem strictConvexOn_mpgnModel {C : Set E} (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W)
    (x : E) : StrictConvexOn ℝ C (mpgnModel F M x) :=
  (strongConvexOn_mpgnModel hconv F M x).strictConvexOn hM
private lemma strongConvexOn_quadratic_growth {C : Set E} {M : ℝ} {φ : E → ℝ} {yStar y : E}
    (hsc : StrongConvexOn C M φ) (hyStar : yStar ∈ C) (hmin : IsMinOn φ C yStar) (hy : y ∈ C) :
    φ yStar + (M / 2) * ‖y - yStar‖ ^ 2 ≤ φ y := by
  set B : ℝ := (M / 2) * ‖y - yStar‖ ^ 2
  have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : φ yStar + (1 - t) * B ≤ φ y := by
    have ha : 0 ≤ 1 - t := sub_nonneg.2 ht1.le
    have hineq := hsc.2 hyStar hy ha ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev yStar y] at hineq
    have hlow := isMinOn_iff.1 hmin _ (hsc.1 hyStar hy ha ht0.le (sub_add_cancel 1 t))
    exact le_of_mul_le_mul_left (show t * (φ yStar + (1 - t) * B) ≤ t * φ y by
      change t * (φ yStar + (1 - t) * (M / 2 * ‖y - yStar‖ ^ 2)) ≤ t * φ y; linarith) ht0
  by_contra hgt; push Not at hgt; have hB_pos : 0 < B := by linarith [isMinOn_iff.1 hmin _ hy]
  set ε : ℝ := φ yStar + B - φ y; have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set t : ℝ := min (1 / 2) (ε / (2 * B))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε_pos (by positivity))
  have htB : t * B ≤ ε / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB_pos.le).trans_eq
    (by field_simp [hB_pos.ne'])
  linarith [hstep t ht0 ((min_le_left _ _).trans_lt (by norm_num))]
end SubproblemModelInner

section SubproblemOperatorAndLineSearch
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- **Existence and uniqueness of the MPG-N subproblem minimizer** on `C` with `0 < M`. -/
theorem existsUnique_isMinOn_mpgnModel {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) :
    ∃! y : E, y ∈ C ∧ IsMinOn (mpgnModel F M x) C y := by
  simpa only [mem_moreauResolventMu_linearized_iff hne hM F x] using
    existsUnique_mem_moreauResolventMu_constrainedLSObjective
      (satisfiesMPGNAssumption_linearized hne hclosed hconv F x) hM x
/-- Feasibility `mpgnStep F C M x ∈ C` for nonempty closed convex `C` and `0 < M`. -/
theorem mpgnStep_mem {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) : mpgnStep F C M x ∈ C :=
  mpgnStep_def F C M x ▸ proxMu_constrainedLSObjective_mem
    (satisfiesMPGNAssumption_linearized hne hclosed hconv F x) hM x
/-- Global optimality of `mpgnStep F C M x` for `mpgnModel F M x` over `C` when `0 < M`. -/
theorem isMinOn_mpgnModel_mpgnStep {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) :
    IsMinOn (mpgnModel F M x) C (mpgnStep F C M x) :=
  ((mem_moreauResolventMu_linearized_iff hne hM F x _).1 (mpgnStep_def F C M x ▸
    proxMu_mem_moreauResolventMu_constrainedLSObjective
      (satisfiesMPGNAssumption_linearized hne hclosed hconv F x) hM x)).2
/-- Unique-minimizer characterization of `mpgnStep F C M x` on nonempty closed convex `C`. -/
theorem eq_mpgnStep_iff_isMinOn {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) {F : E → W} {x y : E} :
    y = mpgnStep F C M x ↔ y ∈ C ∧ IsMinOn (mpgnModel F M x) C y :=
  let hstep := ⟨mpgnStep_mem hne hclosed hconv hM F x,
    isMinOn_mpgnModel_mpgnStep hne hclosed hconv hM F x⟩
  ⟨fun hy ↦ hy ▸ hstep, fun hy ↦ (existsUnique_isMinOn_mpgnModel hne hclosed hconv hM F x).unique
    hy hstep⟩
/-- Pointwise optimality `mpgnModel F M x (mpgnStep F C M x) ≤ mpgnModel F M x y` for `y ∈ C`. -/
theorem mpgnModel_mpgnStep_le {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C) {M : ℝ}
    (hM : 0 < M) (F : E → W) (x : E) {y : E} (hy : y ∈ C) :
    mpgnModel F M x (mpgnStep F C M x) ≤ mpgnModel F M x y :=
  isMinOn_iff.1 (isMinOn_mpgnModel_mpgnStep ⟨y, hy⟩ hclosed hconv hM F x) _ hy
/-- Basepoint majorization `mpgnModel F M x (mpgnStep F C M x) ≤ ‖F x‖` when `x ∈ C` and `0 < M`. -/
theorem mpgnModel_mpgnStep_le_norm {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C) {M : ℝ}
    (hM : 0 < M) (F : E → W) {x : E} (hx : x ∈ C) : mpgnModel F M x (mpgnStep F C M x) ≤ ‖F x‖ :=
  (mpgnModel_mpgnStep_le hclosed hconv hM F x hx).trans_eq (mpgnModel_self F M x)
/-- **Strong-convexity quadratic growth around `mpgnStep`** on closed convex `C` for `0 < M`. -/
theorem mpgnModel_mpgnStep_add_sq_le {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) {y : E} (hy : y ∈ C) :
    mpgnModel F M x (mpgnStep F C M x) + (M / 2) * ‖y - mpgnStep F C M x‖ ^ 2 ≤
      mpgnModel F M x y :=
  strongConvexOn_quadratic_growth (strongConvexOn_mpgnModel hconv F M x)
    (mpgnStep_mem ⟨y, hy⟩ hclosed hconv hM F x)
    (isMinOn_mpgnModel_mpgnStep ⟨y, hy⟩ hclosed hconv hM F x) hy
/-- Every iterate of an `IsMPGNSequence` on a closed convex set `C` remains feasible in `C`. -/
theorem IsMPGNSequence.mem_C {F : E → W} {C : Set E} {L_F L₀ δ : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
    (h : IsMPGNSequence F C L_F L₀ δ x M) (hclosed : IsClosed C) (hconv : Convex ℝ C) (k : ℕ) :
    x k ∈ C := by
  induction k with
  | zero => exact h.init_mem
  | succ k ih => rw [h.succ_eq k]; exact mpgnStep_mem ⟨x k, ih⟩ hclosed hconv (h.M_pos k) F (x k)
/-- **Sufficient-regularization guarantee for MPG-N descent** when `0 < M` and `δ ≤ M - L_F`. -/
theorem satisfiesMPGNDescent_of_sub_ge {F : E → W} {C : Set E} {L_F δ M : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) {x : E} (hx : x ∈ C) (hM : 0 < M)
    (hδ : δ ≤ M - L_F) : SatisfiesMPGNDescent F C δ M x := by
  rw [satisfiesMPGNDescent_iff, mpgnModel_def]
  have hy := mpgnStep_mem ⟨x, hx⟩ hass.isClosed hass.convex hM F x
  nlinarith [norm_sub_linearized_le_of_isLipschitzJacobianOn hass.convex hass.lipschitzJacobian
    hy hx, mul_le_mul_of_nonneg_right (show δ / 2 ≤ (M - L_F) / 2 by linarith)
      (sq_nonneg ‖mpgnStep F C M x - x‖)]
/-- **Known-`L_F` constructibility**: for `0 < δ ≤ L_F` and `0 < L₀ ≤ L_F + δ`, constant `L_F + δ`
generates an `IsMPGNSequence` from any `x₀ ∈ C`. -/
theorem isMPGNSequence_const {F : E → W} {C : Set E} {L_F L₀ δ : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) {x₀ : E} (hx₀ : x₀ ∈ C) (hL₀ : 0 < L₀)
    (hL₀_le : L₀ ≤ L_F + δ) (hδ : 0 < δ) (hδL : δ ≤ L_F) :
    IsMPGNSequence F C L_F L₀ δ (mpgnConstSeq F C (L_F + δ) x₀) (fun _ ↦ L_F + δ) := by
  have hM_pos : 0 < L_F + δ := by linarith [hass.lipschitzJacobian.nonneg]
  have hmem (k : ℕ) : mpgnConstSeq F C (L_F + δ) x₀ k ∈ C := by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [mpgnConstSeq_succ]; exact mpgnStep_mem ⟨_, ih⟩ hass.isClosed hass.convex hM_pos F _
  exact ⟨hL₀, hδ, hx₀, fun k ↦ ⟨hL₀_le, by linarith,
    satisfiesMPGNDescent_of_sub_ge hass (hmem k) hM_pos (by linarith), rfl⟩⟩
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] in
private lemma nat_cast_le_two_pow (j : ℕ) : (j : ℝ) ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
/-- **Finite termination of doubling line search** at `x ∈ C` with `0 < M_init`. -/
theorem exists_pow_two_mul_satisfiesMPGNDescent {F : E → W} {C : Set E} {L_F M_init : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) {x : E} (hx : x ∈ C) (hM_init : 0 < M_init)
    (δ : ℝ) : ∃ j : ℕ, SatisfiesMPGNDescent F C δ ((2 : ℝ) ^ j * M_init) x :=
  let ⟨j, hj⟩ := exists_nat_ge ((L_F + δ) / M_init)
  ⟨j, satisfiesMPGNDescent_of_sub_ge hass hx (by positivity) (by
    linarith [(div_le_iff₀ hM_init).1 hj,
      mul_le_mul_of_nonneg_right (nat_cast_le_two_pow j) hM_init.le])⟩
/-- Acceptance and sharp interval bounds for `mpgnLineSearchStep` at `x ∈ C` with `0 < M_init`. -/
theorem mpgnLineSearchStep_spec {F : E → W} {C : Set E} {L_F M_init : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) {x : E} (hx : x ∈ C) (hM_init : 0 < M_init) (δ : ℝ) :
    SatisfiesMPGNDescent F C δ (mpgnLineSearchStep F C δ M_init x) x ∧
      M_init ≤ mpgnLineSearchStep F C δ M_init x ∧
      mpgnLineSearchStep F C δ M_init x ≤ max M_init (2 * (L_F + δ)) ∧
      ((∃ N : ℕ, (2 : ℝ) ^ N * M_init ∈ Icc (L_F + δ) (2 * L_F)) →
        mpgnLineSearchStep F C δ M_init x ≤ 2 * L_F) := by
  classical
  have hex := exists_pow_two_mul_satisfiesMPGNDescent hass hx hM_init δ
  rw [show mpgnLineSearchStep F C δ M_init x =
    (2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hex) * M_init by
      rw [mpgnLineSearchStep_def, dite_eq_left hex]]
  set j := @Nat.find _ (Classical.decPred _) hex
  refine ⟨@Nat.find_spec _ (Classical.decPred _) hex,
    le_mul_of_one_le_left hM_init.le (one_le_pow₀ (by norm_num)), ?_, fun ⟨N, hNl, hNh⟩ ↦ ?_⟩
  · rcases eq_or_ne j 0 with hj0 | hj_pos
    · rw [hj0, pow_zero, one_mul]; exact le_max_left _ _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos
      have hm_lt : m < j := hm ▸ Nat.lt_succ_self m
      have hnot := @Nat.find_min _ (Classical.decPred _) hex m hm_lt
      have hm_ub : (2 : ℝ) ^ m * M_init < L_F + δ := by
        by_contra hge; push Not at hge
        exact hnot (satisfiesMPGNDescent_of_sub_ge hass hx (by positivity) (by linarith))
      exact (show (2 : ℝ) ^ j * M_init < 2 * (L_F + δ) by rw [hm, pow_succ']; linarith).le.trans
        (le_max_right _ _)
  · have hj_le_N : j ≤ N := @Nat.find_min' _ (Classical.decPred _) hex N
      (satisfiesMPGNDescent_of_sub_ge hass hx (by positivity) (by linarith))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj_le_N) hM_init.le).trans
      hNh
/-- **Adaptive line-search constructibility** of `(mpgnLineSearchSeq, mpgnLineSearchReg)`. -/
theorem isMPGNSequence_mpgnLineSearchSeq {F : E → W} {C : Set E} {L_F L₀ δ M_init : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) {x₀ : E} (hx₀ : x₀ ∈ C) (hL₀ : 0 < L₀) (hδ : 0 < δ)
    (hM_low : L₀ ≤ M_init) (hM_high : M_init ≤ 2 * (L_F + δ)) :
    SatisfiesMPGNAssumption (L_F + δ) F C ∧ IsMPGNSequence F C (L_F + δ) L₀ δ
      (mpgnLineSearchSeq F C L₀ δ M_init x₀) (mpgnLineSearchReg F C L₀ δ M_init x₀) := by
  have hinv (k : ℕ) : (mpgnLineSearchState F C L₀ δ M_init x₀ k).1 ∈ C ∧
      L₀ ≤ (mpgnLineSearchState F C L₀ δ M_init x₀ k).2 ∧
      (mpgnLineSearchState F C L₀ δ M_init x₀ k).2 ≤ 2 * (L_F + δ) := by
    induction k with
    | zero => exact ⟨hx₀, hM_low, hM_high⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hMk_low, hMk_high⟩; have htp := lt_of_lt_of_le hL₀ hMk_low
      have hspec := mpgnLineSearchStep_spec hass hxk htp δ
      have hMk_ub := hspec.2.2.1.trans (max_le hMk_high le_rfl)
      exact ⟨mpgnStep_mem ⟨_, hxk⟩ hass.isClosed hass.convex (lt_of_lt_of_le htp hspec.2.1) F _,
        le_max_right _ _, max_le (by linarith) (hM_low.trans hM_high)⟩
  refine ⟨⟨hass.isClosed, hass.convex, hass.lipschitzJacobian.mono (by linarith) Subset.rfl,
    hass.2.2.2⟩, hL₀, hδ, hx₀, fun k ↦ ?_⟩
  rcases hinv k with ⟨hxk, hlow_k, hhigh_k⟩
  have hspec := mpgnLineSearchStep_spec hass hxk (lt_of_lt_of_le hL₀ hlow_k) δ
  exact ⟨hlow_k.trans hspec.2.1, hspec.2.2.1.trans (max_le hhigh_k le_rfl), hspec.1, rfl⟩

/-- **Exact-`L_F` adaptive doubling line-search constructibility under dyadic grid alignment**: if a
dyadic multiple `(2 : ℝ) ^ N * L₀` lies in `[L_F + δ, 2 * L_F]`, then starting from `M_init = L₀`
guarantees `M k ≤ 2 * L_F` at every iteration, yielding `IsMPGNSequence F C L_F L₀ δ` with the
original Lipschitz modulus `L_F`. -/
theorem isMPGNSequence_mpgnLineSearchSeq_of_dyadic_mem {F : E → W} {C : Set E} {L_F L₀ δ : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) {x₀ : E} (hx₀ : x₀ ∈ C) (hL₀ : 0 < L₀) (hδ : 0 < δ)
    {N : ℕ} (hdyadic : (2 : ℝ) ^ N * L₀ ∈ Icc (L_F + δ) (2 * L_F)) :
    IsMPGNSequence F C L_F L₀ δ
      (mpgnLineSearchSeq F C L₀ δ L₀ x₀) (mpgnLineSearchReg F C L₀ δ L₀ x₀) := by
  classical
  have step_idx (k : ℕ) :
      (mpgnLineSearchState F C L₀ δ L₀ x₀ k).1 ∈ C ∧
        ∃ r ≤ N, (mpgnLineSearchState F C L₀ δ L₀ x₀ k).2 = (2 : ℝ) ^ r * L₀ := by
    induction k with
    | zero => exact ⟨hx₀, 0, Nat.zero_le N, by simp [mpgnLineSearchState]⟩
    | succ k ih =>
      rcases ih with ⟨hxk, r, hrN, hr_eq⟩
      let cur := mpgnLineSearchState F C L₀ δ L₀ x₀ k
      change cur.1 ∈ C at hxk
      have htp : 0 < cur.2 := by rw [hr_eq]; positivity
      have hex := exists_pow_two_mul_satisfiesMPGNDescent hass hxk htp δ
      set j := @Nat.find _ (Classical.decPred _) hex
      have hj_le : j ≤ N - r := @Nat.find_min' _ (Classical.decPred _) hex (N - r)
        (satisfiesMPGNDescent_of_sub_ge hass hxk (by positivity) (by
          rw [hr_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hrN]; linarith [hdyadic.1]))
      have hstep_eq : mpgnLineSearchStep F C δ cur.2 cur.1 = (2 : ℝ) ^ j * cur.2 := by
        rw [mpgnLineSearchStep_def, dite_eq_left hex]
      have hMk_eq : mpgnLineSearchStep F C δ cur.2 cur.1 = (2 : ℝ) ^ (r + j) * L₀ := by
        rw [hstep_eq, hr_eq, ← mul_assoc, ← pow_add, add_comm]
      have hMk_pos : 0 < mpgnLineSearchStep F C δ cur.2 cur.1 := by
        rw [hMk_eq]; positivity
      refine ⟨mpgnStep_mem ⟨_, hxk⟩ hass.isClosed hass.convex hMk_pos F _, ?_⟩
      change ∃ r' ≤ N, max (mpgnLineSearchStep F C δ cur.2 cur.1 / 2) L₀ = (2 : ℝ) ^ r' * L₀
      rw [hMk_eq]
      rcases eq_or_ne (r + j) 0 with h0 | hpos
      · refine ⟨0, Nat.zero_le N, ?_⟩
        rw [h0, pow_zero, one_mul, max_eq_right (by linarith)]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        refine ⟨m, by omega, ?_⟩
        have hhalf : (2 : ℝ) ^ (r + j) * L₀ / 2 = (2 : ℝ) ^ m * L₀ := by
          rw [hm, pow_succ]; ring
        have hm_ge : L₀ ≤ (2 : ℝ) ^ m * L₀ :=
          le_mul_of_one_le_left hL₀.le (one_le_pow₀ (by norm_num))
        rw [hhalf, max_eq_left hm_ge]
  refine ⟨hL₀, hδ, hx₀, fun k ↦ ?_⟩
  rcases step_idx k with ⟨hxk, r, hrN, hr_eq⟩
  have htp : 0 < (mpgnLineSearchState F C L₀ δ L₀ x₀ k).2 := by rw [hr_eq]; positivity
  have hex := exists_pow_two_mul_satisfiesMPGNDescent hass hxk htp δ
  set j := @Nat.find _ (Classical.decPred _) hex
  have hj_le : j ≤ N - r := @Nat.find_min' _ (Classical.decPred _) hex (N - r)
    (satisfiesMPGNDescent_of_sub_ge hass hxk (by positivity) (by
      rw [hr_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hrN]; linarith [hdyadic.1]))
  have hstep_eq : mpgnLineSearchStep F C δ
      (mpgnLineSearchState F C L₀ δ L₀ x₀ k).2 (mpgnLineSearchState F C L₀ δ L₀ x₀ k).1 =
      (2 : ℝ) ^ j * (mpgnLineSearchState F C L₀ δ L₀ x₀ k).2 := by
    rw [mpgnLineSearchStep_def, dite_eq_left hex]
  have hreg_eq : mpgnLineSearchReg F C L₀ δ L₀ x₀ k = (2 : ℝ) ^ (r + j) * L₀ := by
    rw [mpgnLineSearchReg_def, hstep_eq, hr_eq, ← mul_assoc, ← pow_add, add_comm]
  have hspec := mpgnLineSearchStep_spec hass hxk htp δ
  have hrj_le : r + j ≤ N := by omega
  refine ⟨?_, ?_, hspec.1, rfl⟩
  · rw [hreg_eq]; exact le_mul_of_one_le_left hL₀.le (one_le_pow₀ (by norm_num))
  · rw [hreg_eq]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hrj_le) hL₀.le).trans
      hdyadic.2

/-- **Counterexample to an unconditional `M_k ≤ 2 * L_F` bound in doubling line search**: on
`E = EuclideanSpace ℝ (Fin 1)` with `C = Set.univ`, `F z = ((1 / 2) * (z 0) ^ 2) • e₀` (`L_F = 1`),
`δ = 1 / 2 < L_F`, `L₀ = M_init = 3 / 5 < L_F`, and `x₀ = e₀`, the doubling line search rejects
`3 / 5` and `6 / 5` and selects `M₀ = 12 / 5 > 2 * L_F`. -/
theorem lineSearch_overshoot_two_mul_counterexample :
    let E := EuclideanSpace ℝ (Fin 1); let e₀ : E := EuclideanSpace.single (0 : Fin 1) 1
    let F : E → E := fun z ↦ ((1 / 2 : ℝ) * (z 0) ^ 2) • e₀
    let x₀ : E := (1 : ℝ) • e₀
    SatisfiesMPGNAssumption 1 F Set.univ ∧
      mpgnLineSearchReg F Set.univ (3 / 5) (1 / 2) (3 / 5) x₀ 0 = 12 / 5 ∧
      2 * (1 : ℝ) < mpgnLineSearchReg F Set.univ (3 / 5) (1 / 2) (3 / 5) x₀ 0 ∧
      ¬ IsMPGNSequence F Set.univ 1 (3 / 5) (1 / 2)
        (mpgnLineSearchSeq F Set.univ (3 / 5) (1 / 2) (3 / 5) x₀)
        (mpgnLineSearchReg F Set.univ (3 / 5) (1 / 2) (3 / 5) x₀) := by
  classical
  intro E e₀ F x₀
  have he₀_coord (i : Fin 1) : e₀ i = 1 := by
    rcases Subsingleton.elim i 0 with rfl
    change (PiLp.single (β := fun _ : Fin 1 ↦ ℝ) 2 (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1
    rw [PiLp.ofLp_single, Pi.single_apply]; simp
  have hvec (v : E) : v = (v 0) • e₀ := PiLp.ext fun i ↦ by
    rcases Subsingleton.elim i 0 with rfl
    change v 0 = v 0 * e₀ 0; rw [he₀_coord 0, mul_one]
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hnorm_eq (v : E) : ‖v‖ = |v 0| := by
    conv_lhs => rw [hvec v]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  have hsmul_coord (t : ℝ) : (t • e₀) 0 = t := by
    change t * e₀ 0 = t; rw [he₀_coord 0, mul_one]
  let p₀ : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfderiv (z : E) : HasFDerivAt F ((z 0) • ContinuousLinearMap.id ℝ E) z := by
    have hsq : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * (p₀ w) ^ 2) ((z 0) • p₀) z := by
      have hpz : HasFDerivAt p₀ (p₀ : E →L[ℝ] ℝ) z := p₀.hasFDerivAt
      have h := (hpz.mul hpz).const_mul (1 / 2 : ℝ)
      have hfn : (fun y ↦ (1 / 2 : ℝ) * (⇑p₀ * ⇑p₀) y) = fun w ↦ (1 / 2 : ℝ) * (p₀ w) ^ 2 := by
        ext w; simp [sq]
      rw [hfn] at h
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change (1 / 2 : ℝ) * (z 0 * v 0 + z 0 * v 0) = z 0 * v 0; ring
    refine (hsq.smul_const e₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, p₀]
    conv_rhs => rw [hvec v]
    rw [smul_smul]; rfl
  have hass : SatisfiesMPGNAssumption 1 F Set.univ := by
    refine satisfiesMPGNAssumption_iff_nonempty.2 ⟨isClosed_univ, convex_univ,
      ⟨by norm_num, fun z ↦ (hfderiv z).differentiableAt, fun z₁ _ z₂ _ ↦ ?_⟩, ⟨0, mem_univ 0⟩⟩
    rw [(hfderiv z₁).fderiv, (hfderiv z₂).fderiv, ← sub_smul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(z₁ 0 - z₂ 0) • v‖ ≤ 1 * ‖z₁ - z₂‖ * ‖v‖
    rw [norm_smul, Real.norm_eq_abs, one_mul, hnorm_eq (z₁ - z₂), WithLp.ofLp_sub, Pi.sub_apply]
  have hx₀_coord : x₀ 0 = 1 := hsmul_coord 1
  have hFx₀ : F x₀ = (1 / 2 : ℝ) • e₀ := by simp [F, hx₀_coord]
  have hJx₀ : fderiv ℝ F x₀ = ContinuousLinearMap.id ℝ E := by
    rw [(hfderiv x₀).fderiv, hx₀_coord, one_smul]
  let yStar : E := (1 / 2 : ℝ) • e₀
  have hstep_le {M : ℝ} (hM_pos : 0 < M) (hM_le : M ≤ 2) :
      mpgnStep F Set.univ M x₀ = yStar := by
    symm; rw [eq_mpgnStep_iff_isMinOn ⟨0, mem_univ 0⟩ isClosed_univ convex_univ hM_pos]
    refine ⟨mem_univ yStar, isMinOn_iff.2 fun y _ ↦ ?_⟩
    have heval (w : E) :
        mpgnModel F M x₀ w = |1 / 2 + (w 0 - 1)| + (M / 2) * (w 0 - 1) ^ 2 := by
      rw [mpgnModel_def, hFx₀, hJx₀, ContinuousLinearMap.id_apply]
      have hwy : w - x₀ = (w 0 - 1) • e₀ := by
        conv_lhs => rw [hvec w]
        change (w 0) • e₀ - (1 : ℝ) • e₀ = (w 0 - 1) • e₀; rw [sub_smul]
      have hlin : (1 / 2 : ℝ) • e₀ + (w - x₀) = (1 / 2 + (w 0 - 1)) • e₀ := by
        rw [hwy, ← add_smul]
      rw [hlin, hwy, hnorm_eq, hnorm_eq, hsmul_coord, hsmul_coord, sq_abs]
    rw [heval yStar, heval y, show yStar 0 = 1 / 2 from hsmul_coord (1 / 2)]
    have hM_star : |(1 / 2 : ℝ) + (1 / 2 - 1)| + (M / 2) * (1 / 2 - 1) ^ 2 = M / 8 := by
      norm_num; ring
    rw [hM_star]
    by_cases hsign : 0 ≤ (1 / 2 : ℝ) + (y 0 - 1)
    · rw [abs_of_nonneg hsign]
      nlinarith [sq_nonneg (y 0 - 1 / 2)]
    · rw [abs_of_neg (lt_of_not_ge hsign)]
      nlinarith [sq_nonneg (y 0 - 1 / 2)]
  have hnot_le {M : ℝ} (hM_pos : 0 < M) (hM_lt : M < 3 / 2) :
      ¬ SatisfiesMPGNDescent F Set.univ (1 / 2) M x₀ := by
    have hM_le2 : M ≤ 2 := by linarith
    rw [satisfiesMPGNDescent_iff, hstep_le hM_pos hM_le2, mpgnModel_def, hFx₀, hJx₀,
      ContinuousLinearMap.id_apply]
    have hyx : yStar - x₀ = (-1 / 2 : ℝ) • e₀ := by
      change (1 / 2 : ℝ) • e₀ - (1 : ℝ) • e₀ = (-1 / 2 : ℝ) • e₀; rw [← sub_smul]; norm_num
    have hlin : (1 / 2 : ℝ) • e₀ + (yStar - x₀) = 0 := by
      rw [hyx, ← add_smul]; norm_num
    have hFy : F yStar = (1 / 8 : ℝ) • e₀ := by
      simp only [F, show yStar 0 = 1 / 2 from hsmul_coord (1 / 2)]; norm_num
    rw [hlin, hyx, hFy, norm_zero, zero_add, norm_smul, norm_smul, he₀_norm, mul_one, mul_one]
    norm_num; linarith
  have hex := exists_pow_two_mul_satisfiesMPGNDescent hass (mem_univ x₀)
    (by norm_num : (0 : ℝ) < 3 / 5) (1 / 2)
  have hfind2 : @Nat.find _ (Classical.decPred _) hex = 2 := by
    rw [Nat.find_eq_iff]
    refine ⟨satisfiesMPGNDescent_of_sub_ge hass (mem_univ x₀) (by norm_num) (by norm_num),
      fun m hm ↦ ?_⟩
    interval_cases m
    · exact hnot_le (by norm_num) (by norm_num)
    · exact hnot_le (by norm_num) (by norm_num)
  have hst0 : mpgnLineSearchState F Set.univ (3 / 5) (1 / 2) (3 / 5) x₀ 0 = (x₀, 3 / 5) := rfl
  have hreg0 : mpgnLineSearchReg F Set.univ (3 / 5) (1 / 2) (3 / 5) x₀ 0 = 12 / 5 := by
    rw [mpgnLineSearchReg_def, hst0, mpgnLineSearchStep_def, dite_eq_left hex, hfind2]
    norm_num
  refine ⟨hass, hreg0, by rw [hreg0]; norm_num, fun hseq ↦ ?_⟩
  have hle := hseq.le_two_mul 0
  rw [hreg0] at hle; norm_num at hle
end SubproblemOperatorAndLineSearch

section SubproblemDuality
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
/-- Metric-projection dual objective for the MPG-N subproblem:
$\frac{M}{2}\|\Pi_C(x - \frac{1}{M}\nabla F(x)^\top s) - x + \frac{1}{M}\nabla F(x)^\top s\|^2
- \frac{1}{2M}\|\nabla F(x)^\top s\|^2 + \langle s, F(x) \rangle$. -/
@[expose] noncomputable def mpgnDualObjective (F : E → W) (C : Set E) (M : ℝ) (x : E) (s : W) : ℝ :=
  (M / 2) * ‖Optimization.metricProj C
      (x - (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s) -
      x + (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s‖ ^ 2 -
    (1 / (2 * M)) * ‖(ContinuousLinearMap.adjoint (fderiv ℝ F x)) s‖ ^ 2 + ⟪s, F x⟫_ℝ
theorem mpgnDualObjective_def (F : E → W) (C : Set E) (M : ℝ) (x : E) (s : W) :
    mpgnDualObjective F C M x s =
      (M / 2) * ‖Optimization.metricProj C
          (x - (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s) -
          x + (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s‖ ^ 2 -
        (1 / (2 * M)) * ‖(ContinuousLinearMap.adjoint (fderiv ℝ F x)) s‖ ^ 2 + ⟪s, F x⟫_ℝ := rfl
private lemma saddle_complete_square {M : ℝ} (hM : 0 < M) (F : E → W) (x y : E) (s : W) :
    ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2 =
      (M / 2) * ‖y - x + (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s‖ ^ 2 -
        (1 / (2 * M)) * ‖(ContinuousLinearMap.adjoint (fderiv ℝ F x)) s‖ ^ 2 + ⟪s, F x⟫_ℝ := by
  set g : E := (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s
  rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
    norm_add_sq_real (y - x) ((1 / M) • g), real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), real_inner_comm (y - x) g]
  field_simp [hM.ne']; ring
private lemma dual_add_sq_le_saddle {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) (s : W) {y : E} (hy : y ∈ C) :
    mpgnDualObjective F C M x s + (M / 2) * ‖y - Optimization.metricProj C
        (x - (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s)‖ ^ 2 ≤
      ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2 := by
  set g : E := (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s
  set z : E := x - (1 / M) • g; set p : E := Optimization.metricProj C z
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv z hy
  have hrewrite (w : E) : w - x + (1 / M) • g = w - z := by simp only [z]; abel
  rw [saddle_complete_square hM F x y s, mpgnDualObjective_def]
  change (M / 2) * ‖p - x + (1 / M) • g‖ ^ 2 - (1 / (2 * M)) * ‖g‖ ^ 2 + ⟪s, F x⟫_ℝ +
      (M / 2) * ‖y - p‖ ^ 2 ≤
    (M / 2) * ‖y - x + (1 / M) • g‖ ^ 2 - (1 / (2 * M)) * ‖g‖ ^ 2 + ⟪s, F x⟫_ℝ
  rw [hrewrite p, hrewrite y, show ‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * ⟪z - p, y - p⟫_ℝ + ‖p - z‖ ^ 2 by
    rw [show y - z = (y - p) + (p - z) by abel, norm_add_sq_real,
      show p - z = -(z - p) by abel, inner_neg_right, real_inner_comm (y - p) (z - p)]; ring]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hM.le hvi]
/-- **Inner saddle minimization via metric projection**: `metricProj C (x - (1 / M) • J† s)`
uniquely minimizes `y ↦ ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2` on `C` with
minimum value `mpgnDualObjective F C M x s`. -/
theorem isMinOn_saddle_mpgn {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) (s : W) :
    let p := Optimization.metricProj C
      (x - (1 / M) • (ContinuousLinearMap.adjoint (fderiv ℝ F x)) s)
    p ∈ C ∧ (⟪s, F x + fderiv ℝ F x (p - x)⟫_ℝ + (M / 2) * ‖p - x‖ ^ 2 =
        mpgnDualObjective F C M x s) ∧
      IsMinOn (fun y ↦ ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2) C p ∧
      ∀ y ∈ C, IsMinOn (fun z ↦ ⟪s, F x + fderiv ℝ F x (z - x)⟫_ℝ + (M / 2) * ‖z - x‖ ^ 2) C y →
        y = p := by
  intro p; have hp_mem : p ∈ C := Optimization.metricProj_mem hne hclosed hconv _
  have hp_val : ⟪s, F x + fderiv ℝ F x (p - x)⟫_ℝ + (M / 2) * ‖p - x‖ ^ 2 =
      mpgnDualObjective F C M x s := saddle_complete_square hM F x p s
  have hp_min : IsMinOn (fun y ↦ ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2) C p :=
    isMinOn_iff.2 fun y hy ↦ by
      rw [hp_val]; nlinarith [dual_add_sq_le_saddle hne hclosed hconv hM F x s hy,
        sq_nonneg ‖y - p‖, hM.le]
  refine ⟨hp_mem, hp_val, hp_min, fun y hy hy_min ↦ ?_⟩
  have hle := (isMinOn_iff.1 hy_min _ hp_mem).trans_eq hp_val
  have hq := dual_add_sq_le_saddle hne hclosed hconv hM F x s hy
  change mpgnDualObjective F C M x s + (M / 2) * ‖y - p‖ ^ 2 ≤
    ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2 at hq
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith : (M / 2) * ‖y - p‖ ^ 2 ≤ 0) (by positivity)) (sq_nonneg _))))
/-- Infimum of the inner saddle quadratic over `C` equals `mpgnDualObjective F C M x s`. -/
theorem sInf_saddle_eq_mpgnDualObjective {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) (s : W) :
    sInf ((fun y ↦ ⟪s, F x + fderiv ℝ F x (y - x)⟫_ℝ + (M / 2) * ‖y - x‖ ^ 2) '' C) =
      mpgnDualObjective F C M x s := by
  obtain ⟨hp_mem, hp_val, hp_min, _⟩ := isMinOn_saddle_mpgn hne hclosed hconv hM F x s
  exact le_antisymm (hp_val ▸ csInf_le ⟨mpgnDualObjective F C M x s, forall_mem_image.2 fun y hy ↦
    hp_val ▸ isMinOn_iff.1 hp_min _ hy⟩ ⟨_, hp_mem, rfl⟩) (le_csInf (hne.image _)
    (forall_mem_image.2 fun y hy ↦ hp_val ▸ isMinOn_iff.1 hp_min _ hy))
/-- **Weak duality for the MPG-N subproblem** on closed convex `C` for `0 < M` and `‖s‖ ≤ 1`. -/
theorem mpgnDualObjective_le_mpgnModel {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) {s : W} (hs : s ∈ Metric.closedBall (0 : W) 1)
    {y : E} (hy : y ∈ C) : mpgnDualObjective F C M x s ≤ mpgnModel F M x y := by
  have hs_norm : ‖s‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
  obtain ⟨_, hp_val, hp_min, _⟩ := isMinOn_saddle_mpgn ⟨y, hy⟩ hclosed hconv hM F x s
  have h1 := hp_val.symm.trans_le (isMinOn_iff.1 hp_min _ hy)
  have h2 := (real_inner_le_norm s (F x + fderiv ℝ F x (y - x))).trans
    (by nlinarith [norm_nonneg (F x + fderiv ℝ F x (y - x))] :
      ‖s‖ * ‖F x + fderiv ℝ F x (y - x)‖ ≤ ‖F x + fderiv ℝ F x (y - x)‖)
  rw [mpgnModel_def]; linarith
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
private lemma nonneg_of_forall_pos_lt_one {A K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ A + t * K) : 0 ≤ A := by
  by_contra hneg; push Not at hneg; set t : ℝ := min (1 / 2) ((-A) / (2 * (K + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have htK : t * K ≤ (-A) / 2 := (show t * K ≤ t * (K + 1) by nlinarith [ht0.le]).trans
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [show K + 1 ≠ 0 by positivity]))
  linarith [h t ht0 ((min_le_left _ _).trans_lt (by norm_num))]
/-- **Strong duality and dual attainment for the MPG-N subproblem**: on complete real Hilbert
spaces `E` and `W`, some `sStar ∈ Metric.closedBall 0 1` attains
`mpgnModel F M x (mpgnStep F C M x)`. -/
theorem exists_mem_closedBall_mpgnDualObjective_eq {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) :
    ∃ sStar ∈ Metric.closedBall (0 : W) 1,
      mpgnDualObjective F C M x sStar = mpgnModel F M x (mpgnStep F C M x) := by
  set yStar : E := mpgnStep F C M x; have hyStar := mpgnStep_mem hne hclosed hconv hM F x
  have hmin := isMinOn_mpgnModel_mpgnStep hne hclosed hconv hM F x
  let J : E →L[ℝ] W := fderiv ℝ F x; set rStar : W := F x + J (yStar - x)
  suffices hex : ∃ sStar : W, ‖sStar‖ ≤ 1 ∧ ⟪sStar, rStar⟫_ℝ = ‖rStar‖ ∧
      ∀ y ∈ C, 0 ≤ ⟪sStar, J (y - yStar)⟫_ℝ + M * ⟪yStar - x, y - yStar⟫_ℝ by
    obtain ⟨sStar, hs_norm, hs_r, hs_vi⟩ := hex
    have hs_ball : sStar ∈ Metric.closedBall (0 : W) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hs_norm
    refine ⟨sStar, hs_ball, le_antisymm
      (mpgnDualObjective_le_mpgnModel hclosed hconv hM F x hs_ball hyStar) ?_⟩
    obtain ⟨hp_mem, hp_val, _, _⟩ := isMinOn_saddle_mpgn hne hclosed hconv hM F x sStar
    set p := Optimization.metricProj C (x - (1 / M) • J.adjoint sStar); rw [← hp_val, mpgnModel_def]
    change ‖rStar‖ + (M / 2) * ‖yStar - x‖ ^ 2 ≤ ⟪sStar, F x + J (p - x)⟫_ℝ + (M / 2) * ‖p - x‖ ^ 2
    rw [show F x + J (p - x) = rStar + J (p - yStar) by
        rw [show p - x = (yStar - x) + (p - yStar) by abel, map_add, ← add_assoc], inner_add_right,
      hs_r, show ‖p - x‖ ^ 2 = ‖yStar - x‖ ^ 2 + 2 * ⟪yStar - x, p - yStar⟫_ℝ + ‖p - yStar‖ ^ 2 by
        rw [show p - x = (yStar - x) + (p - yStar) by abel, norm_add_sq_real]]
    nlinarith [hs_vi p hp_mem, sq_nonneg ‖p - yStar‖, hM.le]
  by_cases hr : rStar = 0
  · have hdir (y : E) (hy : y ∈ C) : -M * ⟪yStar - x, y - yStar⟫_ℝ ≤ ‖J (y - yStar)‖ := by
      set d := y - yStar; suffices h0 : 0 ≤ ‖J d‖ + M * ⟪yStar - x, d⟫_ℝ by linarith
      refine nonneg_of_forall_pos_lt_one (K := (M / 2) * ‖d‖ ^ 2) (by positivity) fun t ht0 ht1 ↦ ?_
      have hle := isMinOn_iff.1 hmin _
        (hconv hyStar hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t))
      have hyt_eq : (1 - t) • yStar + t • y - x = (yStar - x) + t • d := by simp only [d]; module
      rw [mpgnModel_def, mpgnModel_def] at hle
      change ‖rStar‖ + (M / 2) * ‖yStar - x‖ ^ 2 ≤
        ‖F x + J ((1 - t) • yStar + t • y - x)‖ + (M / 2) * ‖(1 - t) • yStar + t • y - x‖ ^ 2 at hle
      rw [hyt_eq, map_add, ← add_assoc, show F x + J (yStar - x) = rStar from rfl, hr, norm_zero,
        zero_add, zero_add, map_smul, norm_smul, Real.norm_of_nonneg ht0.le, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hle
      exact le_of_mul_le_mul_left (show t * 0 ≤
        t * (‖J d‖ + M * ⟪yStar - x, d⟫_ℝ + t * ((M / 2) * ‖d‖ ^ 2)) by linarith) ht0
    set U : Set (W × ℝ) := {p | ‖p.1‖ < p.2}
    let A : E → W × ℝ := fun y ↦ (J (y - yStar), -M * ⟪yStar - x, y - yStar⟫_ℝ); set V := A '' C
    have hU_conv : Convex ℝ U := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
      simp only [U, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hp₁ hp₂ ⊢
      have htri := (norm_add_le (a • p₁.1) (b • p₂.1)).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; simpa using hp₂
      · exact htri.trans_lt (by nlinarith)
    have hV_conv : Convex ℝ V := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
      refine ⟨a • y₁ + b • y₂, hconv hy₁ hy₂ ha hb hab, ?_⟩
      have hcomb : (a • y₁ + b • y₂) - yStar = a • (y₁ - yStar) + b • (y₂ - yStar) := by
        rw [show (a • y₁ + b • y₂) - yStar = (a • y₁ + b • y₂) - (a + b) • yStar by
          rw [hab, one_smul]]; module
      ext
      · simp only [A, hcomb, map_add, map_smul, Prod.smul_fst, Prod.fst_add]
      · simp only [A, hcomb, inner_add_right, real_inner_smul_right, Prod.smul_snd, Prod.snd_add,
          smul_eq_mul]; ring
    obtain ⟨φ, u, hφU, hφV⟩ := geometric_hahn_banach_open hU_conv
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd) hV_conv (Set.disjoint_left.2
        (by rintro _ hpU ⟨y, hyC, rfl⟩; exact not_lt_of_ge (hdir y hyC) hpU))
    have hu_le : u ≤ 0 := (hφV _ ⟨yStar, hyStar, by simp [A]⟩).trans_eq (map_zero φ)
    have hu_ge : 0 ≤ u := by
      by_contra hu_neg; push Not at hu_neg; set t : ℝ := (-u) / (2 * (|φ (0, 1)| + 1))
      have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
      have hφt : φ (0, t) = t * φ (0, 1) := by
        rw [show ((0 : W), t) = t • ((0 : W), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
      have habs : |t * φ (0, 1)| ≤ (-u) / 2 := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact (show t * |φ (0, 1)| ≤ t * (|φ (0, 1)| + 1) by nlinarith [ht_pos.le]).trans_eq
          (by simp only [t]; field_simp [show |φ (0, 1)| + 1 ≠ 0 by positivity])
      have hlt := hφU (0, t) (by simp [U, ht_pos]); rw [hφt] at hlt
      linarith [neg_abs_le (t * φ (0, 1))]
    have hu0 : u = 0 := le_antisymm hu_le hu_ge; subst hu0; set τ : ℝ := -φ (0, 1)
    have hτ_pos : 0 < τ := neg_pos.2 (hφU _ (by simp [U] : ((0 : W), (1 : ℝ)) ∈ U))
    let ℓ : W →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ W ℝ)
    set sStar : W := τ⁻¹ • (InnerProductSpace.toDual ℝ W).symm ℓ
    have hφ_decomp (w : W) (r : ℝ) : φ (w, r) = τ * ⟪sStar, w⟫_ℝ - τ * r := by
      rw [show (w, r) = ContinuousLinearMap.inl ℝ W ℝ w + r • ((0 : W), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, smul_eq_mul, show ⟪sStar, w⟫_ℝ = τ⁻¹ * ℓ w by
          simp only [sStar, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]]
      change ℓ w + r * φ (0, 1) = τ * (τ⁻¹ * ℓ w) - τ * r; field_simp [hτ_pos.ne']; ring
    have hs_norm : ‖sStar‖ ≤ 1 := by
      by_cases hs0 : sStar = 0
      · simp [hs0]
      · have hpos : 0 < ‖sStar‖ := norm_pos_iff.2 hs0
        by_contra hgt1; push Not at hgt1; set r : ℝ := (1 + ‖sStar‖) / 2
        have hlt := hφU (‖sStar‖⁻¹ • sStar, r) (by
          simp only [U, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hpos.ne']; dsimp [r]; linarith)
        rw [hφ_decomp, real_inner_smul_right, real_inner_self_eq_norm_sq,
          show ‖sStar‖⁻¹ * ‖sStar‖ ^ 2 = ‖sStar‖ by field_simp [hpos.ne']] at hlt
        have hsr := lt_of_mul_lt_mul_left (by linarith : τ * ‖sStar‖ < τ * r) hτ_pos.le
        dsimp [r] at hsr; linarith
    refine ⟨sStar, hs_norm, by simp [hr], fun y hy ↦ ?_⟩
    have hV_ge := hφV (A y) ⟨y, hy, rfl⟩; simp only [A, hφ_decomp] at hV_ge
    exact le_of_mul_le_mul_left (show τ * 0 ≤
      τ * (⟪sStar, J (y - yStar)⟫_ℝ + M * ⟪yStar - x, y - yStar⟫_ℝ) by linarith) hτ_pos
  · have hr_pos : 0 < ‖rStar‖ := norm_pos_iff.2 hr; set sStar : W := ‖rStar‖⁻¹ • rStar
    have hs_norm : ‖sStar‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hr_pos.ne']
    have hs_r : ⟪sStar, rStar⟫_ℝ = ‖rStar‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hr_pos.ne']
    refine ⟨sStar, hs_norm, hs_r, fun y hy ↦ ?_⟩; set d : E := y - yStar; set v : W := J d
    refine nonneg_of_forall_pos_lt_one (K := ‖v‖ ^ 2 / (2 * ‖rStar‖) + (M / 2) * ‖d‖ ^ 2)
      (by positivity) fun t ht0 ht1 ↦ ?_
    have hle := isMinOn_iff.1 hmin _
      (hconv hyStar hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t))
    have hyt_eq : (1 - t) • yStar + t • y - x = (yStar - x) + t • d := by simp only [d]; module
    rw [mpgnModel_def, mpgnModel_def] at hle
    change ‖rStar‖ + (M / 2) * ‖yStar - x‖ ^ 2 ≤
      ‖F x + J ((1 - t) • yStar + t • y - x)‖ + (M / 2) * ‖(1 - t) • yStar + t • y - x‖ ^ 2 at hle
    have hnorm_ub : ‖rStar + t • v‖ - ‖rStar‖ ≤
        t * ⟪sStar, v⟫_ℝ + t ^ 2 * (‖v‖ ^ 2 / (2 * ‖rStar‖)) :=
      le_of_mul_le_mul_left ((show 2 * ‖rStar‖ * (‖rStar + t • v‖ - ‖rStar‖) ≤
          ‖rStar + t • v‖ ^ 2 - ‖rStar‖ ^ 2 by
        nlinarith [sq_nonneg (‖rStar + t • v‖ - ‖rStar‖)]).trans_eq
        (by rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
          mul_pow]; simp only [sStar, real_inner_smul_left]; field_simp [hr_pos.ne']; ring))
        (by positivity)
    have hquad_eq : ‖(1 - t) • yStar + t • y - x‖ ^ 2 - ‖yStar - x‖ ^ 2 =
        2 * t * ⟪yStar - x, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [hyt_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht0.le, mul_pow]; ring
    rw [show F x + J ((1 - t) • yStar + t • y - x) = rStar + t • v by
      rw [hyt_eq, map_add, map_smul, ← add_assoc]] at hle
    exact le_of_mul_le_mul_left (show t * 0 ≤ t * (⟪sStar, v⟫_ℝ + M * ⟪yStar - x, d⟫_ℝ +
      t * (‖v‖ ^ 2 / (2 * ‖rStar‖) + (M / 2) * ‖d‖ ^ 2)) by
        nlinarith [mul_nonneg hM.le (sq_nonneg ‖d‖)]) ht0
/-- **Minimax projection-dual identity** on nonempty closed convex `C` with `0 < M`. -/
theorem mpgnModel_mpgnStep_eq_sSup_mpgnDualObjective {C : Set E} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {M : ℝ} (hM : 0 < M) (F : E → W) (x : E) :
    mpgnModel F M x (mpgnStep F C M x) =
      sSup (mpgnDualObjective F C M x '' Metric.closedBall (0 : W) 1) := by
  obtain ⟨sStar, hsStar, heq⟩ := exists_mem_closedBall_mpgnDualObjective_eq hne hclosed hconv hM F x
  have hyStar := mpgnStep_mem hne hclosed hconv hM F x
  have hball_ne : (Metric.closedBall (0 : W) 1).Nonempty := ⟨sStar, hsStar⟩
  have hbdd : BddAbove (mpgnDualObjective F C M x '' Metric.closedBall (0 : W) 1) :=
    ⟨mpgnModel F M x (mpgnStep F C M x), forall_mem_image.2 fun s hs ↦
      mpgnDualObjective_le_mpgnModel hclosed hconv hM F x hs hyStar⟩
  exact le_antisymm (heq ▸ le_csSup hbdd ⟨sStar, hsStar, rfl⟩) (csSup_le (hball_ne.image _)
    (forall_mem_image.2 fun s hs ↦ mpgnDualObjective_le_mpgnModel hclosed hconv hM F x hs hyStar))
/-- **Counterexample to the un-differentiated quadratic term in the subproblem dual display**. -/
theorem erratum_subproblem_dual_counterexample :
    let E := EuclideanSpace ℝ (Fin 1); let e₀ : E := EuclideanSpace.single (0 : Fin 1) 1
    let F : E → E := fun _ ↦ e₀
    let paperDual : E → ℝ := fun s ↦
      ((1 : ℝ) / 2) * ‖Optimization.metricProj Set.univ
          ((0 : E) - (1 / (1 : ℝ)) • (ContinuousLinearMap.adjoint (fderiv ℝ F 0)) s) -
          0 + (1 / (1 : ℝ)) • (ContinuousLinearMap.adjoint (fderiv ℝ F 0)) s‖ ^ 2 -
        (1 / (2 * (1 : ℝ))) * ⟪F 0, s⟫_ℝ ^ 2 + ⟪s, F 0⟫_ℝ
    SatisfiesMPGNAssumption 1 F Set.univ ∧ mpgnModel F 1 0 (mpgnStep F Set.univ 1 0) = 1 ∧
      sSup (paperDual '' Metric.closedBall (0 : E) 1) = 1 / 2 ∧
      mpgnModel F 1 0 (mpgnStep F Set.univ 1 0) ≠ sSup (paperDual '' Metric.closedBall 0 1) := by
  intro E e₀ F paperDual; have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hfderiv0 : fderiv ℝ F 0 = 0 := fderiv_const_apply e₀
  have hass : SatisfiesMPGNAssumption 1 F Set.univ := satisfiesMPGNAssumption_iff_nonempty.2
    ⟨isClosed_univ, convex_univ, ⟨by norm_num, differentiable_const e₀, fun _ _ _ _ ↦ by
      simp [F, fderiv_const_apply, norm_nonneg]⟩, ⟨0, mem_univ 0⟩⟩
  have hstep0 : (0 : E) = mpgnStep F Set.univ 1 0 := by
    rw [eq_mpgnStep_iff_isMinOn ⟨0, mem_univ 0⟩ isClosed_univ convex_univ one_pos]
    refine ⟨mem_univ 0, isMinOn_iff.2 fun y _ ↦ ?_⟩
    simp only [mpgnModel_def, hfderiv0, zero_apply, add_zero, sub_zero, norm_zero, F, he₀]
    linarith [sq_nonneg ‖y‖]
  have hprimal : mpgnModel F 1 0 (mpgnStep F Set.univ 1 0) = 1 := by
    rw [← hstep0, mpgnModel_self]; exact he₀
  have hpaper_eval (s : E) : paperDual s = -(1 / 2 : ℝ) * ⟪e₀, s⟫_ℝ ^ 2 + ⟪e₀, s⟫_ℝ := by
    simp only [paperDual, hfderiv0, map_zero, zero_apply, smul_zero, sub_zero,
      Optimization.metricProj_eq_self (mem_univ (0 : E)), add_zero, norm_zero, F,
      real_inner_comm s e₀]; ring
  have hpaper_le (s : E) : paperDual s ≤ 1 / 2 := by
    rw [hpaper_eval s]; nlinarith [sq_nonneg (⟪e₀, s⟫_ℝ - 1)]
  have he₀_ball : e₀ ∈ Metric.closedBall (0 : E) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, he₀]
  have hpaper_e₀ : paperDual e₀ = 1 / 2 := by
    rw [hpaper_eval e₀, real_inner_self_eq_norm_sq, he₀]; ring
  have hsup : sSup (paperDual '' Metric.closedBall (0 : E) 1) = 1 / 2 :=
    le_antisymm (csSup_le ⟨paperDual e₀, ⟨e₀, he₀_ball, rfl⟩⟩
      (forall_mem_image.2 fun s _ ↦ hpaper_le s))
      (hpaper_e₀ ▸ le_csSup ⟨1 / 2, forall_mem_image.2 fun s _ ↦ hpaper_le s⟩ ⟨e₀, he₀_ball, rfl⟩)
  exact ⟨hass, hprimal, hsup, by rw [hprimal, hsup]; norm_num⟩
end SubproblemDuality

private lemma sum_Icc_pred_eq_sum_range (g : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, g (j - 1) = ∑ m ∈ Finset.range k, g m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]; simp
/-- Equivalence `1 / μ ∈ Set.Ioo 0 (1 / (3 * L_F)) ↔ 3 * L_F < μ` for `0 < L_F`. -/
theorem one_div_mem_Ioo_iff_three_mul_lt {L_F μ : ℝ} (hLF : 0 < L_F) :
    1 / μ ∈ Ioo 0 (1 / (3 * L_F)) ↔ 3 * L_F < μ := by
  have h3 : 0 < 3 * L_F := by positivity
  exact ⟨fun ⟨hpos, hlt⟩ ↦ (one_div_lt_one_div (one_div_pos.1 hpos) h3).1 hlt,
    fun hgt ↦ ⟨one_div_pos.2 (h3.trans hgt), (one_div_lt_one_div (h3.trans hgt) h3).2 hgt⟩⟩

section ConvergenceAnalysis
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

section DescentAndSummability
variable {F : E → W} {C : Set E} {L_F L₀ δ : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
  (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
include hass hseq
/-- **One-step objective decrease of MPG-N**: `(δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ ‖F (x k)‖ -
‖F (x (k + 1))‖`. -/
theorem mpgn_descent_step (k : ℕ) :
    (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ ‖F (x k)‖ - ‖F (x (k + 1))‖ := by
  have hdesc := satisfiesMPGNDescent_iff.1 (hseq.descent k); rw [← hseq.succ_eq k] at hdesc
  have hmod := mpgnModel_mpgnStep_le_norm hass.isClosed hass.convex (hseq.M_pos k) F
    (hseq.mem_C hass.isClosed hass.convex k)
  rw [← hseq.succ_eq k] at hmod; linarith
/-- Objective decrease of `constrainedLSObjective F C` in `.toReal` along `IsMPGNSequence`. -/
theorem mpgn_descent_step_toReal (k : ℕ) :
    (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ (constrainedLSObjective F C (x k)).toReal -
      (constrainedLSObjective F C (x (k + 1))).toReal := by
  rw [toReal_constrainedLSObjective_of_mem (hseq.mem_C hass.isClosed hass.convex k),
    toReal_constrainedLSObjective_of_mem (hseq.mem_C hass.isClosed hass.convex (k + 1))]
  exact mpgn_descent_step hass hseq k
/-- Monotone nonincreasing property of residual norms `k ↦ ‖F (x k)‖` along `IsMPGNSequence`. -/
theorem antitone_norm_mpgn : Antitone (fun k ↦ ‖F (x k)‖) := antitone_nat_of_succ_le fun k ↦ by
  have hd := mpgn_descent_step hass hseq k; have hδ := hseq.δ_pos
  linarith [show 0 ≤ (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 by positivity]
/-- Monotone nonincreasing property of `k ↦ constrainedLSObjective F C (x k)`. -/
theorem antitone_constrainedLSObjective_mpgn :
    Antitone (fun k ↦ constrainedLSObjective F C (x k)) := fun i j hij ↦ by
  dsimp only; rw [constrainedLSObjective_of_mem (hseq.mem_C hass.isClosed hass.convex i),
    constrainedLSObjective_of_mem (hseq.mem_C hass.isClosed hass.convex j), EReal.coe_le_coe_iff]
  exact antitone_norm_mpgn hass hseq hij
/-- Telescoping partial-sum bound on squared step lengths along `IsMPGNSequence`. -/
theorem sum_norm_sub_sq_mpgn_le (N : ℕ) : ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
    (2 / δ) * (‖F (x 0)‖ - sInf (norm '' (F '' C))) := by
  have htel : ∑ k ∈ Finset.range N, ((δ / 2) * ‖x (k + 1) - x k‖ ^ 2) ≤ ‖F (x 0)‖ - ‖F (x N)‖ := by
    induction N with | zero => simp | succ N ih =>
      rw [Finset.sum_range_succ]; linarith [mpgn_descent_step hass hseq N]
  rw [← Finset.mul_sum] at htel; have hδ := hseq.δ_pos
  have hinf_le : sInf (norm '' (F '' C)) ≤ ‖F (x N)‖ := csInf_le
    ⟨0, forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩
    ⟨F (x N), ⟨x N, hseq.mem_C hass.isClosed hass.convex N, rfl⟩, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left (show (δ / 2) * ∑ k ∈ Finset.range N,
    ‖x (k + 1) - x k‖ ^ 2 ≤ ‖F (x 0)‖ - sInf (norm '' (F '' C)) by linarith)
    (by positivity : (0 : ℝ) ≤ 2 / δ)
  rwa [← mul_assoc, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], one_mul] at hmul
/-- **Square-summability of MPG-N step lengths**: `∑' k, ‖x (k + 1) - x k‖ ^ 2 < ∞`. -/
theorem summable_norm_sub_sq_mpgn : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (sum_norm_sub_sq_mpgn_le hass hseq)
/-- Squared step lengths `‖x (k + 1) - x k‖ ^ 2` converge to `0` as `k → ∞`. -/
theorem tendsto_norm_sub_sq_mpgn : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
  (summable_norm_sub_sq_mpgn hass hseq).tendsto_atTop_zero
/-- Step lengths `‖x (k + 1) - x k‖` converge to `0` as `k → ∞`. -/
theorem tendsto_norm_sub_mpgn : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  (Real.sqrt_zero ▸ ((Real.continuous_sqrt.tendsto 0).comp
    (tendsto_norm_sub_sq_mpgn hass hseq))).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
/-- Existence of a nonnegative limit `fStar ≥ 0` for the residual norms `‖F (x k)‖`. -/
theorem exists_tendsto_norm_mpgn : ∃ fStar ≥ 0, Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 fStar) :=
  ⟨⨅ k, ‖F (x k)‖, le_ciInf fun k ↦ norm_nonneg (F (x k)), tendsto_atTop_ciInf
    (antitone_norm_mpgn hass hseq) ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩⟩
end DescentAndSummability

section ProximalSubgradientPointwise
variable {F : E → W} {C : Set E} {L_F μ : ℝ} (hass : SatisfiesMPGNAssumption L_F F C) (hμ : L_F < μ)
include hass hμ
/-- **Proximal Fréchet subgradient inclusion** for `constrainedLSObjective F C` when `L_F < μ`. -/
theorem neg_smul_proxMu_sub_mem_hilbertFrechetSubdiff (z : E) :
    -(μ • (proxMu μ (constrainedLSObjective F C) z - z)) ∈
      hilbertFrechetSubdiff (constrainedLSObjective F C)
        (proxMu μ (constrainedLSObjective F C) z) :=
  neg_smul_sub_mem_hilbertFrechetSubdiff_of_mem_moreauResolventMu
    (lt_of_le_of_lt hass.lipschitzJacobian.nonneg hμ)
    (proxMu_mem_moreauResolventMu_constrainedLSObjective hass hμ z)
    (constrainedLSObjective_ne_bot F C _) (constrainedLSObjective_eq_top_iff.not.2
      (not_not.2 (proxMu_constrainedLSObjective_mem hass hμ z)))
/-- **Proximal limiting subgradient inclusion** for `constrainedLSObjective F C` when `L_F < μ`. -/
theorem neg_smul_proxMu_sub_mem_hilbertLimitingSubdiff (z : E) :
    -(μ • (proxMu μ (constrainedLSObjective F C) z - z)) ∈
      hilbertLimitingSubdiff (constrainedLSObjective F C)
        (proxMu μ (constrainedLSObjective F C) z) :=
  hilbertFrechetSubdiff_subset_hilbertLimitingSubdiff _ _
    (neg_smul_proxMu_sub_mem_hilbertFrechetSubdiff hass hμ z)
/-- Nonemptiness of `hilbertLimitingSubdiff` at `proxMu μ (constrainedLSObjective F C) z`. -/
theorem nonempty_hilbertLimitingSubdiff_proxMu (z : E) :
    (hilbertLimitingSubdiff (constrainedLSObjective F C)
      (proxMu μ (constrainedLSObjective F C) z)).Nonempty :=
  ⟨_, neg_smul_proxMu_sub_mem_hilbertLimitingSubdiff hass hμ z⟩
/-- **Proximal subgradient norm bound** when `L_F < μ`. -/
theorem subdiffDistZero_proxMu_le (z : E) :
    subdiffDistZero (constrainedLSObjective F C) (proxMu μ (constrainedLSObjective F C) z) ≤
      μ * ‖proxMu μ (constrainedLSObjective F C) z - z‖ := by
  refine (subdiffDistZero_le_norm_of_mem
    (neg_smul_proxMu_sub_mem_hilbertLimitingSubdiff hass hμ z)).trans_eq ?_
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (lt_of_le_of_lt hass.lipschitzJacobian.nonneg hμ).le]
/-- Extended-real `subdiffSlope` proximal upper bound when `L_F < μ`. -/
theorem subdiffSlope_proxMu_le (z : E) :
    subdiffSlope (constrainedLSObjective F C) (proxMu μ (constrainedLSObjective F C) z) ≤
      ((μ * ‖proxMu μ (constrainedLSObjective F C) z - z‖ : ℝ) : EReal) :=
  (subdiffSlope_of_nonempty (nonempty_hilbertLimitingSubdiff_proxMu hass hμ z)).symm ▸
    EReal.coe_le_coe_iff.2 (subdiffDistZero_proxMu_le hass hμ z)
end ProximalSubgradientPointwise

section ProximalStepBoundsAndRate
variable {F : E → W} {C : Set E} {L_F L₀ δ μ : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
  (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
  (hμ : 3 * L_F < μ)
include hass hseq hμ
/-- **Proximal majorization of the next MPG-N residual** when `3 * L_F < μ`. -/
theorem norm_mpgn_succ_le_proxMu_add (k : ℕ) :
    ‖F (x (k + 1))‖ ≤ ‖F (proxMu μ (constrainedLSObjective F C) (x k))‖ +
      (3 * L_F / 2) * ‖proxMu μ (constrainedLSObjective F C) (x k) - x k‖ ^ 2 := by
  have hLF_μ : L_F < μ := by linarith [hass.lipschitzJacobian.nonneg]
  set yk := proxMu μ (constrainedLSObjective F C) (x k)
  have hyk := proxMu_constrainedLSObjective_mem hass hLF_μ (x k)
  have hdesc := satisfiesMPGNDescent_iff.1 (hseq.descent k); have hδ := hseq.δ_pos
  have h1 : ‖F (x (k + 1))‖ ≤ mpgnModel F (M k) (x k) (mpgnStep F C (M k) (x k)) := by
    rw [hseq.succ_eq k]
    linarith [show 0 ≤ (δ / 2) * ‖mpgnStep F C (M k) (x k) - x k‖ ^ 2 by positivity]
  have h2 : mpgnModel F (M k) (x k) (mpgnStep F C (M k) (x k)) ≤
      ‖F (x k) + fderiv ℝ F (x k) (yk - x k)‖ + (M k / 2) * ‖yk - x k‖ ^ 2 :=
    mpgnModel_mpgnStep_le hass.isClosed hass.convex (hseq.M_pos k) F (x k) hyk
  linarith [norm_linearized_sub_le_of_isLipschitzJacobianOn hass.convex hass.lipschitzJacobian hyk
    (hseq.mem_C hass.isClosed hass.convex k), mul_le_mul_of_nonneg_right
      (show M k / 2 ≤ L_F by linarith [hseq.le_two_mul k]) (sq_nonneg ‖yk - x k‖)]
/-- **Proximal-displacement bound in terms of MPG-N step length** when `3 * L_F < μ`. -/
theorem norm_proxMu_sub_mpgn_sq_le (k : ℕ) :
    ‖proxMu μ (constrainedLSObjective F C) (x k) - x k‖ ^ 2 ≤
      (μ / (μ - 3 * L_F)) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hLF_μ : L_F < μ := by linarith [hass.lipschitzJacobian.nonneg]
  have hsub_pos : 0 < μ - 3 * L_F := sub_pos.2 hμ
  set yk := proxMu μ (constrainedLSObjective F C) (x k)
  have hprox := norm_proxMu_constrainedLSObjective_add_le hass hLF_μ (x k)
    (hseq.mem_C hass.isClosed hass.convex (k + 1))
  have hmaj := norm_mpgn_succ_le_proxMu_add hass hseq hμ k
  have hcomb : (μ - 3 * L_F) * ‖yk - x k‖ ^ 2 ≤ μ * ‖x (k + 1) - x k‖ ^ 2 := by
    change ‖F yk‖ + (μ / 2) * ‖yk - x k‖ ^ 2 ≤
      ‖F (x (k + 1))‖ + (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 at hprox
    change ‖F (x (k + 1))‖ ≤ ‖F yk‖ + (3 * L_F / 2) * ‖yk - x k‖ ^ 2 at hmaj; linarith
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_pos.2 hsub_pos).le
  rwa [inv_mul_cancel_left₀ hsub_pos.ne', show (μ - 3 * L_F)⁻¹ * (μ * ‖x (k + 1) - x k‖ ^ 2) =
    (μ / (μ - 3 * L_F)) * ‖x (k + 1) - x k‖ ^ 2 by ring] at hdiv
/-- **Global $O(k^{-1/2})$ proximal subgradient stationarity rate** for `3 * L_F < μ` and `k ≥ 1`.
-/
theorem min_subdiffDistZero_proxMu_le {k : ℕ} (hs : (Finset.Icc 1 k).Nonempty) :
    (Finset.Icc 1 k).inf' hs (fun j ↦ subdiffDistZero (constrainedLSObjective F C)
        (proxMu μ (constrainedLSObjective F C) (x (j - 1)))) ≤
      Real.sqrt (2 * μ ^ 3 * (‖F (x 0)‖ - sInf (norm '' (F '' C))) / (δ * (μ - 3 * L_F))) /
        Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Finset.nonempty_Icc.1 hs
  have hLF_μ : L_F < μ := by linarith [hass.lipschitzJacobian.nonneg]
  have hμ_pos : 0 < μ := lt_of_le_of_lt hass.lipschitzJacobian.nonneg hLF_μ
  have hsub_pos : 0 < μ - 3 * L_F := sub_pos.2 hμ; have hδ_pos : 0 < δ := hseq.δ_pos
  set g : ℕ → ℝ := fun m ↦ subdiffDistZero (constrainedLSObjective F C)
    (proxMu μ (constrainedLSObjective F C) (x m))
  set mMin : ℝ := (Finset.Icc 1 k).inf' hs (fun j ↦ g (j - 1))
  have hg_nonneg (m : ℕ) : 0 ≤ g m :=
    subdiffDistZero_nonneg_of_nonempty (nonempty_hilbertLimitingSubdiff_proxMu hass hLF_μ (x m))
  have hmMin_nonneg : 0 ≤ mMin := Finset.le_inf' hs _ fun j _ ↦ hg_nonneg (j - 1)
  have hg_sq (m : ℕ) : g m ^ 2 ≤ (μ ^ 3 / (μ - 3 * L_F)) * ‖x (m + 1) - x m‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (hg_nonneg m) (subdiffDistZero_proxMu_le hass hLF_μ (x m)) 2
    rw [mul_pow] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left (norm_proxMu_sub_mpgn_sq_le hass hseq hμ m)
      (sq_nonneg μ)).trans_eq (by ring))
  have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by
    rw [Nat.card_Icc]; have hk1 := Finset.nonempty_Icc.1 hs
    exact_mod_cast (show k + 1 - 1 = k by omega)
  have hsum_low : (k : ℝ) * mMin ^ 2 ≤ ∑ m ∈ Finset.range k, g m ^ 2 := by
    rw [← sum_Icc_pred_eq_sum_range (fun m ↦ g m ^ 2) k, ← hcard, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦
      pow_le_pow_left₀ hmMin_nonneg (Finset.inf'_le (fun i ↦ g (i - 1)) hj) 2
  have hsum_high : ∑ m ∈ Finset.range k, g m ^ 2 ≤
      2 * μ ^ 3 * (‖F (x 0)‖ - sInf (norm '' (F '' C))) / (δ * (μ - 3 * L_F)) :=
    (show ∑ m ∈ Finset.range k, g m ^ 2 ≤ (μ ^ 3 / (μ - 3 * L_F)) *
        ∑ m ∈ Finset.range k, ‖x (m + 1) - x m‖ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hg_sq m).trans
      ((mul_le_mul_of_nonneg_left (sum_norm_sub_sq_mpgn_le hass hseq k) (by positivity)).trans_eq
        (by field_simp [hδ_pos.ne', hsub_pos.ne']))
  set C_num : ℝ := 2 * μ ^ 3 * (‖F (x 0)‖ - sInf (norm '' (F '' C))) / (δ * (μ - 3 * L_F))
  calc mMin = Real.sqrt (mMin ^ 2) := (Real.sqrt_sq hmMin_nonneg).symm
    _ ≤ Real.sqrt (C_num / (k : ℝ)) :=
      Real.sqrt_le_sqrt ((le_div_iff₀' hk_pos).2 (hsum_low.trans hsum_high))
    _ = Real.sqrt C_num / Real.sqrt (k : ℝ) :=
      Real.sqrt_div (le_trans (by positivity) (hsum_low.trans hsum_high)) (k : ℝ)
/-- Asymptotic `=O[atTop]` formulation of the $O(k^{-1/2})$ proximal subgradient rate. -/
theorem isBigO_min_subdiffDistZero_proxMu :
    (fun k : ℕ ↦ @dite ℝ (Finset.Icc 1 k).Nonempty (Classical.propDecidable _)
      (fun hs ↦ (Finset.Icc 1 k).inf' hs (fun j ↦ subdiffDistZero (constrainedLSObjective F C)
        (proxMu μ (constrainedLSObjective F C) (x (j - 1)))))
      (fun _ ↦ 0)) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 / 2 : ℝ)) := by
  have hLF_μ : L_F < μ := by linarith [hass.lipschitzJacobian.nonneg]
  refine Asymptotics.IsBigO.of_bound
    (Real.sqrt (2 * μ ^ 3 * (‖F (x 0)‖ - sInf (norm '' (F '' C))) / (δ * (μ - 3 * L_F)))) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hs : (Finset.Icc 1 k).Nonempty := Finset.nonempty_Icc.2 hk; rw [dite_eq_left hs]
  have hm_nonneg := Finset.le_inf' hs (fun j ↦ subdiffDistZero (constrainedLSObjective F C)
    (proxMu μ (constrainedLSObjective F C) (x (j - 1)))) fun j _ ↦
    subdiffDistZero_nonneg_of_nonempty (nonempty_hilbertLimitingSubdiff_proxMu hass hLF_μ _)
  rw [Real.norm_of_nonneg hm_nonneg, ← Real.sqrt_eq_rpow (k : ℝ),
    Real.norm_of_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg _)), mul_one_div]
  exact min_subdiffDistZero_proxMu_le hass hseq hμ hs
end ProximalStepBoundsAndRate

section LimitPointStationarity
variable {F : E → W} {C : Set E} {L_F L₀ δ : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
  (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
include hass hseq
/-- **Subsequential limit-point Mordukhovich stationarity of MPG-N** along `StrictMono φ`. -/
theorem zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq {φ : ℕ → ℕ} {xStar : E}
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar)) :
    xStar ∈ C ∧ (0 : E) ∈ hilbertLimitingSubdiff (constrainedLSObjective F C) xStar := by
  have hxStar : xStar ∈ C := hass.isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun j ↦ hseq.mem_C hass.isClosed hass.convex (φ j))
  refine ⟨hxStar, ?_⟩; set μ : ℝ := 3 * L_F + 1
  have hμ : 3 * L_F < μ := by dsimp [μ]; linarith
  have hLF_μ : L_F < μ := by linarith [hass.lipschitzJacobian.nonneg]
  set f := constrainedLSObjective F C
  let u : ℕ → E := fun j ↦ proxMu μ f (x (φ j)); let gSeq : ℕ → E := fun j ↦ -(μ • (u j - x (φ j)))
  have hstep_sq : Tendsto (fun j ↦ ‖x (φ j + 1) - x (φ j)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_norm_sub_sq_mpgn hass hseq).comp hφ.tendsto_atTop
  have hdiff_sq : Tendsto (fun j ↦ ‖u j - x (φ j)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ norm_proxMu_sub_mpgn_sq_le hass hseq hμ (φ j))
      (by simpa using hstep_sq.const_mul (μ / (μ - 3 * L_F)))
  have hdiff_zero : Tendsto (fun j ↦ u j - x (φ j)) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiff_sq; rw [Real.sqrt_zero] at hsq
    exact tendsto_zero_iff_norm_tendsto_zero.2 (hsq.congr fun j ↦ Real.sqrt_sq (norm_nonneg _))
  have hu_lim : Tendsto u atTop (𝓝 xStar) := by simpa using hdiff_zero.add hlim
  have hcont : Continuous (fun z : E ↦ ‖F z‖) :=
    continuous_norm.comp hass.lipschitzJacobian.differentiable.continuous
  have hF_lim := (hcont.tendsto xStar).comp hu_lim
  rw [← toReal_constrainedLSObjective_of_mem hxStar] at hF_lim
  exact mem_hilbertLimitingSubdiff_iff.2 ⟨constrainedLSObjective_ne_bot F C xStar,
    constrainedLSObjective_eq_top_iff.not.2 (not_not.2 hxStar), u, gSeq,
    fun j ↦ neg_smul_proxMu_sub_mem_hilbertFrechetSubdiff hass hLF_μ (x (φ j)), hu_lim,
    hF_lim.congr fun j ↦
      (toReal_constrainedLSObjective_of_mem (proxMu_constrainedLSObjective_mem hass hLF_μ _)).symm,
    by simpa [gSeq] using (hdiff_zero.const_smul μ).neg⟩
/-- Dual-space limiting-subdifferential stationarity `(0 : E →L[ℝ] ℝ) ∈ limitingSubdiff f xStar`. -/
theorem zero_mem_limitingSubdiff_of_tendsto_subseq {φ : ℕ → ℕ} {xStar : E}
    (hφ : StrictMono φ) (hlim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar)) :
    xStar ∈ C ∧
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (constrainedLSObjective F C) xStar :=
  let ⟨hxStar, h0⟩ := zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq hass hseq hφ hlim
  ⟨hxStar, (map_zero (InnerProductSpace.toDual ℝ E)) ▸ toDual_mem_limitingSubdiff_iff.2 h0⟩
/-- **Cluster-point Mordukhovich stationarity of MPG-N** for `MapClusterPt xStar atTop x`. -/
theorem zero_mem_hilbertLimitingSubdiff_of_mapClusterPt {xStar : E}
    (hcl : MapClusterPt xStar atTop x) :
    xStar ∈ C ∧ (0 : E) ∈ hilbertLimitingSubdiff (constrainedLSObjective F C) xStar :=
  let ⟨_, hφ, hlim⟩ := hcl.tendsto_subseq
  zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq hass hseq hφ hlim
end LimitPointStationarity
end ConvergenceAnalysis
end Papers.arxiv_2504_00783
