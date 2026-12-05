module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.BilevelMPCCReformulation
public import PaperLib.Optimization.Control.DirectTranscription
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real

/-!
# Direct Multiple-Shooting NLP Transcription and Discrete MTE LQR Optimality

Formalizes the finite-burn direct multiple-shooting nonlinear program (NLP) transcription, all
eight constraint residual families, benchmark discretization parameters, and discrete-time
missed-thrust linear-quadratic regulator (LQR) optimality and uniqueness from `arXiv:2512.18984v1`
(Section 3.3 and Section 5.2, Tables 3–4):

* **Uniform-grid missed and active segment sets (`eq:nlp_m_omega`, Table 4)**:
  `missedSegmentSet`, `activeSegmentSet`, disjointness and partition union
  (`missedSegmentSet_union_activeSegmentSet`), and exact Table 4 verification for `Nref = 50`,
  `Nω = 40` yielding `10` missed segments `{5, ..., 14}` and `30` active segments
  (`table4_transcription_benchmark`).
* **Discretized leader objective (`eq:leader_obj`)**: `nlpLeaderObj` with nonnegativity,
  minimum-fuel specialization (`nlpLeaderObj_minFuel`), zero-cost characterization
  (`nlpLeaderObj_eq_zero_iff`), and monotonicity (`nlpLeaderObj_mono`).
* **Transcribed single-level NLP residuals and feasibility (`eq:nonlinear_program`,
  `eq:nlp_initial_conditions`–`eq:single_level_NLP`)**: initial residuals
  (`nlpRefInitialResidual`, `nlpRealInitialResidual`), continuity residuals
  (`nlpContinuityResidual`, `forwardEuler_nonautonomous_continuity_iff`), terminal residuals
  (`nlpTerminalResidual`), outage residuals (`nlpMTEResidual`), spherical obstacle avoidance
  (`nlpObstacleResidual`), state and control box bounds (`nlpLowerBoundResidual`,
  `nlpUpperBoundResidual`), active-segment lower-level KKT residuals (`nlpLLStationarityResidual`,
  `nlpLLPaperStationarityResidual`, `nlpLLCostateRecursionResidual`, `nlpLLTransversalityResidual`,
  `eulerCostateResidual`), Erratum 4b (`nlp_recursion_reduced_typo_counterexample`), Table 3
  definiteness (`table3_weights_posDef`), assembled single-level NLP feasibility and optimality
  (`IsSingleLevelTranscribedNLPFeasible`, `IsSingleLevelTranscribedNLPOptimal`), and a concrete
  non-degenerate 2D intended-domain witness (`exists_singleLevelTranscribedNLP_witness`).
* **Discrete follower LQR optimality, uniqueness, and Riccati existence (`eq:follower_obj`)**:
  LTI unconstrained bridge (`discreteFollowerLQRCost_optimal_and_unique`), time-varying (LTV)
  missed-thrust KKT sufficiency and trajectory-control uniqueness
  (`ltvMTEDiscreteLQR_optimal_and_unique_of_kkt`), backward dynamic-programming existence and
  uniqueness (`existsUnique_ltvMTEDiscreteLQR_optimal`), and exact bridge to
  `mteDiscreteFollowerProgram` (`mteDiscreteFollowerProgram_obj_eq_discreteFollowerLQRCost`,
  `existsUnique_mteDiscreteFollowerProgram_optimal_and_kkt`).

## Source correspondence & errata

* `sections/methodology.tex` (`eq:nonlinear_program`, `equation: decision vector (reference)`,
  `equation: decision vector (realization)`) and `sections/experimental_results.tex`
  (`tab:control_parameters`, `tab:transcription parameters`, `eq:leader_obj`–`eq:single_level_NLP`).
* Erratum 4b (`eq:nlp_ll_recursion_reduced`, Table 3): omits the state-deviation factor `X̃_k` in
  `-Λ_{k+1} + (I - Δt A_kᵀ) Λ_k - Δt Q = 0` (`nlp_recursion_reduced_typo_counterexample`), and
  writes `R_u = 0.1 I_6` for 3D thrust controls `u ∈ ℝ^3`.
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2512_18984

/-! ### 1. Grid Segment Partition and Benchmark Transcription Verification -/

section GridSegmentSets

/-- Discrete missed-thrust segment index set `M^ω`: indices `k < N` whose closed grid cell
`[t_k, t_{k+1}]` intersects `outage`. -/
def missedSegmentSet (a b : ℝ) (N : ℕ) (outage : Set ℝ) : Set ℕ :=
  {k : ℕ | k < N ∧
    (Icc (Dynamics.timeGridNode a b N k) (Dynamics.timeGridNode a b N (k + 1)) ∩ outage).Nonempty}
theorem missedSegmentSet_def (a b : ℝ) (N : ℕ) (outage : Set ℝ) :
    missedSegmentSet a b N outage = {k : ℕ | k < N ∧
      (Icc (Dynamics.timeGridNode a b N k) (Dynamics.timeGridNode a b N (k + 1)) ∩
        outage).Nonempty} := by rfl

@[simp, grind =] theorem mem_missedSegmentSet_iff (a b : ℝ) (N : ℕ) (outage : Set ℝ) (k : ℕ) :
    k ∈ missedSegmentSet a b N outage ↔ k < N ∧ ∃ t ∈ outage,
      Dynamics.timeGridNode a b N k ≤ t ∧ t ≤ Dynamics.timeGridNode a b N (k + 1) := by
  simp only [missedSegmentSet, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_Icc]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨t, h1, h2⟩ ↦ ⟨t, h2, h1.1, h1.2⟩, fun ⟨t, h2, h1⟩ ↦ ⟨t, h1, h2⟩⟩

/-- Every missed segment index is strictly less than the horizon segment count `N`. -/
theorem missedSegmentSet_subset_lt (a b : ℝ) (N : ℕ) (outage : Set ℝ) :
    missedSegmentSet a b N outage ⊆ {k : ℕ | k < N} :=
  fun _ hk ↦ ((mem_missedSegmentSet_iff a b N outage _).mp hk).1

/-- Monotonicity of `missedSegmentSet` with respect to set inclusion of the outage set. -/
theorem missedSegmentSet_mono (a b : ℝ) (N : ℕ) {O₁ O₂ : Set ℝ} (hO : O₁ ⊆ O₂) :
    missedSegmentSet a b N O₁ ⊆ missedSegmentSet a b N O₂ := by
  intro k hk; obtain ⟨hkN, t, htO, ht1, ht2⟩ := (mem_missedSegmentSet_iff a b N O₁ k).mp hk
  exact (mem_missedSegmentSet_iff a b N O₂ k).mpr ⟨hkN, t, hO htO, ht1, ht2⟩

/-- For an empty outage set, `missedSegmentSet` is empty. -/
@[simp] theorem missedSegmentSet_empty (a b : ℝ) (N : ℕ) : missedSegmentSet a b N ∅ = ∅ := by
  ext k; simp [mem_missedSegmentSet_iff]

/-- Active discrete segment index set `{k | k < N} \ missedSegmentSet a b N outage`. -/
def activeSegmentSet (a b : ℝ) (N : ℕ) (outage : Set ℝ) : Set ℕ :=
  {k : ℕ | k < N} \ missedSegmentSet a b N outage
theorem activeSegmentSet_def (a b : ℝ) (N : ℕ) (outage : Set ℝ) :
    activeSegmentSet a b N outage = {k : ℕ | k < N} \ missedSegmentSet a b N outage := by rfl
@[simp, grind =] theorem mem_activeSegmentSet_iff (a b : ℝ) (N : ℕ) (outage : Set ℝ) (k : ℕ) :
    k ∈ activeSegmentSet a b N outage ↔ k < N ∧ k ∉ missedSegmentSet a b N outage := by rfl

/-- Every active segment index is strictly less than `N`. -/
theorem activeSegmentSet_subset_lt (a b : ℝ) (N : ℕ) (outage : Set ℝ) :
    activeSegmentSet a b N outage ⊆ {k : ℕ | k < N} :=
  fun _ hk ↦ ((mem_activeSegmentSet_iff a b N outage _).mp hk).1

/-- Disjointness of missed and active discrete segment index sets. -/
theorem missedSegmentSet_disjoint_activeSegmentSet (a b : ℝ) (N : ℕ) (outage : Set ℝ) :
    Disjoint (missedSegmentSet a b N outage) (activeSegmentSet a b N outage) :=
  disjoint_sdiff_self_right

/-- Exact partition of `{0, ..., N - 1}` into missed and active discrete segments. -/
theorem missedSegmentSet_union_activeSegmentSet (a b : ℝ) (N : ℕ) (outage : Set ℝ) :
    missedSegmentSet a b N outage ∪ activeSegmentSet a b N outage = {k : ℕ | k < N} :=
  union_sdiff_cancel (missedSegmentSet_subset_lt a b N outage)

/-- Under zero outage (`outage = ∅`), all `N` segments are active. -/
@[simp] theorem activeSegmentSet_empty (a b : ℝ) (N : ℕ) :
    activeSegmentSet a b N ∅ = {k : ℕ | k < N} := by simp [activeSegmentSet_def]

/-- **Benchmark transcription parameter verification**: on `[0, 1]` with nominal grid `Nref = 50`
(`Δt† = 1 / 50`) and realization grid `Nω = 40` (`Δtω = 1 / 40`), both `(5 / 40, 15 / 40)` and
`[11 / 80, 29 / 80]` induce the missed-thrust index set `M^ω = {5, ..., 14}` of cardinality `10`
and active complement of cardinality `30`. -/
theorem table4_transcription_benchmark :
    let Nref : ℕ := 50
    let Nω : ℕ := 40
    let Mfin : Finset ℕ := Finset.Icc 5 14
    let Afin : Finset ℕ := Finset.range Nω \ Mfin
    Dynamics.timeGridStep 0 1 Nref = 1 / 50 ∧
      Dynamics.timeGridStep 0 1 Nω = 1 / 40 ∧
      missedSegmentSet 0 1 Nω (Ioo (5 / 40 : ℝ) (15 / 40)) = (Mfin : Set ℕ) ∧
      missedSegmentSet 0 1 Nω (Icc (11 / 80 : ℝ) (29 / 80)) = (Mfin : Set ℕ) ∧
      activeSegmentSet 0 1 Nω (Icc (11 / 80 : ℝ) (29 / 80)) = (Afin : Set ℕ) ∧
      Mfin.card = 10 ∧ Afin.card = 30 := by
  intro Nref Nω Mfin Afin
  have hsub : Mfin ⊆ Finset.range Nω := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by dsimp [Nω]; omega)
  have hnode : ∀ j : ℕ, Dynamics.timeGridNode 0 1 Nω j = (j : ℝ) / 40 := fun j ↦ by
    simp [Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply, Nω]; ring
  have h_ic : missedSegmentSet 0 1 Nω (Icc (11 / 80 : ℝ) (29 / 80)) = (Mfin : Set ℕ) := by
    ext k
    simp only [mem_missedSegmentSet_iff, hnode, Finset.mem_coe, Mfin, Finset.mem_Icc, mem_Icc,
      Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, t, ⟨ht1, ht2⟩, hk1, hk2⟩
      have hlo : (4 : ℝ) < (k : ℝ) := by linarith
      have hhi : (k : ℝ) < (15 : ℝ) := by linarith
      have hk4 : 4 < k := by exact_mod_cast hlo
      have hk15 : k < 15 := by exact_mod_cast hhi
      omega
    · rintro ⟨hk5, hk14⟩
      refine ⟨by dsimp [Nω]; omega, (2 * (k : ℝ) + 1) / 80, ⟨?_, ?_⟩, by linarith, by linarith⟩
      · have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        linarith
      · have : (k : ℝ) ≤ 14 := by exact_mod_cast hk14
        linarith
  have h_ioo : missedSegmentSet 0 1 Nω (Ioo (5 / 40 : ℝ) (15 / 40)) = (Mfin : Set ℕ) := by
    refine Subset.antisymm (fun k hk ↦ ?_) ?_
    · simp only [mem_missedSegmentSet_iff, hnode, mem_Ioo, Nat.cast_add, Nat.cast_one] at hk
      obtain ⟨_, t, ⟨ht1, ht2⟩, hk1, hk2⟩ := hk
      have hlo : (4 : ℝ) < (k : ℝ) := by linarith
      have hhi : (k : ℝ) < (15 : ℝ) := by linarith
      have hk4 : 4 < k := by exact_mod_cast hlo
      have hk15 : k < 15 := by exact_mod_cast hhi
      rw [Finset.mem_coe, Finset.mem_Icc]; omega
    · rw [← h_ic]
      exact missedSegmentSet_mono 0 1 Nω fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h_act : activeSegmentSet 0 1 Nω (Icc (11 / 80 : ℝ) (29 / 80)) = (Afin : Set ℕ) := by
    ext k; simp [Afin, activeSegmentSet_def, h_ic]
  refine ⟨by simp [Dynamics.timeGridStep_apply, Nref],
    by simp [Dynamics.timeGridStep_apply, Nω], h_ioo, h_ic, h_act, by decide, ?_⟩
  rw [Finset.card_sdiff_of_subset hsub]; decide

end GridSegmentSets

/-! ### 2. Discretized Leader Objective -/

section LeaderObjective

/-- Discretized leader objective `w_t * T_f + w_u * ∑ k < N, ‖U_ctrl k‖`. -/
def nlpLeaderObj {U : Type*} [Norm U] (w_t w_u T_f : ℝ) (N : ℕ) (U_ctrl : ℕ → U) : ℝ :=
  w_t * T_f + w_u * ∑ k ∈ Finset.range N, ‖U_ctrl k‖
theorem nlpLeaderObj_def {U : Type*} [Norm U] (w_t w_u T_f : ℝ) (N : ℕ) (U_ctrl : ℕ → U) :
    nlpLeaderObj w_t w_u T_f N U_ctrl =
      w_t * T_f + w_u * ∑ k ∈ Finset.range N, ‖U_ctrl k‖ := by rfl
@[simp, grind =] theorem nlpLeaderObj_apply {U : Type*} [Norm U] (w_t w_u T_f : ℝ) (N : ℕ)
    (U_ctrl : ℕ → U) : nlpLeaderObj w_t w_u T_f N U_ctrl =
      w_t * T_f + w_u * ∑ k ∈ Finset.range N, ‖U_ctrl k‖ := by rfl

/-- Nonnegativity of `nlpLeaderObj` for nonnegative weights `w_t, w_u ≥ 0` and `T_f ≥ 0`. -/
theorem nlpLeaderObj_nonneg {U : Type*} [SeminormedAddCommGroup U]
    {w_t w_u T_f : ℝ} (hwt : 0 ≤ w_t) (hwu : 0 ≤ w_u) (hT : 0 ≤ T_f) (N : ℕ) (U_ctrl : ℕ → U) :
    0 ≤ nlpLeaderObj w_t w_u T_f N U_ctrl := by
  rw [nlpLeaderObj_apply]
  exact add_nonneg (mul_nonneg hwt hT)
    (mul_nonneg hwu (Finset.sum_nonneg fun k _ ↦ norm_nonneg (U_ctrl k)))

/-- Minimum-fuel specialization (`w_t = 0`, `w_u = 1`) reducing `nlpLeaderObj` to
`∑ k < N, ‖U_ctrl k‖`. -/
theorem nlpLeaderObj_minFuel {U : Type*} [Norm U] (T_f : ℝ) (N : ℕ) (U_ctrl : ℕ → U) :
    nlpLeaderObj 0 1 T_f N U_ctrl = ∑ k ∈ Finset.range N, ‖U_ctrl k‖ := by
  simp [nlpLeaderObj_apply]

/-- Zero-cost characterization of `nlpLeaderObj` under `w_t ≥ 0`, `w_u > 0`, and `T_f ≥ 0`:
vanishes if and only if `w_t * T_f = 0` and all segment controls vanish. -/
theorem nlpLeaderObj_eq_zero_iff {U : Type*} [NormedAddCommGroup U]
    {w_t w_u T_f : ℝ} (hwt : 0 ≤ w_t) (hwu : 0 < w_u) (hT : 0 ≤ T_f) (N : ℕ) (U_ctrl : ℕ → U) :
    nlpLeaderObj w_t w_u T_f N U_ctrl = 0 ↔ w_t * T_f = 0 ∧ ∀ k < N, U_ctrl k = 0 := by
  rw [nlpLeaderObj_apply]
  have h1 : 0 ≤ w_t * T_f := mul_nonneg hwt hT
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖U_ctrl k‖ :=
    Finset.sum_nonneg fun k _ ↦ norm_nonneg (U_ctrl k)
  have h2 : 0 ≤ w_u * ∑ k ∈ Finset.range N, ‖U_ctrl k‖ := mul_nonneg hwu.le hsum_nn
  refine ⟨fun h0 ↦ ?_, fun ⟨hwt0, hu0⟩ ↦ ?_⟩
  · have hwt0 : w_t * T_f = 0 := by linarith
    have hwu_sum : w_u * ∑ k ∈ Finset.range N, ‖U_ctrl k‖ = 0 := by linarith
    have hsum0 : ∑ k ∈ Finset.range N, ‖U_ctrl k‖ = 0 :=
      (mul_eq_zero.mp hwu_sum).resolve_left hwu.ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg (U_ctrl k)).mp hsum0
    exact ⟨hwt0, fun k hk ↦ norm_eq_zero.mp (hall k (Finset.mem_range.mpr hk))⟩
  · have hsum0 : ∑ k ∈ Finset.range N, ‖U_ctrl k‖ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hu0 k (Finset.mem_range.mp hk)]
    rw [hwt0, hsum0, mul_zero, add_zero]

/-- Monotonicity of `nlpLeaderObj` in the flight time `T_f` and pointwise control norms
`‖U_ctrl k‖` under `w_t, w_u ≥ 0`. -/
theorem nlpLeaderObj_mono {U₁ U₂ : Type*} [Norm U₁] [Norm U₂]
    {w_t w_u T₁ T₂ : ℝ} (hwt : 0 ≤ w_t) (hwu : 0 ≤ w_u) (hT : T₁ ≤ T₂)
    {N : ℕ} {U_ctrl₁ : ℕ → U₁} {U_ctrl₂ : ℕ → U₂} (hU : ∀ k < N, ‖U_ctrl₁ k‖ ≤ ‖U_ctrl₂ k‖) :
    nlpLeaderObj w_t w_u T₁ N U_ctrl₁ ≤ nlpLeaderObj w_t w_u T₂ N U_ctrl₂ := by
  rw [nlpLeaderObj_apply, nlpLeaderObj_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left hT hwt)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ hU k (Finset.mem_range.mp hk)) hwu)

end LeaderObjective

/-! ### 3. Transcribed NLP Constraint Residuals -/

section TranscribedNLPResiduals

/-- Reference initial-state equality residual `Xref 0 - x₀`. -/
def nlpRefInitialResidual {E : Type*} [Sub E] (Xref : ℕ → E) (x₀ : E) : E := Xref 0 - x₀
theorem nlpRefInitialResidual_def {E : Type*} [Sub E] (Xref : ℕ → E) (x₀ : E) :
    nlpRefInitialResidual Xref x₀ = Xref 0 - x₀ := by rfl
@[simp, grind =] theorem nlpRefInitialResidual_apply {E : Type*} [Sub E] (Xref : ℕ → E) (x₀ : E) :
    nlpRefInitialResidual Xref x₀ = Xref 0 - x₀ := by rfl
theorem nlpRefInitialResidual_eq_zero_iff {E : Type*} [AddGroup E] (Xref : ℕ → E) (x₀ : E) :
    nlpRefInitialResidual Xref x₀ = 0 ↔ Xref 0 = x₀ := by
  rw [nlpRefInitialResidual_apply, sub_eq_zero]

/-- Realization initial-state equality residual `Xω 0 - Φinit Tref x₀ Uref` matching the
pre-outage nominal propagation to `τ₁(ω)`. -/
def nlpRealInitialResidual {E U_seq : Type*} [Sub E] (Xω : ℕ → E)
    (Φinit : ℝ → E → U_seq → E) (Tref : ℝ) (x₀ : E) (Uref : U_seq) : E :=
  Xω 0 - Φinit Tref x₀ Uref
theorem nlpRealInitialResidual_def {E U_seq : Type*} [Sub E] (Xω : ℕ → E)
    (Φinit : ℝ → E → U_seq → E) (Tref : ℝ) (x₀ : E) (Uref : U_seq) :
    nlpRealInitialResidual Xω Φinit Tref x₀ Uref = Xω 0 - Φinit Tref x₀ Uref := by rfl
@[simp, grind =] theorem nlpRealInitialResidual_apply {E U_seq : Type*} [Sub E] (Xω : ℕ → E)
    (Φinit : ℝ → E → U_seq → E) (Tref : ℝ) (x₀ : E) (Uref : U_seq) :
    nlpRealInitialResidual Xω Φinit Tref x₀ Uref = Xω 0 - Φinit Tref x₀ Uref := by rfl
theorem nlpRealInitialResidual_eq_zero_iff {E U_seq : Type*} [AddGroup E] (Xω : ℕ → E)
    (Φinit : ℝ → E → U_seq → E) (Tref : ℝ) (x₀ : E) (Uref : U_seq) :
    nlpRealInitialResidual Xω Φinit Tref x₀ Uref = 0 ↔ Xω 0 = Φinit Tref x₀ Uref := by
  rw [nlpRealInitialResidual_apply, sub_eq_zero]

/-- Discrete multiple-shooting continuity residual `X (k + 1) - Φ k (X k) (U_ctrl k)`. -/
def nlpContinuityResidual {E U : Type*} [Sub E] (Φ : ℕ → E → U → E)
    (X : ℕ → E) (U_ctrl : ℕ → U) (k : ℕ) : E := X (k + 1) - Φ k (X k) (U_ctrl k)
theorem nlpContinuityResidual_def {E U : Type*} [Sub E] (Φ : ℕ → E → U → E)
    (X : ℕ → E) (U_ctrl : ℕ → U) (k : ℕ) :
    nlpContinuityResidual Φ X U_ctrl k = X (k + 1) - Φ k (X k) (U_ctrl k) := by rfl
@[simp, grind =] theorem nlpContinuityResidual_apply {E U : Type*} [Sub E] (Φ : ℕ → E → U → E)
    (X : ℕ → E) (U_ctrl : ℕ → U) (k : ℕ) :
    nlpContinuityResidual Φ X U_ctrl k = X (k + 1) - Φ k (X k) (U_ctrl k) := by rfl
theorem nlpContinuityResidual_eq_zero_iff {E U : Type*} [AddGroup E] (Φ : ℕ → E → U → E)
    (X : ℕ → E) (U_ctrl : ℕ → U) (k : ℕ) :
    nlpContinuityResidual Φ X U_ctrl k = 0 ↔ X (k + 1) = Φ k (X k) (U_ctrl k) := by
  rw [nlpContinuityResidual_apply, sub_eq_zero]

/-- Bridge between `Dynamics.IsNonautonomousRKControlledSeq` (specialized to
`forwardEulerTableau`) and vanishing of `nlpContinuityResidual` across all `k < N`. -/
theorem forwardEuler_nonautonomous_continuity_iff {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E → U → E) (a b : ℝ) (N : ℕ) (z : ℕ → E) (u : ℕ → U) :
    Dynamics.IsNonautonomousRKControlledSeq forwardEulerTableau f a b N z (fun k _ ↦ z k) u ↔
      ∀ k < N, nlpContinuityResidual
        (fun k x v ↦ x + Dynamics.timeGridStep a b N • f (Dynamics.timeGridNode a b N k) x v)
        z u k = 0 := by
  simp only [Dynamics.isNonautonomousRKControlledSeq_iff, Fin.sum_univ_one,
    forwardEulerTableau_nodes_apply, zero_mul, add_zero, forwardEulerTableau_matrix_apply,
    zero_smul, Finset.sum_const_zero, smul_zero, forwardEulerTableau_weights_apply, one_smul,
    implies_true, true_and, nlpContinuityResidual_eq_zero_iff]

/-- Terminal state residual `X N - x₁` at final discrete node `N`. -/
def nlpTerminalResidual {E : Type*} [Sub E] (N : ℕ) (X : ℕ → E) (x₁ : E) : E := X N - x₁
theorem nlpTerminalResidual_def {E : Type*} [Sub E] (N : ℕ) (X : ℕ → E) (x₁ : E) :
    nlpTerminalResidual N X x₁ = X N - x₁ := by rfl
@[simp, grind =] theorem nlpTerminalResidual_apply {E : Type*} [Sub E] (N : ℕ) (X : ℕ → E)
    (x₁ : E) : nlpTerminalResidual N X x₁ = X N - x₁ := by rfl
theorem nlpTerminalResidual_eq_zero_iff {E : Type*} [AddGroup E] (N : ℕ) (X : ℕ → E) (x₁ : E) :
    nlpTerminalResidual N X x₁ = 0 ↔ X N = x₁ := by rw [nlpTerminalResidual_apply, sub_eq_zero]

/-- Missed-thrust outage residual `Uω k` enforcing zero thrust on `missedSegmentSet`. -/
def nlpMTEResidual {U : Type*} (Uω : ℕ → U) (k : ℕ) : U := Uω k
theorem nlpMTEResidual_def {U : Type*} (Uω : ℕ → U) : nlpMTEResidual Uω = fun k ↦ Uω k := by rfl
@[simp, grind =] theorem nlpMTEResidual_apply {U : Type*} (Uω : ℕ → U) (k : ℕ) :
    nlpMTEResidual Uω k = Uω k := by rfl

/-- Vanishing of `nlpMTEResidual` across `missedSegmentSet` enforces `Uω k = 0` on all outage
segments. -/
theorem nlpMTEResidual_eq_zero_on_missedSegmentSet_iff {U : Type*} [Zero U]
    (a b : ℝ) (Nω : ℕ) (outage : Set ℝ) (Uω : ℕ → U) :
    (∀ k ∈ missedSegmentSet a b Nω outage, nlpMTEResidual Uω k = 0) ↔
      ∀ k ∈ missedSegmentSet a b Nω outage, Uω k = 0 := by rfl

/-- Spherical obstacle-avoidance inequality residual `radObs - ‖posProj x - rObs‖` in Euclidean
position space `EuclideanSpace ℝ (Fin np)`. -/
noncomputable def nlpObstacleResidual {E : Type*} {np : ℕ}
    (posProj : E → EuclideanSpace ℝ (Fin np)) (rObs : EuclideanSpace ℝ (Fin np))
    (radObs : ℝ) (x : E) : ℝ := radObs - ‖posProj x - rObs‖
theorem nlpObstacleResidual_def {E : Type*} {np : ℕ}
    (posProj : E → EuclideanSpace ℝ (Fin np)) (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) :
    nlpObstacleResidual posProj rObs radObs = fun x ↦ radObs - ‖posProj x - rObs‖ := by rfl
@[simp, grind =] theorem nlpObstacleResidual_apply {E : Type*} {np : ℕ}
    (posProj : E → EuclideanSpace ℝ (Fin np)) (rObs : EuclideanSpace ℝ (Fin np))
    (radObs : ℝ) (x : E) :
    nlpObstacleResidual posProj rObs radObs x = radObs - ‖posProj x - rObs‖ := by rfl

/-- Nonpositivity of `nlpObstacleResidual` is equivalent to Euclidean separation
`radObs ≤ ‖posProj x - rObs‖` outside the spherical keep-out zone. -/
theorem nlpObstacleResidual_nonpos_iff {E : Type*} {np : ℕ}
    (posProj : E → EuclideanSpace ℝ (Fin np)) (rObs : EuclideanSpace ℝ (Fin np))
    (radObs : ℝ) (x : E) :
    nlpObstacleResidual posProj rObs radObs x ≤ 0 ↔ radObs ≤ ‖posProj x - rObs‖ := by
  rw [nlpObstacleResidual_apply, sub_nonpos]

/-- Lower box-bound inequality residual `lo k - V k`. -/
def nlpLowerBoundResidual {V_type : Type*} [Sub V_type] (lo V : ℕ → V_type) (k : ℕ) : V_type :=
  lo k - V k
theorem nlpLowerBoundResidual_def {V_type : Type*} [Sub V_type] (lo V : ℕ → V_type) :
    nlpLowerBoundResidual lo V = fun k ↦ lo k - V k := by rfl
@[simp, grind =] theorem nlpLowerBoundResidual_apply {V_type : Type*} [Sub V_type]
    (lo V : ℕ → V_type) (k : ℕ) : nlpLowerBoundResidual lo V k = lo k - V k := by rfl

/-- Upper box-bound inequality residual `V k - hi k`. -/
def nlpUpperBoundResidual {V_type : Type*} [Sub V_type] (hi V : ℕ → V_type) (k : ℕ) : V_type :=
  V k - hi k
theorem nlpUpperBoundResidual_def {V_type : Type*} [Sub V_type] (hi V : ℕ → V_type) :
    nlpUpperBoundResidual hi V = fun k ↦ V k - hi k := by rfl
@[simp, grind =] theorem nlpUpperBoundResidual_apply {V_type : Type*} [Sub V_type]
    (hi V : ℕ → V_type) (k : ℕ) : nlpUpperBoundResidual hi V k = V k - hi k := by rfl

/-- Componentwise box-bound equivalence on `Fin d → ℝ`: both lower and upper bound residuals are
nonpositive if and only if `lo k ≤ V k ∧ V k ≤ hi k`. -/
theorem nlpBoxResiduals_nonpos_iff {d : ℕ} (lo hi V : ℕ → Fin d → ℝ) (k : ℕ) :
    (nlpLowerBoundResidual lo V k ≤ 0 ∧ nlpUpperBoundResidual hi V k ≤ 0) ↔
      lo k ≤ V k ∧ V k ≤ hi k := by
  rw [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ sub_nonpos.mp (h1 i), fun i ↦ sub_nonpos.mp (h2 i)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ sub_nonpos.mpr (h1 i), fun i ↦ sub_nonpos.mpr (h2 i)⟩⟩

end TranscribedNLPResiduals

/-! ### 4. Active-Segment Lower-Level KKT Residuals, Benchmark Weights, and Typo Counterexample -/

section DiscreteLLKKTResiduals

/-- Repaired lower-level discrete LQR tracking stationarity residual
`R *ᵥ (Uω k - Uref (projIdx k)) + (B k)ᵀ *ᵥ Λ k` on active segments. -/
def nlpLLStationarityResidual {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω Uref : ℕ → m → ℝ)
    (projIdx : ℕ → ℕ) (Λ : ℕ → n → ℝ) (k : ℕ) : m → ℝ :=
  R *ᵥ (Uω k - Uref (projIdx k)) + (B k)ᵀ *ᵥ Λ k
theorem nlpLLStationarityResidual_def {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω Uref : ℕ → m → ℝ)
    (projIdx : ℕ → ℕ) (Λ : ℕ → n → ℝ) : nlpLLStationarityResidual R B Uω Uref projIdx Λ =
      fun k ↦ R *ᵥ (Uω k - Uref (projIdx k)) + (B k)ᵀ *ᵥ Λ k := by rfl
@[simp, grind =] theorem nlpLLStationarityResidual_apply {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω Uref : ℕ → m → ℝ)
    (projIdx : ℕ → ℕ) (Λ : ℕ → n → ℝ) (k : ℕ) :
    nlpLLStationarityResidual R B Uω Uref projIdx Λ k =
      R *ᵥ (Uω k - Uref (projIdx k)) + (B k)ᵀ *ᵥ Λ k := by rfl

/-- Explicit feedback control characterization of `nlpLLStationarityResidual = 0` when `R ≻ 0`:
`Uω k = Uref (projIdx k) - R⁻¹ *ᵥ ((B k)ᵀ *ᵥ Λ k)`. -/
theorem nlpLLStationarityResidual_eq_zero_iff_of_posDef {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {R : Matrix m m ℝ} (hR : R.PosDef) (B : ℕ → Matrix n m ℝ)
    (Uω Uref : ℕ → m → ℝ) (projIdx : ℕ → ℕ) (Λ : ℕ → n → ℝ) (k : ℕ) :
    nlpLLStationarityResidual R B Uω Uref projIdx Λ k = 0 ↔
      Uω k = Uref (projIdx k) - R⁻¹ *ᵥ ((B k)ᵀ *ᵥ Λ k) := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [nlpLLStationarityResidual_apply, add_eq_zero_iff_eq_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (R⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
    exact (sub_eq_iff_eq_add.mp hmul).trans (sub_eq_neg_add _ _).symm
  · have hsub : Uω k - Uref (projIdx k) = -(R⁻¹ *ᵥ ((B k)ᵀ *ᵥ Λ k)) := by rw [h]; ext j; simp
    rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Unshifted stationarity residual `R *ᵥ Uω k + (B k)ᵀ *ᵥ Λ k` coinciding with
`nlpLLStationarityResidual` when `Uref = 0`. -/
def nlpLLPaperStationarityResidual {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω : ℕ → m → ℝ)
    (Λ : ℕ → n → ℝ) (k : ℕ) : m → ℝ := R *ᵥ Uω k + (B k)ᵀ *ᵥ Λ k
theorem nlpLLPaperStationarityResidual_def {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω : ℕ → m → ℝ) (Λ : ℕ → n → ℝ) :
    nlpLLPaperStationarityResidual R B Uω Λ = fun k ↦ R *ᵥ Uω k + (B k)ᵀ *ᵥ Λ k := by rfl
@[simp, grind =] theorem nlpLLPaperStationarityResidual_apply {n m : Type*} [Fintype n]
    [Fintype m] (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω : ℕ → m → ℝ)
    (Λ : ℕ → n → ℝ) (k : ℕ) :
    nlpLLPaperStationarityResidual R B Uω Λ k = R *ᵥ Uω k + (B k)ᵀ *ᵥ Λ k := by rfl

/-- At `Uref = 0`, `nlpLLStationarityResidual` reduces identically to
`nlpLLPaperStationarityResidual`. -/
theorem nlpLLStationarityResidual_zero_ref {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : ℕ → Matrix n m ℝ) (Uω : ℕ → m → ℝ)
    (projIdx : ℕ → ℕ) (Λ : ℕ → n → ℝ) (k : ℕ) :
    nlpLLStationarityResidual R B Uω 0 projIdx Λ k = nlpLLPaperStationarityResidual R B Uω Λ k := by
  simp [nlpLLStationarityResidual_apply, nlpLLPaperStationarityResidual_apply]

/-- General discrete adjoint costate recursion residual
`-Λ (k + 1) + Ψ k *ᵥ Λ k + Γ k *ᵥ (Xω k - Xref (projIdx k))`. -/
def nlpLLCostateRecursionResidual {n : Type*} [Fintype n]
    (Ψ Γ : ℕ → Matrix n n ℝ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) (k : ℕ) : n → ℝ :=
  -Λ (k + 1) + Ψ k *ᵥ Λ k + Γ k *ᵥ (Xω k - Xref (projIdx k))
theorem nlpLLCostateRecursionResidual_def {n : Type*} [Fintype n]
    (Ψ Γ : ℕ → Matrix n n ℝ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) :
    nlpLLCostateRecursionResidual Ψ Γ Λ Xω Xref projIdx =
      fun k ↦ -Λ (k + 1) + Ψ k *ᵥ Λ k + Γ k *ᵥ (Xω k - Xref (projIdx k)) := by rfl
@[simp, grind =] theorem nlpLLCostateRecursionResidual_apply {n : Type*} [Fintype n]
    (Ψ Γ : ℕ → Matrix n n ℝ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) (k : ℕ) :
    nlpLLCostateRecursionResidual Ψ Γ Λ Xω Xref projIdx k =
      -Λ (k + 1) + Ψ k *ᵥ Λ k + Γ k *ᵥ (Xω k - Xref (projIdx k)) := by rfl
theorem nlpLLCostateRecursionResidual_eq_zero_iff {n : Type*} [Fintype n]
    (Ψ Γ : ℕ → Matrix n n ℝ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) (k : ℕ) :
    nlpLLCostateRecursionResidual Ψ Γ Λ Xω Xref projIdx k = 0 ↔
      Λ (k + 1) = Ψ k *ᵥ Λ k + Γ k *ᵥ (Xω k - Xref (projIdx k)) := by
  rw [nlpLLCostateRecursionResidual_apply, add_assoc, neg_add_eq_zero]

/-- Discrete lower-level transversality residual
`Λ Nω - 2 • (Qf *ᵥ (Xω Nω - Xref (projIdx Nω)))`. -/
def nlpLLTransversalityResidual {n : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (Nω : ℕ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) : n → ℝ :=
  Λ Nω - (2 : ℝ) • (Qf *ᵥ (Xω Nω - Xref (projIdx Nω)))
theorem nlpLLTransversalityResidual_def {n : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (Nω : ℕ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) :
    nlpLLTransversalityResidual Qf Nω Λ Xω Xref projIdx =
      Λ Nω - (2 : ℝ) • (Qf *ᵥ (Xω Nω - Xref (projIdx Nω))) := by rfl
@[simp, grind =] theorem nlpLLTransversalityResidual_apply {n : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (Nω : ℕ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) :
    nlpLLTransversalityResidual Qf Nω Λ Xω Xref projIdx =
      Λ Nω - (2 : ℝ) • (Qf *ᵥ (Xω Nω - Xref (projIdx Nω))) := by rfl
theorem nlpLLTransversalityResidual_eq_zero_iff {n : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (Nω : ℕ) (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) :
    nlpLLTransversalityResidual Qf Nω Λ Xω Xref projIdx = 0 ↔
      Λ Nω = (2 : ℝ) • (Qf *ᵥ (Xω Nω - Xref (projIdx Nω))) := by
  rw [nlpLLTransversalityResidual_apply, sub_eq_zero]

/-- Forward-Euler costate recursion residual `-Λ_{k+1} + (I - Δt Aᵀ) Λ_k - Δt Q X̃_k`
discretizing `-μ̇ = Aᵀ μ + Q ξ̃`. -/
def eulerCostateResidual {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (Δt : ℝ) (Λ_next Λ_curr X_err : n → ℝ) : n → ℝ :=
  -Λ_next + ((1 : Matrix n n ℝ) - Δt • Aᵀ) *ᵥ Λ_curr - Δt • (Q *ᵥ X_err)
theorem eulerCostateResidual_def {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (Δt : ℝ) (Λ_next Λ_curr X_err : n → ℝ) :
    eulerCostateResidual A Q Δt Λ_next Λ_curr X_err =
      -Λ_next + ((1 : Matrix n n ℝ) - Δt • Aᵀ) *ᵥ Λ_curr - Δt • (Q *ᵥ X_err) := by rfl
@[simp, grind =] theorem eulerCostateResidual_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (Δt : ℝ) (Λ_next Λ_curr X_err : n → ℝ) (i : n) :
    eulerCostateResidual A Q Δt Λ_next Λ_curr X_err i =
      (-Λ_next + ((1 : Matrix n n ℝ) - Δt • Aᵀ) *ᵥ Λ_curr - Δt • (Q *ᵥ X_err)) i := by rfl

/-- Exact specialization of `nlpLLCostateRecursionResidual` to forward Euler with
`Ψ k = I - Δt • (A k)ᵀ` and `Γ k = -(Δt • Q)`. -/
theorem eulerCostateResidual_eq_nlpLLCostateRecursionResidual {n : Type*} [Fintype n]
    [DecidableEq n] (A : ℕ → Matrix n n ℝ) (Q : Matrix n n ℝ) (Δt : ℝ)
    (Λ Xω Xref : ℕ → n → ℝ) (projIdx : ℕ → ℕ) (k : ℕ) :
    eulerCostateResidual (A k) Q Δt (Λ (k + 1)) (Λ k) (Xω k - Xref (projIdx k)) =
      nlpLLCostateRecursionResidual
        (fun j ↦ (1 : Matrix n n ℝ) - Δt • (A j)ᵀ) (fun _ ↦ -(Δt • Q)) Λ Xω Xref projIdx k := by
  rw [eulerCostateResidual_def, nlpLLCostateRecursionResidual_apply, Matrix.neg_mulVec,
    Matrix.smul_mulVec, sub_eq_add_neg]

/-- Exact equivalence between vanishing of `eulerCostateResidual` and the explicit forward-Euler
step `Λ_{k+1} = Λ_k - Δt (Aᵀ Λ_k + Q X̃_k)` for `-μ̇ = Aᵀ μ + Q ξ̃`. -/
theorem eulerCostateResidual_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (Δt : ℝ) (Λ_next Λ_curr X_err : n → ℝ) :
    eulerCostateResidual A Q Δt Λ_next Λ_curr X_err = 0 ↔
      Λ_next = Λ_curr - Δt • (Aᵀ *ᵥ Λ_curr + Q *ᵥ X_err) := by
  rw [eulerCostateResidual_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;>
  · have hi := congr_fun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢
    linarith

/-- Benchmark LQR weighting matrix definiteness: `Q = I_6` and `Qf = 10 • I_6` on `ℝ^6` and
control weight `R = (1 / 10) • I_3` on `ℝ^3` are all strictly positive definite (`PosDef`) and
hence positive semidefinite (`PosSemidef`). -/
theorem table3_weights_posDef :
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1
    let Qf : Matrix (Fin 6) (Fin 6) ℝ := (10 : ℝ) • 1
    let R : Matrix (Fin 3) (Fin 3) ℝ := (1 / 10 : ℝ) • 1
    Q.PosDef ∧ Q.PosSemidef ∧ Qf.PosDef ∧ Qf.PosSemidef ∧ R.PosDef ∧ R.PosSemidef := by
  intro Q Qf R
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hQf : Qf.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨hQ, hQ.posSemidef, hQf, hQf.posSemidef, hR, hR.posSemidef⟩

/-- Counterexample showing that omitting the state-deviation factor `X̃_k` in the reduced
forward-Euler recursion (`-Λ_{k+1} + (I - Δt A_kᵀ) Λ_k - Δt Q = 0`) evaluates to `-Δt Q ≠ 0` at
the zero-error equilibrium `(0, 0, 0)` where `eulerCostateResidual A Q Δt 0 0 0 = 0`, together
with dimensional mismatch `card (Fin 3) ≠ card (Fin 6)` for 3D thrust controls. -/
theorem nlp_recursion_reduced_typo_counterexample :
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1
    let A : Matrix (Fin 6) (Fin 6) ℝ := 0
    let Δt : ℝ := 1 / 40
    let Λ_curr : Fin 6 → ℝ := 0
    let Λ_next : Fin 6 → ℝ := 0
    let X_err : Fin 6 → ℝ := 0
    let paperMatrixResidual : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of (fun i _ ↦ (-Λ_next + ((1 : Matrix (Fin 6) (Fin 6) ℝ) - Δt • Aᵀ) *ᵥ Λ_curr) i) -
        Δt • Q
    eulerCostateResidual A Q Δt Λ_next Λ_curr X_err = 0 ∧
      paperMatrixResidual ≠ 0 ∧ paperMatrixResidual 0 0 = -(1 / 40 : ℝ) ∧
      Fintype.card (Fin 3) ≠ Fintype.card (Fin 6) := by
  intro Q A Δt Λ_curr Λ_next X_err paperMatrixResidual
  refine ⟨by simp [eulerCostateResidual_def, Λ_next, Λ_curr, X_err], fun h0 ↦ ?_,
    by simp [paperMatrixResidual, Q, A, Δt, Λ_curr, Λ_next], by simp⟩
  have h00 := congr_arg (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M 0 0) h0
  simp [paperMatrixResidual, Q, A, Δt, Λ_curr, Λ_next] at h00

end DiscreteLLKKTResiduals

/-! ### 5. Assembled Single-Level Transcribed NLP and Intended-Domain Witness -/

section SingleLevelTranscribedNLP

section Definitions

variable {nx nu np : ℕ} {ιObs : Type*}
  (Nref Nω : ℕ) (outage : Set ℝ) (projIdx : ℕ → ℕ) (x₀ x₁ : Fin nx → ℝ)
  (Φinit : ℝ → (Fin nx → ℝ) → (ℕ → Fin nu → ℝ) → (Fin nx → ℝ))
  (Φref Φω : ℝ → ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
  (posProj : (Fin nx → ℝ) → EuclideanSpace ℝ (Fin np))
  (rObs : ιObs → EuclideanSpace ℝ (Fin np)) (radObs : ιObs → ℝ)
  (xRefLo xRefHi xRealLo xRealHi : ℕ → Fin nx → ℝ)
  (uRefLo uRefHi uRealLo uRealHi : ℕ → Fin nu → ℝ)
  (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
  (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Ψ Γ : ℕ → Matrix (Fin nx) (Fin nx) ℝ)

/-- Complete feasibility predicate for the transcribed single-level NLP bundling positive flight
times `Tref, Tω > 0` and all eight constraint classes: initial conditions, multiple-shooting
continuity, missed-thrust zero control on `missedSegmentSet`, terminal conditions, spherical
obstacle avoidance, state domain bounds, control box bounds, and active-segment lower-level KKT
stationarity, costate recursion, and transversality. -/
def IsSingleLevelTranscribedNLPFeasible
    (Tref : ℝ) (Xref : ℕ → Fin nx → ℝ) (Uref : ℕ → Fin nu → ℝ)
    (Tω : ℝ) (Xω : ℕ → Fin nx → ℝ) (Uω : ℕ → Fin nu → ℝ) (Λω : ℕ → Fin nx → ℝ) : Prop :=
  0 < Tref ∧ 0 < Tω ∧
  (nlpRefInitialResidual Xref x₀ = 0 ∧ nlpRealInitialResidual Xω Φinit Tref x₀ Uref = 0) ∧
  ((∀ k < Nref, nlpContinuityResidual (Φref Tref) Xref Uref k = 0) ∧
    (∀ k < Nω, nlpContinuityResidual (Φω Tω) Xω Uω k = 0)) ∧
  (∀ k ∈ missedSegmentSet 0 1 Nω outage, nlpMTEResidual Uω k = 0) ∧
  (nlpTerminalResidual Nref Xref x₁ = 0 ∧ nlpTerminalResidual Nω Xω x₁ = 0) ∧
  ((∀ k ≤ Nref, ∀ j : ιObs, nlpObstacleResidual posProj (rObs j) (radObs j) (Xref k) ≤ 0) ∧
    (∀ k ≤ Nω, ∀ j : ιObs, nlpObstacleResidual posProj (rObs j) (radObs j) (Xω k) ≤ 0)) ∧
  ((∀ k ≤ Nref, nlpLowerBoundResidual xRefLo Xref k ≤ 0 ∧
      nlpUpperBoundResidual xRefHi Xref k ≤ 0) ∧
    (∀ k ≤ Nω, nlpLowerBoundResidual xRealLo Xω k ≤ 0 ∧
      nlpUpperBoundResidual xRealHi Xω k ≤ 0)) ∧
  ((∀ k < Nref, nlpLowerBoundResidual uRefLo Uref k ≤ 0 ∧
      nlpUpperBoundResidual uRefHi Uref k ≤ 0) ∧
    (∀ k < Nω, nlpLowerBoundResidual uRealLo Uω k ≤ 0 ∧
      nlpUpperBoundResidual uRealHi Uω k ≤ 0)) ∧
  ((∀ k ∈ activeSegmentSet 0 1 Nω outage,
      nlpLLStationarityResidual R B Uω Uref projIdx Λω k = 0 ∧
        nlpLLCostateRecursionResidual Ψ Γ Λω Xω Xref projIdx k = 0) ∧
    nlpLLTransversalityResidual Qf Nω Λω Xω Xref projIdx = 0)

theorem isSingleLevelTranscribedNLPFeasible_def
    (Tref : ℝ) (Xref : ℕ → Fin nx → ℝ) (Uref : ℕ → Fin nu → ℝ)
    (Tω : ℝ) (Xω : ℕ → Fin nx → ℝ) (Uω : ℕ → Fin nu → ℝ) (Λω : ℕ → Fin nx → ℝ) :
    IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
      rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
      Tref Xref Uref Tω Xω Uω Λω =
    (0 < Tref ∧ 0 < Tω ∧
      (nlpRefInitialResidual Xref x₀ = 0 ∧ nlpRealInitialResidual Xω Φinit Tref x₀ Uref = 0) ∧
      ((∀ k < Nref, nlpContinuityResidual (Φref Tref) Xref Uref k = 0) ∧
        (∀ k < Nω, nlpContinuityResidual (Φω Tω) Xω Uω k = 0)) ∧
      (∀ k ∈ missedSegmentSet 0 1 Nω outage, nlpMTEResidual Uω k = 0) ∧
      (nlpTerminalResidual Nref Xref x₁ = 0 ∧ nlpTerminalResidual Nω Xω x₁ = 0) ∧
      ((∀ k ≤ Nref, ∀ j : ιObs, nlpObstacleResidual posProj (rObs j) (radObs j) (Xref k) ≤ 0) ∧
        (∀ k ≤ Nω, ∀ j : ιObs, nlpObstacleResidual posProj (rObs j) (radObs j) (Xω k) ≤ 0)) ∧
      ((∀ k ≤ Nref, nlpLowerBoundResidual xRefLo Xref k ≤ 0 ∧
          nlpUpperBoundResidual xRefHi Xref k ≤ 0) ∧
        (∀ k ≤ Nω, nlpLowerBoundResidual xRealLo Xω k ≤ 0 ∧
          nlpUpperBoundResidual xRealHi Xω k ≤ 0)) ∧
      ((∀ k < Nref, nlpLowerBoundResidual uRefLo Uref k ≤ 0 ∧
          nlpUpperBoundResidual uRefHi Uref k ≤ 0) ∧
        (∀ k < Nω, nlpLowerBoundResidual uRealLo Uω k ≤ 0 ∧
          nlpUpperBoundResidual uRealHi Uω k ≤ 0)) ∧
      ((∀ k ∈ activeSegmentSet 0 1 Nω outage,
          nlpLLStationarityResidual R B Uω Uref projIdx Λω k = 0 ∧
            nlpLLCostateRecursionResidual Ψ Γ Λω Xω Xref projIdx k = 0) ∧
        nlpLLTransversalityResidual Qf Nω Λω Xω Xref projIdx = 0)) := by rfl

@[simp, grind =] theorem isSingleLevelTranscribedNLPFeasible_iff
    (Tref : ℝ) (Xref : ℕ → Fin nx → ℝ) (Uref : ℕ → Fin nu → ℝ)
    (Tω : ℝ) (Xω : ℕ → Fin nx → ℝ) (Uω : ℕ → Fin nu → ℝ) (Λω : ℕ → Fin nx → ℝ) :
    IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
      rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
      Tref Xref Uref Tω Xω Uω Λω ↔
    0 < Tref ∧ 0 < Tω ∧
      (nlpRefInitialResidual Xref x₀ = 0 ∧ nlpRealInitialResidual Xω Φinit Tref x₀ Uref = 0) ∧
      ((∀ k < Nref, nlpContinuityResidual (Φref Tref) Xref Uref k = 0) ∧
        (∀ k < Nω, nlpContinuityResidual (Φω Tω) Xω Uω k = 0)) ∧
      (∀ k ∈ missedSegmentSet 0 1 Nω outage, nlpMTEResidual Uω k = 0) ∧
      (nlpTerminalResidual Nref Xref x₁ = 0 ∧ nlpTerminalResidual Nω Xω x₁ = 0) ∧
      ((∀ k ≤ Nref, ∀ j : ιObs, nlpObstacleResidual posProj (rObs j) (radObs j) (Xref k) ≤ 0) ∧
        (∀ k ≤ Nω, ∀ j : ιObs, nlpObstacleResidual posProj (rObs j) (radObs j) (Xω k) ≤ 0)) ∧
      ((∀ k ≤ Nref, nlpLowerBoundResidual xRefLo Xref k ≤ 0 ∧
          nlpUpperBoundResidual xRefHi Xref k ≤ 0) ∧
        (∀ k ≤ Nω, nlpLowerBoundResidual xRealLo Xω k ≤ 0 ∧
          nlpUpperBoundResidual xRealHi Xω k ≤ 0)) ∧
      ((∀ k < Nref, nlpLowerBoundResidual uRefLo Uref k ≤ 0 ∧
          nlpUpperBoundResidual uRefHi Uref k ≤ 0) ∧
        (∀ k < Nω, nlpLowerBoundResidual uRealLo Uω k ≤ 0 ∧
          nlpUpperBoundResidual uRealHi Uω k ≤ 0)) ∧
      ((∀ k ∈ activeSegmentSet 0 1 Nω outage,
          nlpLLStationarityResidual R B Uω Uref projIdx Λω k = 0 ∧
            nlpLLCostateRecursionResidual Ψ Γ Λω Xω Xref projIdx k = 0) ∧
        nlpLLTransversalityResidual Qf Nω Λω Xω Xref projIdx = 0) := by rfl

/-- Global optimality predicate for the transcribed single-level NLP: minimizes the Euclidean-norm
leader objective `nlpLeaderObj` over all decision tuples satisfying
`IsSingleLevelTranscribedNLPFeasible`. -/
def IsSingleLevelTranscribedNLPOptimal (w_t w_u : ℝ)
    (Tref : ℝ) (Xref : ℕ → Fin nx → ℝ) (Uref : ℕ → Fin nu → ℝ)
    (Tω : ℝ) (Xω : ℕ → Fin nx → ℝ) (Uω : ℕ → Fin nu → ℝ) (Λω : ℕ → Fin nx → ℝ) : Prop :=
  IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
    rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
    Tref Xref Uref Tω Xω Uω Λω ∧
  ∀ Tref' Xref' Uref' Tω' Xω' Uω' Λω',
    IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
      rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
      Tref' Xref' Uref' Tω' Xω' Uω' Λω' →
    nlpLeaderObj w_t w_u Tref Nref (fun k ↦ WithLp.toLp 2 (Uref k)) ≤
      nlpLeaderObj w_t w_u Tref' Nref (fun k ↦ WithLp.toLp 2 (Uref' k))

@[simp, grind =] theorem isSingleLevelTranscribedNLPOptimal_iff (w_t w_u : ℝ)
    (Tref : ℝ) (Xref : ℕ → Fin nx → ℝ) (Uref : ℕ → Fin nu → ℝ)
    (Tω : ℝ) (Xω : ℕ → Fin nx → ℝ) (Uω : ℕ → Fin nu → ℝ) (Λω : ℕ → Fin nx → ℝ) :
    IsSingleLevelTranscribedNLPOptimal Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
      rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
      w_t w_u Tref Xref Uref Tω Xω Uω Λω ↔
    IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
      rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
      Tref Xref Uref Tω Xω Uω Λω ∧
    ∀ Tref' Xref' Uref' Tω' Xω' Uω' Λω',
      IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
        rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
        Tref' Xref' Uref' Tω' Xω' Uω' Λω' →
      nlpLeaderObj w_t w_u Tref Nref (fun k ↦ WithLp.toLp 2 (Uref k)) ≤
        nlpLeaderObj w_t w_u Tref' Nref (fun k ↦ WithLp.toLp 2 (Uref' k)) := by rfl

end Definitions

/-- **Non-vacuity witness for `IsSingleLevelTranscribedNLPFeasible`**: on a 2-segment planar
(`nx = nu = np = 2`, `Nref = Nω = 2`) transfer from `x₀ = (0, 0)` to `x₁ = (1, 0)` with outage
`O^ω = (0, 1/2)` (segment `0` missed, segment `1` active), positive spherical obstacle radius
`radObs = 1` centered at `(0, -2)`, state/control box bounds, and forward-Euler costate matrices
for `Q = 8 I_2 ≻ 0`, `R = I_2 ≻ 0`, `Qf = I_2 ≻ 0`, the nominal cruise `Uref = (1, 0)` and
realization outage-recovery profile `Uω 0 = (0, 0)`, `Uω 1 = (2, 0)` (`Λω 1 = (-2, 0) ≠ 0`)
jointly satisfy all eight constraint families. -/
theorem exists_singleLevelTranscribedNLP_witness :
    let outage : Set ℝ := Ioo 0 (1 / 2)
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let x₁ : Fin 2 → ℝ := ![1, 0]
    let Φinit : ℝ → (Fin 2 → ℝ) → (ℕ → Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ x _ ↦ x
    let Φstep : ℝ → ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun T _ x u ↦ x + (T / 2) • u
    let posProj : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
    let rObs : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, -2]
    let radObs : Fin 1 → ℝ := fun _ ↦ 1
    let xLo : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, -1]
    let xHi : ℕ → Fin 2 → ℝ := fun _ ↦ ![2, 1]
    let uLo : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, -1]
    let uHi : ℕ → Fin 2 → ℝ := fun _ ↦ ![3, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Qf : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
    let Ψ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Γ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -(4 : ℝ) • 1
    let Xref : ℕ → Fin 2 → ℝ := fun k ↦
      if k = 0 then ![0, 0] else if k = 1 then ![1 / 2, 0] else ![1, 0]
    let Uref : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let Xω : ℕ → Fin 2 → ℝ := fun k ↦ if k ≤ 1 then ![0, 0] else ![1, 0]
    let Uω : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![0, 0] else ![2, 0]
    let Λω : ℕ → Fin 2 → ℝ := fun k ↦ if k ≤ 1 then ![-2, 0] else ![0, 0]
    0 ∈ missedSegmentSet 0 1 2 outage ∧ 1 ∈ activeSegmentSet 0 1 2 outage ∧
      Uω 0 = 0 ∧ Uω 1 ≠ Uref 1 ∧ Xω 1 ≠ Xref 1 ∧ Λω 1 ≠ 0 ∧
      IsSingleLevelTranscribedNLPFeasible 2 2 outage id x₀ x₁ Φinit Φstep Φstep posProj
        rObs radObs xLo xHi xLo xHi uLo uHi uLo uHi R Qf B Ψ Γ 1 Xref Uref 1 Xω Uω Λω := by
  intro outage x₀ x₁ Φinit Φstep posProj rObs radObs xLo xHi uLo uHi R Qf B Ψ Γ Xref Uref Xω Uω Λω
  have hmiss : missedSegmentSet 0 1 2 outage = {0} := by
    ext k
    simp only [mem_missedSegmentSet_iff, Dynamics.timeGridNode_apply,
      Dynamics.timeGridStep_apply, outage, mem_Ioo, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hk2, t, ⟨ht0, ht1⟩, hle1, _⟩
      norm_num at hle1
      have hlt1 : (k : ℝ) < (1 : ℝ) := by linarith
      have hk1 : k < 1 := by exact_mod_cast hlt1
      omega
    · rintro rfl; exact ⟨by omega, 1 / 4, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hact : activeSegmentSet 0 1 2 outage = {1} := by
    ext k; simp only [mem_activeSegmentSet_iff, hmiss, mem_singleton_iff]; omega
  have hobs_bound :
      ∀ a : ℝ, 1 ≤ ‖WithLp.toLp 2 ![a, (0 : ℝ)] - WithLp.toLp 2 ![0, (-2 : ℝ)]‖ := fun a ↦ by
    have h1 :
        (2 : ℝ) = ‖(WithLp.toLp 2 ![a, (0 : ℝ)] - WithLp.toLp 2 ![0, (-2 : ℝ)]).ofLp 1‖ := by simp
    have h2 := PiLp.norm_apply_le (WithLp.toLp 2 ![a, (0 : ℝ)] - WithLp.toLp 2 ![0, (-2 : ℝ)]) 1
    linarith
  have hu0 : Uω 0 = 0 := by ext i; fin_cases i <;> simp [Uω]
  refine ⟨by simp [hmiss], by simp [hact], hu0, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_fun h 0; simp [Uω, Uref] at h0
  · intro h; have h0 := congr_fun h 0; simp [Xω, Xref] at h0
  · intro h; have h0 := congr_fun h 0; simp [Λω] at h0
  · rw [isSingleLevelTranscribedNLPFeasible_iff]
    refine ⟨zero_lt_one, zero_lt_one,
      ⟨by simp [nlpRefInitialResidual_apply, Xref, x₀],
        by simp [nlpRealInitialResidual_apply, Xω, Φinit, x₀]⟩,
      ⟨?_, ?_⟩, ?_,
      ⟨by simp [nlpTerminalResidual_apply, Xref, x₁],
        by simp [nlpTerminalResidual_apply, Xω, x₁]⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro k hk; interval_cases k <;> ext i <;> fin_cases i <;>
        simp [nlpContinuityResidual_apply, Xref, Uref, Φstep]; norm_num
    · intro k hk; interval_cases k <;> ext i <;> fin_cases i <;>
        simp [nlpContinuityResidual_apply, Xω, Uω, Φstep]
    · intro k hk; rw [hmiss, mem_singleton_iff] at hk; subst hk
      simpa [nlpMTEResidual_apply] using hu0
    · intro k hk j; interval_cases k <;>
        simpa [nlpObstacleResidual_nonpos_iff, posProj, rObs, radObs, Xref] using hobs_bound _
    · intro k hk j; interval_cases k <;>
        simpa [nlpObstacleResidual_nonpos_iff, posProj, rObs, radObs, Xω] using hobs_bound _
    · intro k hk; rw [nlpBoxResiduals_nonpos_iff]
      interval_cases k <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
        simp [xLo, xHi, Xref] <;> norm_num
    · intro k hk; rw [nlpBoxResiduals_nonpos_iff]
      interval_cases k <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [xLo, xHi, Xω]
    · intro k hk; rw [nlpBoxResiduals_nonpos_iff]
      interval_cases k <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [uLo, uHi, Uref]
    · intro k hk; rw [nlpBoxResiduals_nonpos_iff]
      interval_cases k <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
        simp [uLo, uHi, Uω] <;> norm_num
    · intro k hk; rw [hact, mem_singleton_iff] at hk; subst hk
      refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
        simp [nlpLLStationarityResidual_apply, nlpLLCostateRecursionResidual_apply,
          R, B, Ψ, Γ, Uω, Uref, Λω, Xω, Xref, Matrix.smul_mulVec, Matrix.neg_mulVec,
          Matrix.one_mulVec] <;> norm_num
    · ext i; fin_cases i <;> simp [nlpLLTransversalityResidual_apply, Qf, Λω, Xω, Xref]

end SingleLevelTranscribedNLP

/-! ### 6. Discrete Follower LQR Global Optimality, Uniqueness, and Riccati Existence -/

section DiscreteFollowerLQR

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Discrete follower LQR objective:
`∑ k < N, (X̃_kᵀ Q X̃_k + Ũ_kᵀ R Ũ_k) + X̃_Nᵀ Qf X̃_N` where `X̃_k = Xω k - Xref (projIdx k)`
and `Ũ_k = Uω k - Uref (projIdx k)`. -/
def discreteFollowerLQRCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Qf : Matrix n n ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (Xω Xref : ℕ → n → ℝ) (Uω Uref : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N,
    ((Xω k - Xref (projIdx k)) ⬝ᵥ (Q *ᵥ (Xω k - Xref (projIdx k))) +
      (Uω k - Uref (projIdx k)) ⬝ᵥ (R *ᵥ (Uω k - Uref (projIdx k))))) +
  (Xω N - Xref (projIdx N)) ⬝ᵥ (Qf *ᵥ (Xω N - Xref (projIdx N)))
theorem discreteFollowerLQRCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Qf : Matrix n n ℝ)
    (N : ℕ) (projIdx : ℕ → ℕ) (Xω Xref : ℕ → n → ℝ) (Uω Uref : ℕ → m → ℝ) :
    discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
      (∑ k ∈ Finset.range N,
        ((Xω k - Xref (projIdx k)) ⬝ᵥ (Q *ᵥ (Xω k - Xref (projIdx k))) +
          (Uω k - Uref (projIdx k)) ⬝ᵥ (R *ᵥ (Uω k - Uref (projIdx k))))) +
      (Xω N - Xref (projIdx N)) ⬝ᵥ (Qf *ᵥ (Xω N - Xref (projIdx N))) := by rfl
@[simp, grind =] theorem discreteFollowerLQRCost_apply (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (N : ℕ) (projIdx : ℕ → ℕ) (Xω Xref : ℕ → n → ℝ) (Uω Uref : ℕ → m → ℝ) :
    discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
      (∑ k ∈ Finset.range N,
        ((Xω k - Xref (projIdx k)) ⬝ᵥ (Q *ᵥ (Xω k - Xref (projIdx k))) +
          (Uω k - Uref (projIdx k)) ⬝ᵥ (R *ᵥ (Uω k - Uref (projIdx k))))) +
      (Xω N - Xref (projIdx N)) ⬝ᵥ (Qf *ᵥ (Xω N - Xref (projIdx N))) := by rfl

/-- Along any linear error rollout `Xω k - Xref (projIdx k) = controlTrajectory A B xErr₀ Ũ k`,
`discreteFollowerLQRCost` coincides identically with `Matrix.lqrFiniteCost`. -/
theorem discreteFollowerLQRCost_eq_lqrFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Qf : Matrix n n ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (xErr₀ : n → ℝ) (Xω Xref : ℕ → n → ℝ) (Uω Uref : ℕ → m → ℝ)
    (hroll : ∀ k ≤ N, Xω k - Xref (projIdx k) =
      Matrix.controlTrajectory A B xErr₀ (fun j ↦ Uω j - Uref (projIdx j)) k) :
    discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
      Matrix.lqrFiniteCost A B Q R Qf N xErr₀ (fun j ↦ Uω j - Uref (projIdx j)) := by
  rw [discreteFollowerLQRCost_apply, Matrix.lqrFiniteCost_def, hroll N le_rfl]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hroll k (Finset.mem_range.mp hk).le]

/-- **Unconstrained LTI discrete LQR global optimality and uniqueness** via
`Matrix.lqrFiniteCost_eq_optimal_iff`: for `Q, Qf ⪰ 0` and `R ≻ 0`, the Riccati feedback recovery
control `Uref (projIdx k) + lqrOptimalControl` achieves the global minimum of
`discreteFollowerLQRCost`, and any control sequence attaining this minimum agrees with it for all
`k < N`. -/
theorem discreteFollowerLQRCost_optimal_and_unique [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Qf : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQf : Qf.PosSemidef)
    (N : ℕ) (projIdx : ℕ → ℕ) (xErr₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ)
    (Xω : ℕ → n → ℝ) (Uω : ℕ → m → ℝ)
    (hroll : ∀ k ≤ N, Xω k - Xref (projIdx k) =
      Matrix.controlTrajectory A B xErr₀ (fun j ↦ Uω j - Uref (projIdx j)) k) :
    let uStar := Matrix.lqrOptimalControl A B Q R Qf N xErr₀
    let xStar := Matrix.lqrOptimalTrajectory A B Q R Qf N xErr₀
    let XωStar : ℕ → n → ℝ := fun k ↦ Xref (projIdx k) + xStar k
    let UωStar : ℕ → m → ℝ := fun k ↦ Uref (projIdx k) + uStar k
    discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref ≤
        discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref ∧
      (discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
          discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref ↔
        ∀ k < N, Uω k = UωStar k) := by
  intro uStar xStar XωStar UωStar
  have hstar_roll : ∀ k ≤ N, XωStar k - Xref (projIdx k) =
      Matrix.controlTrajectory A B xErr₀ (fun j ↦ UωStar j - Uref (projIdx j)) k := fun k _ ↦ by
    have hu : (fun j ↦ UωStar j - Uref (projIdx j)) = uStar := funext fun j ↦ by simp [UωStar]
    rw [hu, Matrix.controlTrajectory_lqrOptimalControl]; simp [XωStar, xStar]
  have hcost_star : discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref =
      Matrix.lqrFiniteCost A B Q R Qf N xErr₀ uStar := by
    rw [discreteFollowerLQRCost_eq_lqrFiniteCost A B Q R Qf N projIdx xErr₀
      XωStar Xref UωStar Uref hstar_roll]
    congr 1; funext j; simp [UωStar]
  have hcost : discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
      Matrix.lqrFiniteCost A B Q R Qf N xErr₀ (fun j ↦ Uω j - Uref (projIdx j)) :=
    discreteFollowerLQRCost_eq_lqrFiniteCost A B Q R Qf N projIdx xErr₀ Xω Xref Uω Uref hroll
  rw [hcost_star, hcost]
  refine ⟨Matrix.lqrFiniteCost_lqrOptimalControl_le A B hQ hR hQf N xErr₀ _, ?_⟩
  rw [Matrix.lqrFiniteCost_eq_optimal_iff A B hQ hR hQf N xErr₀]
  exact forall₂_congr fun k _ ↦ by simp [UωStar, uStar, sub_eq_iff_eq_add']

private lemma symm_quad_expansion {p : Type*} [Fintype p] {S : Matrix p p ℝ}
    (hS : S.IsSymm) (e δ : p → ℝ) :
    (e + δ) ⬝ᵥ (S *ᵥ (e + δ)) - e ⬝ᵥ (S *ᵥ e) = 2 * (δ ⬝ᵥ (S *ᵥ e)) + δ ⬝ᵥ (S *ᵥ δ) := by
  have hcomm : e ⬝ᵥ (S *ᵥ δ) = δ ⬝ᵥ (S *ᵥ e) := hS.dotProduct_mulVec_comm (x := e) (y := δ)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcomm]; ring

private lemma posSemidef_quad_nonneg' {p : Type*} [Fintype p] {S : Matrix p p ℝ}
    (hS : S.PosSemidef) (v : p → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff' {p : Type*} [Fintype p] {S : Matrix p p ℝ}
    (hS : S.PosDef) (v : p → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

/-- **LTV missed-thrust discrete LQR KKT sufficiency and global uniqueness**: for time-varying
affine dynamics `X (k + 1) = A k *ᵥ X k + B k *ᵥ U k + d k` with outage set `Mω`, `Q, Qf ⪰ 0`,
and `R ≻ 0`, any MTE-feasible rollout `(XωStar, UωStar)` admitting discrete costates `μ`
satisfying terminal transversality, backward adjoint recursion, and active-segment stationarity
achieves the strict global minimum of `discreteFollowerLQRCost` among all MTE-feasible rollouts
`(Xω, Uω)`, with equality if and only if `(Uω, Xω)` agrees identically with `(UωStar, XωStar)`. -/
theorem ltvMTEDiscreteLQR_optimal_and_unique_of_kkt
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ) (Mω : Set ℕ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (projIdx : ℕ → ℕ) (x₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ)
    {XωStar : ℕ → n → ℝ} {UωStar : ℕ → m → ℝ} {μ : ℕ → n → ℝ}
    (h0_star : XωStar 0 = x₀)
    (hroll_star : ∀ k < N, XωStar (k + 1) = A k *ᵥ XωStar k + B k *ᵥ UωStar k + d k)
    (hout_star : ∀ k < N, k ∈ Mω → UωStar k = 0)
    (hμN : μ N = Qf *ᵥ (XωStar N - Xref (projIdx N)))
    (hμ_rec : ∀ k < N, μ k = (A k)ᵀ *ᵥ μ (k + 1) + Q *ᵥ (XωStar k - Xref (projIdx k)))
    (hstat : ∀ k < N, k ∉ Mω → R *ᵥ (UωStar k - Uref (projIdx k)) + (B k)ᵀ *ᵥ μ (k + 1) = 0)
    {Xω : ℕ → n → ℝ} {Uω : ℕ → m → ℝ}
    (h0 : Xω 0 = x₀)
    (hroll : ∀ k < N, Xω (k + 1) = A k *ᵥ Xω k + B k *ᵥ Uω k + d k)
    (hout : ∀ k < N, k ∈ Mω → Uω k = 0) :
    discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref ≤
        discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref ∧
      (discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
          discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref ↔
        (∀ k < N, Uω k = UωStar k) ∧ (∀ k ≤ N, Xω k = XωStar k)) := by
  let δX : ℕ → n → ℝ := fun k ↦ Xω k - XωStar k
  let δU : ℕ → m → ℝ := fun k ↦ Uω k - UωStar k
  let eX : ℕ → n → ℝ := fun k ↦ XωStar k - Xref (projIdx k)
  let eU : ℕ → m → ℝ := fun k ↦ UωStar k - Uref (projIdx k)
  have hδX0 : δX 0 = 0 := by simp [δX, h0, h0_star]
  have hδX_step : ∀ k < N, δX (k + 1) = A k *ᵥ δX k + B k *ᵥ δU k := fun k hk ↦ by
    dsimp only [δX, δU]; rw [hroll k hk, hroll_star k hk]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
  have htele_step : ∀ k < N, δX k ⬝ᵥ (Q *ᵥ eX k) + δU k ⬝ᵥ (R *ᵥ eU k) =
      δX k ⬝ᵥ μ k - δX (k + 1) ⬝ᵥ μ (k + 1) := fun k hk ↦ by
    have hAt : (A k *ᵥ δX k) ⬝ᵥ μ (k + 1) = δX k ⬝ᵥ ((A k)ᵀ *ᵥ μ (k + 1)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hBt : (B k *ᵥ δU k) ⬝ᵥ μ (k + 1) = δU k ⬝ᵥ ((B k)ᵀ *ᵥ μ (k + 1)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hstat_dot : δU k ⬝ᵥ (R *ᵥ eU k + (B k)ᵀ *ᵥ μ (k + 1)) = 0 := by
      by_cases hkM : k ∈ Mω
      · have hδU0 : δU k = 0 := by simp [δU, hout k hk hkM, hout_star k hk hkM]
        simp [hδU0]
      · rw [hstat k hk hkM, dotProduct_zero]
    rw [hμ_rec k hk, hδX_step k hk, dotProduct_add, add_dotProduct, hAt, hBt]
    have hstat_dot' : δU k ⬝ᵥ (R *ᵥ eU k) + δU k ⬝ᵥ ((B k)ᵀ *ᵥ μ (k + 1)) = 0 := by
      rwa [dotProduct_add] at hstat_dot
    linarith
  have hlin_zero : (∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ eX k) + δU k ⬝ᵥ (R *ᵥ eU k))) +
      δX N ⬝ᵥ (Qf *ᵥ eX N) = 0 := by
    have hsum : ∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ eX k) + δU k ⬝ᵥ (R *ᵥ eU k)) =
        ∑ k ∈ Finset.range N, (δX k ⬝ᵥ μ k - δX (k + 1) ⬝ᵥ μ (k + 1)) :=
      Finset.sum_congr rfl fun k hk ↦ htele_step k (Finset.mem_range.mp hk)
    rw [hsum, Finset.sum_range_sub' (fun k ↦ δX k ⬝ᵥ μ k) N, hδX0, zero_dotProduct, zero_sub,
      hμN, neg_add_cancel]
  have hdiff : discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref -
      discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref =
      (∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k))) +
        δX N ⬝ᵥ (Qf *ᵥ δX N) := by
    have hX_split : ∀ k, Xω k - Xref (projIdx k) = eX k + δX k := fun k ↦ by ext i; simp [eX, δX]
    have hU_split : ∀ k, Uω k - Uref (projIdx k) = eU k + δU k := fun k ↦ by ext j; simp [eU, δU]
    rw [discreteFollowerLQRCost_apply, discreteFollowerLQRCost_apply]
    have hstage : ∀ k ∈ Finset.range N,
        ((Xω k - Xref (projIdx k)) ⬝ᵥ (Q *ᵥ (Xω k - Xref (projIdx k))) +
          (Uω k - Uref (projIdx k)) ⬝ᵥ (R *ᵥ (Uω k - Uref (projIdx k)))) -
        (eX k ⬝ᵥ (Q *ᵥ eX k) + eU k ⬝ᵥ (R *ᵥ eU k)) =
        2 * (δX k ⬝ᵥ (Q *ᵥ eX k) + δU k ⬝ᵥ (R *ᵥ eU k)) +
          (δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k)) := fun k _ ↦ by
      rw [hX_split k, hU_split k]
      linarith [symm_quad_expansion hQ.isHermitian.isSymm (eX k) (δX k),
        symm_quad_expansion hR.isHermitian.isSymm (eU k) (δU k)]
    have hterm : (Xω N - Xref (projIdx N)) ⬝ᵥ (Qf *ᵥ (Xω N - Xref (projIdx N))) -
        eX N ⬝ᵥ (Qf *ᵥ eX N) = 2 * (δX N ⬝ᵥ (Qf *ᵥ eX N)) + δX N ⬝ᵥ (Qf *ᵥ δX N) := by
      rw [hX_split N]; exact symm_quad_expansion hQf.isHermitian.isSymm (eX N) (δX N)
    have hsum_sub :
        (∑ k ∈ Finset.range N,
          ((Xω k - Xref (projIdx k)) ⬝ᵥ (Q *ᵥ (Xω k - Xref (projIdx k))) +
            (Uω k - Uref (projIdx k)) ⬝ᵥ (R *ᵥ (Uω k - Uref (projIdx k))))) -
        (∑ k ∈ Finset.range N, (eX k ⬝ᵥ (Q *ᵥ eX k) + eU k ⬝ᵥ (R *ᵥ eU k))) =
        2 * (∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ eX k) + δU k ⬝ᵥ (R *ᵥ eU k))) +
          ∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hstage, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    dsimp only [eX, eU] at hsum_sub hterm; linarith
  have hstage_nn : ∀ k ∈ Finset.range N,
      0 ≤ δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k) := fun k _ ↦
    add_nonneg (posSemidef_quad_nonneg' hQ (δX k)) (posSemidef_quad_nonneg' hR.posSemidef (δU k))
  have hterm_nn : 0 ≤ δX N ⬝ᵥ (Qf *ᵥ δX N) := posSemidef_quad_nonneg' hQf (δX N)
  have hquad_nn : 0 ≤ (∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k))) +
      δX N ⬝ᵥ (Qf *ᵥ δX N) := add_nonneg (Finset.sum_nonneg hstage_nn) hterm_nn
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨hU_eq, hX_eq⟩ ↦ ?_⟩⟩
  · have hsum0 : ∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k)) = 0 := by
      linarith [Finset.sum_nonneg hstage_nn]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hstage_nn).mp hsum0
    have hU_eq : ∀ k < N, Uω k = UωStar k := fun k hk ↦ by
      have hk0 := hall k (Finset.mem_range.mpr hk)
      have hQ_nn := posSemidef_quad_nonneg' hQ (δX k)
      have hR_nn := posSemidef_quad_nonneg' hR.posSemidef (δU k)
      exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff' hR (δU k)).mp (by linarith))
    have hX_eq : ∀ k ≤ N, Xω k = XωStar k := by
      intro k hk; induction k with
      | zero => exact sub_eq_zero.mp hδX0
      | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        have hstep := hδX_step k hkN
        have hδXk : δX k = 0 := sub_eq_zero.mpr (ih hkN.le)
        have hδUk : δU k = 0 := sub_eq_zero.mpr (hU_eq k hkN)
        rw [hδXk, hδUk, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at hstep
        exact sub_eq_zero.mp hstep
    exact ⟨hU_eq, hX_eq⟩
  · have hsum0 : ∑ k ∈ Finset.range N, (δX k ⬝ᵥ (Q *ᵥ δX k) + δU k ⬝ᵥ (R *ᵥ δU k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkN : k < N := Finset.mem_range.mp hk
        dsimp only [δX, δU]; simp [sub_eq_zero.mpr (hX_eq k hkN.le), sub_eq_zero.mpr (hU_eq k hkN)]
    have hterm0 : δX N ⬝ᵥ (Qf *ᵥ δX N) = 0 := by
      dsimp only [δX]; simp [sub_eq_zero.mpr (hX_eq N le_rfl)]
    linarith

/-! ### 7. Backward Riccati Construction, Existence, and `mteDiscreteFollowerProgram` Bridge -/

private noncomputable def ltvMTERiccatiRev [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Mω : Set ℕ) [DecidablePred (· ∈ Mω)]
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) : ℕ → Matrix n n ℝ
  | 0 => Qf
  | r + 1 =>
    let k := N - (r + 1)
    if k ∈ Mω then Q + (A k)ᵀ * ltvMTERiccatiRev A B Mω Q Qf R N r * A k
    else Matrix.riccatiStep (A k) (B k) Q R (ltvMTERiccatiRev A B Mω Q Qf R N r)

private lemma posSemidef_ltvMTERiccatiRev [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Mω : Set ℕ) [DecidablePred (· ∈ Mω)]
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N r : ℕ) :
    (ltvMTERiccatiRev A B Mω Q Qf R N r).PosSemidef := by
  induction r with
  | zero => exact hQf
  | succ r ih =>
    simp only [ltvMTERiccatiRev]; split_ifs
    · refine hQ.add ?_
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact ih.conjTranspose_mul_mul_same (A (N - (r + 1)))
    · exact Matrix.posSemidef_riccatiStep (A (N - (r + 1))) (B (N - (r + 1))) hQ hR ih

private noncomputable def ltvMTEShiftRev [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ)
    (Mω : Set ℕ) [DecidablePred (· ∈ Mω)] (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => -(Qf *ᵥ Xref (projIdx N))
  | r + 1 =>
    let k := N - (r + 1)
    let P_next := ltvMTERiccatiRev A B Mω Q Qf R N r
    let s_next := ltvMTEShiftRev A B d Mω Q Qf R N projIdx Xref Uref r
    let u_ff : m → ℝ :=
      if k ∈ Mω then 0
      else (Matrix.lqrControlHessian (B k) R P_next)⁻¹ *ᵥ
        (R *ᵥ Uref (projIdx k) - (B k)ᵀ *ᵥ (P_next *ᵥ d k + s_next))
    (A k)ᵀ *ᵥ (P_next *ᵥ (B k *ᵥ u_ff + d k) + s_next) - Q *ᵥ Xref (projIdx k)

private noncomputable def ltvMTEFeedbackStep [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ)
    (Mω : Set ℕ) [DecidablePred (· ∈ Mω)] (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) (k : ℕ) (x : n → ℝ) : m → ℝ :=
  if k < N ∧ k ∉ Mω then
    let r := N - (k + 1)
    let P_next := ltvMTERiccatiRev A B Mω Q Qf R N r
    let s_next := ltvMTEShiftRev A B d Mω Q Qf R N projIdx Xref Uref r
    (Matrix.lqrControlHessian (B k) R P_next)⁻¹ *ᵥ
      (R *ᵥ Uref (projIdx k) - (B k)ᵀ *ᵥ (P_next *ᵥ (A k *ᵥ x + d k) + s_next))
  else 0

private noncomputable def ltvMTEOptState [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ)
    (Mω : Set ℕ) [DecidablePred (· ∈ Mω)] (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (x₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := ltvMTEOptState A B d Mω Q Qf R N projIdx x₀ Xref Uref k
    let uk := ltvMTEFeedbackStep A B d Mω Q Qf R N projIdx Xref Uref k xk
    A k *ᵥ xk + B k *ᵥ uk + d k

private noncomputable def ltvMTEOptCtrl [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ)
    (Mω : Set ℕ) [DecidablePred (· ∈ Mω)] (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (x₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  ltvMTEFeedbackStep A B d Mω Q Qf R N projIdx Xref Uref k
    (ltvMTEOptState A B d Mω Q Qf R N projIdx x₀ Xref Uref k)

private noncomputable def ltvMTEOptCostate [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ)
    (Mω : Set ℕ) [DecidablePred (· ∈ Mω)] (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ)
    (projIdx : ℕ → ℕ) (x₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) (k : ℕ) : n → ℝ :=
  if k ≤ N then
    ltvMTERiccatiRev A B Mω Q Qf R N (N - k) *ᵥ
      ltvMTEOptState A B d Mω Q Qf R N projIdx x₀ Xref Uref k +
      ltvMTEShiftRev A B d Mω Q Qf R N projIdx Xref Uref (N - k)
  else 0

private lemma ltvMTEOpt_satisfies_kkt [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ)
    (Mω : Set ℕ) [DecidablePred (· ∈ Mω)] {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (projIdx : ℕ → ℕ) (x₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) :
    let XStar := ltvMTEOptState A B d Mω Q Qf R N projIdx x₀ Xref Uref
    let UStar := ltvMTEOptCtrl A B d Mω Q Qf R N projIdx x₀ Xref Uref
    let μStar := ltvMTEOptCostate A B d Mω Q Qf R N projIdx x₀ Xref Uref
    XStar 0 = x₀ ∧
      (∀ k < N, XStar (k + 1) = A k *ᵥ XStar k + B k *ᵥ UStar k + d k) ∧
      (∀ k < N, k ∈ Mω → UStar k = 0) ∧
      μStar N = Qf *ᵥ (XStar N - Xref (projIdx N)) ∧
      (∀ k < N, μStar k = (A k)ᵀ *ᵥ μStar (k + 1) + Q *ᵥ (XStar k - Xref (projIdx k))) ∧
      (∀ k < N, k ∉ Mω → R *ᵥ (UStar k - Uref (projIdx k)) + (B k)ᵀ *ᵥ μStar (k + 1) = 0) := by
  intro XStar UStar μStar
  refine ⟨rfl, fun k _ ↦ rfl, fun k _ hkM ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk hkM ↦ ?_⟩
  · simp [UStar, ltvMTEOptCtrl, ltvMTEFeedbackStep, hkM]
  · dsimp only [μStar, XStar]
    simp only [ltvMTEOptCostate, le_rfl, ↓reduceIte, Nat.sub_self, ltvMTERiccatiRev,
      ltvMTEShiftRev, Matrix.mulVec_sub]; abel
  · have hk1 : k + 1 ≤ N := hk
    have hk_le : k ≤ N := hk.le
    let r := N - (k + 1)
    have hr1 : N - k = r + 1 := by omega
    have hkr : N - (r + 1) = k := by omega
    let P_next := ltvMTERiccatiRev A B Mω Q Qf R N r
    let s_next := ltvMTEShiftRev A B d Mω Q Qf R N projIdx Xref Uref r
    have hμk : μStar k = ltvMTERiccatiRev A B Mω Q Qf R N (r + 1) *ᵥ XStar k +
        ltvMTEShiftRev A B d Mω Q Qf R N projIdx Xref Uref (r + 1) := by
      dsimp only [μStar, XStar]; simp only [ltvMTEOptCostate, hk_le, ↓reduceIte, hr1]
    have hμk1 : μStar (k + 1) = P_next *ᵥ XStar (k + 1) + s_next := by
      dsimp only [μStar, XStar, P_next, s_next, r]; simp only [ltvMTEOptCostate, hk1, ↓reduceIte]
    have hXstep : XStar (k + 1) = A k *ᵥ XStar k + B k *ᵥ UStar k + d k := rfl
    rw [hμk, hμk1, hXstep]
    by_cases hkM : k ∈ Mω
    · have hU0 : UStar k = 0 := by simp [UStar, ltvMTEOptCtrl, ltvMTEFeedbackStep, hkM]
      simp only [ltvMTERiccatiRev, ltvMTEShiftRev, hkr, hkM, ↓reduceIte, hU0, Matrix.mulVec_zero,
        zero_add, P_next, s_next, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        add_zero, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; abel
    · let H_mat := Matrix.lqrControlHessian (B k) R P_next
      let u_ff : m → ℝ := H_mat⁻¹ *ᵥ (R *ᵥ Uref (projIdx k) - (B k)ᵀ *ᵥ (P_next *ᵥ d k + s_next))
      have hU_raw : UStar k = H_mat⁻¹ *ᵥ (R *ᵥ Uref (projIdx k) -
          (B k)ᵀ *ᵥ (P_next *ᵥ (A k *ᵥ XStar k + d k) + s_next)) := by
        dsimp only [UStar, ltvMTEOptCtrl, XStar, H_mat, P_next, s_next, r]
        simp only [ltvMTEFeedbackStep, hk, hkM, not_false_eq_true, and_self, ↓reduceIte]
      have hU_split : UStar k = -(Matrix.lqrGain (A k) (B k) R P_next *ᵥ XStar k) + u_ff := by
        rw [hU_raw]; dsimp only [u_ff, H_mat]
        rw [Matrix.lqrGain_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_neg, ← Matrix.mulVec_add]
        congr 1; simp only [Matrix.mulVec_add]; abel
      simp only [ltvMTERiccatiRev, ltvMTEShiftRev, hkr, hkM, ↓reduceIte, P_next, s_next]
      change Matrix.riccatiStep (A k) (B k) Q R P_next *ᵥ XStar k +
        ((A k)ᵀ *ᵥ (P_next *ᵥ (B k *ᵥ u_ff + d k) + s_next) - Q *ᵥ Xref (projIdx k)) = _
      rw [hU_split, Matrix.riccatiStep_def, Matrix.lqrGain_def]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_neg, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; abel
  · have hk1 : k + 1 ≤ N := hk
    let r := N - (k + 1)
    let P_next := ltvMTERiccatiRev A B Mω Q Qf R N r
    let s_next := ltvMTEShiftRev A B d Mω Q Qf R N projIdx Xref Uref r
    have hP : P_next.PosSemidef := posSemidef_ltvMTERiccatiRev A B Mω hQ hQf hR N r
    let H_mat := Matrix.lqrControlHessian (B k) R P_next
    have hdet : IsUnit H_mat.det :=
      (Matrix.isUnit_iff_isUnit_det H_mat).mp (Matrix.isUnit_lqrControlHessian (B k) hR hP)
    have hμk1 : μStar (k + 1) = P_next *ᵥ (A k *ᵥ XStar k + B k *ᵥ UStar k + d k) + s_next := by
      dsimp only [μStar, XStar, P_next, s_next, r]
      simp only [ltvMTEOptCostate, hk1, ↓reduceIte]; rfl
    have hU : UStar k = H_mat⁻¹ *ᵥ (R *ᵥ Uref (projIdx k) -
        (B k)ᵀ *ᵥ (P_next *ᵥ (A k *ᵥ XStar k + d k) + s_next)) := by
      dsimp only [UStar, ltvMTEOptCtrl, XStar, H_mat, P_next, s_next, r]
      simp only [ltvMTEFeedbackStep, hk, hkM, not_false_eq_true, and_self, ↓reduceIte]
    rw [hμk1]
    have hlhs : R *ᵥ (UStar k - Uref (projIdx k)) +
        (B k)ᵀ *ᵥ (P_next *ᵥ (A k *ᵥ XStar k + B k *ᵥ UStar k + d k) + s_next) =
        H_mat *ᵥ UStar k -
          (R *ᵥ Uref (projIdx k) - (B k)ᵀ *ᵥ (P_next *ᵥ (A k *ᵥ XStar k + d k) + s_next)) := by
      dsimp only [H_mat]; rw [Matrix.lqrControlHessian_def]
      simp only [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]; abel
    rw [hlhs, hU, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]

/-- **Existence and uniqueness of the LTV MTE-constrained discrete LQR optimal trajectory,
control, and costate**: for every `(x₀, Xref, Uref)` under `Q, Qf ⪰ 0` and `R ≻ 0`, backward
Riccati dynamic programming produces an MTE-feasible trajectory-control pair `(XωStar, UωStar)`
and discrete costate `μStar` satisfying the LTV MTE discrete KKT system, globally minimizing
`discreteFollowerLQRCost`, and uniquely determined on `{0, ..., N}` / `{0, ..., N - 1}` among all
KKT solutions and all global minimizers. -/
theorem existsUnique_ltvMTEDiscreteLQR_optimal
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d : ℕ → n → ℝ) (Mω : Set ℕ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (projIdx : ℕ → ℕ) (x₀ : n → ℝ) (Xref : ℕ → n → ℝ) (Uref : ℕ → m → ℝ) :
    ∃ (XωStar : ℕ → n → ℝ) (UωStar : ℕ → m → ℝ) (μStar : ℕ → n → ℝ),
      XωStar 0 = x₀ ∧
      (∀ k < N, XωStar (k + 1) = A k *ᵥ XωStar k + B k *ᵥ UωStar k + d k) ∧
      (∀ k < N, k ∈ Mω → UωStar k = 0) ∧
      μStar N = Qf *ᵥ (XωStar N - Xref (projIdx N)) ∧
      (∀ k < N, μStar k = (A k)ᵀ *ᵥ μStar (k + 1) + Q *ᵥ (XωStar k - Xref (projIdx k))) ∧
      (∀ k < N, k ∉ Mω → R *ᵥ (UωStar k - Uref (projIdx k)) + (B k)ᵀ *ᵥ μStar (k + 1) = 0) ∧
      (∀ (Xω : ℕ → n → ℝ) (Uω : ℕ → m → ℝ), Xω 0 = x₀ →
        (∀ k < N, Xω (k + 1) = A k *ᵥ Xω k + B k *ᵥ Uω k + d k) →
        (∀ k < N, k ∈ Mω → Uω k = 0) →
        discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref ≤
          discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref ∧
        (discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
            discreteFollowerLQRCost Q R Qf N projIdx XωStar Xref UωStar Uref ↔
          (∀ k < N, Uω k = UωStar k) ∧ (∀ k ≤ N, Xω k = XωStar k))) ∧
      (∀ (Xω' : ℕ → n → ℝ) (Uω' : ℕ → m → ℝ) (μ' : ℕ → n → ℝ),
        Xω' 0 = x₀ →
        (∀ k < N, Xω' (k + 1) = A k *ᵥ Xω' k + B k *ᵥ Uω' k + d k) →
        (∀ k < N, k ∈ Mω → Uω' k = 0) →
        μ' N = Qf *ᵥ (Xω' N - Xref (projIdx N)) →
        (∀ k < N, μ' k = (A k)ᵀ *ᵥ μ' (k + 1) + Q *ᵥ (Xω' k - Xref (projIdx k))) →
        (∀ k < N, k ∉ Mω → R *ᵥ (Uω' k - Uref (projIdx k)) + (B k)ᵀ *ᵥ μ' (k + 1) = 0) →
        (∀ k ≤ N, Xω' k = XωStar k) ∧ (∀ k < N, Uω' k = UωStar k) ∧
          (∀ k ≤ N, μ' k = μStar k)) := by
  classical
  let XStar := ltvMTEOptState A B d Mω Q Qf R N projIdx x₀ Xref Uref
  let UStar := ltvMTEOptCtrl A B d Mω Q Qf R N projIdx x₀ Xref Uref
  let μStar := ltvMTEOptCostate A B d Mω Q Qf R N projIdx x₀ Xref Uref
  obtain ⟨h0, hroll, hout, hμN, hμrec, hstat⟩ :=
    ltvMTEOpt_satisfies_kkt A B d Mω hQ hQf hR N projIdx x₀ Xref Uref
  have hopt : ∀ (Xω : ℕ → n → ℝ) (Uω : ℕ → m → ℝ), Xω 0 = x₀ →
      (∀ k < N, Xω (k + 1) = A k *ᵥ Xω k + B k *ᵥ Uω k + d k) →
      (∀ k < N, k ∈ Mω → Uω k = 0) →
      discreteFollowerLQRCost Q R Qf N projIdx XStar Xref UStar Uref ≤
        discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref ∧
      (discreteFollowerLQRCost Q R Qf N projIdx Xω Xref Uω Uref =
          discreteFollowerLQRCost Q R Qf N projIdx XStar Xref UStar Uref ↔
        (∀ k < N, Uω k = UStar k) ∧ (∀ k ≤ N, Xω k = XStar k)) :=
    fun Xω Uω h0' hroll' hout' ↦
      ltvMTEDiscreteLQR_optimal_and_unique_of_kkt A B d Mω hQ hQf hR N projIdx x₀ Xref Uref
        h0 hroll hout hμN hμrec hstat h0' hroll' hout'
  refine ⟨XStar, UStar, μStar, h0, hroll, hout, hμN, hμrec, hstat, hopt, ?_⟩
  intro Xω' Uω' μ' h0' hroll' hout' hμN' hμrec' hstat'
  have hle1 := (hopt Xω' Uω' h0' hroll' hout').1
  have hle2 := (ltvMTEDiscreteLQR_optimal_and_unique_of_kkt A B d Mω hQ hQf hR N projIdx
    x₀ Xref Uref h0' hroll' hout' hμN' hμrec' hstat' h0 hroll hout).1
  obtain ⟨hU_eq, hX_eq⟩ := (hopt Xω' Uω' h0' hroll' hout').2.mp (le_antisymm hle2 hle1)
  have hμ_rev : ∀ r : ℕ, ∀ k ≤ N, N - k = r → μ' k = μStar k := by
    intro r; induction r with
    | zero =>
      intro k hk hsub; have hkN : k = N := by omega
      rw [hkN]; dsimp only [μStar, XStar] at hμN ⊢; rw [hμN', hμN, hX_eq N le_rfl]
    | succ r ih =>
      intro k hk hsub; have hk_lt : k < N := by omega
      have hrec := hμrec k hk_lt; dsimp only [μStar, XStar] at hrec ⊢
      rw [hμrec' k hk_lt, hrec, ih (k + 1) hk_lt (by omega), hX_eq k hk]
  exact ⟨hX_eq, hU_eq, fun k hk ↦ hμ_rev (N - k) k hk rfl⟩

end DiscreteFollowerLQR

/-! ### 8. Direct Bridge to `mteDiscreteFollowerProgram` on `Fin N` -/

section MTEDiscreteFollowerBridge

/-- Exact objective identity connecting `(mteDiscreteFollowerProgram Q Qf R A B d outageIdx).obj`
on `Fin N` to `discreteFollowerLQRCost` on `ℕ`. -/
theorem mteDiscreteFollowerProgram_obj_eq_discreteFollowerLQRCost {N n m : ℕ}
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (B : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (d : Fin N → Fin n → ℝ) (outageIdx : Finset (Fin N))
    (Xref : Fin (N + 1) → Fin n → ℝ) (Uref : Fin N → Fin m → ℝ) (x₀ : Fin n → ℝ)
    (Xω : Fin (N + 1) → Fin n → ℝ) (Uω : Fin N → Fin m → ℝ) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).obj ((Xref, Uref), x₀) (Xω, Uω) =
      discreteFollowerLQRCost Q R Qf N id
        (fun k ↦ if hk : k ≤ N then Xω ⟨k, Nat.lt_succ_of_le hk⟩ else 0)
        (fun k ↦ if hk : k ≤ N then Xref ⟨k, Nat.lt_succ_of_le hk⟩ else 0)
        (fun k ↦ if hk : k < N then Uω ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then Uref ⟨k, hk⟩ else 0) := by
  rw [mteDiscreteFollowerProgram_obj, discreteFollowerLQRCost_apply, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.1 ≤ N := k.2.le
    simp only [id_eq, hk_le, k.2, ↓reduceDIte]; rfl
  · simp [Fin.last]

/-- **Exact `∃!` existence and uniqueness for `mteDiscreteFollowerProgram`**: for every upper-level
parameter `x = ((Xref, Uref), x₀)` under `Q, Qf ⪰ 0` and `R ≻ 0`, there exists a unique optimal
follower trajectory-control pair `y = (Xω, Uω) ∈ P.followerResponse x` (equivalently `(x, y) ∈
P.mpccProj`) and a unique discrete costate `μ : Fin (N + 1) → Fin n → ℝ` satisfying the LTV MTE
discrete KKT conditions. -/
theorem existsUnique_mteDiscreteFollowerProgram_optimal_and_kkt {N n m : ℕ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (B : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (d : Fin N → Fin n → ℝ) (outageIdx : Finset (Fin N))
    (Xref : Fin (N + 1) → Fin n → ℝ) (Uref : Fin N → Fin m → ℝ) (x₀ : Fin n → ℝ) :
    let P := mteDiscreteFollowerProgram Q Qf R A B d outageIdx
    let x := ((Xref, Uref), x₀)
    (∃! y : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ), y ∈ P.followerResponse x) ∧
    (∃! yμ : ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) × (Fin (N + 1) → Fin n → ℝ),
      P.IsFollowerFeasible x yμ.1 ∧
      yμ.2 (Fin.last N) = Qf *ᵥ (yμ.1.1 (Fin.last N) - Xref (Fin.last N)) ∧
      (∀ k : Fin N,
        yμ.2 k.castSucc = (A k)ᵀ *ᵥ yμ.2 k.succ + Q *ᵥ (yμ.1.1 k.castSucc - Xref k.castSucc)) ∧
      (∀ k : Fin N, k ∉ outageIdx →
        R *ᵥ (yμ.1.2 k - Uref k) + (B k)ᵀ *ᵥ yμ.2 k.succ = 0)) := by
  intro P x
  let A_nat : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ if hk : k < N then A ⟨k, hk⟩ else 0
  let B_nat : ℕ → Matrix (Fin n) (Fin m) ℝ := fun k ↦ if hk : k < N then B ⟨k, hk⟩ else 0
  let d_nat : ℕ → Fin n → ℝ := fun k ↦ if hk : k < N then d ⟨k, hk⟩ else 0
  let Mω : Set ℕ := {k : ℕ | ∃ hk : k < N, (⟨k, hk⟩ : Fin N) ∈ outageIdx}
  let Xref_nat : ℕ → Fin n → ℝ := fun k ↦ if hk : k ≤ N then Xref ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  let Uref_nat : ℕ → Fin m → ℝ := fun k ↦ if hk : k < N then Uref ⟨k, hk⟩ else 0
  obtain ⟨XStar, UStar, μStar, h0, hroll, hout, hμN, hμrec, hstat, hopt, huniq⟩ :=
    existsUnique_ltvMTEDiscreteLQR_optimal A_nat B_nat d_nat Mω hQ hQf hR N id x₀ Xref_nat Uref_nat
  let yStar : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ) :=
    (fun k ↦ XStar k.1, fun k ↦ UStar k.1)
  let μFin : Fin (N + 1) → Fin n → ℝ := fun k ↦ μStar k.1
  have hyStar_feas : P.IsFollowerFeasible x yStar := by
    rw [mteDiscreteFollowerProgram_isFollowerFeasible_iff]
    refine ⟨h0, fun k ↦ ?_, fun k hk ↦ hout k.1 k.2 ⟨k.2, hk⟩⟩
    simpa [yStar, A_nat, B_nat, d_nat, k.2] using hroll k.1 k.2
  have hcost_bridge : ∀ y : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ),
      P.obj x y = discreteFollowerLQRCost Q R Qf N id
        (fun k ↦ if hk : k ≤ N then y.1 ⟨k, Nat.lt_succ_of_le hk⟩ else 0) Xref_nat
        (fun k ↦ if hk : k < N then y.2 ⟨k, hk⟩ else 0) Uref_nat := fun y ↦
    mteDiscreteFollowerProgram_obj_eq_discreteFollowerLQRCost Q Qf R A B d outageIdx
      Xref Uref x₀ y.1 y.2
  have hcost_star : P.obj x yStar =
      discreteFollowerLQRCost Q R Qf N id XStar Xref_nat UStar Uref_nat := by
    rw [hcost_bridge yStar, discreteFollowerLQRCost_apply, discreteFollowerLQRCost_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      simp [yStar, hkN.le, hkN]
    · simp [yStar]
  have hy_roll : ∀ y : (Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ),
      P.IsFollowerFeasible x y →
      let Xy : ℕ → Fin n → ℝ := fun k ↦ if hk : k ≤ N then y.1 ⟨k, Nat.lt_succ_of_le hk⟩ else 0
      let Uy : ℕ → Fin m → ℝ := fun k ↦ if hk : k < N then y.2 ⟨k, hk⟩ else 0
      Xy 0 = x₀ ∧ (∀ k < N, Xy (k + 1) = A_nat k *ᵥ Xy k + B_nat k *ᵥ Uy k + d_nat k) ∧
        (∀ k < N, k ∈ Mω → Uy k = 0) := by
    intro y hy
    obtain ⟨hy0, hyr, hyo⟩ :=
      (mteDiscreteFollowerProgram_isFollowerFeasible_iff Q Qf R A B d outageIdx x y).mp hy
    refine ⟨by simpa [x] using hy0, fun k hk ↦ ?_, fun k hk ⟨_, hmem⟩ ↦ by
      simpa [hk] using hyo ⟨k, hk⟩ hmem⟩
    have hk1 : k + 1 ≤ N := hk; have hkle : k ≤ N := hk.le
    simpa [hk1, hkle, hk, A_nat, B_nat, d_nat] using hyr ⟨k, hk⟩
  have hyStar_min : ∀ y, P.IsFollowerFeasible x y → P.obj x yStar ≤ P.obj x y := fun y hy ↦ by
    obtain ⟨hy0, hyr, hyo⟩ := hy_roll y hy
    rw [hcost_star, hcost_bridge y]; exact (hopt _ _ hy0 hyr hyo).1
  have hyStar_resp : yStar ∈ P.followerResponse x :=
    (P.mem_followerResponse_iff).mpr ⟨hyStar_feas, hyStar_min⟩
  refine ⟨⟨yStar, hyStar_resp, fun y hy ↦ ?_⟩, ⟨(yStar, μFin), ?_, ?_⟩⟩
  · dsimp only at hy
    obtain ⟨hyf, hymin⟩ := (P.mem_followerResponse_iff).mp hy
    obtain ⟨hy0, hyr, hyo⟩ := hy_roll y hyf
    have heq_cost : discreteFollowerLQRCost Q R Qf N id
          (fun k ↦ if hk : k ≤ N then y.1 ⟨k, Nat.lt_succ_of_le hk⟩ else 0) Xref_nat
          (fun k ↦ if hk : k < N then y.2 ⟨k, hk⟩ else 0) Uref_nat =
        discreteFollowerLQRCost Q R Qf N id XStar Xref_nat UStar Uref_nat := by
      rw [← hcost_bridge y, ← hcost_star]
      exact le_antisymm (hymin yStar hyStar_feas) (hyStar_min y hyf)
    obtain ⟨hU_eq, hX_eq⟩ := (hopt _ _ hy0 hyr hyo).2.mp heq_cost
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · have hk_le : k.1 ≤ N := Nat.le_of_lt_succ k.2
      simpa [yStar, hk_le] using hX_eq k.1 hk_le
    · simpa [yStar, k.2] using hU_eq k.1 k.2
  · refine ⟨hyStar_feas, by simpa [μFin, yStar, Xref_nat, Fin.last] using hμN,
      fun k ↦ ?_, fun k hk ↦ ?_⟩
    · have hk_le : k.1 ≤ N := k.2.le
      have hcast : (⟨k.1, Nat.lt_succ_of_le hk_le⟩ : Fin (N + 1)) = k.castSucc := rfl
      simpa [μFin, yStar, A_nat, Xref_nat, k.2, hk_le, hcast] using hμrec k.1 k.2
    · have hkM : k.1 ∉ Mω := fun ⟨_, hm⟩ ↦ hk hm
      simpa [μFin, yStar, B_nat, Uref_nat, k.2] using hstat k.1 k.2 hkM
  · rintro ⟨y, μ⟩ ⟨hyf, hμ_last, hμ_step, hstat_fin⟩
    obtain ⟨hy0, hyr, hyo⟩ := hy_roll y hyf
    let μ_nat : ℕ → Fin n → ℝ := fun k ↦ if hk : k ≤ N then μ ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    have hμN' : μ_nat N =
        Qf *ᵥ ((if hk : N ≤ N then y.1 ⟨N, Nat.lt_succ_of_le hk⟩ else 0) - Xref_nat N) := by
      simpa [μ_nat, Xref_nat, Fin.last] using hμ_last
    have hμrec' : ∀ k < N, μ_nat k = (A_nat k)ᵀ *ᵥ μ_nat (k + 1) +
        Q *ᵥ ((if hk : k ≤ N then y.1 ⟨k, Nat.lt_succ_of_le hk⟩ else 0) - Xref_nat k) := by
      intro k hk; have hk1 : k + 1 ≤ N := hk; have hkle : k ≤ N := hk.le
      simpa [μ_nat, A_nat, Xref_nat, hk, hk1, hkle] using hμ_step ⟨k, hk⟩
    have hstat' : ∀ k < N, k ∉ Mω →
        R *ᵥ ((if hk : k < N then y.2 ⟨k, hk⟩ else 0) - Uref_nat k) +
          (B_nat k)ᵀ *ᵥ μ_nat (k + 1) = 0 := by
      intro k hk hkM; have hk1 : k + 1 ≤ N := hk
      have hk_out : (⟨k, hk⟩ : Fin N) ∉ outageIdx := fun hm ↦ hkM ⟨hk, hm⟩
      simpa [μ_nat, B_nat, Uref_nat, hk, hk1] using hstat_fin ⟨k, hk⟩ hk_out
    obtain ⟨hX_eq, hU_eq, hμ_eq⟩ := huniq _ _ μ_nat hy0 hyr hyo hμN' hμrec' hstat'
    refine Prod.ext (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) (funext fun k ↦ ?_)
    · have hk_le : k.1 ≤ N := Nat.le_of_lt_succ k.2
      simpa [yStar, hk_le] using hX_eq k.1 hk_le
    · simpa [yStar, k.2] using hU_eq k.1 k.2
    · have hk_le : k.1 ≤ N := Nat.le_of_lt_succ k.2
      simpa [μFin, μ_nat, hk_le] using hμ_eq k.1 hk_le

end MTEDiscreteFollowerBridge

end Papers.arxiv_2512_18984
