module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Neil Yorke-Smith, Tamas Keviczky,
   "On Data-Driven Robust Optimization With Multiple Uncertainty Subsets: Unified Uncertainty
   Set Representation and Mitigating Conservatism", arXiv:2502.11867,
   https://arxiv.org/abs/2502.11867. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11867.Defs
public import PaperLib.Optimization.BigM.Sos1McCormick
public import PaperLib.Optimization.LinearProgramming.RobustDuality

/-!
# Robust Predictive Control With Multiple Uncertainty Subsets

Formalization of Section 3 (`sec:predictive_control`) and Appendix *"Proof of Theorem 1"* of
Yun Li, Neil Yorke-Smith, and Tamas Keviczky, *"On Data-Driven Robust Optimization With Multiple
Uncertainty Subsets: Unified Uncertainty Set Representation and Mitigating Conservatism"*
(`arXiv:2502.11867`). All results are proved under standard Lean axioms.

## Main declarations

- **Predictive control trajectory model (`\eqref{eq:predictive_control}`)**:
  `LinearPredictiveControlSystem`, `LinearPredictiveControlSystem.IsTrajectory`,
  `LinearPredictiveControlSystem.rolloutState`, `LinearPredictiveControlSystem.rolloutState_zero`,
  `LinearPredictiveControlSystem.rolloutState_succ`,
  `LinearPredictiveControlSystem.isTrajectory_iff_eq_rolloutState`,
  `LinearPredictiveControlSystem.rolloutStateLinearMap`,
  `LinearPredictiveControlSystem.rolloutState_eq_pow_add_linear`, and
  `LinearPredictiveControlSystem.rolloutState_convex_comb`.
- **Stacked I.I.D. multi-subset uncertainty set (`\eqref{eq:uncerset_exp}`) & Remark 1**:
  `stackedUncertaintySet`, `productSubset`, `mem_stackedUncertaintySet_iff_exists_tuple`,
  `stackedUncertaintySet_eq_iUnion`, and `card_subsetIndexTuples` (`Fintype.card (Fin N → Fin K)
  = K ^ N`).
- **Assumption 1 & monolithic mixed-integer uncertainty set (`\eqref{eq:MI_uncertset}`)**:
  `PolyhedralStageUncertainty`, `PolyhedralStageUncertainty.subset`,
  `PolyhedralStageUncertainty.IsValid`, `PolyhedralStageUncertainty.miUncertaintySet`,
  `PolyhedralStageUncertainty.sos1TupleEquiv`,
  `PolyhedralStageUncertainty.miConstraint_iff_mem_productSubset`, and
  `PolyhedralStageUncertainty.mem_miUncertaintySet_iff_mem_stacked`.
- **Block-column decomposition & Theorem 1 monolithic reformulation (`\eqref{eq:RO_reform}`)**:
  `blockCol`, `mulVec_eq_sum_blockCol`, `TwoStageLinearRO.monolithicRecourseVal`,
  `TwoStageLinearRO.monolithicObjective`, `TwoStageLinearRO.worstCaseRecourse_eq_monolithic`, and
  `TwoStageLinearRO.roObjective_eq_monolithic`.
- **Subproblems SP1 (`\eqref{eq:subp_reform1}`) and SP2 (`\eqref{eq:subp_reform2}`) Big-M**:
  `PolyhedralStageUncertainty.SP1Feasible`, `PolyhedralStageUncertainty.SP2Feasible`,
  `PolyhedralStageUncertainty.SP2Feasible.eq_smul`,
  `PolyhedralStageUncertainty.exists_bigM_bound_of_bounded`, and
  `PolyhedralStageUncertainty.sp1_iff_exists_sp2`.
- **Master problem MP (`\eqref{eq:mp2}`), CCG Algorithm 1 (`\ref{alg:ccg_worst_case}`), and
  Theorem 1**: `TwoStageLinearRO.CCGWorstCaseMasterFeasible`, `TwoStageLinearRO.ccgWorstCaseLB`,
  `TwoStageLinearRO.ccgWorstCaseLB_le_roOptVal`, `TwoStageLinearRO.ccgWorstCaseLB_le_roObjective`,
  `TwoStageLinearRO.ccgWorstCaseLB_mono_append`, `TwoStageLinearRO.roOptVal_le_ccgWorstCaseUB`,
  `TwoStageLinearRO.roObjective_le_roOptVal_add_eps`,
  `PolyhedralStageUncertainty.stackedVertexSet`,
  `PolyhedralStageUncertainty.finite_stackedVertexSet`,
  `TwoStageLinearRO.exists_worstCaseRecourse_attained_stackedVertex`, and
  `TwoStageLinearRO.theorem1_ccg_worst_case_finite_convergence`.

## Source correspondence

Corresponds to `main.tex`, Section 3
(`\label{sec:predictive_control}`, equations
`\eqref{eq:predictive_control}`–`\eqref{eq:subp_reform2}`, Remark 1, Assumption 1, Theorem 1,
Algorithm `\ref{alg:ccg_worst_case}`, Remark 2) and Appendix *"Proof of Theorem 1"*.
-/

public section

namespace Papers.arxiv_2502_11867

open Matrix

/-! ### 1. Deterministic and robust predictive control trajectory model -/

section PredictiveControlModel

/-- Linear time-invariant predictive control system (`\eqref{eq:predictive_control}`):
$$\mathbf{s}_{t+1} = \bm{\Phi}\mathbf{s}_t + \bm{\Gamma}\mathbf{u}_t + \mathbf{v}_t,\quad
\mathbf{s}_t \in \mathcal{S},\ \mathbf{u}_t \in \mathcal{U},\ \mathbf{v}_t \in \mathcal{V}_t,$$
over a finite prediction horizon of length `N`. -/
structure LinearPredictiveControlSystem (ιs ιu : Type*) [Fintype ιs] [Fintype ιu] where
  /-- Prediction horizon length `N`. -/
  N : ℕ
  /-- State transition matrix `\Phi`. -/
  Φ : Matrix ιs ιs ℝ
  /-- Input transition matrix `\Gamma`. -/
  Γ : Matrix ιs ιu ℝ
  /-- Initial state `s_0` at stage `0`. -/
  s0 : ιs → ℝ
  /-- Feasible state constraint set `\mathcal{S}`. -/
  stateSet : Set (ιs → ℝ)
  /-- Feasible control input constraint set `\mathcal{U}`. -/
  inputSet : Set (ιu → ℝ)
  /-- Stage disturbance uncertainty set `\mathcal{V}_t`. -/
  stageUncertaintySet : Set (ιs → ℝ)

namespace LinearPredictiveControlSystem

variable {ιs ιu : Type*} [Fintype ιs] [Fintype ιu]

/-- State trajectory recurrence predicate (`\eqref{eq:predictive_control}`): `s 0 = sys.s0` and
`s t.succ = sys.Φ *ᵥ s t.castSucc + sys.Γ *ᵥ u t + v t` for every stage `t : Fin sys.N`. -/
def IsTrajectory (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ)
    (s : Fin (sys.N + 1) → ιs → ℝ) : Prop :=
  s 0 = sys.s0 ∧
    ∀ t : Fin sys.N, s t.succ = sys.Φ *ᵥ s t.castSucc + sys.Γ *ᵥ u t + v t

/-- Definitional equality for `LinearPredictiveControlSystem.IsTrajectory`. -/
lemma isTrajectory_def (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ)
    (s : Fin (sys.N + 1) → ιs → ℝ) :
    sys.IsTrajectory u v s =
      (s 0 = sys.s0 ∧
        ∀ t : Fin sys.N, s t.succ = sys.Φ *ᵥ s t.castSucc + sys.Γ *ᵥ u t + v t) := by
  simp only [IsTrajectory]

/-- Characterization of `LinearPredictiveControlSystem.IsTrajectory`. -/
@[simp, grind =]
lemma isTrajectory_iff (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ)
    (s : Fin (sys.N + 1) → ιs → ℝ) :
    sys.IsTrajectory u v s ↔
      s 0 = sys.s0 ∧
        ∀ t : Fin sys.N, s t.succ = sys.Φ *ᵥ s t.castSucc + sys.Γ *ᵥ u t + v t := by
  simp only [IsTrajectory]

/-- Explicit state rollout along the prediction horizon starting from `sys.s0` under control
sequence `u` and disturbance sequence `v`. -/
def rolloutState (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) : Fin (sys.N + 1) → ιs → ℝ :=
  Fin.induction sys.s0 (fun t prev ↦ sys.Φ *ᵥ prev + sys.Γ *ᵥ u t + v t)

/-- Definitional equality for `LinearPredictiveControlSystem.rolloutState`. -/
lemma rolloutState_def (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) :
    sys.rolloutState u v =
      Fin.induction sys.s0 (fun t prev ↦ sys.Φ *ᵥ prev + sys.Γ *ᵥ u t + v t) := by
  ext t
  simp only [rolloutState]

/-- At stage `0`, `sys.rolloutState u v 0` equals the initial state `sys.s0`. -/
@[simp, grind =]
lemma rolloutState_zero (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) :
    sys.rolloutState u v 0 = sys.s0 := by
  rw [rolloutState_def]
  exact Fin.induction_zero _ _

/-- One-step state transition identity for `sys.rolloutState`. -/
@[simp, grind =]
lemma rolloutState_succ (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) (t : Fin sys.N) :
    sys.rolloutState u v t.succ =
      sys.Φ *ᵥ sys.rolloutState u v t.castSucc + sys.Γ *ᵥ u t + v t := by
  rw [rolloutState_def]
  exact Fin.induction_succ _ _ t

/-- A state sequence `s` satisfies the trajectory recurrence `sys.IsTrajectory u v s` if and only
if `s` equals the explicit rollout `sys.rolloutState u v`. -/
theorem isTrajectory_iff_eq_rolloutState (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ)
    (s : Fin (sys.N + 1) → ιs → ℝ) :
    sys.IsTrajectory u v s ↔ s = sys.rolloutState u v := by
  constructor
  · intro ⟨hs0, hstep⟩
    refine funext fun t ↦ ?_
    induction t using Fin.induction with
    | zero => rw [hs0, rolloutState_zero]
    | succ t ih => rw [hstep t, ih, rolloutState_succ]
  · rintro rfl
    exact ⟨rolloutState_zero sys u v, rolloutState_succ sys u v⟩

/-- State and input constraint admissibility along the rollout trajectory
(`\eqref{eq:predictive_control}`). -/
def IsTrajectoryAdmissible (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) : Prop :=
  ∀ t : Fin sys.N, sys.rolloutState u v t.castSucc ∈ sys.stateSet ∧ u t ∈ sys.inputSet

/-- Definitional equality for `LinearPredictiveControlSystem.IsTrajectoryAdmissible`. -/
lemma isTrajectoryAdmissible_def (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) :
    sys.IsTrajectoryAdmissible u v =
      (∀ t : Fin sys.N, sys.rolloutState u v t.castSucc ∈ sys.stateSet ∧ u t ∈ sys.inputSet) := by
  simp only [IsTrajectoryAdmissible]

/-- Characterization of `LinearPredictiveControlSystem.IsTrajectoryAdmissible`. -/
@[simp, grind =]
lemma isTrajectoryAdmissible_iff (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) :
    sys.IsTrajectoryAdmissible u v ↔
      ∀ t : Fin sys.N, sys.rolloutState u v t.castSucc ∈ sys.stateSet ∧ u t ∈ sys.inputSet := by
  simp only [IsTrajectoryAdmissible]

/-- Cumulative stage cost `\sum_{t} l(s_t, u_t)` (`\eqref{eq:predictive_control}`) along the
explicit state rollout. -/
def totalStageCost (sys : LinearPredictiveControlSystem ιs ιu)
    (stageCost : (ιs → ℝ) → (ιu → ℝ) → ℝ)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) : ℝ :=
  ∑ t : Fin sys.N, stageCost (sys.rolloutState u v t.castSucc) (u t)

/-- Definitional equality for `LinearPredictiveControlSystem.totalStageCost`. -/
lemma totalStageCost_def (sys : LinearPredictiveControlSystem ιs ιu)
    (stageCost : (ιs → ℝ) → (ιu → ℝ) → ℝ)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) :
    sys.totalStageCost stageCost u v =
      ∑ t : Fin sys.N, stageCost (sys.rolloutState u v t.castSucc) (u t) := by
  simp only [totalStageCost]

/-- Zero-initial-state linear response map `(u, v) ↦ rolloutState {sys with s0 := 0} u v t`,
capturing the linear dependence of the predicted state on control inputs and disturbances. -/
def rolloutStateLinearMap (sys : LinearPredictiveControlSystem ιs ιu)
    (t : Fin (sys.N + 1)) :
    (Fin sys.N → ιu → ℝ) × (Fin sys.N → ιs → ℝ) →ₗ[ℝ] (ιs → ℝ) where
  toFun p := ({sys with s0 := 0} : LinearPredictiveControlSystem ιs ιu).rolloutState p.1 p.2 t
  map_add' p₁ p₂ := by
    induction t using Fin.induction with
    | zero => simp
    | succ t ih =>
      simp only [rolloutState_succ]
      rw [ih]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add]
      abel
  map_smul' a p := by
    induction t using Fin.induction with
    | zero => simp
    | succ t ih =>
      simp only [rolloutState_succ]
      rw [ih]
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul, RingHom.id_apply,
        smul_add]

private lemma rolloutStateLinearMap_apply (sys : LinearPredictiveControlSystem ιs ιu)
    (t : Fin (sys.N + 1)) (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) :
    sys.rolloutStateLinearMap t (u, v) =
      ({sys with s0 := 0} : LinearPredictiveControlSystem ιs ιu).rolloutState u v t := by
  simp only [rolloutStateLinearMap, LinearMap.coe_mk, AddHom.coe_mk]

/-- Explicit affine decomposition of the predicted state at stage `t`:
`sys.rolloutState u v t = (sys.Φ ^ (t : ℕ)) *ᵥ sys.s0 + sys.rolloutStateLinearMap t (u, v)`. -/
theorem rolloutState_eq_pow_add_linear [DecidableEq ιs]
    (sys : LinearPredictiveControlSystem ιs ιu)
    (u : Fin sys.N → ιu → ℝ) (v : Fin sys.N → ιs → ℝ) (t : Fin (sys.N + 1)) :
    sys.rolloutState u v t =
      (sys.Φ ^ (t : ℕ)) *ᵥ sys.s0 + sys.rolloutStateLinearMap t (u, v) := by
  induction t using Fin.induction with
  | zero =>
    simp [rolloutStateLinearMap_apply]
  | succ t ih =>
    rw [rolloutState_succ, rolloutStateLinearMap_apply, rolloutState_succ, ih,
      rolloutStateLinearMap_apply]
    simp only [mulVec_add, Fin.val_succ, Fin.val_castSucc, pow_succ', mulVec_mulVec]
    abel

/-- Affine preservation of convex combinations by `sys.rolloutState`: for `a + b = 1`,
`sys.rolloutState (a • u₁ + b • u₂) (a • v₁ + b • v₂) t =
  a • sys.rolloutState u₁ v₁ t + b • sys.rolloutState u₂ v₂ t`. -/
theorem rolloutState_convex_comb (sys : LinearPredictiveControlSystem ιs ιu)
    {u₁ u₂ : Fin sys.N → ιu → ℝ} {v₁ v₂ : Fin sys.N → ιs → ℝ}
    {a b : ℝ} (hab : a + b = 1) (t : Fin (sys.N + 1)) :
    sys.rolloutState (a • u₁ + b • u₂) (a • v₁ + b • v₂) t =
      a • sys.rolloutState u₁ v₁ t + b • sys.rolloutState u₂ v₂ t := by
  classical
  have hpair : (a • u₁ + b • u₂, a • v₁ + b • v₂) = a • (u₁, v₁) + b • (u₂, v₂) := rfl
  rw [rolloutState_eq_pow_add_linear, rolloutState_eq_pow_add_linear,
    rolloutState_eq_pow_add_linear, hpair, map_add, map_smul, map_smul, smul_add, smul_add]
  have hs0 : (sys.Φ ^ (t : ℕ)) *ᵥ sys.s0 =
      a • ((sys.Φ ^ (t : ℕ)) *ᵥ sys.s0) + b • ((sys.Φ ^ (t : ℕ)) *ᵥ sys.s0) := by
    rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hs0]
  abel

end LinearPredictiveControlSystem

end PredictiveControlModel

/-! ### 2. Stacked I.I.D. multi-subset uncertainty set and Remark 1 cardinality -/

section StackedUncertainty

/-- Stacked I.I.D. multi-subset uncertainty set `\mathcal{V} = \mathcal{V}_t \otimes \cdots
\otimes \mathcal{V}_t` with `\mathcal{V}_t = \bigcup_{k=1}^K \mathcal{V}_{t,k}`
(`\eqref{eq:uncerset_exp}`), represented on stacked horizon vectors `v : Fin N × ιv → ℝ`. -/
def stackedUncertaintySet {N K : ℕ} {ιv : Type*}
    (Vsub : Fin K → Set (ιv → ℝ)) : Set (Fin N × ιv → ℝ) :=
  {v | ∀ t : Fin N, ∃ k : Fin K, (fun i ↦ v (t, i)) ∈ Vsub k}

/-- Definitional equality for `stackedUncertaintySet`. -/
lemma stackedUncertaintySet_def {N K : ℕ} {ιv : Type*} (Vsub : Fin K → Set (ιv → ℝ)) :
    stackedUncertaintySet Vsub =
      {v | ∀ t : Fin N, ∃ k : Fin K, (fun i ↦ v (t, i)) ∈ Vsub k} := by
  simp only [stackedUncertaintySet]

/-- Membership in `stackedUncertaintySet Vsub`. -/
@[simp, grind =]
lemma mem_stackedUncertaintySet_iff {N K : ℕ} {ιv : Type*}
    {Vsub : Fin K → Set (ιv → ℝ)} {v : Fin N × ιv → ℝ} :
    v ∈ stackedUncertaintySet Vsub ↔
      ∀ t : Fin N, ∃ k : Fin K, (fun i ↦ v (t, i)) ∈ Vsub k := by
  simp only [stackedUncertaintySet, Set.mem_ofPred_eq]

/-- Stage-wise characterization of `stackedUncertaintySet Vsub` via `unionUncertaintySet Vsub`. -/
lemma mem_stackedUncertaintySet_iff_forall_mem_union {N K : ℕ} {ιv : Type*}
    {Vsub : Fin K → Set (ιv → ℝ)} {v : Fin N × ιv → ℝ} :
    v ∈ stackedUncertaintySet Vsub ↔
      ∀ t : Fin N, (fun i ↦ v (t, i)) ∈ unionUncertaintySet Vsub := by
  simp only [mem_stackedUncertaintySet_iff, mem_unionUncertaintySet_iff]

/-- Characterization of `Matrix.stackVec vSeq ∈ stackedUncertaintySet Vsub`. -/
lemma stackVec_mem_stackedUncertaintySet_iff {N K : ℕ} {ιv : Type*}
    {Vsub : Fin K → Set (ιv → ℝ)} {vSeq : Fin N → ιv → ℝ} :
    Matrix.stackVec vSeq ∈ stackedUncertaintySet Vsub ↔
      ∀ t : Fin N, vSeq t ∈ unionUncertaintySet Vsub := by
  rw [mem_stackedUncertaintySet_iff_forall_mem_union]
  simp only [Matrix.stackVec_apply]

/-- `stackedUncertaintySet Vsub` is the image under `Matrix.stackVec` of sequences taking each
stage value in `unionUncertaintySet Vsub`. -/
theorem stackedUncertaintySet_eq_image_stackVec {N K : ℕ} {ιv : Type*}
    (Vsub : Fin K → Set (ιv → ℝ)) :
    stackedUncertaintySet Vsub =
      Matrix.stackVec ''
        {vSeq : Fin N → ιv → ℝ | ∀ t : Fin N, vSeq t ∈ unionUncertaintySet Vsub} := by
  ext v
  simp only [mem_stackedUncertaintySet_iff_forall_mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hv
    exact ⟨fun t i ↦ v (t, i), hv, rfl⟩
  · rintro ⟨vSeq, hvSeq, rfl⟩
    exact hvSeq

/-- Product uncertainty subset
`\mathcal{V}_{\sigma(1)} \times \cdots \times \mathcal{V}_{\sigma(N)}` associated with a
subset-index tuple `σ : Fin N → Fin K`. -/
def productSubset {N K : ℕ} {ιv : Type*}
    (Vsub : Fin K → Set (ιv → ℝ)) (σ : Fin N → Fin K) : Set (Fin N × ιv → ℝ) :=
  {v | ∀ t : Fin N, (fun i ↦ v (t, i)) ∈ Vsub (σ t)}

/-- Definitional equality for `productSubset`. -/
lemma productSubset_def {N K : ℕ} {ιv : Type*}
    (Vsub : Fin K → Set (ιv → ℝ)) (σ : Fin N → Fin K) :
    productSubset Vsub σ = {v | ∀ t : Fin N, (fun i ↦ v (t, i)) ∈ Vsub (σ t)} := by
  simp only [productSubset]

/-- Membership in `productSubset Vsub σ`. -/
@[simp, grind =]
lemma mem_productSubset_iff {N K : ℕ} {ιv : Type*}
    {Vsub : Fin K → Set (ιv → ℝ)} {σ : Fin N → Fin K} {v : Fin N × ιv → ℝ} :
    v ∈ productSubset Vsub σ ↔ ∀ t : Fin N, (fun i ↦ v (t, i)) ∈ Vsub (σ t) := by
  simp only [productSubset, Set.mem_ofPred_eq]

/-- Characterization of `Matrix.stackVec vSeq ∈ productSubset Vsub σ`. -/
lemma stackVec_mem_productSubset_iff {N K : ℕ} {ιv : Type*}
    {Vsub : Fin K → Set (ιv → ℝ)} {σ : Fin N → Fin K} {vSeq : Fin N → ιv → ℝ} :
    Matrix.stackVec vSeq ∈ productSubset Vsub σ ↔ ∀ t : Fin N, vSeq t ∈ Vsub (σ t) := by
  simp only [mem_productSubset_iff, Matrix.stackVec_apply]

/-- A stacked uncertainty vector belongs to `stackedUncertaintySet Vsub` if and only if it lies
in `productSubset Vsub σ` for some stage-subset index tuple `σ : Fin N → Fin K`. -/
theorem mem_stackedUncertaintySet_iff_exists_tuple {N K : ℕ} {ιv : Type*}
    {Vsub : Fin K → Set (ιv → ℝ)} {v : Fin N × ιv → ℝ} :
    v ∈ stackedUncertaintySet Vsub ↔ ∃ σ : Fin N → Fin K, v ∈ productSubset Vsub σ := by
  simp only [mem_stackedUncertaintySet_iff, mem_productSubset_iff]
  exact ⟨fun h ↦ Classical.axiomOfChoice h, fun ⟨σ, hσ⟩ t ↦ ⟨σ t, hσ t⟩⟩

/-- Cartesian expansion of `stackedUncertaintySet Vsub` as the union of `K^N` product subsets
`productSubset Vsub σ` indexed by `σ : Fin N → Fin K` (`\eqref{eq:uncerset_exp}`). -/
theorem stackedUncertaintySet_eq_iUnion {N K : ℕ} {ιv : Type*}
    (Vsub : Fin K → Set (ιv → ℝ)) :
    stackedUncertaintySet Vsub = ⋃ σ : Fin N → Fin K, productSubset Vsub σ := by
  ext v
  rw [mem_stackedUncertaintySet_iff_exists_tuple, Set.mem_iUnion]

/-- Equivalence between `stackedUncertaintySet Vsub` and
`unionUncertaintySet (productSubset Vsub)`. -/
theorem stackedUncertaintySet_eq_unionUncertaintySet (N : ℕ) {K : ℕ} {ιv : Type*}
    (Vsub : Fin K → Set (ιv → ℝ)) :
    stackedUncertaintySet (N := N) Vsub = unionUncertaintySet (productSubset (N := N) Vsub) :=
  (stackedUncertaintySet_eq_iUnion Vsub).trans (unionUncertaintySet_def _).symm

/-- **Remark 1 (Exponential subset count)**: the index space `Fin N → Fin K` of product subsets
constituting `\mathcal{V} = \mathcal{V}_t \otimes \cdots \otimes \mathcal{V}_t` has cardinality
`K ^ N`. -/
theorem card_subsetIndexTuples (N K : ℕ) :
    Fintype.card (Fin N → Fin K) = K ^ N := by
  simp

end StackedUncertainty

/-! ### 3. Assumption 1 and monolithic mixed-integer uncertainty set -/

section MixedIntegerUncertainty

/-- Polyhedral data `(D_k, d_k)_{k=1}^K` defining the stage uncertainty subsets
`\mathcal{V}_{t,k} = \{v_t \mid D_k v_t \le d_k\}` over horizon `N` (Assumption 1). -/
structure PolyhedralStageUncertainty (N K : ℕ) (ιv ιD : Type*)
    [Fintype ιv] [Fintype ιD] where
  /-- Half-space constraint matrices `D_k` for `k : Fin K`. -/
  D : Fin K → Matrix ιD ιv ℝ
  /-- Half-space right-hand side vectors `d_k` for `k : Fin K`. -/
  d : Fin K → ιD → ℝ

namespace PolyhedralStageUncertainty

variable {N K : ℕ} {ιv ιD : Type*} [Fintype ιv] [Fintype ιD]

/-- The `k`-th polyhedral stage uncertainty subset
`\mathcal{V}_{t,k} := \{v_t \mid D_k v_t \le d_k\}` (Assumption 1). -/
def subset (U : PolyhedralStageUncertainty N K ιv ιD) (k : Fin K) : Set (ιv → ℝ) :=
  (U.D k).halfspacePolyhedron (U.d k)

/-- Definitional equality for `PolyhedralStageUncertainty.subset`. -/
lemma subset_def (U : PolyhedralStageUncertainty N K ιv ιD) (k : Fin K) :
    U.subset k = (U.D k).halfspacePolyhedron (U.d k) := by
  simp only [subset]

/-- Membership in `U.subset k`. -/
@[simp, grind =]
lemma mem_subset_iff (U : PolyhedralStageUncertainty N K ιv ιD) {k : Fin K} {v_t : ιv → ℝ} :
    v_t ∈ U.subset k ↔ U.D k *ᵥ v_t ≤ U.d k := by
  simp only [subset, Matrix.mem_halfspacePolyhedron_iff]

/-- **Assumption 1**: every stage uncertainty subset `\mathcal{V}_{t,k}` is a nonempty and
bounded polytope. -/
def IsValid (U : PolyhedralStageUncertainty N K ιv ιD) : Prop :=
  ∀ k : Fin K, (U.subset k).Nonempty ∧ Bornology.IsBounded (U.subset k)

/-- Definitional equality for `PolyhedralStageUncertainty.IsValid`. -/
lemma isValid_def (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.IsValid = ∀ k : Fin K, (U.subset k).Nonempty ∧ Bornology.IsBounded (U.subset k) := by
  simp only [IsValid]

/-- Characterization of `PolyhedralStageUncertainty.IsValid`. -/
@[simp, grind =]
lemma isValid_iff (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.IsValid ↔ ∀ k : Fin K, (U.subset k).Nonempty ∧ Bornology.IsBounded (U.subset k) := by
  simp only [IsValid]

/-- Under Assumption 1 (`U.IsValid`), every stage uncertainty subset `U.subset k` is nonempty. -/
lemma IsValid.nonempty {U : PolyhedralStageUncertainty N K ιv ιD} (hU : U.IsValid) (k : Fin K) :
    (U.subset k).Nonempty :=
  (hU k).1

/-- Under Assumption 1 (`U.IsValid`), every stage uncertainty subset `U.subset k` is bounded. -/
lemma IsValid.isBounded {U : PolyhedralStageUncertainty N K ιv ιD} (hU : U.IsValid) (k : Fin K) :
    Bornology.IsBounded (U.subset k) :=
  (hU k).2

/-- Under Assumption 1 (`U.IsValid`), every stage uncertainty subset `U.subset k` is compact. -/
theorem IsValid.isCompact {U : PolyhedralStageUncertainty N K ιv ιD} (hU : U.IsValid) (k : Fin K) :
    IsCompact (U.subset k) :=
  Metric.isCompact_of_isClosed_isBounded
    ((U.D k).isClosed_halfspacePolyhedron (U.d k)) (hU.isBounded k)

/-- Monolithic mixed-integer representation `\eqref{eq:MI_uncertset}` of the stacked multi-subset
uncertainty set `\mathcal{V}` using stage-wise SOS1 binary selectors `\delta_{t,k} \in \{0, 1\}`. -/
def miUncertaintySet (U : PolyhedralStageUncertainty N K ιv ιD) : Set (Fin N × ιv → ℝ) :=
  {v | ∃ δ : Fin N → Fin K → ℝ,
    (∀ t, Optimization.IsSos1 (δ t)) ∧
    ∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k}

/-- Definitional equality for `PolyhedralStageUncertainty.miUncertaintySet`. -/
lemma miUncertaintySet_def (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.miUncertaintySet =
      {v | ∃ δ : Fin N → Fin K → ℝ,
        (∀ t, Optimization.IsSos1 (δ t)) ∧
        ∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k} := by
  simp only [miUncertaintySet]

/-- Membership in `U.miUncertaintySet`. -/
@[simp, grind =]
lemma mem_miUncertaintySet_iff (U : PolyhedralStageUncertainty N K ιv ιD) {v : Fin N × ιv → ℝ} :
    v ∈ U.miUncertaintySet ↔
      ∃ δ : Fin N → Fin K → ℝ,
        (∀ t, Optimization.IsSos1 (δ t)) ∧
        ∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k := by
  simp only [miUncertaintySet, Set.mem_ofPred_eq]

/-- Bijection between stage-wise SOS1 binary selectors `δ : Fin N → Fin K → ℝ` and subset-index
tuples `σ : Fin N → Fin K` (Section 3.2 and Appendix *"Proof of Theorem 1"*). -/
noncomputable def sos1TupleEquiv (N K : ℕ) :
    {δ : Fin N → Fin K → ℝ // ∀ t, Optimization.IsSos1 (δ t)} ≃ (Fin N → Fin K) where
  toFun d t := Classical.choose (d.2 t).existsUnique_eq_one
  invFun σ := ⟨fun t k ↦ if k = σ t then 1 else 0, fun t ↦ Optimization.isSos1_single (σ t)⟩
  left_inv d := by
    ext t k
    have hk₀ : d.1 t (Classical.choose (d.2 t).existsUnique_eq_one) = 1 :=
      (Classical.choose_spec (d.2 t).existsUnique_eq_one).1
    by_cases hk : k = Classical.choose (d.2 t).existsUnique_eq_one
    · subst hk
      simp [hk₀]
    · simp [hk, (d.2 t).eq_zero_of_ne hk₀ hk]
  right_inv σ := by
    ext t
    have hspec :=
      (Classical.choose_spec (Optimization.isSos1_single (σ t)).existsUnique_eq_one).1
    dsimp only at hspec
    split_ifs at hspec with h
    · exact congrArg Fin.val h
    · norm_num at hspec

/-- At every stage `t`, `δ t` takes value `1` at `sos1TupleEquiv N K ⟨δ, hδ⟩ t`. -/
lemma sos1TupleEquiv_apply_eq_one {δ : Fin N → Fin K → ℝ}
    (hδ : ∀ t, Optimization.IsSos1 (δ t)) (t : Fin N) :
    δ t (sos1TupleEquiv N K ⟨δ, hδ⟩ t) = 1 :=
  (Classical.choose_spec (hδ t).existsUnique_eq_one).1

/-- For a fixed stage-wise SOS1 binary selector `δ`, the monolithic mixed-integer inequality
`(∑ k, δ t k • U.D k) *ᵥ v_t ≤ ∑ k, δ t k • U.d k` holds for all `t` if and only if `v` belongs
to the specific product subset `productSubset U.subset (sos1TupleEquiv N K ⟨δ, hδ⟩)`. -/
theorem miConstraint_iff_mem_productSubset (U : PolyhedralStageUncertainty N K ιv ιD)
    {δ : Fin N → Fin K → ℝ} (hδ : ∀ t, Optimization.IsSos1 (δ t))
    {v : Fin N × ιv → ℝ} :
    (∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k) ↔
      v ∈ productSubset U.subset (sos1TupleEquiv N K ⟨δ, hδ⟩) := by
  simp only [mem_productSubset_iff, mem_subset_iff]
  refine forall_congr' fun t ↦ ?_
  set k₀ : Fin K := sos1TupleEquiv N K ⟨δ, hδ⟩ t
  have hk₀ : δ t k₀ = 1 := sos1TupleEquiv_apply_eq_one hδ t
  have hD : ∑ k, δ t k • U.D k = U.D k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hne
      simp [(hδ t).eq_zero_of_ne hk₀ hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k₀))
  have hd : ∑ k, δ t k • U.d k = U.d k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hne
      simp [(hδ t).eq_zero_of_ne hk₀ hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k₀))
  rw [hD, hd]

/-- **Exact equivalence between `\eqref{eq:MI_uncertset}` and `\eqref{eq:uncerset_exp}`**:
a stacked uncertainty vector `v` lies in the monolithic mixed-integer uncertainty set
`U.miUncertaintySet` if and only if it lies in `stackedUncertaintySet U.subset`. -/
theorem mem_miUncertaintySet_iff_mem_stacked (U : PolyhedralStageUncertainty N K ιv ιD)
    {v : Fin N × ιv → ℝ} :
    v ∈ U.miUncertaintySet ↔ v ∈ stackedUncertaintySet U.subset := by
  rw [mem_miUncertaintySet_iff, mem_stackedUncertaintySet_iff_exists_tuple]
  constructor
  · rintro ⟨δ, hδ, hcon⟩
    exact ⟨sos1TupleEquiv N K ⟨δ, hδ⟩,
      (U.miConstraint_iff_mem_productSubset hδ).mp hcon⟩
  · rintro ⟨σ, hv⟩
    let d := (sos1TupleEquiv N K).symm σ
    refine ⟨d.1, d.2, (U.miConstraint_iff_mem_productSubset d.2).mpr ?_⟩
    simpa [d] using hv

/-- Set equality `U.miUncertaintySet = stackedUncertaintySet U.subset`. -/
theorem miUncertaintySet_eq_stackedUncertaintySet (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.miUncertaintySet = stackedUncertaintySet U.subset := by
  ext v
  exact U.mem_miUncertaintySet_iff_mem_stacked

end PolyhedralStageUncertainty

end MixedIntegerUncertainty

/-! ### 4. Block-column decomposition and Theorem 1 monolithic reformulation -/

section MonolithicReformulation

/-- Extract the `t`-th column block `M_t : Matrix ιH ιv ℝ` of a horizon-stacked uncertainty
matrix `M : Matrix ιH (Fin N × ιv) ℝ` (`\eqref{eq:RO_reform}`). -/
def blockCol {ιH ιv : Type*} {N : ℕ}
    (M : Matrix ιH (Fin N × ιv) ℝ) (t : Fin N) : Matrix ιH ιv ℝ :=
  Matrix.of fun i j ↦ M i (t, j)

/-- Definitional equality for `blockCol`. -/
lemma blockCol_def {ιH ιv : Type*} {N : ℕ} (M : Matrix ιH (Fin N × ιv) ℝ) (t : Fin N) :
    blockCol M t = Matrix.of fun i j ↦ M i (t, j) := by
  simp only [blockCol]

/-- Entry evaluation of `blockCol M t`. -/
@[simp, grind =]
lemma blockCol_apply {ιH ιv : Type*} {N : ℕ}
    (M : Matrix ιH (Fin N × ιv) ℝ) (t : Fin N) (i : ιH) (j : ιv) :
    blockCol M t i j = M i (t, j) := by
  simp only [blockCol, Matrix.of_apply]

/-- Block-column decomposition `M *ᵥ v = ∑ t, M_t *ᵥ v_t` of a horizon-stacked matrix-vector
product (`\eqref{eq:RO_reform}`). -/
theorem mulVec_eq_sum_blockCol {ιH ιv : Type*} [Fintype ιv] {N : ℕ}
    (M : Matrix ιH (Fin N × ιv) ℝ) (v : Fin N × ιv → ℝ) :
    M *ᵥ v = ∑ t : Fin N, blockCol M t *ᵥ (fun j ↦ v (t, j)) := by
  ext i
  simp only [mulVec, dotProduct, blockCol_apply, Finset.sum_apply, Fintype.sum_prod_type]

namespace PolyhedralStageUncertainty

variable {N K : ℕ} {ιv ιD : Type*} [Fintype ιv] [Fintype ιD]

/-- Joint monolithic mixed-integer stage uncertainty constraint in `\eqref{eq:RO_reform}` on
`(δ, vSeq)`. -/
def MonolithicStageConstraint (U : PolyhedralStageUncertainty N K ιv ιD)
    (δ : Fin N → Fin K → ℝ) (vSeq : Fin N → ιv → ℝ) : Prop :=
  (∀ t, Optimization.IsSos1 (δ t)) ∧
    ∀ t, (∑ k, δ t k • U.D k) *ᵥ vSeq t ≤ ∑ k, δ t k • U.d k

/-- Definitional equality for `PolyhedralStageUncertainty.MonolithicStageConstraint`. -/
lemma monolithicStageConstraint_def (U : PolyhedralStageUncertainty N K ιv ιD)
    (δ : Fin N → Fin K → ℝ) (vSeq : Fin N → ιv → ℝ) :
    U.MonolithicStageConstraint δ vSeq =
      ((∀ t, Optimization.IsSos1 (δ t)) ∧
        ∀ t, (∑ k, δ t k • U.D k) *ᵥ vSeq t ≤ ∑ k, δ t k • U.d k) := by
  simp only [MonolithicStageConstraint]

/-- Characterization of `PolyhedralStageUncertainty.MonolithicStageConstraint`. -/
@[simp, grind =]
lemma monolithicStageConstraint_iff (U : PolyhedralStageUncertainty N K ιv ιD)
    (δ : Fin N → Fin K → ℝ) (vSeq : Fin N → ιv → ℝ) :
    U.MonolithicStageConstraint δ vSeq ↔
      (∀ t, Optimization.IsSos1 (δ t)) ∧
        ∀ t, (∑ k, δ t k • U.D k) *ᵥ vSeq t ≤ ∑ k, δ t k • U.d k := by
  simp only [MonolithicStageConstraint]

end PolyhedralStageUncertainty

namespace TwoStageLinearRO

variable {ιx ιy ιv ιA ιH ιD : Type*} {N K : ℕ}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH] [Fintype ιD]

/-- Block-column recourse polyhedron `\{y \mid T x + W y + \sum_t M_t v_t \le h\}` in
`\eqref{eq:RO_reform}`. -/
def monolithicRecourseSet (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (x : ιx → ℝ) (vSeq : Fin N → ιv → ℝ) : Set (ιy → ℝ) :=
  P.W.halfspacePolyhedron (P.h - P.T *ᵥ x - ∑ t : Fin N, blockCol P.M t *ᵥ vSeq t)

/-- Definitional equality for `TwoStageLinearRO.monolithicRecourseSet`. -/
lemma monolithicRecourseSet_def (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (x : ιx → ℝ) (vSeq : Fin N → ιv → ℝ) :
    P.monolithicRecourseSet x vSeq =
      P.W.halfspacePolyhedron (P.h - P.T *ᵥ x - ∑ t : Fin N, blockCol P.M t *ᵥ vSeq t) := by
  simp only [monolithicRecourseSet]

/-- Membership in `P.monolithicRecourseSet x vSeq` in the coupled block-column form
`T *ᵥ x + W *ᵥ y + ∑ t, blockCol P.M t *ᵥ vSeq t ≤ h` (`\eqref{eq:RO_reform}`). -/
@[simp, grind =]
lemma mem_monolithicRecourseSet_iff (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    {x : ιx → ℝ} {vSeq : Fin N → ιv → ℝ} {y : ιy → ℝ} :
    y ∈ P.monolithicRecourseSet x vSeq ↔
      P.T *ᵥ x + P.W *ᵥ y + ∑ t : Fin N, blockCol P.M t *ᵥ vSeq t ≤ P.h := by
  simp only [monolithicRecourseSet, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.sub_apply,
    Pi.add_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro hi <;> linarith

/-- Equivalence between `P.monolithicRecourseSet x (fun t i ↦ v (t, i))` and
`P.recourseSet x v`. -/
lemma monolithicRecourseSet_eq_recourseSet (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (x : ιx → ℝ) (v : Fin N × ιv → ℝ) :
    P.monolithicRecourseSet x (fun t i ↦ v (t, i)) = P.recourseSet x v := by
  ext y
  rw [mem_monolithicRecourseSet_iff, mem_recourseSet_iff_add_le, mulVec_eq_sum_blockCol]

/-- Inner minimization value `\inf_y \{b^\top y \mid T x + W y + \sum_t M_t v_t \le h\}` for a
stage-wise disturbance sequence `vSeq : Fin N → ιv → ℝ`. -/
noncomputable def monolithicStageRecourseVal (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (x : ιx → ℝ) (vSeq : Fin N → ιv → ℝ) : ℝ :=
  sInf ((fun y ↦ P.b ⬝ᵥ y) '' P.monolithicRecourseSet x vSeq)

/-- Definitional equality for `TwoStageLinearRO.monolithicStageRecourseVal`. -/
lemma monolithicStageRecourseVal_def (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (x : ιx → ℝ) (vSeq : Fin N → ιv → ℝ) :
    P.monolithicStageRecourseVal x vSeq =
      sInf ((fun y ↦ P.b ⬝ᵥ y) '' P.monolithicRecourseSet x vSeq) := by
  simp only [monolithicStageRecourseVal]

/-- Agreement of `P.monolithicStageRecourseVal x (fun t i ↦ v (t, i))` with `P.recourseVal x v`. -/
lemma monolithicStageRecourseVal_eq_recourseVal (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (x : ιx → ℝ) (v : Fin N × ιv → ℝ) :
    P.monolithicStageRecourseVal x (fun t i ↦ v (t, i)) = P.recourseVal x v := by
  rw [monolithicStageRecourseVal_def, recourseVal_def, monolithicRecourseSet_eq_recourseSet]

/-- Monolithic mixed-integer worst-case recourse value `\sup_{\delta, v} \inf_y b^\top y` in
`\eqref{eq:RO_reform}`. -/
noncomputable def monolithicRecourseVal (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD) (x : ιx → ℝ) : ℝ :=
  sSup ((fun p : (Fin N → Fin K → ℝ) × (Fin N → ιv → ℝ) ↦
      P.monolithicStageRecourseVal x p.2) '' {p | U.MonolithicStageConstraint p.1 p.2})

/-- Definitional equality for `TwoStageLinearRO.monolithicRecourseVal`. -/
lemma monolithicRecourseVal_def (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD) (x : ιx → ℝ) :
    P.monolithicRecourseVal U x =
      sSup ((fun p : (Fin N → Fin K → ℝ) × (Fin N → ιv → ℝ) ↦
        P.monolithicStageRecourseVal x p.2) '' {p | U.MonolithicStageConstraint p.1 p.2}) := by
  simp only [monolithicRecourseVal]

/-- Monolithic mixed-integer robust optimization objective
`c^\top x + \sup_{\delta, v} \inf_y b^\top y` (`\eqref{eq:RO_reform}`). -/
noncomputable def monolithicObjective (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD) (x : ιx → ℝ) : ℝ :=
  P.c ⬝ᵥ x + P.monolithicRecourseVal U x

/-- Definitional equality for `TwoStageLinearRO.monolithicObjective`. -/
lemma monolithicObjective_def (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD) (x : ιx → ℝ) :
    P.monolithicObjective U x = P.c ⬝ᵥ x + P.monolithicRecourseVal U x := by
  simp only [monolithicObjective]

/-- Optimal value of the monolithic mixed-integer reformulation `\eqref{eq:RO_reform}`. -/
noncomputable def monolithicOptVal (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD) : ℝ :=
  sInf ((fun x ↦ P.monolithicObjective U x) '' {x | P.FirstStageFeasible x})

/-- Definitional equality for `TwoStageLinearRO.monolithicOptVal`. -/
lemma monolithicOptVal_def (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD) :
    P.monolithicOptVal U =
      sInf ((fun x ↦ P.monolithicObjective U x) '' {x | P.FirstStageFeasible x}) := by
  simp only [monolithicOptVal]

/-- **Theorem 1 (Monolithic worst-case recourse equivalence)**: when `P.V = U.miUncertaintySet`,
`P.worstCaseRecourse x` equals `P.monolithicRecourseVal U x`. -/
theorem worstCaseRecourse_eq_monolithic (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hV : P.V = U.miUncertaintySet) (x : ιx → ℝ) :
    P.worstCaseRecourse x = P.monolithicRecourseVal U x := by
  rw [worstCaseRecourse_def, monolithicRecourseVal_def, hV]
  congr 1
  ext r
  simp only [Set.mem_image, PolyhedralStageUncertainty.mem_miUncertaintySet_iff,
    Set.mem_ofPred_eq, PolyhedralStageUncertainty.monolithicStageConstraint_iff, Prod.exists]
  constructor
  · rintro ⟨v, ⟨δ, hδ, hcon⟩, rfl⟩
    exact ⟨δ, fun t i ↦ v (t, i), ⟨hδ, hcon⟩, P.monolithicStageRecourseVal_eq_recourseVal x v⟩
  · rintro ⟨δ, vSeq, ⟨hδ, hcon⟩, rfl⟩
    refine ⟨Matrix.stackVec vSeq, ⟨δ, hδ, hcon⟩, ?_⟩
    exact (P.monolithicStageRecourseVal_eq_recourseVal x (Matrix.stackVec vSeq)).symm

/-- **Theorem 1 (Monolithic objective equivalence)**: when `P.V = U.miUncertaintySet`,
`P.roObjective x` equals `P.monolithicObjective U x`. -/
theorem roObjective_eq_monolithic (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hV : P.V = U.miUncertaintySet) (x : ιx → ℝ) :
    P.roObjective x = P.monolithicObjective U x := by
  rw [roObjective_def, monolithicObjective_def, P.worstCaseRecourse_eq_monolithic U hV x]

/-- **Theorem 1 (Monolithic optimal value equivalence)**: when `P.V = U.miUncertaintySet`,
`P.roOptVal` equals `P.monolithicOptVal U`. -/
theorem roOptVal_eq_monolithic (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hV : P.V = U.miUncertaintySet) :
    P.roOptVal = P.monolithicOptVal U := by
  rw [roOptVal_def, monolithicOptVal_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [P.roObjective_eq_monolithic U hV x]

/-- Variant of `worstCaseRecourse_eq_monolithic` stated directly on the stacked multi-subset
uncertainty set `P.V = stackedUncertaintySet U.subset`. -/
theorem worstCaseRecourse_eq_monolithic_of_stacked (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hV : P.V = stackedUncertaintySet U.subset) (x : ιx → ℝ) :
    P.worstCaseRecourse x = P.monolithicRecourseVal U x :=
  P.worstCaseRecourse_eq_monolithic U
    (hV.trans U.miUncertaintySet_eq_stackedUncertaintySet.symm) x

/-- Variant of `roObjective_eq_monolithic` stated directly on
`P.V = stackedUncertaintySet U.subset`. -/
theorem roObjective_eq_monolithic_of_stacked (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hV : P.V = stackedUncertaintySet U.subset) (x : ιx → ℝ) :
    P.roObjective x = P.monolithicObjective U x :=
  P.roObjective_eq_monolithic U (hV.trans U.miUncertaintySet_eq_stackedUncertaintySet.symm) x

end TwoStageLinearRO

end MonolithicReformulation

/-! ### 5. Subproblems SP1 and SP2 big-M linearization equivalence -/

section SubproblemBigM

namespace PolyhedralStageUncertainty

variable {N K : ℕ} {ιv ιD : Type*} [Fintype ιv] [Fintype ιD]

/-- Bilinear mixed-integer uncertainty feasibility predicate for subproblem **SP1**
(`\eqref{eq:subp_reform1}`). -/
def SP1Feasible (U : PolyhedralStageUncertainty N K ιv ιD)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) : Prop :=
  (∀ t, Optimization.IsSos1 (δ t)) ∧
    ∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k

/-- Definitional equality for `PolyhedralStageUncertainty.SP1Feasible`. -/
lemma sp1Feasible_def (U : PolyhedralStageUncertainty N K ιv ιD)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) :
    U.SP1Feasible δ v =
      ((∀ t, Optimization.IsSos1 (δ t)) ∧
        ∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k) := by
  simp only [SP1Feasible]

/-- Characterization of `PolyhedralStageUncertainty.SP1Feasible`. -/
@[simp, grind =]
lemma sp1Feasible_iff (U : PolyhedralStageUncertainty N K ιv ιD)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) :
    U.SP1Feasible δ v ↔
      (∀ t, Optimization.IsSos1 (δ t)) ∧
        ∀ t, (∑ k, δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) ≤ ∑ k, δ t k • U.d k := by
  simp only [SP1Feasible]

/-- Big-M linearized mixed-integer uncertainty feasibility predicate for subproblem **SP2**
(`\eqref{eq:subp_reform2}`) with auxiliary variables `w t k i` representing `\delta_{t,k} v_{t,i}`
and big-M constant `\Delta > 0`. -/
def SP2Feasible (U : PolyhedralStageUncertainty N K ιv ιD) (Δ : ℝ)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) (w : Fin N → Fin K → ιv → ℝ) : Prop :=
  (∀ t, Optimization.IsSos1 (δ t)) ∧
    (∀ t, (∑ k, U.D k *ᵥ w t k) ≤ ∑ k, δ t k • U.d k) ∧
    (∀ t k i, -Δ * (1 - δ t k) ≤ v (t, i) - w t k i ∧ v (t, i) - w t k i ≤ Δ * (1 - δ t k)) ∧
    (∀ t k i, -Δ * δ t k ≤ w t k i ∧ w t k i ≤ Δ * δ t k)

/-- Definitional equality for `PolyhedralStageUncertainty.SP2Feasible`. -/
lemma sp2Feasible_def (U : PolyhedralStageUncertainty N K ιv ιD) (Δ : ℝ)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) (w : Fin N → Fin K → ιv → ℝ) :
    U.SP2Feasible Δ δ v w =
      ((∀ t, Optimization.IsSos1 (δ t)) ∧
        (∀ t, (∑ k, U.D k *ᵥ w t k) ≤ ∑ k, δ t k • U.d k) ∧
        (∀ t k i, -Δ * (1 - δ t k) ≤ v (t, i) - w t k i ∧ v (t, i) - w t k i ≤ Δ * (1 - δ t k)) ∧
        (∀ t k i, -Δ * δ t k ≤ w t k i ∧ w t k i ≤ Δ * δ t k)) := by
  simp only [SP2Feasible]

/-- Characterization of `PolyhedralStageUncertainty.SP2Feasible`. -/
@[simp, grind =]
lemma sp2Feasible_iff (U : PolyhedralStageUncertainty N K ιv ιD) (Δ : ℝ)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) (w : Fin N → Fin K → ιv → ℝ) :
    U.SP2Feasible Δ δ v w ↔
      (∀ t, Optimization.IsSos1 (δ t)) ∧
        (∀ t, (∑ k, U.D k *ᵥ w t k) ≤ ∑ k, δ t k • U.d k) ∧
        (∀ t k i, -Δ * (1 - δ t k) ≤ v (t, i) - w t k i ∧ v (t, i) - w t k i ≤ Δ * (1 - δ t k)) ∧
        (∀ t k i, -Δ * δ t k ≤ w t k i ∧ w t k i ≤ Δ * δ t k) := by
  simp only [SP2Feasible]

/-- Soundness of the big-M auxiliary variables in **SP2**: for any `U.SP2Feasible Δ δ v w`,
`w t k i = δ t k * v (t, i)` holds identically for all `t`, `k`, and `i`. -/
theorem SP2Feasible.eq_smul {U : PolyhedralStageUncertainty N K ιv ιD} {Δ : ℝ}
    {δ : Fin N → Fin K → ℝ} {v : Fin N × ιv → ℝ} {w : Fin N → Fin K → ιv → ℝ}
    (h : U.SP2Feasible Δ δ v w) (t : Fin N) (k : Fin K) (i : ιv) :
    w t k i = δ t k * v (t, i) := by
  rcases (h.1 t).1 k with h0 | h1
  · have hb := h.2.2.2 t k i
    rw [h0] at hb ⊢
    simp only [mul_zero, zero_mul] at hb ⊢
    linarith
  · have hb := h.2.2.1 t k i
    rw [h1] at hb ⊢
    simp only [sub_self, mul_zero, one_mul] at hb ⊢
    linarith

/-- Under Assumption 1 (`U.IsValid`), there exists a valid big-M constant `Δ > 0` uniformly
bounding `|v_t i| ≤ Δ` across every uncertainty subset `U.subset k`. -/
theorem exists_bigM_bound_of_bounded (U : PolyhedralStageUncertainty N K ιv ιD)
    (hU : U.IsValid) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ k : Fin K, ∀ v_t ∈ U.subset k, ∀ i : ιv, |v_t i| ≤ Δ := by
  have hex_k : ∀ k : Fin K, ∃ R : ℝ, 0 < R ∧ ∀ v_t ∈ U.subset k, ‖v_t‖ ≤ R := fun k ↦
    (hU.isBounded k).exists_pos_norm_le
  choose R hR_pos hR_bound using hex_k
  refine ⟨1 + ∑ k : Fin K, R k, ?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ k : Fin K, R k :=
      Finset.sum_nonneg fun k _ ↦ (hR_pos k).le
    linarith
  · intro k v_t hv_t i
    have hi_le : |v_t i| ≤ ‖v_t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v_t i
    have hRk_le : R k ≤ ∑ j : Fin K, R j :=
      Finset.single_le_sum (fun j _ ↦ (hR_pos j).le) (Finset.mem_univ k)
    linarith [hR_bound k v_t hv_t]

/-- **Exact Big-M linearization equivalence between SP1 (`\eqref{eq:subp_reform1}`) and SP2
(`\eqref{eq:subp_reform2}`)**: whenever `Δ > 0` bounds `|v_t i| ≤ Δ` across all subsets
`U.subset k`, `(δ, v)` is **SP1**-feasible if and only if there exist auxiliary variables `w`
such that `(δ, v, w)` is **SP2**-feasible. -/
theorem sp1_iff_exists_sp2 (U : PolyhedralStageUncertainty N K ιv ιD) {Δ : ℝ}
    (_hΔ_pos : 0 < Δ)
    (hΔ : ∀ k : Fin K, ∀ v_t ∈ U.subset k, ∀ i : ιv, |v_t i| ≤ Δ)
    (δ : Fin N → Fin K → ℝ) (v : Fin N × ιv → ℝ) :
    U.SP1Feasible δ v ↔ ∃ w : Fin N → Fin K → ιv → ℝ, U.SP2Feasible Δ δ v w := by
  constructor
  · intro ⟨hδ, hcon⟩
    let w : Fin N → Fin K → ιv → ℝ := fun t k i ↦ δ t k * v (t, i)
    have hmem_prod : v ∈ productSubset U.subset (sos1TupleEquiv N K ⟨δ, hδ⟩) :=
      (U.miConstraint_iff_mem_productSubset hδ).mp hcon
    refine ⟨w, hδ, ?_, ?_, ?_⟩
    · intro t
      have hw_eq : ∀ k : Fin K, U.D k *ᵥ w t k = (δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) := by
        intro k
        have hvec : w t k = δ t k • (fun i ↦ v (t, i)) := rfl
        rw [hvec, mulVec_smul, smul_mulVec]
      simp_rw [hw_eq]
      rw [← sum_mulVec]
      exact hcon t
    · intro t k i
      have hv_bound : |v (t, i)| ≤ Δ :=
        hΔ (sos1TupleEquiv N K ⟨δ, hδ⟩ t) (fun j ↦ v (t, j)) (hmem_prod t) i
      have habs := abs_le.mp hv_bound
      rcases (hδ t).1 k with h0 | h1
      · simp only [w, h0, zero_mul, sub_zero, mul_one]
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      · simp only [w, h1, one_mul, sub_self, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
    · intro t k i
      have hv_bound : |v (t, i)| ≤ Δ :=
        hΔ (sos1TupleEquiv N K ⟨δ, hδ⟩ t) (fun j ↦ v (t, j)) (hmem_prod t) i
      have habs := abs_le.mp hv_bound
      rcases (hδ t).1 k with h0 | h1
      · simp only [w, h0, zero_mul, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
      · simp only [w, h1, one_mul, mul_one]
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  · rintro ⟨w, h2⟩
    refine ⟨h2.1, fun t ↦ ?_⟩
    have hw_eq : ∀ k : Fin K, (δ t k • U.D k) *ᵥ (fun i ↦ v (t, i)) = U.D k *ᵥ w t k := by
      intro k
      have hvec : w t k = δ t k • (fun i ↦ v (t, i)) := by
        ext i
        exact h2.eq_smul t k i
      rw [hvec, mulVec_smul, smul_mulVec]
    rw [sum_mulVec]
    simp_rw [hw_eq]
    exact h2.2.1 t

end PolyhedralStageUncertainty

end SubproblemBigM

/-! ### 6. Master problem MP, CCG Algorithm 1, and Theorem 1 convergence -/

section CCGAlgorithmAndTheorem1

namespace TwoStageLinearRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- Feasibility predicate for the CCG master problem **MP** (`\eqref{eq:mp2}`) generated by a
finite family `scenarios : Fin r → (ιv → ℝ)` of realized uncertainty scenarios:
`P.FirstStageFeasible x` and there exist recourse vectors `y : Fin r → (ιy → ℝ)` satisfying
`y j ∈ P.recourseSet x (scenarios j)` and `P.b ⬝ᵥ y j ≤ η` for every `j : Fin r`. -/
def CCGWorstCaseMasterFeasible (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (ιv → ℝ)) (x : ιx → ℝ) (η : ℝ) : Prop :=
  P.FirstStageFeasible x ∧
    ∃ y : Fin r → (ιy → ℝ), ∀ j : Fin r,
      y j ∈ P.recourseSet x (scenarios j) ∧ P.b ⬝ᵥ y j ≤ η

/-- Definitional equality for `TwoStageLinearRO.CCGWorstCaseMasterFeasible`. -/
lemma ccgWorstCaseMasterFeasible_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (ιv → ℝ)) (x : ιx → ℝ) (η : ℝ) :
    P.CCGWorstCaseMasterFeasible scenarios x η =
      (P.FirstStageFeasible x ∧
        ∃ y : Fin r → (ιy → ℝ), ∀ j : Fin r,
          y j ∈ P.recourseSet x (scenarios j) ∧ P.b ⬝ᵥ y j ≤ η) := by
  simp only [CCGWorstCaseMasterFeasible]

/-- Characterization of `TwoStageLinearRO.CCGWorstCaseMasterFeasible`. -/
@[simp, grind =]
lemma ccgWorstCaseMasterFeasible_iff (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (ιv → ℝ)) (x : ιx → ℝ) (η : ℝ) :
    P.CCGWorstCaseMasterFeasible scenarios x η ↔
      P.FirstStageFeasible x ∧
        ∃ y : Fin r → (ιy → ℝ), ∀ j : Fin r,
          y j ∈ P.recourseSet x (scenarios j) ∧ P.b ⬝ᵥ y j ≤ η := by
  simp only [CCGWorstCaseMasterFeasible]

/-- Block-column characterization of `CCGWorstCaseMasterFeasible` matching `\eqref{eq:mp2}`
explicitly: `A *ᵥ x ≤ q`, binary integrality on `P.binIdx`, `b ⬝ᵥ y j ≤ η`, and
`T *ᵥ x + W *ᵥ y j + ∑ t, blockCol P.M t *ᵥ (fun i ↦ scenarios j (t, i)) ≤ h`. -/
theorem ccgWorstCaseMasterFeasible_iff_blockCol {N : ℕ} {ιv' : Type*} [Fintype ιv']
    (P : TwoStageLinearRO ιx ιy (Fin N × ιv') ιA ιH)
    {r : ℕ} (scenarios : Fin r → (Fin N × ιv' → ℝ)) (x : ιx → ℝ) (η : ℝ) :
    P.CCGWorstCaseMasterFeasible scenarios x η ↔
      (P.A *ᵥ x ≤ P.q ∧ ∀ i ∈ P.binIdx, Optimization.IsBinary (x i)) ∧
        ∃ y : Fin r → (ιy → ℝ), ∀ j : Fin r,
          (P.T *ᵥ x + P.W *ᵥ y j +
              ∑ t : Fin N, blockCol P.M t *ᵥ (fun i ↦ scenarios j (t, i)) ≤ P.h) ∧
            P.b ⬝ᵥ y j ≤ η := by
  simp only [ccgWorstCaseMasterFeasible_iff, firstStageFeasible_iff, mem_recourseSet_iff_add_le,
    mulVec_eq_sum_blockCol]

/-- Optimal lower bound `LB` returned by the CCG master problem **MP** (`\eqref{eq:mp2}`) on a
finite scenario list `scenarios : Fin r → (ιv → ℝ)`. -/
noncomputable def ccgWorstCaseLB (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (ιv → ℝ)) : ℝ :=
  sInf ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
    {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2})

/-- Definitional equality for `TwoStageLinearRO.ccgWorstCaseLB`. -/
lemma ccgWorstCaseLB_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (ιv → ℝ)) :
    P.ccgWorstCaseLB scenarios =
      sInf ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
        {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2}) := by
  simp only [ccgWorstCaseLB]

/-- Every first-stage feasible `x` lifts with `η := P.worstCaseRecourse x` to a master-feasible
pair `(x, P.worstCaseRecourse x)` whenever `scenarios` lie in `P.V`, `P.RelativelyCompleteRecourse`,
`P.RecourseDualFeasible`, and `v ↦ P.recourseVal x v` is bounded above on `P.V`. -/
theorem ccgWorstCaseMasterFeasible_worstCaseRecourse (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} {scenarios : Fin r → (ιv → ℝ)} (hscen : ∀ j : Fin r, scenarios j ∈ P.V)
    {x : ιx → ℝ} (hx : P.FirstStageFeasible x)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible)
    (hbdd_V : BddAbove ((fun v ↦ P.recourseVal x v) '' P.V)) :
    P.CCGWorstCaseMasterFeasible scenarios x (P.worstCaseRecourse x) := by
  refine ⟨hx, ?_⟩
  have hrc' := P.relativelyCompleteRecourse_iff.mp hrc
  have hex : ∀ j : Fin r, ∃ yj ∈ P.recourseSet x (scenarios j),
      P.b ⬝ᵥ yj = P.recourseVal x (scenarios j) := fun j ↦
    P.exists_recourseVal_attained (hrc' x hx (scenarios j) (hscen j)) hdual
  choose y hy_mem hy_val using hex
  refine ⟨y, fun j ↦ ⟨hy_mem j, ?_⟩⟩
  rw [hy_val j, worstCaseRecourse_def]
  exact le_csSup hbdd_V ⟨scenarios j, hscen j, rfl⟩

/-- **Lower-bound validity against any feasible `x`**: whenever the master objective image is
bounded below, `P.ccgWorstCaseLB scenarios ≤ P.roObjective x` for every first-stage feasible `x`. -/
theorem ccgWorstCaseLB_le_roObjective (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} {scenarios : Fin r → (ιv → ℝ)} (hscen : ∀ j : Fin r, scenarios j ∈ P.V)
    {x : ιx → ℝ} (hx : P.FirstStageFeasible x)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible)
    (hbdd_V : BddAbove ((fun v ↦ P.recourseVal x v) '' P.V))
    (hbdd_mp : BddBelow ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
      {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2})) :
    P.ccgWorstCaseLB scenarios ≤ P.roObjective x := by
  have hmem := P.ccgWorstCaseMasterFeasible_worstCaseRecourse hscen hx hrc hdual hbdd_V
  rw [ccgWorstCaseLB_def, roObjective_def]
  exact csInf_le hbdd_mp ⟨(x, P.worstCaseRecourse x), hmem, rfl⟩

/-- **Lower-bound validity of the CCG master problem MP**: when `{x | P.FirstStageFeasible x}`
is nonempty and the master objective image is bounded below,
`P.ccgWorstCaseLB scenarios ≤ P.roOptVal`. -/
theorem ccgWorstCaseLB_le_roOptVal (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} {scenarios : Fin r → (ιv → ℝ)} (hscen : ∀ j : Fin r, scenarios j ∈ P.V)
    (hne_x : {x | P.FirstStageFeasible x}.Nonempty)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible)
    (hbdd_V : ∀ x, P.FirstStageFeasible x → BddAbove ((fun v ↦ P.recourseVal x v) '' P.V))
    (hbdd_mp : BddBelow ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
      {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2})) :
    P.ccgWorstCaseLB scenarios ≤ P.roOptVal := by
  rw [roOptVal_def]
  refine le_csInf (hne_x.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact P.ccgWorstCaseLB_le_roObjective hscen hx hrc hdual (hbdd_V x hx) hbdd_mp

/-- Appending a new scenario `v_new` shrinks the master feasible set of **MP**
(`\eqref{eq:mp2}`). -/
lemma ccgWorstCaseMasterFeasible_of_snoc (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} {scenarios : Fin r → (ιv → ℝ)} {v_new : ιv → ℝ} {x : ιx → ℝ} {η : ℝ}
    (h : P.CCGWorstCaseMasterFeasible (Fin.snoc scenarios v_new) x η) :
    P.CCGWorstCaseMasterFeasible scenarios x η := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  refine ⟨fun j : Fin r ↦ y j.castSucc, fun j ↦ ?_⟩
  have hj := hy j.castSucc
  simpa only [Fin.snoc_castSucc] using hj

/-- **Monotonicity of the CCG lower bound**: adding a new scenario `v_new` to `scenarios`
non-strictly increases the master optimal value `P.ccgWorstCaseLB`. -/
theorem ccgWorstCaseLB_mono_append (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (scenarios : Fin r → (ιv → ℝ)) (v_new : ιv → ℝ)
    (hne_mp' : {p : (ιx → ℝ) × ℝ |
      P.CCGWorstCaseMasterFeasible (Fin.snoc scenarios v_new) p.1 p.2}.Nonempty)
    (hbdd_mp : BddBelow ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
      {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2})) :
    P.ccgWorstCaseLB scenarios ≤ P.ccgWorstCaseLB (Fin.snoc scenarios v_new) := by
  rw [ccgWorstCaseLB_def, ccgWorstCaseLB_def]
  refine csInf_le_csInf hbdd_mp (hne_mp'.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, P.ccgWorstCaseMasterFeasible_of_snoc hp, rfl⟩

/-- Running upper bound `UB = \min_{0 \le m \le r} \mathrm{roObjective}(x^{(m)})` maintained in
Step 4 of Algorithm 1 (`\ref{alg:ccg_worst_case}`) over a nonempty sequence of first-stage
iterates `xIter : Fin (r + 1) → (ιx → ℝ)`. -/
noncomputable def ccgWorstCaseUB (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (xIter : Fin (r + 1) → (ιx → ℝ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun m ↦ P.roObjective (xIter m))

/-- Definitional equality for `TwoStageLinearRO.ccgWorstCaseUB`. -/
lemma ccgWorstCaseUB_def (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} (xIter : Fin (r + 1) → (ιx → ℝ)) :
    P.ccgWorstCaseUB xIter =
      Finset.univ.inf' Finset.univ_nonempty (fun m ↦ P.roObjective (xIter m)) := by
  simp only [ccgWorstCaseUB]

/-- **Upper-bound validity of Algorithm 1**: for any sequence of first-stage feasible iterates
`xIter : Fin (r + 1) → (ιx → ℝ)`, the running upper bound `P.ccgWorstCaseUB xIter` upper-bounds
the optimal value `P.roOptVal`. -/
theorem roOptVal_le_ccgWorstCaseUB (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} {xIter : Fin (r + 1) → (ιx → ℝ)}
    (hxIter : ∀ m : Fin (r + 1), P.FirstStageFeasible (xIter m))
    (hbdd_ro : BddBelow ((fun x ↦ P.roObjective x) '' {x | P.FirstStageFeasible x})) :
    P.roOptVal ≤ P.ccgWorstCaseUB xIter := by
  rw [ccgWorstCaseUB_def, Finset.le_inf'_iff, roOptVal_def]
  intro m _
  exact csInf_le hbdd_ro ⟨xIter m, hxIter m, rfl⟩

/-- **`\epsilon`-optimality certificate upon Algorithm 1 termination**: whenever
`P.ccgWorstCaseLB scenarios ≤ P.roOptVal` and the termination criterion
`P.ccgWorstCaseUB xIter - P.ccgWorstCaseLB scenarios ≤ ε` holds, there exists an iterate
`xIter m` attaining `P.ccgWorstCaseUB xIter` with
`P.roObjective (xIter m) ≤ P.roOptVal + ε`. -/
theorem roObjective_le_roOptVal_add_eps (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r₁ r₂ : ℕ} {scenarios : Fin r₁ → (ιv → ℝ)} {xIter : Fin (r₂ + 1) → (ιx → ℝ)} {ε : ℝ}
    (hLB : P.ccgWorstCaseLB scenarios ≤ P.roOptVal)
    (hgap : P.ccgWorstCaseUB xIter - P.ccgWorstCaseLB scenarios ≤ ε) :
    ∃ m : Fin (r₂ + 1),
      P.roObjective (xIter m) = P.ccgWorstCaseUB xIter ∧
      P.roObjective (xIter m) ≤ P.roOptVal + ε := by
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m ↦ P.roObjective (xIter m))
  refine ⟨m, hm.symm, ?_⟩
  have hUB_eq : P.ccgWorstCaseUB xIter = P.roObjective (xIter m) := hm
  linarith

end TwoStageLinearRO

namespace PolyhedralStageUncertainty

variable {N K : ℕ} {ιv ιD : Type*} [Fintype ιv] [Fintype ιD]

/-- Finite set of stacked vertex scenarios: stacked horizon vectors `v : Fin N × ιv → ℝ` whose
stage block `v_t` is an extreme point of at least one polyhedral uncertainty subset `U.subset k`. -/
def stackedVertexSet (U : PolyhedralStageUncertainty N K ιv ιD) :
    Set (Fin N × ιv → ℝ) :=
  {v | ∀ t : Fin N, ∃ k : Fin K, (fun i ↦ v (t, i)) ∈ Set.extremePoints ℝ (U.subset k)}

/-- Definitional equality for `PolyhedralStageUncertainty.stackedVertexSet`. -/
lemma stackedVertexSet_def (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.stackedVertexSet =
      {v | ∀ t : Fin N, ∃ k : Fin K,
        (fun i ↦ v (t, i)) ∈ Set.extremePoints ℝ (U.subset k)} := by
  simp only [stackedVertexSet]

/-- Membership in `U.stackedVertexSet`. -/
@[simp, grind =]
lemma mem_stackedVertexSet_iff (U : PolyhedralStageUncertainty N K ιv ιD)
    {v : Fin N × ιv → ℝ} :
    v ∈ U.stackedVertexSet ↔
      ∀ t : Fin N, ∃ k : Fin K, (fun i ↦ v (t, i)) ∈ Set.extremePoints ℝ (U.subset k) := by
  simp only [stackedVertexSet, Set.mem_ofPred_eq]

/-- Every stacked vertex scenario belongs to `stackedUncertaintySet U.subset`. -/
theorem stackedVertexSet_subset_stackedUncertaintySet
    (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.stackedVertexSet ⊆ stackedUncertaintySet U.subset := by
  intro v hv t
  obtain ⟨k, hk⟩ := hv t
  exact ⟨k, extremePoints_subset hk⟩

/-- Every stacked vertex scenario belongs to the monolithic uncertainty set `U.miUncertaintySet`. -/
theorem stackedVertexSet_subset_miUncertaintySet
    (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.stackedVertexSet ⊆ U.miUncertaintySet :=
  U.stackedVertexSet_subset_stackedUncertaintySet.trans
    U.miUncertaintySet_eq_stackedUncertaintySet.symm.subset

/-- **Finiteness of stacked vertex scenarios (Appendix "Proof of Theorem 1")**:
because each stage polytope `U.subset k` has finitely many extreme points, `U.stackedVertexSet`
is finite. -/
theorem finite_stackedVertexSet (U : PolyhedralStageUncertainty N K ιv ιD) :
    U.stackedVertexSet.Finite := by
  let E : Set (ιv → ℝ) := ⋃ k : Fin K, Set.extremePoints ℝ (U.subset k)
  have hE_fin : E.Finite := Set.finite_iUnion fun k ↦
    (U.D k).finite_extremePoints_halfspacePolyhedron (U.d k)
  have hpi_fin : ({vSeq : Fin N → ιv → ℝ | ∀ t : Fin N, vSeq t ∈ E}).Finite :=
    Set.Finite.pi' fun _ ↦ hE_fin
  have hsub : U.stackedVertexSet ⊆
      Matrix.stackVec '' {vSeq : Fin N → ιv → ℝ | ∀ t : Fin N, vSeq t ∈ E} := by
    intro v hv
    refine ⟨fun t i ↦ v (t, i), ?_, rfl⟩
    intro t
    obtain ⟨k, hk⟩ := hv t
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  exact (hpi_fin.image Matrix.stackVec).subset hsub

end PolyhedralStageUncertainty

namespace TwoStageLinearRO

variable {ιx ιy ιv ιA ιH ιD : Type*} {N K : ℕ}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH] [Fintype ιD]

private lemma productSubset_eq_halfspacePolyhedron
    (U : PolyhedralStageUncertainty N K ιv ιD) (σ : Fin N → Fin K) :
    productSubset U.subset σ =
      (Matrix.blockDiagMatrixSeq fun t ↦ U.D (σ t)).halfspacePolyhedron
        (Matrix.stackVec fun t ↦ U.d (σ t)) := by
  ext v
  have hv : v = Matrix.stackVec (fun t i ↦ v (t, i)) := rfl
  rw [mem_productSubset_iff, Matrix.mem_halfspacePolyhedron_iff]
  conv_rhs => rw [hv, Matrix.blockDiagMatrixSeq_mulVec_stackVec]
  simp only [PolyhedralStageUncertainty.mem_subset_iff, Pi.le_def, Prod.forall,
    Matrix.stackVec_apply]

private lemma extremePoints_productSubset_subset_stackedVertexSet
    (U : PolyhedralStageUncertainty N K ιv ιD) (σ : Fin N → Fin K)
    {v : Fin N × ιv → ℝ} (hv : v ∈ Set.extremePoints ℝ (productSubset U.subset σ)) :
    v ∈ U.stackedVertexSet := by
  intro t₀
  refine ⟨σ t₀, hv.1 t₀, ?_⟩
  intro y₁ hy₁ y₂ hy₂ hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  let w₁ : Fin N × ιv → ℝ := fun p ↦ if p.1 = t₀ then y₁ p.2 else v p
  let w₂ : Fin N × ιv → ℝ := fun p ↦ if p.1 = t₀ then y₂ p.2 else v p
  have hw₁ : w₁ ∈ productSubset U.subset σ := by
    intro t
    by_cases ht : t = t₀
    · subst ht
      simpa [w₁] using hy₁
    · simpa [w₁, ht] using hv.1 t
  have hw₂ : w₂ ∈ productSubset U.subset σ := by
    intro t
    by_cases ht : t = t₀
    · subst ht
      simpa [w₂] using hy₂
    · simpa [w₂, ht] using hv.1 t
  have hw_comb : a • w₁ + b • w₂ = v := by
    ext ⟨t, i⟩
    simp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ht : t = t₀
    · subst ht
      simp only [↓reduceIte]
      have hi := congrFun hcomb i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    · simp only [ht, ↓reduceIte]
      calc a * v (t, i) + b * v (t, i) = (a + b) * v (t, i) := by ring
        _ = v (t, i) := by rw [hab, one_mul]
  have heq := hv.2 hw₁ hw₂ ⟨a, b, ha, hb, hab, hw_comb⟩
  ext i
  have h1 := congrFun heq (t₀, i)
  simpa [w₁, w₂] using h1

private lemma productSubset_nonempty
    (U : PolyhedralStageUncertainty N K ιv ιD) (hU : U.IsValid) (σ : Fin N → Fin K) :
    (productSubset U.subset σ).Nonempty := by
  choose v_t hv_t using fun t ↦ hU.nonempty (σ t)
  exact ⟨Matrix.stackVec v_t, hv_t⟩

private lemma productSubset_isBounded
    (U : PolyhedralStageUncertainty N K ιv ιD) (hU : U.IsValid) (σ : Fin N → Fin K) :
    Bornology.IsBounded (productSubset U.subset σ) := by
  choose R hR_pos hR_bdd using fun t ↦ (hU.isBounded (σ t)).exists_pos_norm_le
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N × ιv → ℝ)]
  refine ⟨∑ t : Fin N, R t, fun v hv ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun t _ ↦ (hR_pos t).le)]
  rintro ⟨t, i⟩
  have hi : ‖v (t, i)‖ ≤ ‖fun j ↦ v (t, j)‖ := norm_le_pi_norm (fun j ↦ v (t, j)) i
  have hRt : R t ≤ ∑ s : Fin N, R s :=
    Finset.single_le_sum (fun s _ ↦ (hR_pos s).le) (Finset.mem_univ t)
  exact hi.trans ((hR_bdd t (fun j ↦ v (t, j)) (hv t)).trans hRt)

/-- Under Assumption 1 (`U.IsValid`), `v ↦ P.recourseVal x v` is bounded above on
`P.V = U.miUncertaintySet`. -/
theorem bddAbove_recourseVal_miUncertaintySet
    (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hU : U.IsValid) (hV : P.V = U.miUncertaintySet)
    {x : ιx → ℝ} (hx : P.FirstStageFeasible x)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible) :
    BddAbove ((fun v ↦ P.recourseVal x v) '' P.V) := by
  have hrc' := P.relativelyCompleteRecourse_iff.mp hrc
  by_cases hV_ne : P.V.Nonempty
  · have hV_stack : P.V = stackedUncertaintySet U.subset :=
      hV.trans U.miUncertaintySet_eq_stackedUncertaintySet
    have hne_tup : Nonempty (Fin N → Fin K) := by
      obtain ⟨v₀, hv₀⟩ := hV_ne
      rw [hV_stack, mem_stackedUncertaintySet_iff_exists_tuple] at hv₀
      exact ⟨hv₀.choose⟩
    let Dblock : (Fin N → Fin K) → Matrix (Fin N × ιD) (Fin N × ιv) ℝ :=
      fun σ ↦ Matrix.blockDiagMatrixSeq fun t ↦ U.D (σ t)
    let dblock : (Fin N → Fin K) → (Fin N × ιD → ℝ) :=
      fun σ ↦ Matrix.stackVec fun t ↦ U.d (σ t)
    have hV_union :
        P.V = unionUncertaintySet (fun σ ↦ (Dblock σ).halfspacePolyhedron (dblock σ)) := by
      rw [hV_stack, stackedUncertaintySet_eq_unionUncertaintySet]
      ext v
      simp only [mem_unionUncertaintySet_iff, Dblock, dblock,
        ← productSubset_eq_halfspacePolyhedron U]
    have hne_sub : ∀ σ, ((Dblock σ).halfspacePolyhedron (dblock σ)).Nonempty := fun σ ↦ by
      rw [← productSubset_eq_halfspacePolyhedron U]
      exact productSubset_nonempty U hU σ
    have hcomp_sub : ∀ σ, IsCompact ((Dblock σ).halfspacePolyhedron (dblock σ)) := fun σ ↦
      Metric.isCompact_of_isClosed_isBounded ((Dblock σ).isClosed_halfspacePolyhedron (dblock σ))
        (by rw [← productSubset_eq_halfspacePolyhedron U]; exact productSubset_isBounded U hU σ)
    have hsup := P.worstCaseRecourse_eq_iSup_subsets hV_union hne_sub hcomp_sub (hrc' x hx) hdual
    refine ⟨P.worstCaseRecourse x, ?_⟩
    rintro _ ⟨v, hv, hrv⟩
    rw [← hrv]
    rw [hV_union, mem_unionUncertaintySet_iff] at hv
    obtain ⟨σ, hvσ⟩ := hv
    have hsub_feas : (Dblock σ).halfspacePolyhedron (dblock σ) ⊆
        {u | (P.recourseSet x u).Nonempty} := fun u hu ↦
      hrc' x hx u (hV_union ▸ subset_unionUncertaintySet _ σ hu)
    have hsub_bdd : BddAbove ((fun u ↦ P.recourseVal x u) ''
        (Dblock σ).halfspacePolyhedron (dblock σ)) :=
      ((hcomp_sub σ).image_of_continuousOn
        ((P.continuousOn_recourseVal_right x hdual).mono hsub_feas)).bddAbove
    rw [hsup]
    exact (le_csSup hsub_bdd ⟨v, hvσ, rfl⟩).trans
      (Finset.le_sup' (fun τ ↦ sSup ((fun u ↦ P.recourseVal x u) ''
        (Dblock τ).halfspacePolyhedron (dblock τ))) (Finset.mem_univ σ))
  · rw [Set.not_nonempty_iff_eq_empty] at hV_ne
    simp [hV_ne]

/-- **Worst-case recourse attainment at a stacked vertex scenario**: under Assumption 1
(`U.IsValid`), when `P.V = U.miUncertaintySet` is nonempty, `P.FirstStageFeasible x`,
`P.RelativelyCompleteRecourse`, and `P.RecourseDualFeasible`, the worst-case recourse value
`P.worstCaseRecourse x` is attained at some stacked vertex scenario `v* ∈ U.stackedVertexSet`. -/
theorem exists_worstCaseRecourse_attained_stackedVertex
    (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hU : U.IsValid) (hV : P.V = U.miUncertaintySet) (hV_ne : P.V.Nonempty)
    {x : ιx → ℝ} (hx : P.FirstStageFeasible x)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible) :
    ∃ vStar ∈ U.stackedVertexSet, P.worstCaseRecourse x = P.recourseVal x vStar := by
  have hV_stack : P.V = stackedUncertaintySet U.subset :=
    hV.trans U.miUncertaintySet_eq_stackedUncertaintySet
  have hne_tup : Nonempty (Fin N → Fin K) := by
    obtain ⟨v₀, hv₀⟩ := hV_ne
    rw [hV_stack, mem_stackedUncertaintySet_iff_exists_tuple] at hv₀
    exact ⟨hv₀.choose⟩
  let Dblock : (Fin N → Fin K) → Matrix (Fin N × ιD) (Fin N × ιv) ℝ :=
    fun σ ↦ Matrix.blockDiagMatrixSeq fun t ↦ U.D (σ t)
  let dblock : (Fin N → Fin K) → (Fin N × ιD → ℝ) :=
    fun σ ↦ Matrix.stackVec fun t ↦ U.d (σ t)
  have hV_union :
      P.V = unionUncertaintySet (fun σ ↦ (Dblock σ).halfspacePolyhedron (dblock σ)) := by
    rw [hV_stack, stackedUncertaintySet_eq_unionUncertaintySet]
    ext v
    simp only [mem_unionUncertaintySet_iff, Dblock, dblock,
      ← productSubset_eq_halfspacePolyhedron U]
  have hne_sub : ∀ σ, ((Dblock σ).halfspacePolyhedron (dblock σ)).Nonempty := fun σ ↦ by
    rw [← productSubset_eq_halfspacePolyhedron U]
    exact productSubset_nonempty U hU σ
  have hbdd_sub : ∀ σ, Bornology.IsBounded ((Dblock σ).halfspacePolyhedron (dblock σ)) := fun σ ↦ by
    rw [← productSubset_eq_halfspacePolyhedron U]
    exact productSubset_isBounded U hU σ
  obtain ⟨σ, vStar, hvStar_ext, hvStar_val⟩ :=
    P.exists_worstCaseRecourse_attained_extremePoint Dblock dblock hV_union hne_sub hbdd_sub
      hx hrc hdual
  rw [← productSubset_eq_halfspacePolyhedron U] at hvStar_ext
  exact ⟨vStar, extremePoints_productSubset_subset_stackedVertexSet U σ hvStar_ext, hvStar_val⟩

/-- **Exact convergence upon scenario repetition in Algorithm 1**: if at iteration `r` of
Algorithm 1 (`\ref{alg:ccg_worst_case}`), `(x*, η*)` is master-feasible for `scenarios`, attains
`P.ccgWorstCaseLB scenarios = P.c ⬝ᵥ x* + η*`, and the worst-case scenario `v*` returned by **SP1**
or **SP2** (`P.worstCaseRecourse x* = P.recourseVal x* v*`) already belongs to
`Set.range scenarios`, then `P.ccgWorstCaseLB (Fin.snoc scenarios v*) = P.ccgWorstCaseLB scenarios
= P.roOptVal = P.roObjective x*`. -/
theorem ccgWorstCase_exact_of_mem_range (P : TwoStageLinearRO ιx ιy ιv ιA ιH)
    {r : ℕ} {scenarios : Fin r → (ιv → ℝ)} (hscen : ∀ j : Fin r, scenarios j ∈ P.V)
    (hne_x : {x | P.FirstStageFeasible x}.Nonempty)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible)
    (hbdd_V : ∀ x, P.FirstStageFeasible x → BddAbove ((fun v ↦ P.recourseVal x v) '' P.V))
    (hbdd_mp : BddBelow ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
      {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2}))
    (hbdd_ro : BddBelow ((fun x ↦ P.roObjective x) '' {x | P.FirstStageFeasible x}))
    {xStar : ιx → ℝ} {ηStar : ℝ}
    (hmpStar : P.CCGWorstCaseMasterFeasible scenarios xStar ηStar)
    (hLB_eq : P.ccgWorstCaseLB scenarios = P.c ⬝ᵥ xStar + ηStar)
    {vStar : ιv → ℝ} (hvStar_val : P.worstCaseRecourse xStar = P.recourseVal xStar vStar)
    (hvStar_mem : vStar ∈ Set.range scenarios) :
    P.ccgWorstCaseLB (Fin.snoc scenarios vStar) = P.ccgWorstCaseLB scenarios ∧
      P.ccgWorstCaseLB scenarios = P.roOptVal ∧
      P.roOptVal = P.roObjective xStar := by
  obtain ⟨j₀, hj₀⟩ := hvStar_mem
  obtain ⟨y, hy⟩ := hmpStar.2
  have hvStar_le : P.worstCaseRecourse xStar ≤ ηStar := by
    rw [hvStar_val, ← hj₀]
    exact (P.recourseVal_le_dotProduct hdual (hy j₀).1).trans (hy j₀).2
  have hobj_le_LB : P.roObjective xStar ≤ P.ccgWorstCaseLB scenarios := by
    rw [roObjective_def, hLB_eq]
    linarith
  have hLB_le_opt : P.ccgWorstCaseLB scenarios ≤ P.roOptVal :=
    P.ccgWorstCaseLB_le_roOptVal hscen hne_x hrc hdual hbdd_V hbdd_mp
  have hopt_le_obj : P.roOptVal ≤ P.roObjective xStar := by
    rw [roOptVal_def]
    exact csInf_le hbdd_ro ⟨xStar, hmpStar.1, rfl⟩
  have hsnoc_eq : P.ccgWorstCaseLB (Fin.snoc scenarios vStar) = P.ccgWorstCaseLB scenarios := by
    rw [ccgWorstCaseLB_def, ccgWorstCaseLB_def]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, ccgWorstCaseMasterFeasible_iff, Prod.exists]
    refine exists_congr fun x ↦ exists_congr fun η ↦
      and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨y', hy'⟩
      refine ⟨fun j : Fin r ↦ y' j.castSucc, fun j ↦ ?_⟩
      simpa only [Fin.snoc_castSucc] using hy' j.castSucc
    · rintro ⟨y', hy'⟩
      refine ⟨Fin.snoc y' (y' j₀), ?_⟩
      refine Fin.lastCases ?_ ?_
      · simpa only [Fin.snoc_last, ← hj₀] using hy' j₀
      · intro j
        simpa only [Fin.snoc_castSucc] using hy' j
  exact ⟨hsnoc_eq, le_antisymm hLB_le_opt (hopt_le_obj.trans hobj_le_LB),
    le_antisymm hopt_le_obj (hobj_le_LB.trans hLB_le_opt)⟩

/-- **Theorem 1 (Finite-iteration convergence of Algorithm 1, `main.tex:261`, `712–714`)**:
under Assumption 1 (`U.IsValid`), for any sequence of `(U.stackedVertexSet).ncard + 1` stacked
vertex scenarios `seq : Fin ((U.stackedVertexSet).ncard + 1) → (Fin N × ιv → ℝ)` generated in
Algorithm 1 (`\ref{alg:ccg_worst_case}`), there exists an iteration `r ≤ (U.stackedVertexSet).ncard`
at which `seq r` repeats an earlier scenario `seq j` (`j < r`), so Algorithm 1 terminates within at
most `(U.stackedVertexSet).ncard + 1` iterations with exact optimality `LB = UB = P.roOptVal`. -/
theorem theorem1_ccg_worst_case_finite_convergence
    (P : TwoStageLinearRO ιx ιy (Fin N × ιv) ιA ιH)
    (U : PolyhedralStageUncertainty N K ιv ιD)
    (hU : U.IsValid) (hV : P.V = U.miUncertaintySet)
    (hne_x : {x | P.FirstStageFeasible x}.Nonempty)
    (hrc : P.RelativelyCompleteRecourse) (hdual : P.RecourseDualFeasible)
    (hbdd_ro : BddBelow ((fun x ↦ P.roObjective x) '' {x | P.FirstStageFeasible x}))
    (seq : Fin ((U.stackedVertexSet).ncard + 1) → (Fin N × ιv → ℝ))
    (hseq_vert : ∀ m, seq m ∈ U.stackedVertexSet) :
    ∃ (r : ℕ) (hr : r < (U.stackedVertexSet).ncard + 1),
      let scenarios : Fin r → (Fin N × ιv → ℝ) := fun j ↦ seq ⟨j.1, Nat.lt_trans j.2 hr⟩
      (seq ⟨r, hr⟩ ∈ Set.range scenarios) ∧
      ∀ {xStar : ιx → ℝ} {ηStar : ℝ},
        P.CCGWorstCaseMasterFeasible scenarios xStar ηStar →
        P.ccgWorstCaseLB scenarios = P.c ⬝ᵥ xStar + ηStar →
        P.worstCaseRecourse xStar = P.recourseVal xStar (seq ⟨r, hr⟩) →
        BddBelow ((fun p : (ιx → ℝ) × ℝ ↦ P.c ⬝ᵥ p.1 + p.2) ''
          {p | P.CCGWorstCaseMasterFeasible scenarios p.1 p.2}) →
        P.ccgWorstCaseLB (Fin.snoc scenarios (seq ⟨r, hr⟩)) = P.ccgWorstCaseLB scenarios ∧
          P.ccgWorstCaseLB scenarios = P.roOptVal ∧
          P.roOptVal = P.roObjective xStar := by
  classical
  have hfin : U.stackedVertexSet.Finite := U.finite_stackedVertexSet
  let Vfin : Finset (Fin N × ιv → ℝ) := hfin.toFinset
  have hcard : Vfin.card = (U.stackedVertexSet).ncard := by
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hmaps : ∀ m ∈ (Finset.univ : Finset (Fin ((U.stackedVertexSet).ncard + 1))),
      seq m ∈ Vfin := fun m _ ↦ hfin.mem_toFinset.mpr (hseq_vert m)
  have hcard_lt :
      Vfin.card < (Finset.univ : Finset (Fin ((U.stackedVertexSet).ncard + 1))).card := by
    simp [hcard]
  obtain ⟨m₁, _, m₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hlt_or : m₁ < m₂ ∨ m₂ < m₁ := lt_or_gt_of_ne hne
  have hex_pair : ∃ a b : Fin ((U.stackedVertexSet).ncard + 1), a < b ∧ seq a = seq b := by
    rcases hlt_or with h12 | h21
    · exact ⟨m₁, m₂, h12, heq⟩
    · exact ⟨m₂, m₁, h21, heq.symm⟩
  obtain ⟨a, b, hab, hseq_ab⟩ := hex_pair
  refine ⟨b.1, b.2, ?_, ?_⟩
  · exact ⟨⟨a.1, hab⟩, hseq_ab⟩
  · intro xStar ηStar hmpStar hLB_eq hvStar_val hbdd_mp
    let scenarios : Fin b.1 → (Fin N × ιv → ℝ) := fun j ↦ seq ⟨j.1, Nat.lt_trans j.2 b.2⟩
    have hscen_V : ∀ j : Fin b.1, scenarios j ∈ P.V := fun j ↦
      hV ▸ U.stackedVertexSet_subset_miUncertaintySet (hseq_vert ⟨j.1, Nat.lt_trans j.2 b.2⟩)
    have hbdd_V : ∀ x, P.FirstStageFeasible x → BddAbove ((fun v ↦ P.recourseVal x v) '' P.V) :=
      fun x hx ↦ P.bddAbove_recourseVal_miUncertaintySet U hU hV hx hrc hdual
    have hvStar_mem : seq b ∈ Set.range scenarios := ⟨⟨a.1, hab⟩, hseq_ab⟩
    exact P.ccgWorstCase_exact_of_mem_range hscen_V hne_x hrc hdual hbdd_V hbdd_mp hbdd_ro
      hmpStar hLB_eq hvStar_val hvStar_mem

end TwoStageLinearRO

end CCGAlgorithmAndTheorem1

end Papers.arxiv_2502_11867
