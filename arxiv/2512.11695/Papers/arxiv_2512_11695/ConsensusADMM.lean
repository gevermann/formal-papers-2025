module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Convergence
public import Papers.arxiv_2512_11695.ConsensusSaddlePoint
public import Papers.arxiv_2512_11695.ProximalData
public import Papers.arxiv_2512_11695.Regularization

import Papers.arxiv_2512_11695.AdamGlobalUpdate

/-!
# Consensus ADMM Trajectories and Convergence for PIV Refinement

End-to-end formalization of the Particle Image Velocimetry (PIV) refinement consensus ADMM
algorithm from *Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid
Control* (`arXiv:2512.11695v3`), bridging the ADMM `z`-subproblem equivalence and exact global
solver, initialization and infinite-horizon exact/Adam trajectories, inner-loop Adam gradient and
step bounds, and ergodic $O(1/K_1)$ exact and inexact ADMM convergence rates (including actual Adam
`z`-iterate Lagrangian, residual, and objective-value bounds) under standard Lean axioms. Follows
the sequential Gauss–Seidel update order in `\label{algo:consensus_admm}` using `x (k + 1)` inside
the `z`-update.

## Main declarations

- **Global-update equivalence & exact solver**:
  `Papers.arxiv_2512_11695.convex_epigraph_pivReg`,
  `Papers.arxiv_2512_11695.isAdmmZMin_pivReg_iff`,
  `Papers.arxiv_2512_11695.isAdmmZMin_pivReg_scaled_iff`,
  `Papers.arxiv_2512_11695.isAdmmZMin_pivReg_scaled_iff_grad_eq_zero`,
  `Papers.arxiv_2512_11695.existsUnique_isAdmmZMin_pivReg`,
  `Papers.arxiv_2512_11695.exactGlobalUpdate`,
  `Papers.arxiv_2512_11695.exactGlobalUpdate_spec`,
  `Papers.arxiv_2512_11695.isMinOn_globalUpdateObj_iff_eq_exactGlobalUpdate`.
- **Initialization, dual scaling, and trajectories**:
  `Papers.arxiv_2512_11695.consensusAdmmInitZ`,
  `Papers.arxiv_2512_11695.consensusAdmmInitD`,
  `Papers.arxiv_2512_11695.sum_consensusAdmmInitD_eq_zero`,
  `Papers.arxiv_2512_11695.scaledDualUpdate_iff_admmDualUpdate`,
  `Papers.arxiv_2512_11695.IsConsensusAdmmExactTraj`,
  `Papers.arxiv_2512_11695.IsConsensusAdmmExactTraj.isInexactAdmmTraj`,
  `Papers.arxiv_2512_11695.IsConsensusAdmmAdamTraj`,
  `Papers.arxiv_2512_11695.consensusAdmmAdamRefZ`,
  `Papers.arxiv_2512_11695.IsConsensusAdmmAdamTraj.isInexactAdmmTraj`,
  `Papers.arxiv_2512_11695.IsConsensusAdmmAdamTraj.norm_z_sub_ref_le_of_grad`,
  `Papers.arxiv_2512_11695.IsConsensusAdmmAdamTraj.norm_z_succ_sub_le`,
  `Papers.arxiv_2512_11695.exists_consensusAdmmExactTraj_l1`,
  `Papers.arxiv_2512_11695.exists_consensusAdmmExactTraj_l2`,
  `Papers.arxiv_2512_11695.exists_consensusAdmmExactTraj_huber`,
  `Papers.arxiv_2512_11695.exists_consensusAdmmAdamTraj_l1`,
  `Papers.arxiv_2512_11695.exists_consensusAdmmAdamTraj_l2`,
  `Papers.arxiv_2512_11695.exists_consensusAdmmAdamTraj_huber`.
- **Convergence rates & witness**:
  `Papers.arxiv_2512_11695.consensusAdmm_exact_ergodic_rate`,
  `Papers.arxiv_2512_11695.consensusAdmm_exact_ergodic_rate_of_coercive`,
  `Papers.arxiv_2512_11695.consensusAdmm_adam_bounded_rate`,
  `Papers.arxiv_2512_11695.consensusAdmm_adam_summable_rate`,
  `Papers.arxiv_2512_11695.consensusAdmm_fin2_nondegenerate_witness`.

## Source correspondence

Anchored to `sections/method.tex` (`arXiv:2512.11695v3`):

- `sections/method.tex` (`\label{sec:method}`, L23--73):
  `isAdmmZMin_pivReg_iff`, `isAdmmZMin_pivReg_scaled_iff`,
  `isAdmmZMin_pivReg_scaled_iff_grad_eq_zero`, `scaledDualUpdate_iff_admmDualUpdate`.
- `sections/method.tex` (`\label{algo:consensus_admm}`, L76--95; `\label{algo:global_update}`,
  L173--192): `consensusAdmmInitZ`, `consensusAdmmInitD`, `IsConsensusAdmmExactTraj`,
  `IsConsensusAdmmAdamTraj`, `consensusAdmmAdamRefZ`,
  `IsConsensusAdmmAdamTraj.norm_z_sub_ref_le_of_grad`,
  `IsConsensusAdmmAdamTraj.norm_z_succ_sub_le`, `exactGlobalUpdate`,
  `consensusAdmm_exact_ergodic_rate`, `consensusAdmm_adam_bounded_rate`,
  `consensusAdmm_adam_summable_rate`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### 1. ADMM `z`-subproblem equivalence and exact global solver -/

section ZSubproblem

/-- Convexity of the real epigraph of `(pivReg lamS lamAcc lamDiv K · : EReal)` whenever
`λ_s, λ_acc, λ_div ≥ 0`. -/
theorem convex_epigraph_pivReg {H W : ℕ} {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    Convex ℝ {p : FlowField (Grid H W) × ℝ |
      (pivReg lamS lamAcc lamDiv K p.1 : EReal) ≤ (p.2 : EReal)} :=
  fun p hp q hq a b ha hb hab ↦ by
  rw [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := (convexOn_pivReg H W hS hAcc hDiv K).2 (Set.mem_univ p.1) (Set.mem_univ q.1)
    ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hconv ⊢
  nlinarith

private lemma admmZObj_pivReg_eq {N H W : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (x lam : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (u : FlowField (Grid H W)) :
    pivReg lamS lamAcc lamDiv K u + (⟪lam, negConsensusMap N (Grid H W) u⟫_ℝ +
          (ρ / 2) * ‖(ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))) x +
              negConsensusMap N (Grid H W) u - 0‖ ^ 2) =
      globalUpdateObj N ρ lamS lamAcc lamDiv K ((N : ℝ)⁻¹ • ∑ j : Fin N, (x j + ρ⁻¹ • lam j)) u +
        ((ρ / 2) * ∑ j : Fin N,
          ‖(x j + ρ⁻¹ • lam j) - (N : ℝ)⁻¹ • ∑ i : Fin N, (x i + ρ⁻¹ • lam i)‖ ^ 2 -
          ∑ j : Fin N, (⟪lam j, x j⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lam j‖ ^ 2)) := by
  have hinner : ⟪lam, negConsensusMap N (Grid H W) u⟫_ℝ = ∑ j : Fin N, -⟪lam j, u⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [negConsensusMap_apply, inner_neg_right]
  have hnorm : ‖(ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))) x +
      negConsensusMap N (Grid H W) u - 0‖ ^ 2 = ∑ j : Fin N, ‖x j - u‖ ^ 2 := by
    rw [ContinuousLinearMap.id_apply, sub_zero, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (x + negConsensusMap N (Grid H W) u) j = x j - u by
        rw [PiLp.add_apply, negConsensusMap_apply, sub_eq_add_neg]]
  have hcomp : ∀ j : Fin N, (ρ / 2) * ‖u - x j - ρ⁻¹ • lam j‖ ^ 2 =
      (ρ / 2) * ‖x j - u‖ ^ 2 + (-⟪lam j, u⟫_ℝ) +
        (⟪lam j, x j⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lam j‖ ^ 2) := fun j ↦ by
    rw [show u - x j - ρ⁻¹ • lam j = -(x j - u) - ρ⁻¹ • lam j by abel, norm_sub_sq_real, norm_neg,
      inner_neg_left, real_inner_smul_right, inner_sub_left, real_inner_comm (x j) (lam j),
      real_inner_comm u (lam j)]
    field_simp [hρ.ne']; ring
  have hsum_eq := globalUpdateObj_sum_eq hN ρ lamS lamAcc lamDiv K x (fun j ↦ ρ⁻¹ • lam j) u
  dsimp only at hsum_eq; rw [hinner, hnorm]
  have hsum_comp : (ρ / 2) * ∑ j : Fin N, ‖u - x j - ρ⁻¹ • lam j‖ ^ 2 =
      ∑ j : Fin N, (-⟪lam j, u⟫_ℝ) + (ρ / 2) * ∑ j : Fin N, ‖x j - u‖ ^ 2 +
        ∑ j : Fin N, (⟪lam j, x j⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lam j‖ ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ j : Fin N, (ρ / 2) * ‖u - x j - ρ⁻¹ • lam j‖ ^ 2
        = ∑ j : Fin N, ((ρ / 2) * ‖x j - u‖ ^ 2 + (-⟪lam j, u⟫_ℝ) +
            (⟪lam j, x j⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lam j‖ ^ 2)) :=
          Finset.sum_congr rfl fun j _ ↦ hcomp j
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]; ring
  linarith

/-- Equivalence between `ADMM.IsAdmmZMin` for `pivReg` and global minimization of
`globalUpdateObj` at the empirical target `N⁻¹ • ∑ j, (x j + ρ⁻¹ • lam j)` for `0 < N` and
`0 < ρ`. -/
theorem isAdmmZMin_pivReg_iff {N H W : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (x lam : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : FlowField (Grid H W)) :
    ADMM.IsAdmmZMin (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal))
        (ContinuousLinearMap.id ℝ _) (negConsensusMap N (Grid H W)) 0 ρ x lam z ↔
      IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K
        ((N : ℝ)⁻¹ • ∑ j : Fin N, (x j + ρ⁻¹ • lam j))) Set.univ z := by
  rw [ADMM.isAdmmZMin_iff]
  refine ⟨fun hmin w _ ↦ ?_, fun hmin w ↦ ?_⟩
  · have hle := hmin w
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      admmZObj_pivReg_eq hN hρ lamS lamAcc lamDiv K x lam z,
      admmZObj_pivReg_eq hN hρ lamS lamAcc lamDiv K x lam w] at hle
    change globalUpdateObj N ρ lamS lamAcc lamDiv K _ z ≤
      globalUpdateObj N ρ lamS lamAcc lamDiv K _ w
    linarith
  · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      admmZObj_pivReg_eq hN hρ lamS lamAcc lamDiv K x lam z,
      admmZObj_pivReg_eq hN hρ lamS lamAcc lamDiv K x lam w]
    have hw : globalUpdateObj N ρ lamS lamAcc lamDiv K _ z ≤
      globalUpdateObj N ρ lamS lamAcc lamDiv K _ w := hmin (Set.mem_univ w)
    linarith

/-- Scaled-dual (`lam = ρ • d`) characterization of `ADMM.IsAdmmZMin` for `pivReg` via
`globalUpdateObj` at target `N⁻¹ • ∑ j, (x j + d j)`. -/
theorem isAdmmZMin_pivReg_scaled_iff {N H W : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (x d : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : FlowField (Grid H W)) :
    ADMM.IsAdmmZMin (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal))
        (ContinuousLinearMap.id ℝ _) (negConsensusMap N (Grid H W)) 0 ρ x (ρ • d) z ↔
      IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K
        ((N : ℝ)⁻¹ • ∑ j : Fin N, (x j + d j))) Set.univ z := by
  rw [isAdmmZMin_pivReg_iff hN hρ]
  have hsum : ∑ j : Fin N, (x j + ρ⁻¹ • (ρ • d) j) = ∑ j : Fin N, (x j + d j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hsm : (ρ • d) j = ρ • d j := rfl
      rw [hsm, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [hsum]

/-- Scaled-dual first-order optimality characterization of `ADMM.IsAdmmZMin` for `pivReg` via
vanishing of `globalUpdateGrad`. -/
theorem isAdmmZMin_pivReg_scaled_iff_grad_eq_zero {N H W : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (x d : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (z : FlowField (Grid H W)) :
    ADMM.IsAdmmZMin (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal))
        (ContinuousLinearMap.id ℝ _) (negConsensusMap N (Grid H W)) 0 ρ x (ρ • d) z ↔
      globalUpdateGrad N ρ lamS lamAcc lamDiv K ((N : ℝ)⁻¹ • ∑ j : Fin N, (x j + d j)) z = 0 := by
  rw [isAdmmZMin_pivReg_scaled_iff hN hρ, isMinOn_globalUpdateObj_iff_grad_eq_zero N hρ.le hS
    hAcc hDiv]

/-- Existence and uniqueness of the ADMM `z`-subproblem minimizer for `pivReg` whenever `0 < N`,
`0 < ρ`, and `λ_s, λ_acc, λ_div ≥ 0`. -/
theorem existsUnique_isAdmmZMin_pivReg {N H W : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (x lam : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) :
    ∃! z : FlowField (Grid H W), ADMM.IsAdmmZMin (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal))
        (ContinuousLinearMap.id ℝ _) (negConsensusMap N (Grid H W)) 0 ρ x lam z := by
  simp_rw [isAdmmZMin_pivReg_iff hN hρ]
  exact existsUnique_isMinOn_globalUpdateObj hN hρ hS hAcc hDiv K _

/-- Canonical exact global-update solver selecting the unique global minimizer of
`globalUpdateObj N ρ lamS lamAcc lamDiv K target` (`0 < N`, `0 < ρ`, `λ_s, λ_acc, λ_div ≥ 0`). -/
noncomputable def exactGlobalUpdate {H W N : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (target : FlowField (Grid H W)) : FlowField (Grid H W) :=
  Classical.choose (existsUnique_isMinOn_globalUpdateObj hN hρ hS hAcc hDiv K target).exists

/-- Definitional unfolding of `exactGlobalUpdate`. -/
theorem exactGlobalUpdate_def {H W N : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (target : FlowField (Grid H W)) : exactGlobalUpdate hN hρ hS hAcc hDiv K target =
      Classical.choose (existsUnique_isMinOn_globalUpdateObj hN hρ hS hAcc hDiv K target).exists :=
  by rfl

/-- `exactGlobalUpdate` minimizes `globalUpdateObj` globally on `Set.univ`. -/
theorem exactGlobalUpdate_spec {H W N : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (target : FlowField (Grid H W)) :
    IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K target) Set.univ
      (exactGlobalUpdate hN hρ hS hAcc hDiv K target) :=
  Classical.choose_spec
    (existsUnique_isMinOn_globalUpdateObj hN hρ hS hAcc hDiv K target).exists

/-- Characterization of global optimality for `globalUpdateObj` via equality with
`exactGlobalUpdate`. -/
theorem isMinOn_globalUpdateObj_iff_eq_exactGlobalUpdate {H W N : ℕ} (hN : 0 < N)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) :
    IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K target) Set.univ z ↔
      z = exactGlobalUpdate hN hρ hS hAcc hDiv K target :=
  ⟨fun hz ↦ (existsUnique_isMinOn_globalUpdateObj hN hρ hS hAcc hDiv K target).unique hz
      (exactGlobalUpdate_spec hN hρ hS hAcc hDiv K target),
   fun h ↦ h ▸ exactGlobalUpdate_spec hN hρ hS hAcc hDiv K target⟩

end ZSubproblem

/-! ### 2. Algorithm initialization, dual scaling, and trajectory existence -/

section ConsensusTrajectories

/-- Consensus ADMM initialization of the consensus flow field `z[0] = N⁻¹ • ∑ i, uHat i`. -/
noncomputable def consensusAdmmInitZ {N : ℕ} {Ω : Type*} (uHat : Fin N → FlowField Ω) :
    FlowField Ω := (N : ℝ)⁻¹ • ∑ i : Fin N, uHat i

/-- Definitional unfolding of `consensusAdmmInitZ`. -/
theorem consensusAdmmInitZ_def {N : ℕ} {Ω : Type*} (uHat : Fin N → FlowField Ω) :
    consensusAdmmInitZ uHat = (N : ℝ)⁻¹ • ∑ i : Fin N, uHat i := by rfl

/-- Consensus ADMM initialization of the scaled dual multipliers
`d[0] = WithLp.toLp 2 (fun i ↦ uHat i - consensusAdmmInitZ uHat)`. -/
noncomputable def consensusAdmmInitD {N : ℕ} {Ω : Type*} (uHat : Fin N → FlowField Ω) :
    PiLp 2 (fun _ : Fin N ↦ FlowField Ω) := WithLp.toLp 2 fun i ↦ uHat i - consensusAdmmInitZ uHat

/-- Definitional unfolding of `consensusAdmmInitD`. -/
theorem consensusAdmmInitD_def {N : ℕ} {Ω : Type*} (uHat : Fin N → FlowField Ω) :
    consensusAdmmInitD uHat = WithLp.toLp 2 fun i ↦ uHat i - consensusAdmmInitZ uHat := by rfl

/-- Coordinate evaluation of `consensusAdmmInitD`. -/
@[grind =]
theorem consensusAdmmInitD_apply {N : ℕ} {Ω : Type*} (uHat : Fin N → FlowField Ω) (i : Fin N) :
    consensusAdmmInitD uHat i = uHat i - consensusAdmmInitZ uHat := by rfl

/-- The initial scaled dual variables `consensusAdmmInitD uHat` sum to zero whenever `0 < N`. -/
theorem sum_consensusAdmmInitD_eq_zero {N : ℕ} (hN : 0 < N) {Ω : Type*}
    (uHat : Fin N → FlowField Ω) : ∑ i : Fin N, consensusAdmmInitD uHat i = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [consensusAdmmInitD_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N]
  rw [consensusAdmmInitZ_def, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]

/-- Equivalence between the unscaled `ADMM.admmDualUpdate` of `ρ • d` and the scaled dual
update `d' i = d i + (x i - z)` for `ρ ≠ 0`. -/
theorem scaledDualUpdate_iff_admmDualUpdate {N : ℕ} {Ω : Type*} [Fintype Ω] {ρ : ℝ}
    (hρ : ρ ≠ 0) (x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) (z : FlowField Ω)
    (d d' : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ρ • d' = ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ _) (negConsensusMap N Ω) 0 ρ x z
        (ρ • d) ↔ ∀ i : Fin N, d' i = d i + (x i - z) := by
  rw [ADMM.admmDualUpdate_def, ContinuousLinearMap.id_apply, sub_zero, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hsm1 : (ρ • d') i = ρ • d' i := rfl
  have hsm2 : (ρ • d + ρ • (x + negConsensusMap N Ω z)) i = ρ • (d i + (x i - z)) := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.add_apply, negConsensusMap_apply,
      ← smul_add, sub_eq_add_neg]
  rw [hsm1, hsm2, smul_right_inj hρ]

/-- Trajectory predicate for exact consensus ADMM matching the paper initialization and exact
local `x`-updates, global `z`-updates, and scaled dual updates. -/
def IsConsensusAdmmExactTraj {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ) (φ : ℝ → ℝ)
    (uHat : Fin N → FlowField (Grid H W)) (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
    (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) : Prop :=
  z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
    ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
        (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
      IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K
        (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i)))
        Set.univ (z (k + 1)) ∧
      ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1))

/-- Definitional unfolding of `IsConsensusAdmmExactTraj`. -/
theorem isConsensusAdmmExactTraj_def {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ) (φ : ℝ → ℝ)
    (uHat : Fin N → FlowField (Grid H W)) (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
    (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) :
    IsConsensusAdmmExactTraj w φ uHat ρ lamS lamAcc lamDiv K x z d ↔
      z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
        ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
            (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
          IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K
            (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i)))
            Set.univ (z (k + 1)) ∧
          ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1)) := by rfl

/-- Logical characterization of `IsConsensusAdmmExactTraj`. -/
@[grind =]
theorem isConsensusAdmmExactTraj_iff {N H W : ℕ} {w : Fin N → Fin 2 × Grid H W → ℝ} {φ : ℝ → ℝ}
    {uHat : Fin N → FlowField (Grid H W)} {ρ lamS lamAcc lamDiv : ℝ} {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} :
    IsConsensusAdmmExactTraj w φ uHat ρ lamS lamAcc lamDiv K x z d ↔
      z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
        ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
            (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
          IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K
            (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i)))
            Set.univ (z (k + 1)) ∧
          ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1)) := by rfl

/-- Every exact consensus ADMM trajectory embeds as a zero-perturbation `ADMM.IsInexactAdmmTraj`
with unscaled duals `k ↦ ρ • d k`. -/
theorem IsConsensusAdmmExactTraj.isInexactAdmmTraj {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} {φ : ℝ → ℝ} {uHat : Fin N → FlowField (Grid H W)}
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmExactTraj w φ uHat ρ lamS lamAcc lamDiv K x z d) :
    ADMM.IsInexactAdmmTraj (dataTermSum w φ uHat)
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 ρ x z z (fun _ ↦ 0) (fun k ↦ ρ • d k) := by
  intro k; obtain ⟨hxk, hzk, hdk⟩ := htraj.2.2.2 k
  refine ⟨hxk, ?_, (scaledDualUpdate_iff_admmDualUpdate hρ.ne' _ _ _ _).mpr hdk⟩
  rw [ADMM.isInexactZUpdate_zero_err]; refine ⟨?_, rfl⟩
  rw [isAdmmZMin_pivReg_scaled_iff hN hρ, Finset.sum_add_distrib, smul_add]; exact hzk

/-- Trajectory predicate for consensus ADMM with an inner `K₂`-step Adam global update of
learning rate `η`. -/
def IsConsensusAdmmAdamTraj {N H W : ℕ} (η : ℝ) (K₂ : ℕ) (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (z : ℕ → FlowField (Grid H W)) (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) :
    Prop :=
  z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
    ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
        (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
      z (k + 1) = globalUpdateAdam η N ρ lamS lamAcc lamDiv K
        ((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i) (z k) K₂ ∧
      ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1))

/-- Definitional unfolding of `IsConsensusAdmmAdamTraj`. -/
theorem isConsensusAdmmAdamTraj_def {N H W : ℕ} (η : ℝ) (K₂ : ℕ)
    (w : Fin N → Fin 2 × Grid H W → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W))
    (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
    (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) :
    IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d ↔
      z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
        ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
            (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
          z (k + 1) = globalUpdateAdam η N ρ lamS lamAcc lamDiv K
            ((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i) (z k) K₂ ∧
          ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1)) := by rfl

/-- Logical characterization of `IsConsensusAdmmAdamTraj`. -/
@[grind =]
theorem isConsensusAdmmAdamTraj_iff {N H W : ℕ} {η : ℝ} {K₂ : ℕ}
    {w : Fin N → Fin 2 × Grid H W → ℝ} {φ : ℝ → ℝ} {uHat : Fin N → FlowField (Grid H W)}
    {ρ lamS lamAcc lamDiv : ℝ} {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} :
    IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d ↔
      z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
        ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
            (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
          z (k + 1) = globalUpdateAdam η N ρ lamS lamAcc lamDiv K
            ((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i) (z k) K₂ ∧
          ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1)) := by rfl

/-- Exact `z`-subproblem reference sequence associated with an Adam consensus ADMM trajectory,
mapping `k + 1` to `exactGlobalUpdate` at `(x (k + 1), d k)`. -/
noncomputable def consensusAdmmAdamRefZ {N H W : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (x d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) :
    ℕ → FlowField (Grid H W)
  | 0 => 0
  | k + 1 => exactGlobalUpdate hN hρ hS hAcc hDiv K
      (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i))

/-- Definitional unfolding of `consensusAdmmAdamRefZ`. -/
theorem consensusAdmmAdamRefZ_def {N H W : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (x d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (k : ℕ) :
    consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d k = match k with
      | 0 => 0
      | m + 1 => exactGlobalUpdate hN hρ hS hAcc hDiv K
          (((N : ℝ)⁻¹ • ∑ i : Fin N, x (m + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d m i)) := by
  cases k <;> rfl

/-- Initial value of `consensusAdmmAdamRefZ` at `0`. -/
@[simp, grind =]
theorem consensusAdmmAdamRefZ_zero {N H W : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (x d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) :
    consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d 0 = 0 := by rfl

/-- Step value of `consensusAdmmAdamRefZ` at `k + 1`. -/
@[simp, grind =]
theorem consensusAdmmAdamRefZ_succ {N H W : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (x d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (k : ℕ) :
    consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1) = exactGlobalUpdate hN hρ hS hAcc hDiv K
      (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i)) := by rfl

/-- Every Adam consensus ADMM trajectory embeds as an `ADMM.IsInexactAdmmTraj` relative to
`zTilde := consensusAdmmAdamRefZ ...` and `e := fun k ↦ z k - zTilde k`. -/
theorem IsConsensusAdmmAdamTraj.isInexactAdmmTraj {N H W : ℕ} (hN : 0 < N) {η : ℝ} {K₂ : ℕ}
    {w : Fin N → Fin 2 × Grid H W → ℝ} {φ : ℝ → ℝ} {uHat : Fin N → FlowField (Grid H W)}
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d) :
    let zTilde := consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d
    ADMM.IsInexactAdmmTraj (dataTermSum w φ uHat)
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 ρ x zTilde z (fun k ↦ z k - zTilde k)
      (fun k ↦ ρ • d k) := by
  intro zTilde k; obtain ⟨hxk, _, hdk⟩ := htraj.2.2.2 k
  refine ⟨hxk, ?_, (scaledDualUpdate_iff_admmDualUpdate hρ.ne' _ _ _ _).mpr hdk⟩
  rw [ADMM.isInexactZUpdate_iff]
  refine ⟨?_, by rw [add_comm (zTilde (k + 1)), sub_add_cancel]⟩
  rw [isAdmmZMin_pivReg_scaled_iff hN hρ, Finset.sum_add_distrib, smul_add]
  exact exactGlobalUpdate_spec hN hρ hS hAcc hDiv K _

/-- Strong-convexity residual bound along an Adam consensus ADMM trajectory: the distance from
`z (k + 1)` to the exact subproblem minimizer `consensusAdmmAdamRefZ ... (k + 1)` satisfies
`(N * ρ) * ‖z (k + 1) - zTilde (k + 1)‖ ≤ ‖globalUpdateGrad ... (z (k + 1))‖`. -/
theorem IsConsensusAdmmAdamTraj.norm_z_sub_ref_le_of_grad {N H W : ℕ} (hN : 0 < N) {η : ℝ}
    {K₂ : ℕ} {w : Fin N → Fin 2 × Grid H W → ℝ} {φ : ℝ → ℝ}
    {uHat : Fin N → FlowField (Grid H W)} {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d) (k : ℕ) :
    ((N : ℝ) * ρ) * ‖z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1)‖ ≤
      ‖globalUpdateGrad N ρ lamS lamAcc lamDiv K
        (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i))
        (z (k + 1))‖ := by
  have hz := (htraj.2.2.2 k).2.1
  rw [hz, consensusAdmmAdamRefZ_succ]
  exact norm_globalUpdateAdam_sub_exact_le_of_grad hN hρ hS hAcc hDiv K _ _ (z k) _
    (exactGlobalUpdate_spec hN hρ hS hAcc hDiv K _) η K₂

/-- Unconditional per-iteration Adam `z`-step displacement bound along an Adam consensus ADMM
trajectory whenever `0 < η`: `‖z (k + 1) - z k‖ ≤ 73 * √(2 * W * H) * K₂ * η`. -/
theorem IsConsensusAdmmAdamTraj.norm_z_succ_sub_le {N H W : ℕ} {η : ℝ} (hη : 0 < η) {K₂ : ℕ}
    {w : Fin N → Fin 2 × Grid H W → ℝ} {φ : ℝ → ℝ} {uHat : Fin N → FlowField (Grid H W)}
    {ρ lamS lamAcc lamDiv : ℝ} {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d) (k : ℕ) :
    ‖z (k + 1) - z k‖ ≤ 73 * Real.sqrt (2 * (W * H : ℕ)) * (K₂ : ℝ) * η := by
  rw [(htraj.2.2.2 k).2.1]
  exact norm_globalUpdateAdam_sub_le hη N ρ lamS lamAcc lamDiv K _ _ (z k) K₂

private lemma exists_consensusAdmmTraj_of_stepX {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (ρ : ℝ)
    (stepX : FlowField (Grid H W) → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) →
      PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (hstepX : ∀ zk dk, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 ρ zk (ρ • dk) (stepX zk dk))
    (stepZ : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) →
      PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) → FlowField (Grid H W) → FlowField (Grid H W)) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      z 0 = consensusAdmmInitZ uHat ∧ x 0 = WithLp.toLp 2 uHat ∧ d 0 = consensusAdmmInitD uHat ∧
        ∀ k : ℕ, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
            (negConsensusMap N (Grid H W)) 0 ρ (z k) (ρ • d k) (x (k + 1)) ∧
          z (k + 1) = stepZ (x (k + 1)) (d k) (z k) ∧
          ∀ i : Fin N, d (k + 1) i = d k i + (x (k + 1) i - z (k + 1)) := by
  let step : (PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) × FlowField (Grid H W) ×
      PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) → _ := fun s ↦
    let x' := stepX s.2.1 s.2.2; let z' := stepZ x' s.2.2 s.2.1
    (x', z', WithLp.toLp 2 fun i ↦ s.2.2 i + (x' i - z'))
  let state : ℕ → _ := fun k ↦
    step^[k] (WithLp.toLp 2 uHat, consensusAdmmInitZ uHat, consensusAdmmInitD uHat)
  refine ⟨fun k ↦ (state k).1, fun k ↦ (state k).2.1, fun k ↦ (state k).2.2,
    rfl, rfl, rfl, fun k ↦ ?_⟩
  have hs : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k _
  have hx : (state (k + 1)).1 = stepX (state k).2.1 (state k).2.2 := by rw [hs]
  have hz : (state (k + 1)).2.1 = stepZ (state (k + 1)).1 (state k).2.2 (state k).2.1 := by
    rw [hx, hs]
  have hd : ∀ i : Fin N, (state (k + 1)).2.2 i =
      (state k).2.2 i + ((state (k + 1)).1 i - (state (k + 1)).2.1) := fun i ↦ by rw [hz, hx, hs]
  refine ⟨?_, hz, hd⟩; dsimp only; rw [hx]; exact hstepX (state k).2.1 (state k).2.2

private lemma exists_consensusAdmmExactTraj_of_stepX {N H W : ℕ} (hN : 0 < N)
    (w : Fin N → Fin 2 × Grid H W → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W))
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (stepX : FlowField (Grid H W) → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) →
      PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (hstepX : ∀ zk dk, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 ρ zk (ρ • dk) (stepX zk dk)) :
    ∃ x z d, IsConsensusAdmmExactTraj w φ uHat ρ lamS lamAcc lamDiv K x z d :=
  let ⟨x, z, d, hz0, hx0, hd0, hstep⟩ := exists_consensusAdmmTraj_of_stepX w φ uHat ρ stepX
    hstepX (fun x' dk _ ↦ exactGlobalUpdate hN hρ hS hAcc hDiv K
      (((N : ℝ)⁻¹ • ∑ i : Fin N, x' i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, dk i)))
  ⟨x, z, d, hz0, hx0, hd0, fun k ↦
    let ⟨hxk, hzk, hdk⟩ := hstep k; ⟨hxk, hzk ▸ exactGlobalUpdate_spec hN hρ hS hAcc hDiv K _, hdk⟩⟩

private lemma exists_consensusAdmmAdamTraj_of_stepX {N H W : ℕ} (η : ℝ) (K₂ : ℕ)
    (w : Fin N → Fin 2 × Grid H W → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W))
    (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (stepX : FlowField (Grid H W) → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) →
      PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (hstepX : ∀ zk dk, ADMM.IsAdmmXMin (dataTermSum w φ uHat) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 ρ zk (ρ • dk) (stepX zk dk)) :
    ∃ x z d, IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmTraj_of_stepX w φ uHat ρ stepX hstepX
    (fun x' dk zk ↦ globalUpdateAdam η N ρ lamS lamAcc lamDiv K
      ((N : ℝ)⁻¹ • ∑ i : Fin N, x' i) ((N : ℝ)⁻¹ • ∑ i : Fin N, dk i) zk K₂)

/-- Constructive infinite-horizon trajectory existence for exact consensus ADMM with `ℓ₁` loss. -/
theorem exists_consensusAdmmExactTraj_l1 {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W)) {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsConsensusAdmmExactTraj w abs uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmExactTraj_of_stepX hN w abs uHat hρ hS hAcc hDiv K
    (fun zk dk ↦ WithLp.toLp 2 fun i ↦ l1DataProx (w i) ρ (uHat i) (zk - dk i))
    (fun zk dk ↦ (isAdmmXMin_dataTermSum_l1_scaled_iff hw uHat hρ zk dk _).mpr fun _ ↦ rfl)

/-- Constructive infinite-horizon trajectory existence for exact consensus ADMM with `ℓ₂` loss. -/
theorem exists_consensusAdmmExactTraj_l2 {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W)) {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsConsensusAdmmExactTraj w sqLoss uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmExactTraj_of_stepX hN w sqLoss uHat hρ hS hAcc hDiv K
    (fun zk dk ↦ WithLp.toLp 2 fun i ↦ l2DataProx (w i) ρ (uHat i) (zk - dk i))
    (fun zk dk ↦ (isAdmmXMin_dataTermSum_l2_scaled_iff hw uHat hρ zk dk _).mpr fun _ ↦ rfl)

/-- Constructive infinite-horizon trajectory existence for exact consensus ADMM with Huber loss
(`δ ≥ 0`). -/
theorem exists_consensusAdmmExactTraj_huber {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W)) {ρ δ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsConsensusAdmmExactTraj w (Optimization.huber δ) uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmExactTraj_of_stepX hN w (Optimization.huber δ) uHat hρ hS hAcc hDiv K
    (fun zk dk ↦ WithLp.toLp 2 fun i ↦ huberDataProx (w i) ρ δ (uHat i) (zk - dk i))
    (fun zk dk ↦ (isAdmmXMin_dataTermSum_huber_scaled_iff hw uHat hρ hδ zk dk _).mpr fun _ ↦ rfl)

/-- Constructive infinite-horizon trajectory existence for Adam consensus ADMM with `ℓ₁` loss. -/
theorem exists_consensusAdmmAdamTraj_l1 {N H W : ℕ} (η : ℝ) (K₂ : ℕ)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W)) {ρ : ℝ} (hρ : 0 < ρ)
    (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsConsensusAdmmAdamTraj η K₂ w abs uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmAdamTraj_of_stepX η K₂ w abs uHat ρ lamS lamAcc lamDiv K
    (fun zk dk ↦ WithLp.toLp 2 fun i ↦ l1DataProx (w i) ρ (uHat i) (zk - dk i))
    (fun zk dk ↦ (isAdmmXMin_dataTermSum_l1_scaled_iff hw uHat hρ zk dk _).mpr fun _ ↦ rfl)

/-- Constructive infinite-horizon trajectory existence for Adam consensus ADMM with `ℓ₂` loss. -/
theorem exists_consensusAdmmAdamTraj_l2 {N H W : ℕ} (η : ℝ) (K₂ : ℕ)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W)) {ρ : ℝ} (hρ : 0 < ρ)
    (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsConsensusAdmmAdamTraj η K₂ w sqLoss uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmAdamTraj_of_stepX η K₂ w sqLoss uHat ρ lamS lamAcc lamDiv K
    (fun zk dk ↦ WithLp.toLp 2 fun i ↦ l2DataProx (w i) ρ (uHat i) (zk - dk i))
    (fun zk dk ↦ (isAdmmXMin_dataTermSum_l2_scaled_iff hw uHat hρ zk dk _).mpr fun _ ↦ rfl)

/-- Constructive infinite-horizon trajectory existence for Adam consensus ADMM with Huber loss
(`δ ≥ 0`). -/
theorem exists_consensusAdmmAdamTraj_huber {N H W : ℕ} (η : ℝ) (K₂ : ℕ)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (z : ℕ → FlowField (Grid H W))
      (d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsConsensusAdmmAdamTraj η K₂ w (Optimization.huber δ) uHat ρ lamS lamAcc lamDiv K x z d :=
  exists_consensusAdmmAdamTraj_of_stepX η K₂ w (Optimization.huber δ) uHat ρ lamS lamAcc lamDiv K
    (fun zk dk ↦ WithLp.toLp 2 fun i ↦ huberDataProx (w i) ρ δ (uHat i) (zk - dk i))
    (fun zk dk ↦ (isAdmmXMin_dataTermSum_huber_scaled_iff hw uHat hρ hδ zk dk _).mpr fun _ ↦ rfl)

end ConsensusTrajectories

/-! ### 3. Exact and inexact consensus ADMM ergodic convergence instantiations -/

section ConvergenceInstantiations

private lemma consensus_residual_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) (z : FlowField Ω) :
    (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω))) x +
        negConsensusMap N Ω z - 0 = x - consensusOp N Ω z := by
  ext i ℓ; simp [PiLp.add_apply, negConsensusMap_apply, consensusOp_apply, sub_eq_add_neg]

private lemma pivObj_star_eq {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ) (φ : ℝ → ℝ)
    (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    {xStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {zStar : FlowField (Grid H W)}
    {lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 xStar zStar lamStar) :
    dataTermSum w φ uHat xStar + pivReg lamS lamAcc lamDiv K zStar =
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar := by
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, 0, EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  have hxStar : xStar = consensusOp N (Grid H W) zStar := by
    have h0 := hpf.2.2.2.2
    rw [← sub_zero ((ContinuousLinearMap.id ℝ _) xStar + negConsensusMap N (Grid H W) zStar),
      consensus_residual_eq, sub_eq_zero] at h0
    exact h0
  rw [hxStar, pivRefinementObj_def]

private lemma consensus_D0_eq {N : ℕ} {Ω : Type*} [Fintype Ω] (ρ : ℝ)
    (z zStar : FlowField Ω) (d₀ lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    (1 / (2 * ρ)) * ‖ρ • d₀ - lamStar‖ ^ 2 + (ρ / 2) * ‖negConsensusMap N Ω (z - zStar)‖ ^ 2 =
      (1 / (2 * ρ)) * ‖ρ • d₀ - lamStar‖ ^ 2 + ((N : ℝ) * ρ / 2) * ‖z - zStar‖ ^ 2 := by
  rw [norm_sq_negConsensusMap_apply]; ring

private lemma consensus_D0Plus_eq {N : ℕ} {Ω : Type*} [Fintype Ω] (ρ : ℝ)
    (z zStar : FlowField Ω) (d₀ lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    (1 / (2 * ρ)) * (‖ρ • d₀ - lamStar‖ + 1) ^ 2 +
        (ρ / 2) * ‖negConsensusMap N Ω (z - zStar)‖ ^ 2 =
      (1 / (2 * ρ)) * (‖ρ • d₀ - lamStar‖ + 1) ^ 2 + ((N : ℝ) * ρ / 2) * ‖z - zStar‖ ^ 2 := by
  rw [norm_sq_negConsensusMap_apply]; ring

private lemma norm_ergodicAvg_sub_le {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (u v : ℕ → H) (K₁ : ℕ) :
    ‖ADMM.ergodicAvg u K₁ - ADMM.ergodicAvg v K₁‖ ≤
      (K₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range K₁, ‖u (k + 1) - v (k + 1)‖ := by
  rw [← ADMM.ergodicAvg_sub, ADMM.ergodicAvg_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private lemma actual_consensus_residual_le {N H W : ℕ}
    (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (z zTilde : ℕ → FlowField (Grid H W)) (K₁ : ℕ) {b₁ b₂ : ℝ}
    (hb₁ : ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)‖ ≤ b₁)
    (hb₂ : ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖ ≤ b₂) :
    ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
      b₁ + √(N : ℝ) * b₂ := by
  have htri : ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
      ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)‖ +
        ‖consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁)‖ := by
    rw [map_sub, show ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁) =
        (ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)) -
        (consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁) -
          consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)) by abel]
    exact norm_sub_le _ _
  have hCz : ‖consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁)‖ ≤
      √(N : ℝ) * b₂ := by
    rw [norm_consensusOp_apply]
    exact mul_le_mul_of_nonneg_left hb₂ (Real.sqrt_nonneg _)
  exact htri.trans (add_le_add hb₁ hCz)

/-- **Exact consensus ADMM $O(1/K_1)$ ergodic convergence**: given any `IsConsensusAdmmExactTraj`
and ADMM saddle point `(xStar, zStar, lamStar)`, the `K₁`-step ergodic averages satisfy $O(1/K_1)$
Lagrangian gap, consensus residual, and objective value gap bounds. -/
theorem consensusAdmm_exact_ergodic_rate {N H W : ℕ} (hN : 0 < N)
    (w : Fin N → Fin 2 × Grid H W → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField (Grid H W))
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmExactTraj w φ uHat ρ lamS lamAcc lamDiv K x z d)
    {xStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {zStar : FlowField (Grid H W)}
    {lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 xStar zStar lamStar) {K₁ : ℕ} (hK₁ : 0 < K₁) :
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • d 0 - lamStar‖ ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • d 0 - lamStar‖ + 1) ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let gap : ℝ := dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
      pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) +
      ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar
    (0 ≤ gap ∧ gap ≤ D₀ / (K₁ : ℝ)) ∧
      ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤ D₀Plus / (K₁ : ℝ) ∧
      |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg lamS lamAcc lamDiv K
          (ADMM.ergodicAvg z K₁) - pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) := by
  have hrate := ADMM.exact_admm_ergodic_rate hρ (convexOn_dataTermSum w hφ uHat)
    (convex_epigraph_pivReg hS hAcc hDiv K) (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
    (htraj.isInexactAdmmTraj hN hρ) (fun _ ↦ rfl) hsad hK₁
  have hobjStar := pivObj_star_eq w φ uHat lamS lamAcc lamDiv K hsad
  simpa only [EReal.toReal_coe, consensus_residual_eq, sub_sub, hobjStar,
    consensus_D0_eq ρ (z 0) zStar (d 0) lamStar,
    consensus_D0Plus_eq ρ (z 0) zStar (d 0) lamStar] using hrate.2

/-- **End-to-end exact consensus ADMM convergence under coercivity**: automatically establishes
existence of a primal minimizer `zStar` and ADMM saddle point `lamStar`, and concludes $O(1/K_1)$
ergodic convergence along any `IsConsensusAdmmExactTraj`. -/
theorem consensusAdmm_exact_ergodic_rate_of_coercive {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_coerc : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ φ t)
    (uHat : Fin N → FlowField (Grid H W)) {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmExactTraj w φ uHat ρ lamS lamAcc lamDiv K x z d) :
    ∃ (zStar : FlowField (Grid H W)) (lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsMinOn (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) Set.univ zStar ∧
        ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
          (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap N (Grid H W)) 0 (consensusOp N (Grid H W) zStar) zStar lamStar ∧
        ∀ {K₁ : ℕ}, 0 < K₁ →
          let D₀ : ℝ :=
            (1 / (2 * ρ)) * ‖ρ • d 0 - lamStar‖ ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
          let D₀Plus : ℝ :=
            (1 / (2 * ρ)) * (‖ρ • d 0 - lamStar‖ + 1) ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
          let gap : ℝ := dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
            pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) +
            ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
            pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar
          (0 ≤ gap ∧ gap ≤ D₀ / (K₁ : ℝ)) ∧
            ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
              D₀Plus / (K₁ : ℝ) ∧
            |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg lamS lamAcc lamDiv K
                (ADMM.ergodicAvg z K₁) - pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar| ≤
              (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) :=
  let ⟨zStar, lamStar, hzStar, hsad⟩ := exists_isAdmmSaddlePoint_pivRefinement_of_coercive
    hN hw hφ_cont hφ_conv hφ_coerc uHat hS hAcc hDiv K
  ⟨zStar, lamStar, hzStar, hsad, fun hK₁ ↦
    consensusAdmm_exact_ergodic_rate hN w hφ_conv uHat hρ hS hAcc hDiv htraj hsad hK₁⟩

private lemma abs_pivReg_sub_le {H W : ℕ} {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (z₁ z₂ : FlowField (Grid H W)) :
    |pivReg lamS lamAcc lamDiv K z₁ - pivReg lamS lamAcc lamDiv K z₂| ≤
      (3 / 2) * pivRegLip H W lamS lamAcc lamDiv K * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by
  set L : ℝ := pivRegLip H W lamS lamAcc lamDiv K
  set g : FlowField (Grid H W) → FlowField (Grid H W) := pivRegGrad lamS lamAcc lamDiv K
  have hsmooth := hasLipschitzGrad_pivReg H W hS hAcc hDiv K
  have hL : 0 ≤ L := hsmooth.nonneg
  have hle : ∀ u v : FlowField (Grid H W),
      pivReg lamS lamAcc lamDiv K u - pivReg lamS lamAcc lamDiv K v ≤
        (3 / 2) * L * (‖u‖ + ‖v‖) * ‖u - v‖ := fun u v ↦ by
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq v u
    have hg0 : g 0 = 0 := pivRegGrad_zero H W lamS lamAcc lamDiv K
    have hgv : ‖g v‖ ≤ L * ‖v‖ := by
      simpa [g, L, hg0] using hsmooth.2.2 v 0
    have hinner : ⟪g v, u - v⟫_ℝ ≤ L * (‖u‖ + ‖v‖) * ‖u - v‖ := by
      calc ⟪g v, u - v⟫_ℝ
          ≤ ‖g v‖ * ‖u - v‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖v‖) * ‖u - v‖ := mul_le_mul_of_nonneg_right hgv (norm_nonneg _)
        _ ≤ (L * (‖u‖ + ‖v‖)) * ‖u - v‖ := by
            gcongr; exact le_add_of_nonneg_left (norm_nonneg u)
        _ = L * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
    have hquad : (L / 2) * ‖u - v‖ ^ 2 ≤ (L / 2) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
      have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      calc (L / 2) * ‖u - v‖ ^ 2
          = (L / 2) * ‖u - v‖ * ‖u - v‖ := by ring
        _ ≤ (L / 2) * (‖u‖ + ‖v‖) * ‖u - v‖ := by gcongr
    linarith
  refine abs_sub_le_iff.mpr ⟨hle z₁ z₂, ?_⟩
  rw [add_comm ‖z₁‖ ‖z₂‖, norm_sub_rev z₁ z₂]
  exact hle z₂ z₁

private lemma actual_lagrangian_gap_nonneg {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) {xStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    {zStar : FlowField (Grid H W)} {lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 xStar zStar lamStar)
    (xBar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))) (zBar : FlowField (Grid H W)) :
    0 ≤ dataTermSum w φ uHat xBar + pivReg lamS lamAcc lamDiv K zBar +
      ⟪lamStar, xBar - consensusOp N (Grid H W) zBar⟫_ℝ -
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar := by
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, 0, EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  have hle := (ADMM.isAdmmSaddlePoint_iff.mp hsad).2 xBar zBar
  rw [ADMM.admmLagrangian_of_feasible _ _ hpf.2.2.2.2, ADMM.admmLagrangian_def,
    consensus_residual_eq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, pivObj_star_eq w φ uHat lamS lamAcc lamDiv K hsad] at hle
  linarith

private lemma abs_actual_obj_gap_le {N H W : ℕ}
    {lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    {xBar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {zBar : FlowField (Grid H W)}
    {fVal pVal fStar B1 B2 : ℝ}
    (hgap_nn : 0 ≤ fVal + pVal + ⟪lamStar, xBar - consensusOp N (Grid H W) zBar⟫_ℝ - fStar)
    (hgap_ub : fVal + pVal + ⟪lamStar, xBar - consensusOp N (Grid H W) zBar⟫_ℝ - fStar ≤ B1)
    (hres_ub : ‖xBar - consensusOp N (Grid H W) zBar‖ ≤ B2) :
    |fVal + pVal - fStar| ≤ B1 + ‖lamStar‖ * B2 := by
  have hcs1 : -⟪lamStar, xBar - consensusOp N (Grid H W) zBar⟫_ℝ ≤
      ‖lamStar‖ * ‖xBar - consensusOp N (Grid H W) zBar‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hcs2 : ⟪lamStar, xBar - consensusOp N (Grid H W) zBar⟫_ℝ ≤
      ‖lamStar‖ * ‖xBar - consensusOp N (Grid H W) zBar‖ := real_inner_le_norm _ _
  have hmul : ‖lamStar‖ * ‖xBar - consensusOp N (Grid H W) zBar‖ ≤ ‖lamStar‖ * B2 :=
    mul_le_mul_of_nonneg_left hres_ub (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma actual_ergodic_shift_le {N H W : ℕ} (hN : 0 < N)
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (z zTilde : ℕ → FlowField (Grid H W))
    (x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    (zStar : FlowField (Grid H W)) (lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))
    {K₁ : ℕ} (hK₁ : 0 < K₁) {r1 r2 dAvg : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hz : ∀ k < K₁, ‖z (k + 1) - zStar‖ ≤ r1)
    (herr : ∀ k < K₁, ‖z (k + 1) - zTilde (k + 1)‖ ≤ r2)
    (havg : ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖ ≤ dAvg) :
    let Bz : ℝ := ‖zStar‖ + r1 + r2
    |pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) -
        pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg zTilde K₁)| ≤
        3 * pivRegLip H W lamS lamAcc lamDiv K * Bz * dAvg ∧
      |⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
        ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W)
          (ADMM.ergodicAvg zTilde K₁)⟫_ℝ| ≤ ‖lamStar‖ * √(N : ℝ) * dAvg := by
  let Bz : ℝ := ‖zStar‖ + r1 + r2
  have hBz_nn : 0 ≤ Bz := by dsimp only [Bz]; positivity
  have hz_norm : ∀ k < K₁, ‖z (k + 1)‖ ≤ ‖zStar‖ + r1 := fun k hk ↦ by
    have htri : ‖z (k + 1)‖ ≤ ‖zStar‖ + ‖z (k + 1) - zStar‖ := by
      calc ‖z (k + 1)‖ = ‖zStar + (z (k + 1) - zStar)‖ := by congr 1; abel
        _ ≤ ‖zStar‖ + ‖z (k + 1) - zStar‖ := norm_add_le _ _
    linarith [hz k hk]
  have hz_ball : ∀ k < K₁, z (k + 1) ∈ Metric.closedBall (0 : FlowField (Grid H W)) Bz :=
    fun k hk ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [Bz]
      linarith [hz_norm k hk]
  have hzTilde_ball : ∀ k < K₁,
      zTilde (k + 1) ∈ Metric.closedBall (0 : FlowField (Grid H W)) Bz := fun k hk ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have herrk : ‖zTilde (k + 1) - z (k + 1)‖ ≤ r2 := by
      rw [norm_sub_rev]; exact herr k hk
    have htri : ‖zTilde (k + 1)‖ ≤ ‖z (k + 1)‖ + ‖zTilde (k + 1) - z (k + 1)‖ := by
      calc ‖zTilde (k + 1)‖ = ‖z (k + 1) + (zTilde (k + 1) - z (k + 1))‖ := by congr 1; abel
        _ ≤ ‖z (k + 1)‖ + ‖zTilde (k + 1) - z (k + 1)‖ := norm_add_le _ _
    dsimp only [Bz]
    linarith [hz_norm k hk]
  have hzBar_norm : ‖ADMM.ergodicAvg z K₁‖ ≤ Bz := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      ADMM.ergodicAvg_mem_of_convex (convex_closedBall (0 : FlowField (Grid H W)) Bz) hK₁ hz_ball
  have hzTildeBar_norm : ‖ADMM.ergodicAvg zTilde K₁‖ ≤ Bz := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      ADMM.ergodicAvg_mem_of_convex (convex_closedBall (0 : FlowField (Grid H W)) Bz) hK₁
        hzTilde_ball
  refine ⟨?_, ?_⟩
  · have hpiv := abs_pivReg_sub_le hS hAcc hDiv K (ADMM.ergodicAvg z K₁)
      (ADMM.ergodicAvg zTilde K₁)
    have hL_nn : 0 ≤ pivRegLip H W lamS lamAcc lamDiv K :=
      (hasLipschitzGrad_pivReg H W hS hAcc hDiv K).nonneg
    have hsum_norm : ‖ADMM.ergodicAvg z K₁‖ + ‖ADMM.ergodicAvg zTilde K₁‖ ≤ 2 * Bz := by
      linarith
    calc |pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) -
          pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg zTilde K₁)|
        ≤ (3 / 2) * pivRegLip H W lamS lamAcc lamDiv K *
            (‖ADMM.ergodicAvg z K₁‖ + ‖ADMM.ergodicAvg zTilde K₁‖) *
            ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖ := hpiv
      _ ≤ (3 / 2) * pivRegLip H W lamS lamAcc lamDiv K * (2 * Bz) * dAvg := by gcongr
      _ = 3 * pivRegLip H W lamS lamAcc lamDiv K * Bz * dAvg := by ring
  · have heq : ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W)
        (ADMM.ergodicAvg z K₁)⟫_ℝ - ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W)
        (ADMM.ergodicAvg zTilde K₁)⟫_ℝ =
        ⟪lamStar, consensusOp N (Grid H W)
          (ADMM.ergodicAvg zTilde K₁ - ADMM.ergodicAvg z K₁)⟫_ℝ := by
      rw [map_sub, ← inner_sub_right]; congr 1; abel
    rw [heq]
    calc |⟪lamStar, consensusOp N (Grid H W)
          (ADMM.ergodicAvg zTilde K₁ - ADMM.ergodicAvg z K₁)⟫_ℝ|
        ≤ ‖lamStar‖ * ‖consensusOp N (Grid H W)
            (ADMM.ergodicAvg zTilde K₁ - ADMM.ergodicAvg z K₁)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖lamStar‖ * (√(N : ℝ) * ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖) := by
          rw [norm_consensusOp_apply, norm_sub_rev]
      _ ≤ ‖lamStar‖ * (√(N : ℝ) * dAvg) := by gcongr
      _ = ‖lamStar‖ * √(N : ℝ) * dAvg := by ring

/-- **Bounded-error Adam consensus ADMM ergodic convergence**: when the Adam global-update error
`‖z (k + 1) - consensusAdmmAdamRefZ ... (k + 1)‖` is uniformly bounded by `ε` and the iterates
stay inside a ball of radius `R`, the ergodic averages achieve $O(1/K_1) + O(\sqrt{N}\varepsilon)$
rates in Lagrangian gap, consensus residual, and objective gap for both the exact-`z` reference and
the actual Adam `z` iterates. -/
theorem consensusAdmm_adam_bounded_rate {N H W : ℕ} (hN : 0 < N) {η : ℝ} {K₂ : ℕ}
    (w : Fin N → Fin 2 × Grid H W → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField (Grid H W))
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d)
    {xStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {zStar : FlowField (Grid H W)}
    {lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 xStar zStar lamStar) {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (herr : ∀ k : ℕ, ‖z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1)‖ ≤ ε)
    (hbdd : ∀ k : ℕ, ‖ρ • d (k + 1) - lamStar‖ + ρ * √(N : ℝ) * ‖z (k + 1) - zStar‖ ≤ R)
    {K₁ : ℕ} (hK₁ : 0 < K₁) :
    let zTilde := consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • d 0 - lamStar‖ ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • d 0 - lamStar‖ + 1) ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let Bz : ℝ := ‖zStar‖ + R / (ρ * √(N : ℝ)) + ε
    let gap : ℝ := dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
      pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg zTilde K₁) +
      ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)⟫_ℝ -
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar
    let actualGap : ℝ := dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
      pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) +
      ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar
    (0 ≤ gap ∧ gap ≤ D₀ / (K₁ : ℝ) + R * (√(N : ℝ) * ε)) ∧
      ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)‖ ≤
        D₀Plus / (K₁ : ℝ) + (R + 1) * (√(N : ℝ) * ε) ∧
      |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg lamS lamAcc lamDiv K
          (ADMM.ergodicAvg zTilde K₁) - pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) + (R + ‖lamStar‖ * (R + 1)) * (√(N : ℝ) * ε) ∧
      ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
        D₀Plus / (K₁ : ℝ) + (R + 2) * (√(N : ℝ) * ε) ∧
      (0 ≤ actualGap ∧ actualGap ≤ D₀ / (K₁ : ℝ) +
        ((R + ‖lamStar‖) * √(N : ℝ) +
          3 * pivRegLip H W lamS lamAcc lamDiv K * Bz) * ε) ∧
      |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg lamS lamAcc lamDiv K
          (ADMM.ergodicAvg z K₁) - pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) +
          ((R + ‖lamStar‖ * (R + 3)) * √(N : ℝ) +
            3 * pivRegLip H W lamS lamAcc lamDiv K * Bz) * ε := by
  have herr' : ∀ k : ℕ, ‖negConsensusMap N (Grid H W)
      (z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1))‖ ≤ √(N : ℝ) * ε :=
    fun k ↦ by
      rw [norm_negConsensusMap_apply]; exact mul_le_mul_of_nonneg_left (herr k) (Real.sqrt_nonneg _)
  have hbdd' : ∀ k : ℕ,
      ‖ρ • d (k + 1) - lamStar‖ + ρ * ‖negConsensusMap N (Grid H W) (z (k + 1) - zStar)‖ ≤ R :=
    fun k ↦ by rw [norm_negConsensusMap_apply]; linarith [hbdd k]
  have hrate := ADMM.inexact_admm_bounded_rate hρ (convexOn_dataTermSum w hφ uHat)
    (convex_epigraph_pivReg hS hAcc hDiv K) (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
    (htraj.isInexactAdmmTraj hN hρ hS hAcc hDiv) hsad (mul_nonneg (Real.sqrt_nonneg _) hε)
    hR herr' hbdd' hK₁
  have hobjStar := pivObj_star_eq w φ uHat lamS lamAcc lamDiv K hsad
  have hbase := hrate.2
  simp only [EReal.toReal_coe, consensus_residual_eq, sub_sub, hobjStar,
    consensus_D0_eq ρ (z 0) zStar (d 0) lamStar,
    consensus_D0Plus_eq ρ (z 0) zStar (d 0) lamStar] at hbase
  set zTilde := consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁
  have hz_avg : ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖ ≤ ε := by
    have hsum_le : ∑ k ∈ Finset.range K₁, ‖z (k + 1) - zTilde (k + 1)‖ ≤ (K₁ : ℝ) * ε := by
      calc ∑ k ∈ Finset.range K₁, ‖z (k + 1) - zTilde (k + 1)‖
          ≤ ∑ _k ∈ Finset.range K₁, ε := Finset.sum_le_sum fun k _ ↦ herr k
        _ = (K₁ : ℝ) * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖
        ≤ (K₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range K₁, ‖z (k + 1) - zTilde (k + 1)‖ :=
          norm_ergodicAvg_sub_le z zTilde K₁
      _ ≤ (K₁ : ℝ)⁻¹ * ((K₁ : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε := by field_simp [hK₁_pos.ne']
  have hres_actual : ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
      ((1 / (2 * ρ)) * (‖ρ • d 0 - lamStar‖ + 1) ^ 2 +
        ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2) / (K₁ : ℝ) + (R + 2) * (√(N : ℝ) * ε) :=
    (actual_consensus_residual_le x z zTilde K₁ hbase.2.1 hz_avg).trans_eq (by ring)
  have htau_pos : 0 < ρ * √(N : ℝ) := mul_pos hρ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  have hz_sub : ∀ k < K₁, ‖z (k + 1) - zStar‖ ≤ R / (ρ * √(N : ℝ)) := fun k _ ↦ by
    rw [le_div_iff₀ htau_pos]; have := hbdd k; have := norm_nonneg (ρ • d (k + 1) - lamStar)
    nlinarith
  obtain ⟨hpiv_diff, hinner_diff⟩ := actual_ergodic_shift_le hN hS hAcc hDiv K z zTilde x zStar
    lamStar hK₁ (div_nonneg hR htau_pos.le) hε hz_sub (fun k _ ↦ herr k) hz_avg
  have hgap_nn := actual_lagrangian_gap_nonneg w φ uHat lamS lamAcc lamDiv K hsad
    (ADMM.ergodicAvg x K₁) (ADMM.ergodicAvg z K₁)
  have hgap_ub : dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
      pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) +
      ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar ≤
      ((1 / (2 * ρ)) * ‖ρ • d 0 - lamStar‖ ^ 2 +
        ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2) / (K₁ : ℝ) +
        ((R + ‖lamStar‖) * √(N : ℝ) +
          3 * pivRegLip H W lamS lamAcc lamDiv K * (‖zStar‖ + R / (ρ * √(N : ℝ)) + ε)) * ε := by
    have hp1 := (abs_le.mp hpiv_diff).2
    have hi1 := (abs_le.mp hinner_diff).2
    linarith [hbase.1.2]
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, hres_actual, ⟨hgap_nn, hgap_ub⟩, ?_⟩
  exact (abs_actual_obj_gap_le hgap_nn hgap_ub hres_actual).trans_eq (by ring)

/-- **Summable-error Adam consensus ADMM Lyapunov stability and $O(1/K_1)$ ergodic convergence**:
when the Adam inner-solve errors satisfy `Summable (fun k ↦ ‖z (k + 1) - zTilde (k + 1)‖)`, the
ADMM Lyapunov energy stays uniformly bounded and the ergodic averages (including the actual Adam
`z`-iterate Lagrangian gap, consensus residual, and objective gap) achieve full $O(1/K_1)$
convergence. -/
theorem consensusAdmm_adam_summable_rate {N H W : ℕ} (hN : 0 < N) {η : ℝ} {K₂ : ℕ}
    (w : Fin N → Fin 2 × Grid H W → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField (Grid H W))
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) {K : Fin 3 × Fin 3 → ℝ}
    {x : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {z : ℕ → FlowField (Grid H W)}
    {d : ℕ → PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (htraj : IsConsensusAdmmAdamTraj η K₂ w φ uHat ρ lamS lamAcc lamDiv K x z d)
    {xStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))} {zStar : FlowField (Grid H W)}
    {lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
      (fun u ↦ (pivReg lamS lamAcc lamDiv K u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap N (Grid H W)) 0 xStar zStar lamStar) (hsum : Summable fun k ↦
      ‖z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1)‖) :
    let zTilde := consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d
    let S : ℝ := ∑' k, ‖z (k + 1) - zTilde (k + 1)‖
    let SB : ℝ := √(N : ℝ) * S
    let V : ℕ → ℝ := fun k ↦ (1 / ρ) * ‖ρ • d k - lamStar‖ ^ 2 + (N : ℝ) * ρ * ‖z k - zStar‖ ^ 2
    let M : ℝ := √(V 0) + 2 * √(2 * ρ) * SB
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • d 0 - lamStar‖ ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖ρ • d 0 - lamStar‖ + 1) ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
    let Bz : ℝ := ‖zStar‖ + √(2 * ρ) * M / (ρ * √(N : ℝ)) + S
    (∀ k : ℕ, √(V k) ≤ M ∧ ‖ρ • d k - lamStar‖ + ρ * √(N : ℝ) * ‖z k - zStar‖ ≤ √(2 * ρ) * M) ∧
      (∀ {K₁ : ℕ}, 0 < K₁ →
        let gap : ℝ := dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
          pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg zTilde K₁) +
          ⟪lamStar,
              ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)⟫_ℝ -
          pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar
        let actualGap : ℝ := dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
          pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) +
          ⟪lamStar,
              ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
          pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar
        (0 ≤ gap ∧ gap ≤ (D₀ + √(2 * ρ) * M * SB) / (K₁ : ℝ)) ∧
          ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 1) * SB) / (K₁ : ℝ) ∧
          |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg lamS lamAcc lamDiv K
              (ADMM.ergodicAvg zTilde K₁) - pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar| ≤
            (D₀ + √(2 * ρ) * M * SB +
              ‖lamStar‖ * (D₀Plus + (√(2 * ρ) * M + 1) * SB)) / (K₁ : ℝ) ∧
          ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
            (D₀Plus + (√(2 * ρ) * M + 2) * SB) / (K₁ : ℝ) ∧
          (0 ≤ actualGap ∧ actualGap ≤
            (D₀ + (√(2 * ρ) * M + ‖lamStar‖) * SB +
              3 * pivRegLip H W lamS lamAcc lamDiv K * Bz * S) / (K₁ : ℝ)) ∧
          |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg lamS lamAcc lamDiv K
              (ADMM.ergodicAvg z K₁) - pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar| ≤
            (D₀ + (√(2 * ρ) * M + ‖lamStar‖) * SB +
              3 * pivRegLip H W lamS lamAcc lamDiv K * Bz * S +
              ‖lamStar‖ * (D₀Plus + (√(2 * ρ) * M + 2) * SB)) / (K₁ : ℝ)) := by
  have hsumB : Summable (fun k ↦ ‖negConsensusMap N (Grid H W)
      (z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1))‖) := by
    simp only [norm_negConsensusMap_apply]; exact hsum.mul_left √(N : ℝ)
  have hrate := ADMM.summable_inexact_admm_rate hρ (convexOn_dataTermSum w hφ uHat)
    (convex_epigraph_pivReg hS hAcc hDiv K) (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
    (htraj.isInexactAdmmTraj hN hρ hS hAcc hDiv) hsad hsumB
  have hobjStar := pivObj_star_eq w φ uHat lamS lamAcc lamDiv K hsad
  have hSB : ∑' k, ‖negConsensusMap N (Grid H W)
      (z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1))‖ =
        √(N : ℝ) * ∑' k, ‖z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1)‖ := by
    simp only [norm_negConsensusMap_apply]; exact tsum_mul_left
  have hV : ∀ k : ℕ, ADMM.admmLyapunovEnergy (negConsensusMap N (Grid H W)) ρ zStar lamStar
      (z k) (ρ • d k) = (1 / ρ) * ‖ρ • d k - lamStar‖ ^ 2 + (N : ℝ) * ρ * ‖z k - zStar‖ ^ 2 :=
    fun k ↦ by rw [ADMM.admmLyapunovEnergy_def, norm_sq_negConsensusMap_apply]; ring
  have hunif : ∀ k : ℕ, √((1 / ρ) * ‖ρ • d k - lamStar‖ ^ 2 + (N : ℝ) * ρ * ‖z k - zStar‖ ^ 2) ≤
      √((1 / ρ) * ‖ρ • d 0 - lamStar‖ ^ 2 + (N : ℝ) * ρ * ‖z 0 - zStar‖ ^ 2) +
        2 * √(2 * ρ) * (√(N : ℝ) *
          ∑' m, ‖z (m + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (m + 1)‖) ∧
      ‖ρ • d k - lamStar‖ + ρ * √(N : ℝ) * ‖z k - zStar‖ ≤
        √(2 * ρ) * (√((1 / ρ) * ‖ρ • d 0 - lamStar‖ ^ 2 + (N : ℝ) * ρ * ‖z 0 - zStar‖ ^ 2) +
          2 * √(2 * ρ) * (√(N : ℝ) *
            ∑' m, ‖z (m + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (m + 1)‖)) :=
    fun k ↦ by
      have hk := hrate.1 k; dsimp only at hk
      rw [hSB, hV 0, hV k, norm_negConsensusMap_apply] at hk
      simpa only [mul_assoc] using hk
  dsimp only; refine ⟨hunif, fun {K₁} hK₁ ↦ ?_⟩
  have hK := (hrate.2 hK₁).2; dsimp only at hK; rw [hSB, hV 0] at hK
  simp only [EReal.toReal_coe, consensus_residual_eq, sub_sub, hobjStar,
    consensus_D0_eq ρ (z 0) zStar (d 0) lamStar,
    consensus_D0Plus_eq ρ (z 0) zStar (d 0) lamStar] at hK
  set zTilde := consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d
  set S : ℝ := ∑' k, ‖z (k + 1) - zTilde (k + 1)‖
  set SB : ℝ := √(N : ℝ) * S
  set V₀ : ℝ := (1 / ρ) * ‖ρ • d 0 - lamStar‖ ^ 2 + (N : ℝ) * ρ * ‖z 0 - zStar‖ ^ 2
  set M : ℝ := √V₀ + 2 * √(2 * ρ) * SB
  set D₀ : ℝ := (1 / (2 * ρ)) * ‖ρ • d 0 - lamStar‖ ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
  set D₀Plus : ℝ :=
    (1 / (2 * ρ)) * (‖ρ • d 0 - lamStar‖ + 1) ^ 2 + ((N : ℝ) * ρ / 2) * ‖z 0 - zStar‖ ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hM_nn : 0 ≤ M := by positivity
  have hz_avg : ‖ADMM.ergodicAvg z K₁ - ADMM.ergodicAvg zTilde K₁‖ ≤ S / (K₁ : ℝ) := by
    rw [div_eq_inv_mul]
    exact (norm_ergodicAvg_sub_le z zTilde K₁).trans
      (mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (Finset.range K₁) fun _ _ ↦ norm_nonneg _) (by positivity))
  have hres_actual : ‖ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)‖ ≤
      (D₀Plus + (√(2 * ρ) * M + 2) * SB) / (K₁ : ℝ) :=
    (actual_consensus_residual_le x z zTilde K₁ hK.2.1 hz_avg).trans_eq
      (by simp only [SB, div_eq_mul_inv]; ring)
  have htau_pos : 0 < ρ * √(N : ℝ) := mul_pos hρ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  have hz_sub : ∀ k < K₁, ‖z (k + 1) - zStar‖ ≤ √(2 * ρ) * M / (ρ * √(N : ℝ)) := fun k _ ↦ by
    rw [le_div_iff₀ htau_pos]
    have := (hunif (k + 1)).2; have := norm_nonneg (ρ • d (k + 1) - lamStar)
    nlinarith
  obtain ⟨hpiv_diff, hinner_diff⟩ := actual_ergodic_shift_le hN hS hAcc hDiv K z zTilde x zStar
    lamStar hK₁ (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM_nn) htau_pos.le) hS_nn hz_sub
    (fun k _ ↦ hsum.le_tsum k fun _ _ ↦ norm_nonneg _) hz_avg
  have hgap_nn := actual_lagrangian_gap_nonneg w φ uHat lamS lamAcc lamDiv K hsad
    (ADMM.ergodicAvg x K₁) (ADMM.ergodicAvg z K₁)
  have hgap_ub : dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
      pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg z K₁) +
      ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg z K₁)⟫_ℝ -
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar ≤
      (D₀ + (√(2 * ρ) * M + ‖lamStar‖) * SB +
        3 * pivRegLip H W lamS lamAcc lamDiv K *
          (‖zStar‖ + √(2 * ρ) * M / (ρ * √(N : ℝ)) + S) * S) / (K₁ : ℝ) := by
    have hp1 := (abs_le.mp hpiv_diff).2
    have hi1 := (abs_le.mp hinner_diff).2
    have hk_ub : dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) +
        pivReg lamS lamAcc lamDiv K (ADMM.ergodicAvg zTilde K₁) +
        ⟪lamStar, ADMM.ergodicAvg x K₁ - consensusOp N (Grid H W) (ADMM.ergodicAvg zTilde K₁)⟫_ℝ -
        pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar ≤
        (D₀ + √(2 * ρ) * M * SB) / (K₁ : ℝ) := hK.1.2
    have hsum_eq : (D₀ + √(2 * ρ) * M * SB) / (K₁ : ℝ) +
        3 * pivRegLip H W lamS lamAcc lamDiv K *
          (‖zStar‖ + √(2 * ρ) * M / (ρ * √(N : ℝ)) + S) * (S / (K₁ : ℝ)) +
        ‖lamStar‖ * √(N : ℝ) * (S / (K₁ : ℝ)) =
        (D₀ + (√(2 * ρ) * M + ‖lamStar‖) * SB +
          3 * pivRegLip H W lamS lamAcc lamDiv K *
            (‖zStar‖ + √(2 * ρ) * M / (ρ * √(N : ℝ)) + S) * S) / (K₁ : ℝ) := by
      simp only [SB]; ring
    linarith
  refine ⟨hK.1, hK.2.1, hK.2.2, hres_actual, ⟨hgap_nn, hgap_ub⟩, ?_⟩
  exact (abs_actual_obj_gap_le hgap_nn hgap_ub hres_actual).trans_eq (by ring)

end ConvergenceInstantiations

/-! ### 4. Non-degenerate `3 × 3` intended-domain witness -/

section Witnesses

/-- Non-degenerate `3 × 3` (`Grid 3 3`, `N = 2` estimators) consensus ADMM witness with Huber loss
(`δ = 1`), `λ_s = λ_acc = λ_div = ρ = 1`, `K = discreteLoG3x3`, outlier rejection (`w 0` zero at
pixel `(1, 0)`), positive weights `w 1`, and non-constant `uHat 1` (`0 < pivReg 1 1 1` on the
cropped interior grid `InteriorGrid 3 3`), exhibiting primal attainment, ADMM saddle point,
infinite-horizon exact and Adam (`η = 1/100`, `K₂ = 30`) trajectories, nontrivial step-`1` motion
with exact outlier interpolation for both exact and Adam trajectories, and $O(1/K_1)$ ergodic
convergence. -/
theorem consensusAdmm_fin2_nondegenerate_witness :
    let w : Fin 2 → Fin 2 × Grid 3 3 → ℝ := fun i ℓ ↦
      if i = 0 then (if ℓ.2 = (1, 0) then 0 else 4) else 2
    let uHat : Fin 2 → FlowField (Grid 3 3) := fun i ↦
      if i = 0 then 0 else flowFieldMk (fun p ↦ if p.1 = 0 then 0 else 2) (fun _ ↦ 0)
    let φ : ℝ → ℝ := Optimization.huber 1
    uHat 0 ≠ uHat 1 ∧ 0 < pivReg 1 1 1 discreteLoG3x3 (uHat 1) ∧ w 0 (0, (1, 0)) = 0 ∧
      (∀ ℓ : Fin 2 × Grid 3 3, 0 < w 1 ℓ) ∧
      ∃ (zStar : FlowField (Grid 3 3))
        (lamStar : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3)))
        (x : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3))) (z : ℕ → FlowField (Grid 3 3))
        (d : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3)))
        (xA : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3))) (zA : ℕ → FlowField (Grid 3 3))
        (dA : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3))),
        IsMinOn (pivRefinementObj w φ uHat 1 1 1 discreteLoG3x3) Set.univ zStar ∧
          ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w φ uHat u : EReal))
            (fun u ↦ (pivReg 1 1 1 discreteLoG3x3 u : EReal)) (ContinuousLinearMap.id ℝ _)
            (negConsensusMap 2 (Grid 3 3)) 0 (consensusOp 2 (Grid 3 3) zStar) zStar lamStar ∧
          IsConsensusAdmmExactTraj w φ uHat 1 1 1 1 discreteLoG3x3 x z d ∧
          x 1 ≠ x 0 ∧ x 1 0 (0, (1, 0)) = 2 ∧
          IsConsensusAdmmAdamTraj (1 / 100) 30 w φ uHat 1 1 1 1 discreteLoG3x3 xA zA dA ∧
          xA 1 ≠ xA 0 ∧ xA 1 0 (0, (1, 0)) = 2 ∧ ∀ {K₁ : ℕ}, 0 < K₁ →
            let D₀ : ℝ := (1 / 2) * ‖d 0 - lamStar‖ ^ 2 + ‖z 0 - zStar‖ ^ 2
            let D₀Plus : ℝ := (1 / 2) * (‖d 0 - lamStar‖ + 1) ^ 2 + ‖z 0 - zStar‖ ^ 2
            ‖ADMM.ergodicAvg x K₁ - consensusOp 2 (Grid 3 3) (ADMM.ergodicAvg z K₁)‖ ≤
                D₀Plus / (K₁ : ℝ) ∧
              |dataTermSum w φ uHat (ADMM.ergodicAvg x K₁) + pivReg 1 1 1 discreteLoG3x3
                  (ADMM.ergodicAvg z K₁) - pivRefinementObj w φ uHat 1 1 1 discreteLoG3x3 zStar| ≤
                (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) := by
  intro w uHat φ
  have hw_nn : ∀ i ℓ, 0 ≤ w i ℓ := fun i ℓ ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hw1_pos : ∀ ℓ : Fin 2 × Grid 3 3, 0 < w 1 ℓ := fun ℓ ↦ by dsimp only [w]; norm_num
  have hu_ne : uHat 0 ≠ uHat 1 := fun h ↦ by
    have h0 := congr_arg (fun f : FlowField (Grid 3 3) ↦ f (0, (1, 0))) h
    simp only [uHat, PiLp.zero_apply, Fin.isValue, one_ne_zero, ↓reduceIte, flowFieldMk_zero,
      Fin.ext_iff, Fin.val_one, Fin.val_zero] at h0
    norm_num at h0
  have hsq_le : ∀ {ι : Type} [Fintype ι] (f : EuclideanSpace ℝ ι) (p : ι),
      (f p) ^ 2 ≤ ‖f‖ ^ 2 := fun f p ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun q _ ↦ sq_nonneg (f q)) (Finset.mem_univ p)
  have hdx00 : centralDiffX 3 3 (flowFieldXCLM (Grid 3 3) (uHat 1)) (0, 0) = 1 := by
    rw [centralDiffX_apply]
    simp only [flowFieldXCLM_apply, uHat, Fin.isValue, Fin.ext_iff, Fin.val_zero]
    norm_num
  have hsmooth_pos : 0 < smoothnessReg (uHat 1) := by
    have hterm : 0 < ‖centralDiffX 3 3 (flowFieldXCLM (Grid 3 3) (uHat 1))‖ ^ 2 := by
      have hle := hsq_le (centralDiffX 3 3 (flowFieldXCLM (Grid 3 3) (uHat 1))) (0, 0)
      rw [hdx00] at hle; linarith
    have h2 : 0 ≤ ‖centralDiffY 3 3 (flowFieldXCLM (Grid 3 3) (uHat 1))‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖centralDiffX 3 3 (flowFieldYCLM (Grid 3 3) (uHat 1))‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖centralDiffY 3 3 (flowFieldYCLM (Grid 3 3) (uHat 1))‖ ^ 2 := sq_nonneg _
    rw [smoothnessReg_def]; linarith
  have hpiv_pos : 0 < pivReg 1 1 1 discreteLoG3x3 (uHat 1) := by
    rw [pivReg_def]
    have ha := accelReg_nonneg discreteLoG3x3 (uHat 1)
    have hd := divReg_nonneg (uHat 1)
    linarith
  have hw0_out : w 0 (0, (1, 0)) = 0 := by simp [w]
  obtain ⟨zStar, lamStar, hzStar, hsad⟩ := exists_isAdmmSaddlePoint_pivRefinement_huber
    two_pos hw_nn zero_le_one uHat zero_le_one zero_le_one zero_le_one discreteLoG3x3
  obtain ⟨x, z, d, htraj⟩ := exists_consensusAdmmExactTraj_huber two_pos hw_nn uHat one_pos
    zero_le_one zero_le_one zero_le_one zero_le_one discreteLoG3x3
  obtain ⟨xA, zA, dA, htrajA⟩ := exists_consensusAdmmAdamTraj_huber (1 / 100) 30 hw_nn uHat
    one_pos zero_le_one 1 1 1 discreteLoG3x3
  have hz0_val : consensusAdmmInitZ uHat (0, (1, 0)) = 1 := by
    rw [consensusAdmmInitZ_def]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply, uHat, Fin.isValue,
      ↓reduceIte, PiLp.zero_apply, one_ne_zero, flowFieldMk_zero, Fin.ext_iff, Fin.val_one,
      Fin.val_zero]
    norm_num
  have hd0_val : consensusAdmmInitD uHat 0 (0, (1, 0)) = -1 := by
    rw [consensusAdmmInitD_apply]
    simp only [PiLp.sub_apply, hz0_val, uHat, Fin.isValue, ↓reduceIte, PiLp.zero_apply]
    norm_num
  have hx1_out : x 1 0 (0, (1, 0)) = 2 := by
    have hxmin := (htraj.2.2.2 0).1; rw [htraj.1, htraj.2.2.1] at hxmin
    rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero one_pos hxmin hw0_out, hz0_val, hd0_val]
    norm_num
  have hx1_ne : x 1 ≠ x 0 := fun h ↦ by
    have h0 := congr_arg
      (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3)) ↦ v 0 (0, (1, 0))) h
    rw [hx1_out, htraj.2.1] at h0; norm_num [uHat] at h0
  have hxA1_out : xA 1 0 (0, (1, 0)) = 2 := by
    have hxmin := (htrajA.2.2.2 0).1; rw [htrajA.1, htrajA.2.2.1] at hxmin
    rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero one_pos hxmin hw0_out, hz0_val, hd0_val]
    norm_num
  have hxA1_ne : xA 1 ≠ xA 0 := fun h ↦ by
    have h0 := congr_arg
      (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 3 3)) ↦ v 0 (0, (1, 0))) h
    rw [hxA1_out, htrajA.2.1] at h0; norm_num [uHat] at h0
  refine ⟨hu_ne, hpiv_pos, hw0_out, hw1_pos, zStar, lamStar, x, z, d, xA, zA, dA, hzStar, hsad,
    htraj, hx1_ne, hx1_out, htrajA, hxA1_ne, hxA1_out, fun {K₁} hK₁ ↦ ?_⟩
  have hrate := consensusAdmm_exact_ergodic_rate two_pos w (Optimization.convexOn_huber
    zero_le_one) uHat one_pos zero_le_one zero_le_one zero_le_one htraj hsad hK₁
  have hD0 : (1 / (2 * (1 : ℝ))) * ‖(1 : ℝ) • d 0 - lamStar‖ ^ 2 + (((2 : ℕ) : ℝ) * 1 / 2) *
      ‖z 0 - zStar‖ ^ 2 = (1 / 2) * ‖d 0 - lamStar‖ ^ 2 + ‖z 0 - zStar‖ ^ 2 := by
    simp only [one_smul, Nat.cast_ofNat]; norm_num
  have hD0P : (1 / (2 * (1 : ℝ))) * (‖(1 : ℝ) • d 0 - lamStar‖ + 1) ^ 2 + (((2 : ℕ) : ℝ) * 1 / 2)
      * ‖z 0 - zStar‖ ^ 2 = (1 / 2) * (‖d 0 - lamStar‖ + 1) ^ 2 + ‖z 0 - zStar‖ ^ 2 := by
    simp only [one_smul, Nat.cast_ofNat]; norm_num
  exact ⟨hrate.2.1.trans_eq (by rw [hD0P]), hrate.2.2.trans_eq (by rw [hD0, hD0P])⟩

end Witnesses

end Papers.arxiv_2512_11695
