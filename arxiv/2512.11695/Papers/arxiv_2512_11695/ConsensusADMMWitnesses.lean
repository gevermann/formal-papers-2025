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

public import Papers.arxiv_2512_11695.ConsensusADMM

import Papers.arxiv_2512_11695.AdamGlobalUpdate

/-!
# Gradient-Tolerance Convergence and Non-Degenerate Joint Witnesses for Adam Consensus ADMM

Gradient-stopping convergence corollary and unconditional non-degenerate joint-hypothesis witnesses
for the bounded-error and summable-error Adam consensus ADMM convergence theorems from
*Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control*
(`arXiv:2512.11695v3`).

## Main declarations

- `Papers.arxiv_2512_11695.consensusAdmm_adam_bounded_rate_of_grad_tol`:
  derives the bounded-error Adam consensus ADMM $O(1/K_1) + O(\sqrt{N}\delta / (N\rho))$ ergodic
  rates directly from an inner `globalUpdateGrad` stopping tolerance `δ ≥ 0`.
- `Papers.arxiv_2512_11695.consensusAdmm_adam_bounded_joint_witness`:
  unconditional non-degenerate `2 × 2` (`N = 2`, asymmetric weights, distinct estimators,
  `η = 0.01`, `K₂ = 1`) joint-hypothesis witness verifying `herr` (`ε = 1/50`), `hgrad`
  (`δ = 1/25`), and `hbdd` (`R = 1`) directly from `globalUpdateAdam` and instantiating both
  `consensusAdmm_adam_bounded_rate` and `consensusAdmm_adam_bounded_rate_of_grad_tol` with nonzero
  Adam subproblem error (`zA 1 ≠ zTilde 1`) and nontrivial primal/consensus motion.
- `Papers.arxiv_2512_11695.consensusAdmm_adam_summable_joint_witness`:
  unconditional non-degenerate `2 × 2` (`N = 2`, `η = 0.01`, `K₂ = 1`) joint-hypothesis witness
  exhibiting nontrivial primal and dual motion, zero inner subproblem error, and all Lyapunov and
  $O(1/K_1)$ ergodic convergence bounds from `consensusAdmm_adam_summable_rate`.

## Source correspondence

Anchored to `sections/method.tex` (`\label{algo:consensus_admm}`,
L76--95; `\label{algo:global_update}`, L173--192, `arXiv:2512.11695v3`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### 1. Gradient-tolerance Adam consensus ADMM ergodic convergence -/

section GradientToleranceRate

/-- **Gradient-tolerance Adam consensus ADMM ergodic convergence**: when the inner
`globalUpdateAdam` gradient residual satisfies
`‖globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar_{k+1} + dBar_k) (z (k + 1))‖ ≤ δ` for all `k`
and the iterates stay inside a ball of radius `R`, the strong-convexity bound yields
`‖z (k + 1) - consensusAdmmAdamRefZ ... (k + 1)‖ ≤ δ / (N * ρ)` and all six ergodic
`O(1/K₁) + O(√N * δ / (N * ρ))` bounds follow from `consensusAdmm_adam_bounded_rate`. -/
theorem consensusAdmm_adam_bounded_rate_of_grad_tol {N H W : ℕ} (hN : 0 < N) {η : ℝ} {K₂ : ℕ}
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
      (negConsensusMap N (Grid H W)) 0 xStar zStar lamStar) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hgrad : ∀ k : ℕ, ‖globalUpdateGrad N ρ lamS lamAcc lamDiv K
      (((N : ℝ)⁻¹ • ∑ i : Fin N, x (k + 1) i) + ((N : ℝ)⁻¹ • ∑ i : Fin N, d k i))
      (z (k + 1))‖ ≤ δ)
    (hbdd : ∀ k : ℕ, ‖ρ • d (k + 1) - lamStar‖ + ρ * √(N : ℝ) * ‖z (k + 1) - zStar‖ ≤ R)
    {K₁ : ℕ} (hK₁ : 0 < K₁) :
    let ε : ℝ := δ / ((N : ℝ) * ρ)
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
  have htau_pos : 0 < (N : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hN) hρ
  have hε : 0 ≤ δ / ((N : ℝ) * ρ) := div_nonneg hδ htau_pos.le
  have herr : ∀ k : ℕ, ‖z (k + 1) - consensusAdmmAdamRefZ hN hρ hS hAcc hDiv K x d (k + 1)‖ ≤
      δ / ((N : ℝ) * ρ) := fun k ↦ by
    rw [le_div_iff₀' htau_pos]
    exact (htraj.norm_z_sub_ref_le_of_grad hN hρ hS hAcc hDiv k).trans (hgrad k)
  exact consensusAdmm_adam_bounded_rate hN w hφ uHat hρ hS hAcc hDiv htraj hsad hε hR herr hbdd hK₁

end GradientToleranceRate

/-! ### 2. Joint-hypothesis witnesses for bounded-error and summable-error Adam ADMM -/

section JointWitnesses

private lemma exactGlobalUpdate_zeroReg {H W N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (K : Fin 3 × Fin 3 → ℝ) (target : FlowField (Grid H W)) :
    exactGlobalUpdate hN hρ le_rfl le_rfl le_rfl K target = target := by
  refine ((isMinOn_globalUpdateObj_iff_eq_exactGlobalUpdate hN hρ le_rfl le_rfl le_rfl K target
    target).mp fun u _ ↦ ?_).symm
  change globalUpdateObj N ρ 0 0 0 K target target ≤ globalUpdateObj N ρ 0 0 0 K target u
  rw [globalUpdateObj_def, globalUpdateObj_def, pivReg_def, pivReg_def]
  simp only [zero_mul, add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  positivity

private lemma card_grid_two : Fintype.card (Grid 2 2) = 4 := by
  change Fintype.card (Fin 2 × Fin 2) = 4
  decide

private lemma bounded_witness_saddle :
    let w : Fin 2 → Fin 2 × Grid 2 2 → ℝ := fun i _ ↦ if i = 0 then 1 / 3 else 1 / 6
    let uHat : Fin 2 → FlowField (Grid 2 2) := fun i ↦
      if i = 0 then 0 else constFlowField (WithLp.toLp 2 ![1 / 20, 0])
    let zStar : FlowField (Grid 2 2) := constFlowField (WithLp.toLp 2 ![1 / 100, 0])
    let lamStar : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) := WithLp.toLp 2 fun i ↦
      if i = 0 then constFlowField (WithLp.toLp 2 ![-1 / 450, 0])
      else constFlowField (WithLp.toLp 2 ![1 / 450, 0])
    ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w sqLoss uHat u : EReal))
      (fun u ↦ (pivReg 0 0 0 discreteLoG3x3 u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap 2 (Grid 2 2)) 0 (consensusOp 2 (Grid 2 2) zStar) zStar lamStar := by
  intro w uHat zStar lamStar
  rw [ADMM.isAdmmSaddlePoint_iff]
  have hfeas : (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2))))
      (consensusOp 2 (Grid 2 2) zStar) + negConsensusMap 2 (Grid 2 2) zStar = 0 := by
    ext i ℓ
    simp [PiLp.add_apply, consensusOp_apply, negConsensusMap_apply]
  refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def]
    have hpiv : ∀ u : FlowField (Grid 2 2), pivReg 0 0 0 discreteLoG3x3 u = 0 := fun u ↦ by
      simp [pivReg_def]
    rw [hpiv zStar, hpiv z, EReal.coe_zero, add_zero, add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    simp only [dataTermSum_def, dataTerm_def, sqLoss_def, ContinuousLinearMap.id_apply, sub_zero,
      PiLp.inner_apply, PiLp.add_apply, negConsensusMap_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Fintype.sum_prod_type]
    simp only [w, uHat, zStar, lamStar, consensusOp_apply, constFlowField_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    have hdiff :
        ∀ (a00 a01 b00 b01 z0 a10 a11 b10 b11 z1 : ℝ),
          0 ≤ (1 / 9 : ℝ) * (a00 - 1 / 100) ^ 2 + (1 / 36) * (b00 - 1 / 100) ^ 2 +
            (1 / 9) * a01 ^ 2 + (1 / 36) * b01 ^ 2 +
            ((1 / 9) * (a10 - 1 / 100) ^ 2 + (1 / 36) * (b10 - 1 / 100) ^ 2 +
            (1 / 9) * a11 ^ 2 + (1 / 36) * b11 ^ 2) := fun _ _ _ _ _ _ _ _ _ _ ↦ by positivity
    have h4 :=
      add_nonneg
        (hdiff (x 0 (0, (0, 0))) (x 0 (1, (0, 0))) (x 1 (0, (0, 0))) (x 1 (1, (0, 0)))
          (z (0, (0, 0))) (x 0 (0, (0, 1))) (x 0 (1, (0, 1))) (x 1 (0, (0, 1)))
          (x 1 (1, (0, 1))) (z (0, (0, 1))))
        (hdiff (x 0 (0, (1, 0))) (x 0 (1, (1, 0))) (x 1 (0, (1, 0))) (x 1 (1, (1, 0)))
          (z (0, (1, 0))) (x 0 (0, (1, 1))) (x 0 (1, (1, 1))) (x 1 (0, (1, 1)))
          (x 1 (1, (1, 1))) (z (0, (1, 1))))
    linarith [h4]

private lemma bounded_witness_step_bounds {dz m s : ℝ} (hdz : |dz| ≤ 1 / 10) (hm : |m| ≤ 1 / 20)
    (hs : |s| ≤ 1 / 50) :
    let t : ℝ := (369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m
    let u : ℝ := dz - t
    let e : ℝ := (1 - (1 / 50 : ℝ) / (2 * |u| + 1 / 100000000)) * u
    let dz' : ℝ := t + e
    let s' : ℝ := -2 * e
    let m' : ℝ := -(27 / 209 : ℝ) * dz + (27 / 418) * s + (49 / 418) * m
    |e| ≤ 1 / 100 ∧ |dz'| ≤ 1 / 10 ∧ |m'| ≤ 1 / 20 ∧ |s'| ≤ 1 / 50 := by
  intro t u e dz' s' m'
  obtain ⟨hdz1, hdz2⟩ := abs_le.mp hdz
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hu_eq : u = (49 / 418 : ℝ) * dz - (49 / 836) * s - (27 / 836) * m := by
    dsimp only [u, t]; ring
  have hu_abs : |u| ≤ 1 / 60 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hden_pos : 0 < 2 * |u| + 1 / 100000000 := by positivity
  have hden_ub : 2 * |u| + 1 / 100000000 ≤ 1 / 25 := by linarith
  set c : ℝ := 1 - (1 / 50 : ℝ) / (2 * |u| + 1 / 100000000)
  have hc_ub : c ≤ 1 / 2 := by
    have hdiv : (1 / 2 : ℝ) ≤ (1 / 50 : ℝ) / (2 * |u| + 1 / 100000000) := by
      have h0 : (1 / 2 : ℝ) = (1 / 50 : ℝ) / (1 / 25 : ℝ) := by norm_num
      rw [h0]
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub
    dsimp only [c]; linarith
  have hfrac_le : (1 / 50 : ℝ) * |u| / (2 * |u| + 1 / 100000000) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden_pos]; linarith [abs_nonneg u]
  have hcu_eq : c * |u| = |u| - (1 / 50 : ℝ) * |u| / (2 * |u| + 1 / 100000000) := by
    dsimp only [c]; ring
  have hcu_lb : -(1 / 100 : ℝ) ≤ c * |u| := by linarith [abs_nonneg u]
  have hcu_ub : c * |u| ≤ 1 / 120 := by
    calc c * |u| ≤ (1 / 2 : ℝ) * |u| := mul_le_mul_of_nonneg_right hc_ub (abs_nonneg u)
      _ ≤ (1 / 2 : ℝ) * (1 / 60) := by linarith
      _ = 1 / 120 := by norm_num
  have he_abs : |e| ≤ 1 / 100 := by
    have he_eq : |e| = |c * (|u|)| := by
      change |c * u| = |c * (|u|)|
      rw [abs_mul, abs_mul, abs_abs]
    rw [he_eq]
    exact abs_le.mpr ⟨hcu_lb, hcu_ub.trans (by norm_num)⟩
  obtain ⟨he1, he2⟩ := abs_le.mp he_abs
  have hdz'_abs : |dz'| ≤ 1 / 10 := by
    rcases le_or_gt (1 / 600 : ℝ) |u| with hu_ge | hu_lt
    · have hcu_lb' : -(1 / 120 : ℝ) ≤ c * |u| := by linarith
      have he_tight : |e| ≤ 1 / 120 := by
        have he_eq : |e| = |c * (|u|)| := by
          change |c * u| = |c * (|u|)|
          rw [abs_mul, abs_mul, abs_abs]
        rw [he_eq]
        exact abs_le.mpr ⟨hcu_lb', hcu_ub⟩
      obtain ⟨he1', he2'⟩ := abs_le.mp he_tight
      have ht_abs : |t| ≤ 7613 / 83600 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨ht1, ht2⟩ := abs_le.mp ht_abs
      dsimp only [dz']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨hu1, hu2⟩ := abs_lt.mp hu_lt
      have ht_abs : |t| ≤ 9 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨ht1, ht2⟩ := abs_le.mp ht_abs
      dsimp only [dz']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm'_abs : |m'| ≤ 1 / 20 := by dsimp only [m']; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs'_abs : |s'| ≤ 1 / 50 := by dsimp only [s']; exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨he_abs, hdz'_abs, hm'_abs, hs'_abs⟩

private lemma norm_flowField_const_x_zero_y (b : ℝ) (hb : 0 ≤ b) (z : FlowField (Grid 2 2))
    (hx : ∀ p : Grid 2 2, |z (0, p)| ≤ b) (hy : ∀ p : Grid 2 2, z (1, p) = 0) :
    ‖z‖ ≤ 2 * b := by
  have hsq : ‖z‖ ^ 2 ≤ (2 * b) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ p : Grid 2 2, ‖z (0, p)‖ ^ 2 ≤ 4 * b ^ 2 := by
      calc ∑ p : Grid 2 2, ‖z (0, p)‖ ^ 2
          ≤ ∑ _p : Grid 2 2, b ^ 2 := Finset.sum_le_sum fun p _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (neg_le_of_abs_le (hx p)) (le_of_abs_le (hx p))
        _ = (Fintype.card (Grid 2 2) : ℝ) * b ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 4 * b ^ 2 := by rw [card_grid_two]; norm_num
    have h1 : ∑ p : Grid 2 2, ‖z (1, p)‖ ^ 2 = 0 := by
      simp [hy]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Unconditional non-degenerate bounded-error Adam consensus ADMM joint witness**:
instantiates `consensusAdmm_adam_bounded_rate` and `consensusAdmm_adam_bounded_rate_of_grad_tol`
at `N = 2`, `Grid 2 2`, fixed paper learning rate `η = 1 / 100`, `K₂ = 1`, `ρ = 1`,
`λ_s = λ_acc = λ_div = 0`, `φ = sqLoss`, asymmetric weights `w 0 = 1 / 3` and `w 1 = 1 / 6`, and
distinct estimators `uHat 0 ≠ uHat 1`, establishing an exact ADMM saddle point `(zStar, lamStar)`
with `zStar ≠ 0` and `lamStar ≠ 0`, an infinite-horizon Adam trajectory `(xA, zA, dA)` with
nonzero inner subproblem error `zA 1 ≠ zTilde 1` and nontrivial motion (`xA 1 ≠ xA 0`,
`zA 1 ≠ zA 0`), verifying `herr` (`ε = 1 / 50`), `hgrad` (`δ = 1 / 25`), and `hbdd` (`R = 1`)
directly from `globalUpdateAdam`, and deriving all exact-`z` and actual-`z` ergodic bounds for
every `K₁ > 0`. -/
theorem consensusAdmm_adam_bounded_joint_witness :
    let w : Fin 2 → Fin 2 × Grid 2 2 → ℝ := fun i _ ↦ if i = 0 then 1 / 3 else 1 / 6
    let uHat : Fin 2 → FlowField (Grid 2 2) := fun i ↦
      if i = 0 then 0 else constFlowField (WithLp.toLp 2 ![1 / 20, 0])
    let zStar : FlowField (Grid 2 2) := constFlowField (WithLp.toLp 2 ![1 / 100, 0])
    let lamStar : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) := WithLp.toLp 2 fun i ↦
      if i = 0 then constFlowField (WithLp.toLp 2 ![-1 / 450, 0])
      else constFlowField (WithLp.toLp 2 ![1 / 450, 0])
    uHat 0 ≠ uHat 1 ∧ zStar ≠ 0 ∧ lamStar ≠ 0 ∧
      ∃ (xA : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2))) (zA : ℕ → FlowField (Grid 2 2))
        (dA : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2))),
        ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w sqLoss uHat u : EReal))
          (fun u ↦ (pivReg 0 0 0 discreteLoG3x3 u : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap 2 (Grid 2 2)) 0 (consensusOp 2 (Grid 2 2) zStar) zStar lamStar ∧
        IsConsensusAdmmAdamTraj (1 / 100) 1 w sqLoss uHat 1 0 0 0 discreteLoG3x3 xA zA dA ∧
        zA 1 ≠ consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
          discreteLoG3x3 xA dA 1 ∧
        xA 1 ≠ xA 0 ∧ zA 1 ≠ zA 0 ∧
        (∀ k : ℕ, ‖zA (k + 1) - consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
            discreteLoG3x3 xA dA (k + 1)‖ ≤ 1 / 50) ∧
        (∀ k : ℕ, ‖globalUpdateGrad 2 1 0 0 0 discreteLoG3x3
            (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i))
            (zA (k + 1))‖ ≤ 1 / 25) ∧
        (∀ k : ℕ, ‖(1 : ℝ) • dA (k + 1) - lamStar‖ + 1 * √(2 : ℝ) * ‖zA (k + 1) - zStar‖ ≤ 1) ∧
        ∀ {K₁ : ℕ}, 0 < K₁ →
          let zTilde := consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
            discreteLoG3x3 xA dA
          let ε : ℝ := 1 / 50
          let R : ℝ := 1
          let D₀ : ℝ :=
            (1 / (2 * (1 : ℝ))) * ‖(1 : ℝ) • dA 0 - lamStar‖ ^ 2 +
              ((2 : ℝ) * 1 / 2) * ‖zA 0 - zStar‖ ^ 2
          let D₀Plus : ℝ :=
            (1 / (2 * (1 : ℝ))) * (‖(1 : ℝ) • dA 0 - lamStar‖ + 1) ^ 2 +
              ((2 : ℝ) * 1 / 2) * ‖zA 0 - zStar‖ ^ 2
          let Bz : ℝ := ‖zStar‖ + R / (1 * √(2 : ℝ)) + ε
          let gap : ℝ := dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) +
            pivReg 0 0 0 discreteLoG3x3 (ADMM.ergodicAvg zTilde K₁) +
            ⟪lamStar, ADMM.ergodicAvg xA K₁ -
              consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zTilde K₁)⟫_ℝ -
            pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar
          let actualGap : ℝ := dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) +
            pivReg 0 0 0 discreteLoG3x3 (ADMM.ergodicAvg zA K₁) +
            ⟪lamStar, ADMM.ergodicAvg xA K₁ -
              consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zA K₁)⟫_ℝ -
            pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar
          (0 ≤ gap ∧ gap ≤ D₀ / (K₁ : ℝ) + R * (√(2 : ℝ) * ε)) ∧
            ‖ADMM.ergodicAvg xA K₁ - consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zTilde K₁)‖ ≤
              D₀Plus / (K₁ : ℝ) + (R + 1) * (√(2 : ℝ) * ε) ∧
            |dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) + pivReg 0 0 0 discreteLoG3x3
                (ADMM.ergodicAvg zTilde K₁) -
                pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar| ≤
              (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) +
                (R + ‖lamStar‖ * (R + 1)) * (√(2 : ℝ) * ε) ∧
            ‖ADMM.ergodicAvg xA K₁ - consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zA K₁)‖ ≤
              D₀Plus / (K₁ : ℝ) + (R + 2) * (√(2 : ℝ) * ε) ∧
            (0 ≤ actualGap ∧ actualGap ≤ D₀ / (K₁ : ℝ) +
              ((R + ‖lamStar‖) * √(2 : ℝ) +
                3 * pivRegLip 2 2 0 0 0 discreteLoG3x3 * Bz) * ε) ∧
            |dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) + pivReg 0 0 0 discreteLoG3x3
                (ADMM.ergodicAvg zA K₁) -
                pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar| ≤
              (D₀ + ‖lamStar‖ * D₀Plus) / (K₁ : ℝ) +
                ((R + ‖lamStar‖ * (R + 3)) * √(2 : ℝ) +
                  3 * pivRegLip 2 2 0 0 0 discreteLoG3x3 * Bz) * ε := by
  intro w uHat zStar lamStar
  have hu_ne : uHat 0 ≠ uHat 1 := fun h ↦ by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) h
    simp [uHat] at h0
  have hzStar_ne : zStar ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) h
    simp [zStar] at h0
  have hlamStar_ne : lamStar ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) ↦ v 1 (0, (0, 0)))
      h
    simp [lamStar] at h0
  have hw_nn : ∀ i ℓ, 0 ≤ w i ℓ := fun i _ ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w sqLoss uHat u : EReal))
      (fun u ↦ (pivReg 0 0 0 discreteLoG3x3 u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap 2 (Grid 2 2)) 0 (consensusOp 2 (Grid 2 2) zStar) zStar lamStar :=
    bounded_witness_saddle
  obtain ⟨xA, zA, dA, htraj⟩ := exists_consensusAdmmAdamTraj_l2 (1 / 100) 1 hw_nn uHat one_pos
    0 0 0 discreteLoG3x3
  obtain ⟨hzA0, hxA0, hdA0, hstepA⟩ := isConsensusAdmmAdamTraj_iff.mp htraj
  have hz0_x : ∀ p : Grid 2 2, zA 0 (0, p) = 1 / 40 := fun p ↦ by
    rw [hzA0, consensusAdmmInitZ_def]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, uHat, PiLp.add_apply]
    norm_num
  have hz0_y : ∀ p : Grid 2 2, zA 0 (1, p) = 0 := fun p ↦ by
    rw [hzA0, consensusAdmmInitZ_def]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, uHat, PiLp.add_apply]
    norm_num
  have hd0_0x : ∀ p : Grid 2 2, dA 0 0 (0, p) = -1 / 40 := fun p ↦ by
    rw [hdA0, consensusAdmmInitD_apply]
    simp only [PiLp.sub_apply, uHat, ← hzA0, hz0_x p]
    norm_num
  have hd0_0y : ∀ p : Grid 2 2, dA 0 0 (1, p) = 0 := fun p ↦ by
    rw [hdA0, consensusAdmmInitD_apply]
    simp only [PiLp.sub_apply, uHat, ← hzA0, hz0_y p]
    norm_num
  have hd0_1x : ∀ p : Grid 2 2, dA 0 1 (0, p) = 1 / 40 := fun p ↦ by
    rw [hdA0, consensusAdmmInitD_apply]
    simp only [PiLp.sub_apply, uHat, ← hzA0, hz0_x p]
    norm_num
  have hd0_1y : ∀ p : Grid 2 2, dA 0 1 (1, p) = 0 := fun p ↦ by
    rw [hdA0, consensusAdmmInitD_apply]
    simp only [PiLp.sub_apply, uHat, ← hzA0, hz0_y p]
    norm_num
  have hstep_rel : ∀ k : ℕ,
      (∀ p : Grid 2 2, zA k (0, p) = zA k (0, (0, 0)) ∧ zA k (1, p) = 0 ∧
        dA k 0 (0, p) = dA k 0 (0, (0, 0)) ∧ dA k 0 (1, p) = 0 ∧
        dA k 1 (0, p) = dA k 1 (0, (0, 0)) ∧ dA k 1 (1, p) = 0) →
      let z := zA k (0, (0, 0))
      let d0 := dA k 0 (0, (0, 0))
      let d1 := dA k 1 (0, (0, 0))
      let dz := z - 1 / 100
      let dd0 := d0 + 1 / 450
      let dd1 := d1 - 1 / 450
      let s := dd0 + dd1
      let m := dd0 - dd1
      let target := ((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i)
      (∀ p : Grid 2 2, xA (k + 1) 0 (0, p) = 1 / 100 + (9 / 11) * (dz - dd0) ∧
          xA (k + 1) 0 (1, p) = 0 ∧
          xA (k + 1) 1 (0, p) = 1 / 100 + (18 / 19) * (dz - dd1) ∧
          xA (k + 1) 1 (1, p) = 0 ∧
          target (0, p) = 1 / 100 + ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m) ∧
          target (1, p) = 0) ∧
        (∀ p : Grid 2 2, zA (k + 1) (0, p) = zA (k + 1) (0, (0, 0)) ∧ zA (k + 1) (1, p) = 0 ∧
          dA (k + 1) 0 (0, p) = dA (k + 1) 0 (0, (0, 0)) ∧ dA (k + 1) 0 (1, p) = 0 ∧
          dA (k + 1) 1 (0, p) = dA (k + 1) 1 (0, (0, 0)) ∧ dA (k + 1) 1 (1, p) = 0) ∧
        zA (k + 1) (0, (0, 0)) - target (0, (0, 0)) =
          (1 - (1 / 50 : ℝ) / (2 * |dz - ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m)| +
            1 / 100000000)) * (dz - ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m)) ∧
        (dA (k + 1) 0 (0, (0, 0)) + 1 / 450) + (dA (k + 1) 1 (0, (0, 0)) - 1 / 450) =
          -2 * (zA (k + 1) (0, (0, 0)) - target (0, (0, 0))) ∧
        (dA (k + 1) 0 (0, (0, 0)) + 1 / 450) - (dA (k + 1) 1 (0, (0, 0)) - 1 / 450) =
          -(27 / 209 : ℝ) * dz + (27 / 418) * s + (49 / 418) * m := by
    intro k hk z d0 d1 dz dd0 dd1 s m target
    obtain ⟨hxmin, hzstep, hdstep⟩ := hstepA k
    have hx_eq := (isAdmmXMin_dataTermSum_l2_scaled_iff hw_nn uHat one_pos (zA k) (dA k)
      (xA (k + 1))).mp hxmin
    have hx_p : ∀ p : Grid 2 2,
        xA (k + 1) 0 (0, p) = 1 / 100 + (9 / 11) * (dz - dd0) ∧
        xA (k + 1) 0 (1, p) = 0 ∧
        xA (k + 1) 1 (0, p) = 1 / 100 + (18 / 19) * (dz - dd1) ∧
        xA (k + 1) 1 (1, p) = 0 ∧
        target (0, p) = 1 / 100 + ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m) ∧
        target (1, p) = 0 := fun p ↦ by
      obtain ⟨hzp0, hzp1, hd0p0, hd0p1, hd1p0, hd1p1⟩ := hk p
      have hx00 : xA (k + 1) 0 (0, p) = 1 / 100 + (9 / 11) * (dz - dd0) := by
        rw [hx_eq 0, l2DataProx_apply, l2ProxScalar_def]
        simp only [w, uHat, PiLp.sub_apply, hzp0, hd0p0]
        change (2 * (1 / 3 : ℝ) ^ 2 * 0 + 1 * (z - d0)) / (2 * (1 / 3) ^ 2 + 1) =
          1 / 100 + (9 / 11) * (dz - dd0)
        dsimp only [dz, dd0]
        ring
      have hx01 : xA (k + 1) 0 (1, p) = 0 := by
        rw [hx_eq 0, l2DataProx_apply, l2ProxScalar_def]
        simp only [w, uHat, PiLp.sub_apply, hzp1, hd0p1]
        norm_num
      have hx10 : xA (k + 1) 1 (0, p) = 1 / 100 + (18 / 19) * (dz - dd1) := by
        rw [hx_eq 1, l2DataProx_apply, l2ProxScalar_def]
        simp only [w, uHat, PiLp.sub_apply, hzp0, hd1p0]
        change (2 * (1 / 6 : ℝ) ^ 2 * (1 / 20) + 1 * (z - d1)) / (2 * (1 / 6) ^ 2 + 1) =
          1 / 100 + (18 / 19) * (dz - dd1)
        dsimp only [dz, dd1]
        ring
      have hx11 : xA (k + 1) 1 (1, p) = 0 := by
        rw [hx_eq 1, l2DataProx_apply, l2ProxScalar_def]
        simp only [w, uHat, PiLp.sub_apply, hzp1, hd1p1]
        norm_num
      have htar0 : target (0, p) =
          1 / 100 + ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m) := by
        dsimp only [target]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, hx00, hx10,
          hd0p0, hd1p0]
        change (2 : ℝ)⁻¹ * (1 / 100 + 9 / 11 * (dz - dd0) + (1 / 100 + 18 / 19 * (dz - dd1))) +
            (2 : ℝ)⁻¹ * (d0 + d1) = _
        have hsum_d : d0 + d1 = s := by dsimp only [s, dd0, dd1]; ring
        rw [hsum_d]
        dsimp only [s, m]
        ring
      have htar1 : target (1, p) = 0 := by
        dsimp only [target]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, hx01, hx11,
          hd0p1, hd1p1]
        norm_num
      exact ⟨hx00, hx01, hx10, hx11, htar0, htar1⟩
    have hz_coord : ∀ ℓ : Fin 2 × Grid 2 2, zA (k + 1) ℓ - target ℓ =
        (1 - (1 / 50 : ℝ) / (2 * |zA k ℓ - target ℓ| + 1 / 100000000)) *
          (zA k ℓ - target ℓ) := fun ℓ ↦ by
      rw [hzstep]
      have hc := globalUpdateAdam_one_zeroReg_coord (1 / 100) 2 one_pos.le discreteLoG3x3
        ((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i) (zA k) ℓ
      simpa only [target, Nat.cast_ofNat] using by
        convert hc using 2; norm_num
    have hz1_x : ∀ p : Grid 2 2, zA (k + 1) (0, p) = zA (k + 1) (0, (0, 0)) := fun p ↦ by
      have hcp := hz_coord (0, p)
      have hc0 := hz_coord (0, (0, 0))
      rw [(hk p).1, (hx_p p).2.2.2.2.1, ← (hx_p (0, 0)).2.2.2.2.1] at hcp
      linarith
    have hz1_y : ∀ p : Grid 2 2, zA (k + 1) (1, p) = 0 := fun p ↦ by
      have hcp := hz_coord (1, p)
      rw [(hk p).2.1, (hx_p p).2.2.2.2.2] at hcp
      norm_num at hcp
      exact hcp
    have hd1_coord : ∀ p : Grid 2 2,
        dA (k + 1) 0 (0, p) = dA (k + 1) 0 (0, (0, 0)) ∧ dA (k + 1) 0 (1, p) = 0 ∧
        dA (k + 1) 1 (0, p) = dA (k + 1) 1 (0, (0, 0)) ∧ dA (k + 1) 1 (1, p) = 0 := fun p ↦ by
      have hd0p := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, p)) (hdstep 0)
      have hd00 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hdstep 0)
      have hd0p1 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (1, p)) (hdstep 0)
      have hd1p := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, p)) (hdstep 1)
      have hd10 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hdstep 1)
      have hd1p1 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (1, p)) (hdstep 1)
      simp only [PiLp.add_apply, PiLp.sub_apply] at hd0p hd00 hd0p1 hd1p hd10 hd1p1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hd0p, hd00, (hk p).2.2.1, (hx_p p).1, (hx_p (0, 0)).1, hz1_x p]
      · rw [hd0p1, (hk p).2.2.2.1, (hx_p p).2.1, hz1_y p]; ring
      · rw [hd1p, hd10, (hk p).2.2.2.2.1, (hx_p p).2.2.1, (hx_p (0, 0)).2.2.1, hz1_x p]
      · rw [hd1p1, (hk p).2.2.2.2.2, (hx_p p).2.2.2.1, hz1_y p]; ring
    have hz_err0 : zA (k + 1) (0, (0, 0)) - target (0, (0, 0)) =
        (1 - (1 / 50 : ℝ) / (2 * |dz - ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m)| +
          1 / 100000000)) * (dz - ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m)) := by
      have hcp := hz_coord (0, (0, 0))
      have htar00 := (hx_p (0, 0)).2.2.2.2.1
      have hsub : z - (1 / 100 + ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m)) =
          dz - ((369 / 418 : ℝ) * dz + (49 / 836) * s + (27 / 836) * m) := by
        dsimp only [dz]; ring
      rw [htar00] at hcp
      rw [hsub] at hcp
      change zA (k + 1) (0, (0, 0)) - target (0, (0, 0)) = _
      rw [htar00]
      exact hcp
    have hs'_eq : (dA (k + 1) 0 (0, (0, 0)) + 1 / 450) + (dA (k + 1) 1 (0, (0, 0)) - 1 / 450) =
        -2 * (zA (k + 1) (0, (0, 0)) - target (0, (0, 0))) := by
      have hd00 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hdstep 0)
      have hd10 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hdstep 1)
      simp only [PiLp.add_apply, PiLp.sub_apply] at hd00 hd10
      rw [hd00, hd10, (hx_p (0, 0)).1, (hx_p (0, 0)).2.2.1, (hx_p (0, 0)).2.2.2.2.1]
      change (d0 + (1 / 100 + 9 / 11 * (dz - dd0) - zA (k + 1) (0, (0, 0))) + 1 / 450) +
          (d1 + (1 / 100 + 18 / 19 * (dz - dd1) - zA (k + 1) (0, (0, 0))) - 1 / 450) =
        -2 * (zA (k + 1) (0, (0, 0)) -
          (1 / 100 + (369 / 418 * dz + 49 / 836 * s + 27 / 836 * m)))
      dsimp only [s, m, dd0, dd1]
      ring
    have hm'_eq : (dA (k + 1) 0 (0, (0, 0)) + 1 / 450) - (dA (k + 1) 1 (0, (0, 0)) - 1 / 450) =
        -(27 / 209 : ℝ) * dz + (27 / 418) * s + (49 / 418) * m := by
      have hd00 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hdstep 0)
      have hd10 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hdstep 1)
      simp only [PiLp.add_apply, PiLp.sub_apply] at hd00 hd10
      rw [hd00, hd10, (hx_p (0, 0)).1, (hx_p (0, 0)).2.2.1]
      change (d0 + (1 / 100 + 9 / 11 * (dz - dd0) - zA (k + 1) (0, (0, 0))) + 1 / 450) -
          (d1 + (1 / 100 + 18 / 19 * (dz - dd1) - zA (k + 1) (0, (0, 0))) - 1 / 450) =
        -(27 / 209 : ℝ) * dz + 27 / 418 * s + 49 / 418 * m
      dsimp only [s, m, dd0, dd1]
      ring
    refine ⟨hx_p, fun p ↦ ⟨hz1_x p, hz1_y p, hd1_coord p⟩, hz_err0, hs'_eq, hm'_eq⟩
  have hinv : ∀ k : ℕ,
      (∀ p : Grid 2 2, zA k (0, p) = zA k (0, (0, 0)) ∧ zA k (1, p) = 0 ∧
        dA k 0 (0, p) = dA k 0 (0, (0, 0)) ∧ dA k 0 (1, p) = 0 ∧
        dA k 1 (0, p) = dA k 1 (0, (0, 0)) ∧ dA k 1 (1, p) = 0) ∧
      |zA k (0, (0, 0)) - 1 / 100| ≤ 1 / 10 ∧
      |(dA k 0 (0, (0, 0)) + 1 / 450) - (dA k 1 (0, (0, 0)) - 1 / 450)| ≤ 1 / 20 ∧
      |(dA k 0 (0, (0, 0)) + 1 / 450) + (dA k 1 (0, (0, 0)) - 1 / 450)| ≤ 1 / 50 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun p ↦ ⟨by rw [hz0_x p, hz0_x (0, 0)], hz0_y p,
        by rw [hd0_0x p, hd0_0x (0, 0)], hd0_0y p, by rw [hd0_1x p, hd0_1x (0, 0)], hd0_1y p⟩,
        ?_, ?_, ?_⟩
      · rw [hz0_x (0, 0)]; norm_num
      · rw [hd0_0x (0, 0), hd0_1x (0, 0)]; norm_num
      · rw [hd0_0x (0, 0), hd0_1x (0, 0)]; norm_num
    | succ k ih =>
      obtain ⟨hk_coord, hdz_k, hm_k, hs_k⟩ := ih
      obtain ⟨_, hcoord', hz_err0, hs'_eq, hm'_eq⟩ := hstep_rel k hk_coord
      obtain ⟨_, hdz'_abs, hm'_abs, hs'_abs⟩ := bounded_witness_step_bounds hdz_k hm_k hs_k
      have hdz'_eq : zA (k + 1) (0, (0, 0)) - 1 / 100 =
          ((369 / 418 : ℝ) * (zA k (0, (0, 0)) - 1 / 100) +
            (49 / 836) * ((dA k 0 (0, (0, 0)) + 1 / 450) + (dA k 1 (0, (0, 0)) - 1 / 450)) +
            (27 / 836) * ((dA k 0 (0, (0, 0)) + 1 / 450) - (dA k 1 (0, (0, 0)) - 1 / 450))) +
          (1 - (1 / 50 : ℝ) / (2 * |(zA k (0, (0, 0)) - 1 / 100) -
              ((369 / 418 : ℝ) * (zA k (0, (0, 0)) - 1 / 100) +
                (49 / 836) * ((dA k 0 (0, (0, 0)) + 1 / 450) + (dA k 1 (0, (0, 0)) - 1 / 450)) +
                (27 / 836) * ((dA k 0 (0, (0, 0)) + 1 / 450) - (dA k 1 (0, (0, 0)) - 1 / 450)))| +
              1 / 100000000)) *
            ((zA k (0, (0, 0)) - 1 / 100) -
              ((369 / 418 : ℝ) * (zA k (0, (0, 0)) - 1 / 100) +
                (49 / 836) * ((dA k 0 (0, (0, 0)) + 1 / 450) + (dA k 1 (0, (0, 0)) - 1 / 450)) +
                (27 / 836) * ((dA k 0 (0, (0, 0)) +
                  1 / 450) - (dA k 1 (0, (0, 0)) - 1 / 450)))) := by
        have htar00 := ((hstep_rel k hk_coord).1 (0, 0)).2.2.2.2.1
        dsimp only at htar00 hz_err0
        linarith
      refine ⟨hcoord', ?_, ?_, ?_⟩
      · rw [hdz'_eq]; exact hdz'_abs
      · rw [hm'_eq]; exact hm'_abs
      · rw [hs'_eq, hz_err0]; exact hs'_abs
  have herr : ∀ k : ℕ, ‖zA (k + 1) - consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
      discreteLoG3x3 xA dA (k + 1)‖ ≤ 1 / 50 := fun k ↦ by
    obtain ⟨hk_coord, hdz_k, hm_k, hs_k⟩ := hinv k
    obtain ⟨hx_p, hcoord', hz_err0, _, _⟩ := hstep_rel k hk_coord
    obtain ⟨he_abs, _, _, _⟩ := bounded_witness_step_bounds hdz_k hm_k hs_k
    rw [consensusAdmmAdamRefZ_succ, exactGlobalUpdate_zeroReg]
    refine (norm_flowField_const_x_zero_y (1 / 100) (by norm_num) _ (fun p ↦ ?_)
      (fun p ↦ ?_)).trans_eq (by norm_num)
    · rw [PiLp.sub_apply, (hcoord' p).1]
      have htar_eq : ((((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) +
          (((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, dA k i)) (0, p) =
          (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i))
            (0, (0, 0)) := by
        simpa only [Nat.cast_ofNat] using
          ((hx_p p).2.2.2.2.1).trans ((hx_p (0, 0)).2.2.2.2.1).symm
      rw [htar_eq, hz_err0]
      exact he_abs
    · rw [PiLp.sub_apply, (hcoord' p).2.1]
      have htar_eq : ((((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) +
          (((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, dA k i)) (1, p) = 0 := by
        simpa only [Nat.cast_ofNat] using (hx_p p).2.2.2.2.2
      rw [htar_eq, sub_zero]
  have hgrad : ∀ k : ℕ, ‖globalUpdateGrad 2 1 0 0 0 discreteLoG3x3
      (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i))
      (zA (k + 1))‖ ≤ 1 / 25 := fun k ↦ by
    have hgrad_eq : globalUpdateGrad 2 1 0 0 0 discreteLoG3x3
        (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i))
        (zA (k + 1)) =
        (2 : ℝ) • (zA (k + 1) -
          consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl discreteLoG3x3 xA dA
            (k + 1)) := by
      rw [globalUpdateGrad_def, pivRegGrad_def, consensusAdmmAdamRefZ_succ,
        exactGlobalUpdate_zeroReg]
      simp [Nat.cast_ofNat]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [herr k]
  have hbdd : ∀ k : ℕ, ‖(1 : ℝ) • dA (k + 1) - lamStar‖ + 1 * √(2 : ℝ) *
      ‖zA (k + 1) - zStar‖ ≤ 1 := fun k ↦ by
    obtain ⟨hcoord', hdz', hm', hs'⟩ := hinv (k + 1)
    have hz_norm : ‖zA (k + 1) - zStar‖ ≤ 2 * (1 / 10 : ℝ) := by
      refine norm_flowField_const_x_zero_y (1 / 10) (by norm_num) _ (fun p ↦ ?_) (fun p ↦ ?_)
      · rw [PiLp.sub_apply, (hcoord' p).1]
        simpa [zStar] using hdz'
      · rw [PiLp.sub_apply, (hcoord' p).2.1]
        simp [zStar]
    have hd0_norm : ‖dA (k + 1) 0 - lamStar 0‖ ≤ 2 * (7 / 200 : ℝ) := by
      refine norm_flowField_const_x_zero_y (7 / 200) (by norm_num) _ (fun p ↦ ?_) (fun p ↦ ?_)
      · rw [PiLp.sub_apply, (hcoord' p).2.2.1]
        have hdd0 : |dA (k + 1) 0 (0, (0, 0)) + 1 / 450| ≤ 7 / 200 := by
          obtain ⟨hm1, hm2⟩ := abs_le.mp hm'
          obtain ⟨hs1, hs2⟩ := abs_le.mp hs'
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have heq0 : dA (k + 1) 0 (0, (0, 0)) - lamStar 0 (0, p) =
            dA (k + 1) 0 (0, (0, 0)) + 1 / 450 := by
          simp [lamStar]; ring
        rw [heq0]
        exact hdd0
      · rw [PiLp.sub_apply, (hcoord' p).2.2.2.1]
        simp [lamStar]
    have hd1_norm : ‖dA (k + 1) 1 - lamStar 1‖ ≤ 2 * (7 / 200 : ℝ) := by
      refine norm_flowField_const_x_zero_y (7 / 200) (by norm_num) _ (fun p ↦ ?_) (fun p ↦ ?_)
      · rw [PiLp.sub_apply, (hcoord' p).2.2.2.2.1]
        have hdd1 : |dA (k + 1) 1 (0, (0, 0)) - 1 / 450| ≤ 7 / 200 := by
          obtain ⟨hm1, hm2⟩ := abs_le.mp hm'
          obtain ⟨hs1, hs2⟩ := abs_le.mp hs'
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have heq1 : dA (k + 1) 1 (0, (0, 0)) - lamStar 1 (0, p) =
            dA (k + 1) 1 (0, (0, 0)) - 1 / 450 := by
          simp [lamStar]
        rw [heq1]
        exact hdd1
      · rw [PiLp.sub_apply, (hcoord' p).2.2.2.2.2]
        simp [lamStar]
    have hd_norm : ‖(1 : ℝ) • dA (k + 1) - lamStar‖ ≤ 1 / 10 := by
      rw [one_smul]
      have hsq : ‖dA (k + 1) - lamStar‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h0 : ‖(dA (k + 1) - lamStar) 0‖ ^ 2 ≤ (7 / 100 : ℝ) ^ 2 := by
          change ‖dA (k + 1) 0 - lamStar 0‖ ^ 2 ≤ (7 / 100 : ℝ) ^ 2
          exact sq_le_sq' (by linarith [norm_nonneg (dA (k + 1) 0 - lamStar 0)])
            (hd0_norm.trans_eq (by norm_num))
        have h1 : ‖(dA (k + 1) - lamStar) 1‖ ^ 2 ≤ (7 / 100 : ℝ) ^ 2 := by
          change ‖dA (k + 1) 1 - lamStar 1‖ ^ 2 ≤ (7 / 100 : ℝ) ^ 2
          exact sq_le_sq' (by linarith [norm_nonneg (dA (k + 1) 1 - lamStar 1)])
            (hd1_norm.trans_eq (by norm_num))
        linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hsqrt2 : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    nlinarith [norm_nonneg (zA (k + 1) - zStar)]
  have hx0_val : xA 0 0 (0, (0, 0)) = 0 := by
    rw [hxA0]; simp [uHat]
  have hx1_val : xA 1 0 (0, (0, 0)) = 9 / 220 := by
    have h0 := ((hstep_rel 0 (hinv 0).1).1 (0, 0)).1
    rw [hz0_x (0, 0), hd0_0x (0, 0)] at h0
    norm_num at h0
    exact h0
  have hx_ne : xA 1 ≠ xA 0 := fun h ↦ by
    have h0 := congr_arg (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) ↦ v 0 (0, (0, 0)))
      h
    rw [hx1_val, hx0_val] at h0
    norm_num at h0
  have herr0_val : zA 1 (0, (0, 0)) - (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA 1 i) +
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA 0 i)) (0, (0, 0)) =
      (1 - (1 / 50 : ℝ) / (2 * (27 / 8360 : ℝ) + 1 / 100000000)) * (27 / 8360) := by
    have h0 := (hstep_rel 0 (hinv 0).1).2.2.1
    rw [hz0_x (0, 0), hd0_0x (0, 0), hd0_1x (0, 0)] at h0
    norm_num at h0 ⊢
    exact h0
  have hz_tilde_ne : zA 1 ≠
      consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl discreteLoG3x3 xA dA 1 := by
    intro h
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) h
    rw [consensusAdmmAdamRefZ_succ, exactGlobalUpdate_zeroReg] at h0
    have hsub : zA 1 (0, (0, 0)) - (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA 1 i) +
        ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA 0 i)) (0, (0, 0)) = 0 := by
      simp only [Nat.cast_ofNat] at h0
      rw [h0, sub_self]
    rw [herr0_val] at hsub
    norm_num at hsub
  have htar0_val : (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA 1 i) +
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA 0 i)) (0, (0, 0)) = 91 / 4180 := by
    have h0 := ((hstep_rel 0 (hinv 0).1).1 (0, 0)).2.2.2.2.1
    rw [hz0_x (0, 0), hd0_0x (0, 0), hd0_1x (0, 0)] at h0
    rw [h0]
    norm_num
  have hz_ne : zA 1 ≠ zA 0 := fun h ↦ by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) h
    rw [hz0_x (0, 0)] at h0
    linarith [herr0_val, htar0_val]
  refine ⟨hu_ne, hzStar_ne, hlamStar_ne, xA, zA, dA, hsad, htraj, hz_tilde_ne, hx_ne, hz_ne,
    herr, hgrad, hbdd, fun {K₁} hK₁ ↦ ?_⟩
  have hgrad' : ∀ k : ℕ, ‖globalUpdateGrad 2 1 0 0 0 discreteLoG3x3
      ((((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + (((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, dA k i))
      (zA (k + 1))‖ ≤ 1 / 25 := by
    simpa only [Nat.cast_ofNat] using hgrad
  have hrate := consensusAdmm_adam_bounded_rate_of_grad_tol two_pos w convexOn_sqLoss uHat
    one_pos le_rfl le_rfl le_rfl htraj hsad (by norm_num : (0 : ℝ) ≤ 1 / 25) zero_le_one hgrad'
    hbdd hK₁
  have hε_eq : (1 / 25 : ℝ) / (2 * 1) = 1 / 50 := by norm_num
  simp only [Nat.cast_ofNat] at hrate
  simpa only [hε_eq] using hrate

/-- **Unconditional non-degenerate summable-error Adam consensus ADMM joint witness**:
instantiates `consensusAdmm_adam_summable_rate` at `N = 2`, `Grid 2 2`, `η = 1 / 100`, `K₂ = 1`,
`ρ = 1`, `λ_s = λ_acc = λ_div = 0`, `w ≡ 1`, `φ = sqLoss`, `uHat 0 = 0`, and
`uHat 1 = constFlowField ![2, 0]`, proving that `zA k = zStar` and `dA k 0 + dA k 1 = 0` for all
`k` (while `xA 1 ≠ xA 0` and `dA 1 ≠ dA 0`), so the inner Adam subproblem errors vanish identically
and `consensusAdmm_adam_summable_rate` yields Lyapunov stability and all six $O(1/K_1)$ ergodic
convergence bounds. -/
theorem consensusAdmm_adam_summable_joint_witness :
    let w : Fin 2 → Fin 2 × Grid 2 2 → ℝ := fun _ _ ↦ 1
    let uHat : Fin 2 → FlowField (Grid 2 2) := fun i ↦
      if i = 0 then 0 else constFlowField (WithLp.toLp 2 ![2, 0])
    let zStar : FlowField (Grid 2 2) := constFlowField (WithLp.toLp 2 ![1, 0])
    let lamStar : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) := WithLp.toLp 2 fun i ↦
      if i = 0 then constFlowField (WithLp.toLp 2 ![-2, 0])
      else constFlowField (WithLp.toLp 2 ![2, 0])
    uHat 0 ≠ uHat 1 ∧ zStar ≠ 0 ∧ lamStar ≠ 0 ∧
      ∃ (xA : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2))) (zA : ℕ → FlowField (Grid 2 2))
        (dA : ℕ → PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2))),
        ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w sqLoss uHat u : EReal))
          (fun u ↦ (pivReg 0 0 0 discreteLoG3x3 u : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap 2 (Grid 2 2)) 0 (consensusOp 2 (Grid 2 2) zStar) zStar lamStar ∧
        IsConsensusAdmmAdamTraj (1 / 100) 1 w sqLoss uHat 1 0 0 0 discreteLoG3x3 xA zA dA ∧
        xA 1 ≠ xA 0 ∧ dA 1 ≠ dA 0 ∧
        (∀ k : ℕ, ‖zA (k + 1) - consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
            discreteLoG3x3 xA dA (k + 1)‖ = 0) ∧
        let zTilde := consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
          discreteLoG3x3 xA dA
        let S : ℝ := ∑' k, ‖zA (k + 1) - zTilde (k + 1)‖
        let SB : ℝ := √(2 : ℝ) * S
        let V : ℕ → ℝ := fun k ↦
          (1 / (1 : ℝ)) * ‖(1 : ℝ) • dA k - lamStar‖ ^ 2 + (2 : ℝ) * 1 * ‖zA k - zStar‖ ^ 2
        let M : ℝ := √(V 0) + 2 * √(2 * (1 : ℝ)) * SB
        let D₀ : ℝ := (1 / (2 * (1 : ℝ))) * ‖(1 : ℝ) • dA 0 - lamStar‖ ^ 2 +
          ((2 : ℝ) * 1 / 2) * ‖zA 0 - zStar‖ ^ 2
        let D₀Plus : ℝ := (1 / (2 * (1 : ℝ))) * (‖(1 : ℝ) • dA 0 - lamStar‖ + 1) ^ 2 +
          ((2 : ℝ) * 1 / 2) * ‖zA 0 - zStar‖ ^ 2
        let Bz : ℝ := ‖zStar‖ + √(2 * (1 : ℝ)) * M / (1 * √(2 : ℝ)) + S
        (∀ k : ℕ, √(V k) ≤ M ∧
            ‖(1 : ℝ) • dA k - lamStar‖ + 1 * √(2 : ℝ) * ‖zA k - zStar‖ ≤ √(2 * (1 : ℝ)) * M) ∧
          (∀ {K₁ : ℕ}, 0 < K₁ →
            let gap : ℝ := dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) +
              pivReg 0 0 0 discreteLoG3x3 (ADMM.ergodicAvg zTilde K₁) +
              ⟪lamStar, ADMM.ergodicAvg xA K₁ -
                consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zTilde K₁)⟫_ℝ -
              pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar
            let actualGap : ℝ := dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) +
              pivReg 0 0 0 discreteLoG3x3 (ADMM.ergodicAvg zA K₁) +
              ⟪lamStar, ADMM.ergodicAvg xA K₁ -
                consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zA K₁)⟫_ℝ -
              pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar
            (0 ≤ gap ∧ gap ≤ (D₀ + √(2 * (1 : ℝ)) * M * SB) / (K₁ : ℝ)) ∧
              ‖ADMM.ergodicAvg xA K₁ - consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zTilde K₁)‖ ≤
                (D₀Plus + (√(2 * (1 : ℝ)) * M + 1) * SB) / (K₁ : ℝ) ∧
              |dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) + pivReg 0 0 0 discreteLoG3x3
                  (ADMM.ergodicAvg zTilde K₁) -
                  pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar| ≤
                (D₀ + √(2 * (1 : ℝ)) * M * SB +
                  ‖lamStar‖ * (D₀Plus + (√(2 * (1 : ℝ)) * M + 1) * SB)) / (K₁ : ℝ) ∧
              ‖ADMM.ergodicAvg xA K₁ - consensusOp 2 (Grid 2 2) (ADMM.ergodicAvg zA K₁)‖ ≤
                (D₀Plus + (√(2 * (1 : ℝ)) * M + 2) * SB) / (K₁ : ℝ) ∧
              (0 ≤ actualGap ∧ actualGap ≤
                (D₀ + (√(2 * (1 : ℝ)) * M + ‖lamStar‖) * SB +
                  3 * pivRegLip 2 2 0 0 0 discreteLoG3x3 * Bz * S) / (K₁ : ℝ)) ∧
              |dataTermSum w sqLoss uHat (ADMM.ergodicAvg xA K₁) + pivReg 0 0 0 discreteLoG3x3
                  (ADMM.ergodicAvg zA K₁) -
                  pivRefinementObj w sqLoss uHat 0 0 0 discreteLoG3x3 zStar| ≤
                (D₀ + (√(2 * (1 : ℝ)) * M + ‖lamStar‖) * SB +
                  3 * pivRegLip 2 2 0 0 0 discreteLoG3x3 * Bz * S +
                  ‖lamStar‖ * (D₀Plus + (√(2 * (1 : ℝ)) * M + 2) * SB)) / (K₁ : ℝ)) := by
  intro w uHat zStar lamStar
  have hu_ne : uHat 0 ≠ uHat 1 := fun h ↦ by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) h
    simp [uHat] at h0
  have hzStar_ne : zStar ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) h
    simp [zStar] at h0
  have hlamStar_ne : lamStar ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) ↦ v 1 (0, (0, 0)))
      h
    simp [lamStar] at h0
  have hw_nn : ∀ i ℓ, 0 ≤ w i ℓ := fun _ _ ↦ zero_le_one
  have hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (dataTermSum w sqLoss uHat u : EReal))
      (fun u ↦ (pivReg 0 0 0 discreteLoG3x3 u : EReal)) (ContinuousLinearMap.id ℝ _)
      (negConsensusMap 2 (Grid 2 2)) 0 (consensusOp 2 (Grid 2 2) zStar) zStar lamStar := by
    rw [ADMM.isAdmmSaddlePoint_iff]
    have hfeas : (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2))))
        (consensusOp 2 (Grid 2 2) zStar) + negConsensusMap 2 (Grid 2 2) zStar = 0 := by
      ext i ℓ
      simp [PiLp.add_apply, consensusOp_apply, negConsensusMap_apply]
    refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
    · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
    · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def]
      have hpiv : ∀ u : FlowField (Grid 2 2), pivReg 0 0 0 discreteLoG3x3 u = 0 := fun u ↦ by
        simp [pivReg_def]
      rw [hpiv zStar, hpiv z, EReal.coe_zero, add_zero, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      simp only [dataTermSum_def, dataTerm_def, sqLoss_def, ContinuousLinearMap.id_apply, sub_zero,
        PiLp.inner_apply, PiLp.add_apply, negConsensusMap_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Fintype.sum_prod_type]
      simp only [w, uHat, zStar, lamStar, consensusOp_apply, constFlowField_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
      have hdiff :
          ∀ (a00 a01 b00 b01 a10 a11 b10 b11 : ℝ),
            0 ≤ (a00 - 1) ^ 2 + (b00 - 1) ^ 2 + a01 ^ 2 + b01 ^ 2 +
              ((a10 - 1) ^ 2 + (b10 - 1) ^ 2 + a11 ^ 2 + b11 ^ 2) := fun _ _ _ _ _ _ _ _ ↦ by
        positivity
      have h4 :=
        add_nonneg
          (hdiff (x 0 (0, (0, 0))) (x 0 (1, (0, 0))) (x 1 (0, (0, 0))) (x 1 (1, (0, 0)))
            (x 0 (0, (0, 1))) (x 0 (1, (0, 1))) (x 1 (0, (0, 1))) (x 1 (1, (0, 1))))
          (hdiff (x 0 (0, (1, 0))) (x 0 (1, (1, 0))) (x 1 (0, (1, 0))) (x 1 (1, (1, 0)))
            (x 0 (0, (1, 1))) (x 0 (1, (1, 1))) (x 1 (0, (1, 1))) (x 1 (1, (1, 1))))
      linarith [h4]
  obtain ⟨xA, zA, dA, htraj⟩ := exists_consensusAdmmAdamTraj_l2 (1 / 100) 1 hw_nn uHat one_pos
    0 0 0 discreteLoG3x3
  obtain ⟨hzA0, hxA0, hdA0, hstepA⟩ := isConsensusAdmmAdamTraj_iff.mp htraj
  have hz0 : zA 0 = zStar := by
    rw [hzA0, consensusAdmmInitZ_def]
    ext ⟨c, p⟩
    fin_cases c
    · simp [Fin.sum_univ_two, uHat, zStar]
    · simp [Fin.sum_univ_two, uHat, zStar]
  have hd0_sum : dA 0 0 + dA 0 1 = 0 := by
    have hsum := sum_consensusAdmmInitD_eq_zero two_pos uHat
    rw [Fin.sum_univ_two] at hsum
    rw [hdA0]
    exact hsum
  have hstep_sum_tar : ∀ k : ℕ, zA k = zStar → dA k 0 + dA k 1 = 0 →
      xA (k + 1) 0 + xA (k + 1) 1 = (2 : ℝ) • zStar ∧
        ((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) +
          ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i) = zStar := fun k hzk hdk ↦ by
    have hx_eq := (isAdmmXMin_dataTermSum_l2_scaled_iff hw_nn uHat one_pos (zA k) (dA k)
      (xA (k + 1))).mp (hstepA k).1
    have hsum_x : xA (k + 1) 0 + xA (k + 1) 1 = (2 : ℝ) • zStar := by
      ext ⟨c, p⟩
      fin_cases c
      · have hx0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, p)) (hx_eq 0)
        have hx1 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, p)) (hx_eq 1)
        have hdk0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, p)) hdk
        have hzk0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, p)) hzk
        simp only [PiLp.add_apply, PiLp.zero_apply, l2DataProx_apply, l2ProxScalar_def,
          PiLp.sub_apply, w, uHat, zStar, constFlowField_apply,
          Matrix.cons_val_zero] at hx0 hx1 hdk0 hzk0 ⊢
        change xA (k + 1) 0 (0, p) + xA (k + 1) 1 (0, p) = 2 * 1
        rw [hzk0] at hx0 hx1
        norm_num at hx0 hx1
        linarith
      · have hx0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (1, p)) (hx_eq 0)
        have hx1 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (1, p)) (hx_eq 1)
        have hdk1 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (1, p)) hdk
        have hzk1 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (1, p)) hzk
        simp only [PiLp.add_apply, PiLp.zero_apply, l2DataProx_apply, l2ProxScalar_def,
          PiLp.sub_apply, w, uHat, zStar, constFlowField_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hx0 hx1 hdk1 hzk1 ⊢
        change xA (k + 1) 0 (1, p) + xA (k + 1) 1 (1, p) = 2 * 0
        rw [hzk1] at hx0 hx1
        norm_num at hx0 hx1
        linarith
    have htar : ((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i) =
        zStar := by
      simp only [Fin.sum_univ_two, hsum_x, hdk, smul_zero, add_zero, smul_smul]
      norm_num
    exact ⟨hsum_x, htar⟩
  have hinv : ∀ k : ℕ, zA k = zStar ∧ dA k 0 + dA k 1 = 0 := by
    intro k
    induction k with
    | zero => exact ⟨hz0, hd0_sum⟩
    | succ k ih =>
      obtain ⟨hzk, hdk⟩ := ih
      obtain ⟨_, hzk', hdk'⟩ := hstepA k
      obtain ⟨hsum_x, htar⟩ := hstep_sum_tar k hzk hdk
      have hmin : IsMinOn (globalUpdateObj 2 1 0 0 0 discreteLoG3x3
          (((2 : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) + ((2 : ℝ)⁻¹ • ∑ i : Fin 2, dA k i)))
          Set.univ zStar := by
        rw [htar]
        intro u _
        change globalUpdateObj 2 1 0 0 0 discreteLoG3x3 zStar zStar ≤
          globalUpdateObj 2 1 0 0 0 discreteLoG3x3 zStar u
        rw [globalUpdateObj_def, globalUpdateObj_def, pivReg_def, pivReg_def]
        simp only [zero_mul, add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        positivity
      have hz_succ : zA (k + 1) = zStar := by
        rw [hzk', hzk]
        have hmin' : IsMinOn (globalUpdateObj 2 1 0 0 0 discreteLoG3x3
            ((((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) +
              (((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, dA k i))) Set.univ zStar := by
          simpa only [Nat.cast_ofNat] using hmin
        exact globalUpdateAdam_fixed_of_isMinOn (1 / 100) 2 one_pos.le le_rfl le_rfl le_rfl
          discreteLoG3x3 _ _ zStar hmin' 1
      have hd_succ : dA (k + 1) 0 + dA (k + 1) 1 = 0 := by
        rw [hdk' 0, hdk' 1, hz_succ]
        have hre : (dA k 0 + (xA (k + 1) 0 - zStar)) + (dA k 1 + (xA (k + 1) 1 - zStar)) =
            (dA k 0 + dA k 1) + ((xA (k + 1) 0 + xA (k + 1) 1) - (2 : ℝ) • zStar) := by
          ext ℓ
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hre, hdk, hsum_x, sub_self, add_zero]
      exact ⟨hz_succ, hd_succ⟩
  have hxmin0 := (hstepA 0).1
  have hx1_eq := (isAdmmXMin_dataTermSum_l2_scaled_iff hw_nn uHat one_pos (zA 0) (dA 0)
    (xA 1)).mp hxmin0
  have hx1_00 : xA 1 0 (0, (0, 0)) = 2 / 3 := by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0))) (hx1_eq 0)
    rw [l2DataProx_apply, l2ProxScalar_def] at h0
    have hd00 : dA 0 0 (0, (0, 0)) = -1 := by
      rw [hdA0, consensusAdmmInitD_apply, PiLp.sub_apply, ← hzA0, hz0]
      simp [uHat, zStar]
    rw [PiLp.sub_apply, hz0, hd00] at h0
    simp [w, uHat, zStar] at h0
    linarith
  have hx0_00 : xA 0 0 (0, (0, 0)) = 0 := by
    rw [hxA0]; simp [uHat]
  have hx_ne : xA 1 ≠ xA 0 := fun h ↦ by
    have h0 := congr_arg (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) ↦ v 0 (0, (0, 0)))
      h
    rw [hx1_00, hx0_00] at h0
    norm_num at h0
  have hd0_00 : dA 0 0 (0, (0, 0)) = -1 := by
    rw [hdA0, consensusAdmmInitD_apply, PiLp.sub_apply, ← hzA0, hz0]
    simp [uHat, zStar]
  have hd1_00 : dA 1 0 (0, (0, 0)) = -4 / 3 := by
    have h0 := congr_arg (fun f : FlowField (Grid 2 2) ↦ f (0, (0, 0)))
      ((hstepA 0).2.2 0)
    rw [PiLp.add_apply, PiLp.sub_apply, (hinv 1).1, hd0_00, hx1_00] at h0
    simp only [zStar, constFlowField_apply, Matrix.cons_val_zero] at h0
    linarith
  have hd_ne : dA 1 ≠ dA 0 := fun h ↦ by
    have h0 := congr_arg (fun v : PiLp 2 (fun _ : Fin 2 ↦ FlowField (Grid 2 2)) ↦ v 0 (0, (0, 0)))
      h
    rw [hd1_00, hd0_00] at h0
    norm_num at h0
  have herr_zero : ∀ k : ℕ, ‖zA (k + 1) - consensusAdmmAdamRefZ two_pos one_pos le_rfl le_rfl le_rfl
      discreteLoG3x3 xA dA (k + 1)‖ = 0 := fun k ↦ by
    have htar : (((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, xA (k + 1) i) +
        (((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, dA k i) = zStar := by
      simpa only [Nat.cast_ofNat] using (hstep_sum_tar k (hinv k).1 (hinv k).2).2
    rw [consensusAdmmAdamRefZ_succ, exactGlobalUpdate_zeroReg, htar, (hinv (k + 1)).1, sub_self,
      norm_zero]
  have hsum : Summable (fun k : ℕ ↦ ‖zA (k + 1) - consensusAdmmAdamRefZ two_pos one_pos le_rfl
      le_rfl le_rfl discreteLoG3x3 xA dA (k + 1)‖) := by
    simp only [herr_zero]
    exact summable_zero
  refine ⟨hu_ne, hzStar_ne, hlamStar_ne, xA, zA, dA, hsad, htraj, hx_ne, hd_ne, herr_zero, ?_⟩
  have hrate := consensusAdmm_adam_summable_rate two_pos w convexOn_sqLoss uHat one_pos le_rfl
    le_rfl le_rfl htraj hsad hsum
  simpa only [Nat.cast_ofNat] using hrate

end JointWitnesses

end Papers.arxiv_2512_11695
