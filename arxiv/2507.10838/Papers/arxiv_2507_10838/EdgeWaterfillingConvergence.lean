module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Ahmad Ali Khan, Dionysios
   S. Kalogerias, "Waterfilling at the Edge: Optimal Percentile Resource Allocation via
   Risk-Averse Reduction", arXiv:2507.10838 (v1), https://arxiv.org/abs/2507.10838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10838.StrongDualityAndDualSet

/-!
# Edge Waterfilling Algorithm and Inexact Dual Subgradient Convergence

Projected dual subgradient descent (Algorithm 1, `\label{alg:edge_waterfilling}`), positive
dual-iterate invariance via `dualPushThreshold`, inexact VaR perturbation analysis,
convergence rate guarantees for the time-averaged dual iterate $\bar{\mu}^{(n)}$
(**Theorem 3**, `\label{theorem:mu_opt_error}`, and uniform-$T$ **Corollary 1**,
`\label{corollary:tolerance_stepsize}`), the large-stepsize boundary counterexample hitting
$\mu^{(1)} = 0$ where $q(0) = +\infty$, and full joint non-vacuity instantiation on a
4-terminal asymmetric AWGN network.

## Main declarations

- `projInterval`, `projInterval_sq_dist_le`: orthogonal projection $\mathcal{P}_{\mathcal{D}}$
  onto $\mathcal{D} = [0, K_{\mathcal{D}}]$ and its non-expansiveness.
- `dualSubgradient`, `edgeWaterfillingStep`, `edgeWaterfillingTrajectory`, `timeAvgDualIterate`:
  subgradient $g_\mu$ (Equation (15)), projected update (Equation (14)), Algorithm 1 trajectory,
  and ergodic average $\bar{\mu}^{(n)} = \frac{1}{n}\sum_{i=0}^{n-1} \mu^{(i)}$.
- `dualPushThreshold`, `dualPushThreshold_pos`, `edgeWaterfillingTrajectory_ge_lower_bound`:
  intrinsic threshold ensuring all Algorithm 1 iterates remain strictly bounded away from $0$
  whenever $\mu^{(0)} \in (0, K_{\mathcal{D}}]$ and $\gamma \bar{P}_0 < \mathrm{dualPushThreshold}$.
- `edgeWaterfilling_convergence_bound`: **Theorem 3** (`\label{theorem:mu_opt_error}`) on
  Lemma 2's $\mathcal{D} = [0, K_{\mathcal{D}}]$ with no smuggled bound or positivity hypotheses.
- `edgeWaterfilling_sqrt_budget_bound`: **Corollary 1** (`\label{corollary:tolerance_stepsize}`)
  with $T$-uniform constants $K_{\mathrm{VaR}}, K_g, T_0 > 0$ valid for all $T \ge T_0$.
- `edgeWaterfilling_large_step_hits_zero_counterexample`: non-degenerate 2-terminal boundary
  counterexample showing that unrestricted $\gamma > 0$ (even at $\epsilon = 0$, $\gamma = 1$,
  $\mu^{(0)} = K_{\mathcal{D}} = 2$) can hit $\mu^{(1)} = 0$ where $q(0) = +\infty$.
- `fourTerminal_joint_nonvacuity`: joint instantiation of Lemma 1, Strong Duality, Theorem 2
  exact stationarity, Section 4 Remark 4, Lemma 2, Theorem 3, and Corollary 1.

## Source correspondence

- `main.tex` (`arXiv:2507.10838v1`), Section 3.3 Algorithm 1
  (`\label{alg:edge_waterfilling}`), Equations (14)–(15) (`\label{eqn:dual_descent}`,
  `\label{eqn:mu_subgradient}`), Theorem 3 (`\label{theorem:mu_opt_error}`), Corollary 1
  (`\label{corollary:tolerance_stepsize}`), and Section 4 evaluation setup.
  See `README.md#formalization-notes` for the positive-initialization and stepsize-guard
  clarifications on Theorem 3 and Corollary 1.
-/

public section

namespace Papers.arxiv_2507_10838

/-! ### Projection onto the Dual Set and Algorithm 1 Iterates -/

/-- Orthogonal projection $\mathcal{P}_{[0, K]}(x) = \min(\max(x, 0), K)$ onto the compact dual
interval $\mathcal{D} = [0, K_{\mathcal{D}}]$ (Equation (14)). -/
def projInterval (K x : ℝ) : ℝ :=
  min (max x 0) K

theorem projInterval_def (K x : ℝ) :
    projInterval K x = min (max x 0) K := by
  rw [projInterval]

theorem projInterval_mem_Icc {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    projInterval K x ∈ Set.Icc 0 K := by
  rw [projInterval_def, Set.mem_Icc]
  exact ⟨le_min (le_max_right _ _) hK, min_le_right _ _⟩

theorem projInterval_eq_self {y K : ℝ} (hy : y ∈ Set.Icc 0 K) :
    projInterval K y = y := by
  rw [projInterval_def, max_eq_left hy.1, min_eq_left hy.2]

theorem projInterval_sq_dist_le {K y : ℝ} (hy : y ∈ Set.Icc 0 K) (x : ℝ) :
    (projInterval K x - y) ^ 2 ≤ (x - y) ^ 2 := by
  rw [projInterval_def]
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_right hx0, min_eq_left (hy.1.trans hy.2)]
    nlinarith [hy.1]
  · rw [max_eq_left hx0]
    rcases le_total x K with hxK | hxK
    · rw [min_eq_left hxK]
    · rw [min_eq_right hxK]
      nlinarith [hy.2]

/-- Dual subgradient $g_\mu(t, \mu) = \bar{P}_0 - \mathbb{E}[p^*(\alpha, t, \mu, \sigma^2)]$
(Equation (15), `\label{eqn:mu_subgradient}`). -/
noncomputable def dualSubgradient {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (t μ : ℝ) : ℝ :=
  P₀ / (N_U : ℝ) - empExpect fun i ↦ optimalPolicy α t μ (σSq i)

theorem dualSubgradient_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ) (t μ : ℝ) :
    dualSubgradient α P₀ σSq t μ =
      P₀ / (N_U : ℝ) - empExpect fun i ↦ optimalPolicy α t μ (σSq i) := by
  rw [dualSubgradient]

/-- Single projected dual descent step $\mu^{(n)} = \mathcal{P}_{\mathcal{D}}(\mu^{(n-1)} -
\gamma g_\mu(\hat{t}^*, \mu^{(n-1)}))$ of Edge Waterfilling (Algorithm 1, Equation (14)). -/
noncomputable def edgeWaterfillingStep {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (K_D γ μ tHat : ℝ) : ℝ :=
  projInterval K_D (μ - γ * dualSubgradient α P₀ σSq tHat μ)

theorem edgeWaterfillingStep_def {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (K_D γ μ tHat : ℝ) :
    edgeWaterfillingStep α P₀ σSq K_D γ μ tHat =
      projInterval K_D (μ - γ * dualSubgradient α P₀ σSq tHat μ) := by
  rw [edgeWaterfillingStep]

/-- Recursive sequence of dual iterates $\mu^{(0)}, \mu^{(1)}, \dots$ generated by Algorithm 1
(`\label{alg:edge_waterfilling}`) given initial $\mu^{(0)}$ and inexact VaR estimates
$(\hat{t}^{(i)})_{i \ge 0}$. -/
noncomputable def edgeWaterfillingTrajectory {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (K_D γ μ₀ : ℝ) (tHatSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => μ₀
  | i + 1 =>
      edgeWaterfillingStep α P₀ σSq K_D γ
        (edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i) (tHatSeq i)

theorem edgeWaterfillingTrajectory_zero {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (K_D γ μ₀ : ℝ) (tHatSeq : ℕ → ℝ) :
    edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq 0 = μ₀ := by
  rw [edgeWaterfillingTrajectory]

theorem edgeWaterfillingTrajectory_succ {N_U : ℕ} (α P₀ : ℝ) (σSq : Fin N_U → ℝ)
    (K_D γ μ₀ : ℝ) (tHatSeq : ℕ → ℝ) (i : ℕ) :
    edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq (i + 1) =
      edgeWaterfillingStep α P₀ σSq K_D γ
        (edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i) (tHatSeq i) := by
  rw [edgeWaterfillingTrajectory]

/-- Time-averaged dual iterate $\bar{\mu}^{(n)} = \frac{1}{n}\sum_{i=0}^{n-1} \mu^{(i)}$
(Section 3.3). -/
noncomputable def timeAvgDualIterate (μSeq : ℕ → ℝ) (n : ℕ) : ℝ :=
  empExpect fun i : Fin n ↦ μSeq i.1

theorem timeAvgDualIterate_def (μSeq : ℕ → ℝ) (n : ℕ) :
    timeAvgDualIterate μSeq n = empExpect fun i : Fin n ↦ μSeq i.1 := by
  rw [timeAvgDualIterate]

/-! ### Positive-Iterate Invariance Threshold -/

/-- Intrinsic positive dual threshold below which the inexact dual subgradient
$g_\mu(\hat{t}, \mu)$ is guaranteed nonpositive (pushing $\mu$ upward away from $0$). -/
noncomputable def dualPushThreshold {N_U : ℕ} (P₀ ε : ℝ) (σSq : Fin N_U → ℝ) : ℝ :=
  if h : 0 < N_U then
    let hNe : (Finset.univ : Finset (Fin N_U)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)
    let σMin := Finset.univ.inf' hNe σSq
    let σMax := Finset.univ.sup' hNe σSq
    min ((P₀ / (N_U : ℝ) + σMax)⁻¹)
      (Real.exp (-ε) * σMin / (σMax * (P₀ / (N_U : ℝ) + σMin)))
  else 0

theorem dualPushThreshold_pos {N_U : ℕ} (hN : 0 < N_U) {P₀ : ℝ} (hP : 0 < P₀) (ε : ℝ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    0 < dualPushThreshold P₀ ε σSq := by
  rw [dualPushThreshold]
  split_ifs
  have hNe : (Finset.univ : Finset (Fin N_U)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  have hσMinPos : 0 < Finset.univ.inf' hNe σSq :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
  have hσMaxPos : 0 < Finset.univ.sup' hNe σSq :=
    lt_of_lt_of_le (hσ ⟨0, hN⟩) (Finset.le_sup' σSq (Finset.mem_univ ⟨0, hN⟩))
  have hAvgPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  exact lt_min (by positivity) (by positivity)

theorem dualPushThreshold_antitone_eps {N_U : ℕ} (hN : 0 < N_U) {P₀ ε₁ ε₂ : ℝ} (hP : 0 < P₀)
    (hε : ε₁ ≤ ε₂) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) :
    dualPushThreshold P₀ ε₂ σSq ≤ dualPushThreshold P₀ ε₁ σSq := by
  rw [dualPushThreshold, dualPushThreshold]
  split_ifs
  have hNe : (Finset.univ : Finset (Fin N_U)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  have hσMinPos : 0 < Finset.univ.inf' hNe σSq :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
  have hσMaxPos : 0 < Finset.univ.sup' hNe σSq :=
    lt_of_lt_of_le (hσ ⟨0, hN⟩) (Finset.le_sup' σSq (Finset.mem_univ ⟨0, hN⟩))
  have hAvgPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  refine min_le_min_left _ ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hε)) hσMinPos.le

/-- Whenever $0 < \mu \le \mathrm{dualPushThreshold}\ P_0\ \epsilon\ \sigma^2$ and
$|\hat{t} - t^*(\mu)| \le \epsilon$, every terminal receives at least $\bar{P}_0$ power, so the
inexact dual subgradient is nonpositive ($g_\mu(\hat{t}, \mu) \le 0$). -/
theorem dualSubgradient_nonpos_of_le_dualPushThreshold {N_U : ℕ} (hN : 0 < N_U)
    {α P₀ μ ε tHat : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hP : 0 < P₀) (hμPos : 0 < μ)
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (hμLe : μ ≤ dualPushThreshold P₀ ε σSq)
    (hTol : |tHat - optimalVar α μ σSq| ≤ ε) :
    dualSubgradient α P₀ σSq tHat μ ≤ 0 := by
  have hNe : (Finset.univ : Finset (Fin N_U)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let σMin := Finset.univ.inf' hNe σSq
  let σMax := Finset.univ.sup' hNe σSq
  have hσMinPos : 0 < σMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
  have hσMaxPos : 0 < σMax :=
    lt_of_lt_of_le (hσ ⟨0, hN⟩) (Finset.le_sup' σSq (Finset.mem_univ ⟨0, hN⟩))
  have hAvgPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  have hThreshEq : dualPushThreshold P₀ ε σSq =
      min ((P₀ / (N_U : ℝ) + σMax)⁻¹)
        (Real.exp (-ε) * σMin / (σMax * (P₀ / (N_U : ℝ) + σMin))) := by
    rw [dualPushThreshold]
    split_ifs
    rfl
  rw [hThreshEq] at hμLe
  have hμLe1 : μ ≤ (P₀ / (N_U : ℝ) + σMax)⁻¹ := hμLe.trans (min_le_left _ _)
  have hμLe2 : μ ≤ Real.exp (-ε) * σMin / (σMax * (P₀ / (N_U : ℝ) + σMin)) :=
    hμLe.trans (min_le_right _ _)
  rw [dualSubgradient_def]
  have hEachGe : ∀ i : Fin N_U, P₀ / (N_U : ℝ) ≤ optimalPolicy α tHat μ (σSq i) := by
    intro i
    rw [optimalPolicy_def]
    refine le_min ?_ ?_
    · refine le_trans ?_ (le_max_left _ _)
      have hInvGe : P₀ / (N_U : ℝ) + σMax ≤ μ⁻¹ := by
        have h1 : μ * (P₀ / (N_U : ℝ) + σMax) ≤ 1 := by
          calc μ * (P₀ / (N_U : ℝ) + σMax)
              ≤ (P₀ / (N_U : ℝ) + σMax)⁻¹ * (P₀ / (N_U : ℝ) + σMax) :=
                mul_le_mul_of_nonneg_right hμLe1 (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)
        have h2 : (P₀ / (N_U : ℝ) + σMax) * μ ≤ μ⁻¹ * μ := by
          rw [inv_mul_cancel₀ hμPos.ne']
          linarith
        exact le_of_mul_le_mul_right h2 hμPos
      have hAlphaInv : μ⁻¹ ≤ (μ * α)⁻¹ := by
        have hProd : μ * α ≤ μ := by nlinarith
        have h1 : μ⁻¹ * (μ * α) ≤ (μ * α)⁻¹ * (μ * α) := by
          rw [inv_mul_cancel₀ (mul_pos hμPos hα).ne']
          calc μ⁻¹ * (μ * α) ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_left hProd (by positivity)
            _ = 1 := inv_mul_cancel₀ hμPos.ne'
        exact le_of_mul_le_mul_right h1 (mul_pos hμPos hα)
      have hiLeMax : σSq i ≤ σMax := Finset.le_sup' σSq (Finset.mem_univ i)
      linarith
    · have hExpOpt : (μ * σMax)⁻¹ ≤ Real.exp (optimalVar α μ σSq) :=
        inv_mul_sup_le_exp_optimalVar hN hα hα1 hμPos hσ
      have htHatGe : optimalVar α μ σSq - ε ≤ tHat := by
        have := (abs_le.mp hTol).1
        linarith
      have hExpHat : Real.exp (-ε) * (μ * σMax)⁻¹ ≤ Real.exp tHat := by
        calc Real.exp (-ε) * (μ * σMax)⁻¹
            ≤ Real.exp (-ε) * Real.exp (optimalVar α μ σSq) :=
              mul_le_mul_of_nonneg_left hExpOpt (Real.exp_pos _).le
          _ = Real.exp (optimalVar α μ σSq - ε) := by
              rw [← Real.exp_add]
              ring_nf
          _ ≤ Real.exp tHat := Real.exp_le_exp.mpr htHatGe
      have hMul2 : μ * (σMax * (P₀ / (N_U : ℝ) + σMin)) ≤ Real.exp (-ε) * σMin :=
        (le_div_iff₀ (by positivity)).mp hμLe2
      have hMinCap : P₀ / (N_U : ℝ) + σMin ≤ σMin * (Real.exp (-ε) * (μ * σMax)⁻¹) := by
        have h1 : (P₀ / (N_U : ℝ) + σMin) * (μ * σMax) ≤
            (σMin * (Real.exp (-ε) * (μ * σMax)⁻¹)) * (μ * σMax) := by
          have hR : (σMin * (Real.exp (-ε) * (μ * σMax)⁻¹)) * (μ * σMax) =
              Real.exp (-ε) * σMin := by
            field_simp [(mul_pos hμPos hσMaxPos).ne']
          rw [hR]
          linarith
        exact le_of_mul_le_mul_right h1 (mul_pos hμPos hσMaxPos)
      have hMinExp : P₀ / (N_U : ℝ) ≤ σMin * (Real.exp tHat - 1) := by
        have h1 : σMin * (Real.exp (-ε) * (μ * σMax)⁻¹) ≤ σMin * Real.exp tHat :=
          mul_le_mul_of_nonneg_left hExpHat hσMinPos.le
        linarith
      have hExpSubPos : 0 ≤ Real.exp tHat - 1 := by
        by_contra hNeg
        push Not at hNeg
        have : σMin * (Real.exp tHat - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσMinPos.le hNeg.le
        linarith
      have hiGeMin : σMin ≤ σSq i := Finset.inf'_le _ (Finset.mem_univ i)
      exact hMinExp.trans (mul_le_mul_of_nonneg_right hiGeMin hExpSubPos)
  have hExpGe : P₀ / (N_U : ℝ) ≤ empExpect fun i ↦ optimalPolicy α tHat μ (σSq i) := by
    calc P₀ / (N_U : ℝ) = empExpect (fun _ : Fin N_U ↦ P₀ / (N_U : ℝ)) :=
          (empExpect_const hN _).symm
      _ ≤ empExpect fun i ↦ optimalPolicy α tHat μ (σSq i) := empExpect_mono hEachGe
  linarith

/-- Positive-iterate invariance for Algorithm 1: whenever $\mu^{(0)} \in (0, K_{\mathcal{D}}]$,
$\gamma > 0$, $\epsilon \ge 0$, $\gamma \bar{P}_0 < \mathrm{dualPushThreshold}\ P_0\ \epsilon\
\sigma^2$, and $|\hat{t}^{(i)} - t^*(\mu^{(i)})| \le \epsilon$, every iterate satisfies
$\mu_{\min} \le \mu^{(i)} \le K_{\mathcal{D}}$, where
$\mu_{\min} = \min(\mu^{(0)}, \mathrm{dualPushThreshold} - \gamma \bar{P}_0) > 0$. -/
theorem edgeWaterfillingTrajectory_ge_lower_bound {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {K_D μ₀ γ ε : ℝ} (hμ₀ : μ₀ ∈ Set.Ioc 0 K_D) (hγ : 0 < γ)
    (hStepSmall : γ * (P₀ / (N_U : ℝ)) < dualPushThreshold P₀ ε σSq)
    (tHatSeq : ℕ → ℝ)
    (htHat : ∀ i : ℕ, 0 ≤ tHatSeq i ∧
      |tHatSeq i - optimalVar α
        (edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i) σSq| ≤ ε) :
    let μMin := min μ₀ (dualPushThreshold P₀ ε σSq - γ * (P₀ / (N_U : ℝ)))
    0 < μMin ∧ ∀ i : ℕ,
      μMin ≤ edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i ∧
        edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i ≤ K_D := by
  intro μMin
  have hμMinPos : 0 < μMin := lt_min hμ₀.1 (sub_pos.mpr hStepSmall)
  have hμMinLeKD : μMin ≤ K_D := (min_le_left _ _).trans hμ₀.2
  refine ⟨hμMinPos, fun i ↦ ?_⟩
  induction i with
  | zero =>
    rw [edgeWaterfillingTrajectory_zero]
    exact ⟨min_le_left _ _, hμ₀.2⟩
  | succ i ih =>
    let μi := edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i
    have hμiPos : 0 < μi := lt_of_lt_of_le hμMinPos ih.1
    rw [edgeWaterfillingTrajectory_succ, edgeWaterfillingStep_def, projInterval_def]
    refine ⟨le_min ?_ hμMinLeKD, min_le_right _ _⟩
    refine le_trans ?_ (le_max_left _ _)
    by_cases hSmall : μi ≤ dualPushThreshold P₀ ε σSq
    · have hgNonpos : dualSubgradient α P₀ σSq (tHatSeq i) μi ≤ 0 :=
        dualSubgradient_nonpos_of_le_dualPushThreshold hN hα hα1 hP hμiPos hσ hSmall (htHat i).2
      have hMulNonpos : γ * dualSubgradient α P₀ σSq (tHatSeq i) μi ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hγ.le hgNonpos
      linarith [ih.1]
    · push Not at hSmall
      have hExpNonneg : 0 ≤ empExpect fun j ↦ optimalPolicy α (tHatSeq i) μi (σSq j) :=
        empExpect_nonneg fun j ↦ optimalPolicy_nonneg (htHat i).1 (hσ j)
      have hgLe : dualSubgradient α P₀ σSq (tHatSeq i) μi ≤ P₀ / (N_U : ℝ) := by
        rw [dualSubgradient_def]
        linarith
      have hStepLe : γ * dualSubgradient α P₀ σSq (tHatSeq i) μi ≤ γ * (P₀ / (N_U : ℝ)) :=
        mul_le_mul_of_nonneg_left hgLe hγ.le
      have hMinRight : μMin ≤ dualPushThreshold P₀ ε σSq - γ * (P₀ / (N_U : ℝ)) :=
        min_le_right _ _
      linarith

/-! ### Inexact VaR Perturbation and Subgradient Error Bounds -/

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  have hOrdered : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
    intro x y hxy
    have h1 : x - y + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
    have h2 : Real.exp y * (x - y + 1) ≤ Real.exp y * Real.exp (x - y) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
    have h3 : Real.exp y * Real.exp (x - y) = Real.exp x := by
      rw [← Real.exp_add]
      ring_nf
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.exp a) (Real.exp b),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), max_eq_right hab]
    exact hOrdered a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]
    exact hOrdered b a hba

private lemma abs_optimalPolicy_var_diff_le {α μ σSq t₁ t₂ : ℝ} (hσ : 0 < σSq) :
    |optimalPolicy α t₁ μ σSq - optimalPolicy α t₂ μ σSq| ≤
      σSq * Real.exp (max t₁ t₂) * |t₁ - t₂| := by
  rw [optimalPolicy_def, optimalPolicy_def]
  have hMinLip : ∀ c x y : ℝ, |min c x - min c y| ≤ |x - y| := by
    intro c x y
    rcases le_total c x with hcx | hcx <;> rcases le_total c y with hcy | hcy
    · rw [min_eq_left hcx, min_eq_left hcy, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hcx, min_eq_right hcy, abs_of_nonneg (sub_nonneg.mpr hcy),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hcx, min_eq_left hcy, abs_of_nonpos (sub_nonpos.mpr hcx),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hcx, min_eq_right hcy]
  have h1 := hMinLip (max ((μ * α)⁻¹ - σSq) 0) (σSq * (Real.exp t₁ - 1)) (σSq * (Real.exp t₂ - 1))
  have h2 : σSq * (Real.exp t₁ - 1) - σSq * (Real.exp t₂ - 1) =
      σSq * (Real.exp t₁ - Real.exp t₂) := by ring
  rw [h2, abs_mul, abs_of_pos hσ] at h1
  calc |min (max ((μ * α)⁻¹ - σSq) 0) (σSq * (Real.exp t₁ - 1)) -
          min (max ((μ * α)⁻¹ - σSq) 0) (σSq * (Real.exp t₂ - 1))|
      ≤ σSq * |Real.exp t₁ - Real.exp t₂| := h1
    _ ≤ σSq * (Real.exp (max t₁ t₂) * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_exp_le t₁ t₂) hσ.le
    _ = σSq * Real.exp (max t₁ t₂) * |t₁ - t₂| := by ring

/-- Subgradient perturbation bound under $\epsilon$-inexact VaR estimation:
$|g_\mu(\hat{t}, \mu) - g_\mu(t^*, \mu)| \le \epsilon \, \bar{\sigma}^2 \, K_{\mathrm{VaR}}$
whenever $|\hat{t} - t^*| \le \epsilon$ and $e^{\max(\hat{t}, t^*)} \le K_{\mathrm{VaR}}$. -/
theorem abs_dualSubgradient_diff_le {N_U : ℕ} (hN : 0 < N_U) {α P₀ μ tHat tStar ε K_VaR : ℝ}
    {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    (hTol : |tHat - tStar| ≤ ε) (hVarBnd : Real.exp (max tHat tStar) ≤ K_VaR) :
    |dualSubgradient α P₀ σSq tHat μ - dualSubgradient α P₀ σSq tStar μ| ≤
      ε * empExpect σSq * K_VaR := by
  rw [dualSubgradient_def, dualSubgradient_def]
  have hDiff : (P₀ / (N_U : ℝ) - empExpect fun i ↦ optimalPolicy α tHat μ (σSq i)) -
      (P₀ / (N_U : ℝ) - empExpect fun i ↦ optimalPolicy α tStar μ (σSq i)) =
      empExpect fun i ↦ optimalPolicy α tStar μ (σSq i) - optimalPolicy α tHat μ (σSq i) := by
    rw [sub_sub_sub_cancel_left, ← empExpect_sub]
  rw [hDiff, empExpect_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N_U : ℝ))]
  have hSum : |∑ i : Fin N_U, (optimalPolicy α tStar μ (σSq i) - optimalPolicy α tHat μ (σSq i))| ≤
      ∑ i : Fin N_U, (ε * σSq i * K_VaR) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_sub_comm]
    have hPt := abs_optimalPolicy_var_diff_le (α := α) (μ := μ) (t₁ := tHat) (t₂ := tStar) (hσ i)
    have hProd1 : σSq i * Real.exp (max tHat tStar) ≤ σSq i * K_VaR :=
      mul_le_mul_of_nonneg_left hVarBnd (hσ i).le
    have hProd2 : σSq i * Real.exp (max tHat tStar) * |tHat - tStar| ≤
        (σSq i * K_VaR) * ε :=
      mul_le_mul hProd1 hTol (abs_nonneg _) (mul_nonneg (hσ i).le
        ((Real.exp_pos _).le.trans hVarBnd))
    linarith [show (σSq i * K_VaR) * ε = ε * σSq i * K_VaR by ring]
  calc (1 / (N_U : ℝ)) *
        |∑ i : Fin N_U, (optimalPolicy α tStar μ (σSq i) - optimalPolicy α tHat μ (σSq i))|
      ≤ (1 / (N_U : ℝ)) * ∑ i : Fin N_U, (ε * σSq i * K_VaR) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = ε * ((1 / (N_U : ℝ)) * ∑ i : Fin N_U, σSq i) * K_VaR := by
        have hFactor : ∑ i : Fin N_U, (ε * σSq i * K_VaR) =
            (ε * K_VaR) * ∑ i : Fin N_U, σSq i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hFactor]
        ring
    _ = ε * empExpect σSq * K_VaR := by rw [empExpect_def]

/-! ### Jensen's Inequality for `dualFunc` and Explicit Telescoping Core -/

private lemma dualFunc_timeAvg_le_avg {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i) (n : ℕ) (hn : 0 < n)
    (μSeq : ℕ → ℝ) (hPos : ∀ i : Fin n, 0 < μSeq i.1) :
    dualFunc α P₀ σSq (timeAvgDualIterate μSeq n) ≤
      empExpect fun i : Fin n ↦ dualFunc α P₀ σSq (μSeq i.1) := by
  let μBar := timeAvgDualIterate μSeq n
  have hBarPos : 0 < μBar := by
    dsimp [μBar]
    rw [timeAvgDualIterate_def, empExpect_def]
    have hNonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    exact mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ hPos i) hNonempty)
  obtain ⟨tStar, ht0, _, _, hAtt⟩ := exists_dual_attaining_pair hN P₀ hα hα1 hBarPos hσ
  let pStar : Fin N_U → ℝ := fun j ↦ optimalPolicy α tStar μBar (σSq j)
  have hpStar : ∀ j, 0 ≤ pStar j := fun j ↦ optimalPolicy_nonneg ht0 (hσ j)
  let g := P₀ / (N_U : ℝ) - empExpect pStar
  have hPoint : ∀ i : Fin n,
      dualFunc α P₀ σSq μBar + g * (μSeq i.1 - μBar) ≤ dualFunc α P₀ σSq (μSeq i.1) :=
    fun i ↦ dualFunc_subgradient_le hN P₀ hα hα1 (hPos i) hσ hpStar tStar hAtt
  have hAvg : empExpect (fun i : Fin n ↦ dualFunc α P₀ σSq μBar + g * (μSeq i.1 - μBar)) ≤
      empExpect fun i : Fin n ↦ dualFunc α P₀ σSq (μSeq i.1) :=
    empExpect_mono hPoint
  have hLhs : empExpect (fun i : Fin n ↦ dualFunc α P₀ σSq μBar + g * (μSeq i.1 - μBar)) =
      dualFunc α P₀ σSq μBar := by
    rw [empExpect_add, empExpect_const hn, empExpect_smul, empExpect_sub, empExpect_const hn]
    have hBarEq : (empExpect fun i : Fin n ↦ μSeq i.1) = μBar := by
      dsimp [μBar]; rw [timeAvgDualIterate_def]
    rw [hBarEq]
    ring
  linarith

private lemma edgeWaterfilling_telescoping_explicit {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {K_D μStar μ₀ γ ε εBound μLo : ℝ} (hKD : 0 ≤ K_D)
    (hμStarMem : μStar ∈ Set.Icc 0 K_D) (hμStarPos : 0 < μStar)
    (hμStarOpt : ∀ μ : ℝ, 0 < μ → dualFunc α P₀ σSq μStar ≤ dualFunc α P₀ σSq μ)
    (hμ₀Mem : μ₀ ∈ Set.Icc 0 K_D) (hγ : 0 < γ) (hEps : 0 ≤ ε) (hEpsLe : ε ≤ εBound)
    (hμLoPos : 0 < μLo)
    (tHatSeq : ℕ → ℝ)
    (hIterLo : ∀ i : ℕ, μLo ≤ edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i)
    (htHat : ∀ i : ℕ, 0 ≤ tHatSeq i ∧
      |tHatSeq i - optimalVar α
        (edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i) σSq| ≤ ε) :
    let σMin := Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
    let K_VaR := Real.exp εBound * max 1 ((μLo * α * σMin)⁻¹)
    let K_g := P₀ / (N_U : ℝ) + empExpect σSq * K_VaR + 1
    ∀ n : ℕ, 0 < n →
      let μSeq := edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq
      dualFunc α P₀ σSq (timeAvgDualIterate μSeq n) - cvarPrimalOptimalValue P₀ α σSq ≤
        |μ₀ - μStar| ^ 2 / (2 * (n : ℝ) * γ) +
          2 * ε * empExpect σSq * K_VaR * K_D + γ * K_g ^ 2 / 2 := by
  intro σMin K_VaR K_g n hn μSeq
  have hσMinPos : 0 < σMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
  have hKVaRPos : 0 < K_VaR := by
    dsimp [K_VaR]
    exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hAvgSigmaNonneg : 0 ≤ empExpect σSq := empExpect_nonneg fun i ↦ (hσ i).le
  have hAvgBudgetPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  have hIterMem : ∀ i : ℕ, μSeq i ∈ Set.Icc 0 K_D := by
    intro i
    induction i with
    | zero =>
      dsimp [μSeq]
      rw [edgeWaterfillingTrajectory_zero]
      exact hμ₀Mem
    | succ i _ =>
      dsimp [μSeq]
      rw [edgeWaterfillingTrajectory_succ, edgeWaterfillingStep_def]
      exact projInterval_mem_Icc hKD _
  have hIterPos : ∀ i : ℕ, 0 < μSeq i := fun i ↦ lt_of_lt_of_le hμLoPos (hIterLo i)
  have hExpStarLe : ∀ i : ℕ, Real.exp (optimalVar α (μSeq i) σSq) ≤ max 1 ((μLo * α * σMin)⁻¹) := by
    intro i
    refine (exp_optimalVar_le hN hα hα1 (hIterPos i) hσ).trans (max_le_max_left 1 ?_)
    have hProd : μLo * α * σMin ≤ μSeq i * α * σMin :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hIterLo i) hα.le) hσMinPos.le
    have h1 : (μSeq i * α * σMin)⁻¹ * (μLo * α * σMin) ≤
        (μLo * α * σMin)⁻¹ * (μLo * α * σMin) := by
      rw [inv_mul_cancel₀ (mul_pos (mul_pos hμLoPos hα) hσMinPos).ne']
      calc (μSeq i * α * σMin)⁻¹ * (μLo * α * σMin)
          ≤ (μSeq i * α * σMin)⁻¹ * (μSeq i * α * σMin) :=
            mul_le_mul_of_nonneg_left hProd
              (inv_nonneg.mpr (mul_pos (mul_pos (hIterPos i) hα) hσMinPos).le)
        _ = 1 := inv_mul_cancel₀ (mul_pos (mul_pos (hIterPos i) hα) hσMinPos).ne'
    exact le_of_mul_le_mul_right h1 (mul_pos (mul_pos hμLoPos hα) hσMinPos)
  have hExpMaxLe : ∀ i : ℕ, Real.exp (max (tHatSeq i) (optimalVar α (μSeq i) σSq)) ≤ K_VaR := by
    intro i
    have htHatLe : tHatSeq i ≤ optimalVar α (μSeq i) σSq + εBound := by
      have := (abs_le.mp (htHat i).2).2
      linarith
    have hMaxLe : max (tHatSeq i) (optimalVar α (μSeq i) σSq) ≤
        optimalVar α (μSeq i) σSq + εBound :=
      max_le htHatLe (by linarith)
    calc Real.exp (max (tHatSeq i) (optimalVar α (μSeq i) σSq))
        ≤ Real.exp (optimalVar α (μSeq i) σSq + εBound) := Real.exp_le_exp.mpr hMaxLe
      _ = Real.exp εBound * Real.exp (optimalVar α (μSeq i) σSq) := by
          rw [Real.exp_add, mul_comm]
      _ ≤ Real.exp εBound * max 1 ((μLo * α * σMin)⁻¹) :=
          mul_le_mul_of_nonneg_left (hExpStarLe i) (Real.exp_pos _).le
  have hGradBnd : ∀ i : ℕ, |dualSubgradient α P₀ σSq (tHatSeq i) (μSeq i)| ≤ K_g := by
    intro i
    rw [dualSubgradient_def]
    have hExpNonneg : 0 ≤ empExpect fun j ↦ optimalPolicy α (tHatSeq i) (μSeq i) (σSq j) :=
      empExpect_nonneg fun j ↦ optimalPolicy_nonneg (htHat i).1 (hσ j)
    have hExpLe : empExpect (fun j ↦ optimalPolicy α (tHatSeq i) (μSeq i) (σSq j)) ≤
        empExpect σSq * K_VaR := by
      calc empExpect (fun j ↦ optimalPolicy α (tHatSeq i) (μSeq i) (σSq j))
          ≤ empExpect (fun j ↦ σSq j * K_VaR) := by
            refine empExpect_mono fun j ↦ ?_
            refine (optimalPolicy_le_cap _ _ _ _).trans ?_
            have hExpLeK : Real.exp (tHatSeq i) ≤ K_VaR :=
              (Real.exp_le_exp.mpr (le_max_left _ _)).trans (hExpMaxLe i)
            have hSubLe : Real.exp (tHatSeq i) - 1 ≤ K_VaR := by linarith
            exact mul_le_mul_of_nonneg_left hSubLe (hσ j).le
        _ = empExpect σSq * K_VaR := by
            rw [empExpect_def, empExpect_def, ← Finset.sum_mul]
            ring
    rw [abs_le]
    dsimp [K_g]
    constructor <;> linarith
  have hStep : ∀ i : ℕ,
      2 * γ * (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) ≤
        (μSeq i - μStar) ^ 2 - (μSeq (i + 1) - μStar) ^ 2 +
          2 * γ * (ε * empExpect σSq * K_VaR * K_D) + γ ^ 2 * K_g ^ 2 := by
    intro i
    let tStar := optimalVar α (μSeq i) σSq
    let gHat := dualSubgradient α P₀ σSq (tHatSeq i) (μSeq i)
    let gStar := dualSubgradient α P₀ σSq tStar (μSeq i)
    have hProjSq : (μSeq (i + 1) - μStar) ^ 2 ≤ (μSeq i - γ * gHat - μStar) ^ 2 := by
      have hEq : μSeq (i + 1) = projInterval K_D (μSeq i - γ * gHat) := by
        dsimp [μSeq, gHat]
        rw [edgeWaterfillingTrajectory_succ, edgeWaterfillingStep_def]
      rw [hEq]
      exact projInterval_sq_dist_le hμStarMem _
    have hExpandSq : (μSeq i - γ * gHat - μStar) ^ 2 =
        (μSeq i - μStar) ^ 2 - 2 * γ * (gHat * (μSeq i - μStar)) + γ ^ 2 * gHat ^ 2 := by
      ring
    have hgHatSq : gHat ^ 2 ≤ K_g ^ 2 := by
      have h1 := hGradBnd i
      rw [abs_le] at h1
      nlinarith
    have hDiffG : |gHat - gStar| ≤ ε * empExpect σSq * K_VaR :=
      abs_dualSubgradient_diff_le hN hσ (htHat i).2 (hExpMaxLe i)
    have hDistBound : |μSeq i - μStar| ≤ K_D := by
      have hi := hIterMem i
      rw [Set.mem_Icc] at hi hμStarMem
      rw [abs_le]
      constructor <;> linarith
    have hErrProd : |(gStar - gHat) * (μSeq i - μStar)| ≤ ε * empExpect σSq * K_VaR * K_D := by
      rw [abs_mul, abs_sub_comm gStar gHat]
      exact mul_le_mul hDiffG hDistBound (abs_nonneg _)
        (mul_nonneg (mul_nonneg hEps hAvgSigmaNonneg) hKVaRPos.le)
    have hAtt := dualFunc_eq_lagrangian_optimalVar hN P₀ hα hα1 (hIterPos i) hσ
    have hSubGrad := dualFunc_subgradient_le hN P₀ hα hα1 hμStarPos hσ
      (fun j ↦ optimalPolicy_nonneg (optimalVar_nonneg α (μSeq i) σSq) (hσ j)) tStar hAtt
    have hgStar : dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar ≤
        gStar * (μSeq i - μStar) := by
      have hEq : gStar * (μStar - μSeq i) = -(gStar * (μSeq i - μStar)) := by ring
      dsimp [gStar] at hEq ⊢
      rw [dualSubgradient_def] at hEq ⊢
      linarith
    have hCross : gStar * (μSeq i - μStar) ≤
        gHat * (μSeq i - μStar) + ε * empExpect σSq * K_VaR * K_D := by
      have h1 := le_abs_self ((gStar - gHat) * (μSeq i - μStar))
      have h2 : (gStar - gHat) * (μSeq i - μStar) =
          gStar * (μSeq i - μStar) - gHat * (μSeq i - μStar) := by ring
      linarith
    have hMul2γ : 2 * γ * (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) ≤
        2 * γ * (gHat * (μSeq i - μStar) + ε * empExpect σSq * K_VaR * K_D) :=
      mul_le_mul_of_nonneg_left (hgStar.trans hCross) (by positivity)
    have hγSq : γ ^ 2 * gHat ^ 2 ≤ γ ^ 2 * K_g ^ 2 :=
      mul_le_mul_of_nonneg_left hgHatSq (sq_nonneg γ)
    linarith
  have hSumAll : ∀ k : ℕ, 2 * γ * ∑ i ∈ Finset.range k,
      (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) ≤
      (μSeq 0 - μStar) ^ 2 - (μSeq k - μStar) ^ 2 +
        (k : ℝ) * (2 * γ * (ε * empExpect σSq * K_VaR * K_D) + γ ^ 2 * K_g ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hStepM := hStep m
      have hCast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      rw [hCast]
      linarith
  have hSumStep := hSumAll n
  have hDropLast : 0 ≤ (μSeq n - μStar) ^ 2 := sq_nonneg _
  have hSumFin : ∑ i : Fin n, (dualFunc α P₀ σSq (μSeq i.1) - dualFunc α P₀ σSq μStar) =
      ∑ i ∈ Finset.range n, (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) n
  have hAvgGap : empExpect (fun i : Fin n ↦ dualFunc α P₀ σSq (μSeq i.1)) -
      dualFunc α P₀ σSq μStar ≤
      |μ₀ - μStar| ^ 2 / (2 * (n : ℝ) * γ) +
        ε * empExpect σSq * K_VaR * K_D + γ * K_g ^ 2 / 2 := by
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hDenomPos : 0 < 2 * (n : ℝ) * γ := by positivity
    have hExpectDiff : empExpect (fun i : Fin n ↦ dualFunc α P₀ σSq (μSeq i.1)) -
        dualFunc α P₀ σSq μStar =
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
          (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) := by
      rw [← hSumFin, empExpect_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, one_div_mul_cancel hnPos.ne',
        one_mul]
    rw [hExpectDiff]
    refine le_of_mul_le_mul_right ?_ hDenomPos
    have hμ₀Eq : μSeq 0 = μ₀ := edgeWaterfillingTrajectory_zero _ _ _ _ _ _ _
    rw [hμ₀Eq] at hSumStep
    have hMulEq : ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar)) * (2 * (n : ℝ) * γ) =
        2 * γ * ∑ i ∈ Finset.range n,
          (dualFunc α P₀ σSq (μSeq i) - dualFunc α P₀ σSq μStar) := by
      field_simp [hnPos.ne']
    rw [hMulEq]
    have hRhsEq : (|μ₀ - μStar| ^ 2 / (2 * (n : ℝ) * γ) +
        ε * empExpect σSq * K_VaR * K_D + γ * K_g ^ 2 / 2) * (2 * (n : ℝ) * γ) =
        (μ₀ - μStar) ^ 2 +
          (n : ℝ) * (2 * γ * (ε * empExpect σSq * K_VaR * K_D) + γ ^ 2 * K_g ^ 2) := by
      rw [sq_abs]
      field_simp [hDenomPos.ne']
      ring
    rw [hRhsEq]
    linarith
  have hJensen := dualFunc_timeAvg_le_avg hN (P₀ := P₀) hα hα1 hσ n hn μSeq
    (fun i ↦ hIterPos i.1)
  obtain ⟨μOpt, hμOptPos, _, _, _, _, _, _, hStrongOpt, _, _, _⟩ :=
    exists_dual_minimizer_and_strong_duality hN hα hα1 hP hσ
  have hDualOptLe : dualFunc α P₀ σSq μStar ≤ cvarPrimalOptimalValue P₀ α σSq := by
    rw [hStrongOpt]
    exact hμStarOpt μOpt hμOptPos
  have hExtraNonneg : 0 ≤ ε * empExpect σSq * K_VaR * K_D :=
    mul_nonneg (mul_nonneg (mul_nonneg hEps hAvgSigmaNonneg) hKVaRPos.le) hKD
  linarith

/-! ### Theorem 3 and Uniform-T Corollary 1 -/

/-- **Theorem 3 (Convergence Bound I, `\label{theorem:mu_opt_error}`)**:
On an $N_U$-terminal AWGN network with $N_U > 0$, $\alpha \in (0, 1]$, $P_0 > 0$, and
$\sigma_i^2 > 0$, let $\mathcal{D} = [0, K_{\mathcal{D}}]$ be Lemma 2's compact dual set
determined by any Slater vector $(\bar{p}, \bar{t})$ and reference $\tilde{\mu} > 0$, and let
$\mu^* > 0$ be any optimal dual multiplier. For any initial iterate
$\mu^{(0)} \in (0, K_{\mathcal{D}}]$, tolerance $\epsilon \ge 0$, stepsize $\gamma > 0$
satisfying the positivity guard $\gamma \bar{P}_0 < \mathrm{dualPushThreshold}\ P_0\ \epsilon\
\sigma^2$, and any Algorithm 1 trajectory with inexact VaR estimates
$0 \le \hat{t}^{(i)}$ obeying $|\hat{t}^{(i)} - t^*(\mu^{(i)})| \le \epsilon$, there exist
constants $K_{\mathrm{VaR}} > 0$ and $K_g > 0$ (independent of $n$ and of the trajectory
realization) such that for every iteration index $n > 0$,
$$q(\bar{\mu}^{(n)}) - P_R^* \le \frac{|\mu^{(0)} - \mu^*|^2}{2 n \gamma} +
2 \epsilon \bar{\sigma}^2 K_{\mathrm{VaR}} K_{\mathcal{D}} + \frac{\gamma K_g^2}{2}.$$ -/
theorem edgeWaterfilling_convergence_bound {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {pBar : Fin N_U → ℝ} (hSlater : slaterVector P₀ pBar) (tBar : ℝ)
    {μTilde μStar μ₀ γ ε : ℝ} (hμTilde : 0 < μTilde) (hμStarPos : 0 < μStar)
    (hμStarOpt : ∀ μ : ℝ, 0 < μ → dualFunc α P₀ σSq μStar ≤ dualFunc α P₀ σSq μ)
    (hμ₀ : μ₀ ∈ Set.Ioc 0 (dualBoundConst α P₀ σSq pBar tBar μTilde))
    (hγ : 0 < γ) (hEps : 0 ≤ ε)
    (hStepSmall : γ * (P₀ / (N_U : ℝ)) < dualPushThreshold P₀ ε σSq) :
    let K_D := dualBoundConst α P₀ σSq pBar tBar μTilde
    ∃ K_VaR K_g : ℝ, 0 < K_VaR ∧ 0 < K_g ∧
      ∀ tHatSeq : ℕ → ℝ,
        (∀ i : ℕ, 0 ≤ tHatSeq i ∧
          |tHatSeq i - optimalVar α
            (edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq i) σSq| ≤ ε) →
        ∀ n : ℕ, 0 < n →
          let μSeq := edgeWaterfillingTrajectory α P₀ σSq K_D γ μ₀ tHatSeq
          dualFunc α P₀ σSq (timeAvgDualIterate μSeq n) - cvarPrimalOptimalValue P₀ α σSq ≤
            |μ₀ - μStar| ^ 2 / (2 * (n : ℝ) * γ) +
              2 * ε * empExpect σSq * K_VaR * K_D + γ * K_g ^ 2 / 2 := by
  intro K_D
  have hKDPos : 0 < K_D := dualBoundConst_pos hN hα hα1 hμTilde hσ hSlater tBar
  have hμStarMem : μStar ∈ Set.Icc 0 K_D := by
    have hMem := optimal_dual_mem_optimalDualSet hN hα hα1 hμTilde hμStarPos hσ hSlater tBar
      (hμStarOpt μTilde hμTilde)
    rwa [optimalDualSet_def] at hMem
  let μMin := min μ₀ (dualPushThreshold P₀ ε σSq - γ * (P₀ / (N_U : ℝ)))
  have hμMinPos : 0 < μMin := lt_min hμ₀.1 (sub_pos.mpr hStepSmall)
  let σMin := Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
  let K_VaR := Real.exp ε * max 1 ((μMin * α * σMin)⁻¹)
  let K_g := P₀ / (N_U : ℝ) + empExpect σSq * K_VaR + 1
  have hKVaRPos : 0 < K_VaR :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hAvgSigmaNonneg : 0 ≤ empExpect σSq := empExpect_nonneg fun i ↦ (hσ i).le
  have hAvgBudgetPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  have hKgPos : 0 < K_g := by dsimp [K_g]; positivity
  refine ⟨K_VaR, K_g, hKVaRPos, hKgPos, fun tHatSeq htHat n hn ↦ ?_⟩
  have hInv := edgeWaterfillingTrajectory_ge_lower_bound hN hα hα1 hP hσ hμ₀ hγ hStepSmall
    tHatSeq htHat
  exact edgeWaterfilling_telescoping_explicit hN hα hα1 hP hσ hKDPos.le hμStarMem hμStarPos
    hμStarOpt ⟨hμ₀.1.le, hμ₀.2⟩ hγ hEps le_rfl hμMinPos tHatSeq (fun i ↦ (hInv.2 i).1) htHat n hn

/-- **Corollary 1 (Convergence Bound II, `\label{corollary:tolerance_stepsize}`)**:
With **budget-uniform** constants $K_{\mathrm{VaR}}, K_g > 0$ and threshold $T_0 > 0$
(independent of the iteration budget $T$), for every $T \ge T_0$, choosing VaR tolerance
$\epsilon = 1 / \sqrt{T}$ and stepsize $\gamma = 1 / \sqrt{T}$ yields the
$\mathcal{O}(1/\sqrt{T})$ optimality bound
$$q(\bar{\mu}^{(T)}) - P_R^* \le
\frac{|\mu^{(0)} - \mu^*|^2 + 4 \bar{\sigma}^2 K_{\mathrm{VaR}} K_{\mathcal{D}} + K_g^2}
{2 \sqrt{T}}.$$ -/
theorem edgeWaterfilling_sqrt_budget_bound {N_U : ℕ} (hN : 0 < N_U) {α P₀ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hP : 0 < P₀) {σSq : Fin N_U → ℝ} (hσ : ∀ i, 0 < σSq i)
    {pBar : Fin N_U → ℝ} (hSlater : slaterVector P₀ pBar) (tBar : ℝ)
    {μTilde μStar μ₀ : ℝ} (hμTilde : 0 < μTilde) (hμStarPos : 0 < μStar)
    (hμStarOpt : ∀ μ : ℝ, 0 < μ → dualFunc α P₀ σSq μStar ≤ dualFunc α P₀ σSq μ)
    (hμ₀ : μ₀ ∈ Set.Ioc 0 (dualBoundConst α P₀ σSq pBar tBar μTilde)) :
    let K_D := dualBoundConst α P₀ σSq pBar tBar μTilde
    ∃ K_VaR K_g : ℝ, ∃ T₀ : ℕ, 0 < K_VaR ∧ 0 < K_g ∧ 0 < T₀ ∧
      ∀ T : ℕ, T₀ ≤ T →
        ∀ tHatSeq : ℕ → ℝ,
          (∀ i : ℕ, 0 ≤ tHatSeq i ∧
            |tHatSeq i - optimalVar α
              (edgeWaterfillingTrajectory α P₀ σSq K_D (1 / Real.sqrt (T : ℝ)) μ₀ tHatSeq i)
              σSq| ≤ 1 / Real.sqrt (T : ℝ)) →
          let μSeq :=
            edgeWaterfillingTrajectory α P₀ σSq K_D (1 / Real.sqrt (T : ℝ)) μ₀ tHatSeq
          dualFunc α P₀ σSq (timeAvgDualIterate μSeq T) - cvarPrimalOptimalValue P₀ α σSq ≤
            (|μ₀ - μStar| ^ 2 + 4 * empExpect σSq * K_VaR * K_D + K_g ^ 2) /
              (2 * Real.sqrt (T : ℝ)) := by
  intro K_D
  have hKDPos : 0 < K_D := dualBoundConst_pos hN hα hα1 hμTilde hσ hSlater tBar
  have hμStarMem : μStar ∈ Set.Icc 0 K_D := by
    have hMem := optimal_dual_mem_optimalDualSet hN hα hα1 hμTilde hμStarPos hσ hSlater tBar
      (hμStarOpt μTilde hμTilde)
    rwa [optimalDualSet_def] at hMem
  let τ₁ := dualPushThreshold P₀ 1 σSq
  have hτ₁Pos : 0 < τ₁ := dualPushThreshold_pos hN hP 1 hσ
  let μLo := min μ₀ (τ₁ / 2)
  have hμLoPos : 0 < μLo := lt_min hμ₀.1 (half_pos hτ₁Pos)
  let σMin := Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) σSq
  let K_VaR := Real.exp 1 * max 1 ((μLo * α * σMin)⁻¹)
  let K_g := P₀ / (N_U : ℝ) + empExpect σSq * K_VaR + 1
  have hKVaRPos : 0 < K_VaR :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hAvgSigmaNonneg : 0 ≤ empExpect σSq := empExpect_nonneg fun i ↦ (hσ i).le
  have hAvgBudgetPos : 0 < P₀ / (N_U : ℝ) := div_pos hP (Nat.cast_pos.mpr hN)
  have hKgPos : 0 < K_g := by dsimp [K_g]; positivity
  let R := (2 * (P₀ / (N_U : ℝ))) / τ₁
  have hRPos : 0 < R := by dsimp [R]; positivity
  let T₀ := max 1 (Nat.ceil (R ^ 2))
  have hT₀Pos : 0 < T₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨K_VaR, K_g, T₀, hKVaRPos, hKgPos, hT₀Pos, fun T hTGe tHatSeq htHat ↦ ?_⟩
  have hTPosNat : 0 < T := lt_of_lt_of_le hT₀Pos hTGe
  have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTPosNat
  have hSqrtPos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTPos
  let γ := 1 / Real.sqrt (T : ℝ)
  have hγPos : 0 < γ := by dsimp [γ]; positivity
  have hTGe1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hTGe
  have hSqrtGe1 : 1 ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hTGe1
  have hγLe1 : γ ≤ 1 := by
    dsimp [γ]
    exact (div_le_one hSqrtPos).mpr hSqrtGe1
  have hRSqLeT : R ^ 2 ≤ (T : ℝ) := by
    have hNat : Nat.ceil (R ^ 2) ≤ T := le_trans (le_max_right _ _) hTGe
    exact (Nat.le_ceil (R ^ 2)).trans (by exact_mod_cast hNat)
  have hRLeSqrt : R ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_sq hRPos.le]
    exact Real.sqrt_le_sqrt hRSqLeT
  have hStepHalf : γ * (P₀ / (N_U : ℝ)) ≤ τ₁ / 2 := by
    have h1 : 2 * (P₀ / (N_U : ℝ)) ≤ τ₁ * Real.sqrt (T : ℝ) := by
      have h2 := (div_le_iff₀ hτ₁Pos).mp hRLeSqrt
      linarith
    have h3 : (1 / Real.sqrt (T : ℝ)) * (P₀ / (N_U : ℝ)) * (2 * Real.sqrt (T : ℝ)) ≤
        (τ₁ / 2) * (2 * Real.sqrt (T : ℝ)) := by
      have hL : (1 / Real.sqrt (T : ℝ)) * (P₀ / (N_U : ℝ)) * (2 * Real.sqrt (T : ℝ)) =
          2 * (P₀ / (N_U : ℝ)) := by field_simp [hSqrtPos.ne']
      have hR' : (τ₁ / 2) * (2 * Real.sqrt (T : ℝ)) = τ₁ * Real.sqrt (T : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hτLe : τ₁ ≤ dualPushThreshold P₀ γ σSq :=
    dualPushThreshold_antitone_eps hN hP hγLe1 hσ
  have hStepSmall : γ * (P₀ / (N_U : ℝ)) < dualPushThreshold P₀ γ σSq := by linarith
  have hInv := edgeWaterfillingTrajectory_ge_lower_bound hN hα hα1 hP hσ hμ₀ hγPos hStepSmall
    tHatSeq htHat
  have hμLoLeMin : μLo ≤ min μ₀ (dualPushThreshold P₀ γ σSq - γ * (P₀ / (N_U : ℝ))) :=
    min_le_min_left μ₀ (by linarith)
  have hBound := edgeWaterfilling_telescoping_explicit hN hα hα1 hP hσ hKDPos.le hμStarMem
    hμStarPos hμStarOpt ⟨hμ₀.1.le, hμ₀.2⟩ hγPos hγPos.le hγLe1 hμLoPos tHatSeq
    (fun i ↦ hμLoLeMin.trans (hInv.2 i).1) htHat T hTPosNat
  have hAlg : |μ₀ - μStar| ^ 2 / (2 * (T : ℝ) * γ) +
      2 * γ * empExpect σSq * K_VaR * K_D + γ * K_g ^ 2 / 2 =
      (|μ₀ - μStar| ^ 2 + 4 * empExpect σSq * K_VaR * K_D + K_g ^ 2) /
        (2 * Real.sqrt (T : ℝ)) := by
    have hSqrtSq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTPos.le
    have hT1 : 2 * (T : ℝ) * γ = 2 * Real.sqrt (T : ℝ) := by
      dsimp [γ]
      calc 2 * (T : ℝ) * (1 / Real.sqrt (T : ℝ))
          = 2 * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (1 / Real.sqrt (T : ℝ)) := by
              rw [hSqrtSq]
        _ = 2 * Real.sqrt (T : ℝ) := by
              field_simp [hSqrtPos.ne']
    rw [hT1]
    dsimp [γ]
    field_simp [hSqrtPos.ne']
    ring
  linarith

/-! ### Boundary Counterexample: Unrestricted Stepsize Hits $\mu^{(1)} = 0$ -/

/-- **Erratum 3 Boundary Counterexample**: on the non-degenerate 2-terminal network
$\sigma^2 = (1, 2)$ with $\alpha = 1/2$, $P_0 = 20$ ($\bar{P}_0 = 10$), Slater vector
$(\bar{p}, \bar{t}) = (0, 0)$, and $\tilde{\mu} = 2$, Lemma 2 gives $K_{\mathcal{D}} = 2$.
Starting at $\mu^{(0)} = 2 \in (0, K_{\mathcal{D}}]$ with exact VaR $\hat{t}^{(0)} = t^*(2) = 0$
($\epsilon = 0$) and stepsize $\gamma = 1$ (corresponding to $T = 1$ in Corollary 1), the first
projected step lands on $\mu^{(1)} = 0$, where $q(0) = +\infty$ in `EReal`. -/
theorem edgeWaterfilling_large_step_hits_zero_counterexample :
    let K_D := dualBoundConst (1 / 2) 20 twoTerminalNoiseVar (fun _ ↦ 0) 0 2
    let μSeq := edgeWaterfillingTrajectory (1 / 2) 20 twoTerminalNoiseVar K_D 1 2 (fun _ ↦ 0)
    K_D = 2 ∧
      (2 : ℝ) ∈ Set.Ioc 0 K_D ∧
      optimalVar (1 / 2) 2 twoTerminalNoiseVar = 0 ∧
      μSeq 1 = 0 ∧
      dualFuncEReal (1 / 2) 20 twoTerminalNoiseVar (μSeq 1) = ⊤ := by
  intro K_D μSeq
  have hN : 0 < (2 : ℕ) := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hμ2 : (0 : ℝ) < 2 := by norm_num
  have hStat0 : varStationarityLhs (1 / 2) 2 twoTerminalNoiseVar 0 = 0 := by
    rw [varStationarityLhs_eq_empExpect_max hα hμ2]
    have hFun : (fun i : Fin 2 ↦
        max (1 - twoTerminalNoiseVar i * (2 * (1 / 2) * Real.exp 0)) 0) = fun _ ↦ 0 := by
      ext i
      fin_cases i <;>
        exact max_eq_right (by simp [Real.exp_zero])
    rw [hFun, empExpect_const hN]
  have hOpt0 : optimalVar (1 / 2) 2 twoTerminalNoiseVar = 0 :=
    (optimalVar_eq_of_kkt_of_lt_one hN hα hα1 hμ2 twoTerminalNoiseVar_pos le_rfl
      (by linarith) (Or.inl rfl)).symm
  have hDual2 : dualFunc (1 / 2) 20 twoTerminalNoiseVar 2 = 20 := by
    rw [dualFunc_eq_lagrangian_optimalVar hN 20 hα hα1.le hμ2 twoTerminalNoiseVar_pos, hOpt0]
    have hPol0 : (fun i : Fin 2 ↦ optimalPolicy (1 / 2) 0 2 (twoTerminalNoiseVar i)) =
        fun _ ↦ 0 := by
      ext i
      rw [optimalPolicy_def, Real.exp_zero, sub_self, mul_zero]
      exact min_eq_right (le_max_right _ _)
    rw [hPol0, lagrangian_def]
    simp only [linkRate_zero, sub_self, max_self, empExpect_const hN]
    norm_num
  have hKD : K_D = 2 := by
    dsimp [K_D]
    rw [dualBoundConst_def, hDual2]
    simp only [linkRate_zero, sub_self, max_self, empExpect_const hN]
    norm_num
  have hStep1 : μSeq 1 = 0 := by
    dsimp [μSeq]
    rw [edgeWaterfillingTrajectory_succ, edgeWaterfillingTrajectory_zero,
      edgeWaterfillingStep_def, dualSubgradient_def, hKD, projInterval_def]
    have hPol0 : (fun i : Fin 2 ↦ optimalPolicy (1 / 2) 0 2 (twoTerminalNoiseVar i)) =
        fun _ ↦ 0 := by
      ext i
      rw [optimalPolicy_def, Real.exp_zero, sub_self, mul_zero]
      exact min_eq_right (le_max_right _ _)
    rw [hPol0, empExpect_const hN]
    norm_num
  refine ⟨hKD, ⟨by norm_num, by linarith⟩, hOpt0, hStep1, ?_⟩
  rw [hStep1]
  exact dualFuncEReal_zero hN (1 / 2) 20 twoTerminalNoiseVar_pos

/-! ### Joint Non-Vacuity Instantiation on an Intended-Domain Multi-Terminal Network -/

/-- Noise variance vector $\sigma^2 = (1, 2, 4, 8)$ for a 4-terminal heterogeneous AWGN network
with average power budget $\bar{P}_0 = 5$ ($P_0 = 20$) and quantile level $\alpha = 1/2$
($N_\alpha = 2$, cf. Section 4). -/
def fourTerminalNoiseVar : Fin 4 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8

theorem fourTerminalNoiseVar_pos (i : Fin 4) : 0 < fourTerminalNoiseVar i := by
  fin_cases i <;> norm_num [fourTerminalNoiseVar]

/-- **Joint Non-Vacuity Witness (Section 4)**: on the 4-terminal asymmetric AWGN network
$\sigma^2 = (1, 2, 4, 8)$ with $P_0 = 20$ ($\bar{P}_0 = 5$) and $\alpha = 1/2 = 2/4$, all
hypotheses of Lemma 1, Theorem 1, Theorem 2 (with $t^* > 0$ and exact $\Phi(t^*) = 1/2$),
Strong Duality ($P_R^* = D_R^* = q(\mu^*)$), Section 4 Remark 4 ($\ge 3$ equal-rate terminals),
Lemma 2 ($\mu^* \in \mathcal{D} = [0, K_{\mathcal{D}}]$), Theorem 3, and uniform-$T$
Corollary 1 hold jointly on the Slater vector $(\bar{p}, \bar{t}) = (0, 0)$ and
$\tilde{\mu} = 1$. -/
theorem fourTerminal_joint_nonvacuity :
    ∃ (μStar tStar K_D K_VaR K_g : ℝ) (T₀ : ℕ),
      0 < μStar ∧ 0 < tStar ∧ 0 < K_D ∧ 0 < K_VaR ∧ 0 < K_g ∧ 0 < T₀ ∧
      μStar ∈ optimalDualSet (1 / 2) 20 fourTerminalNoiseVar (fun _ ↦ 0) 0 1 ∧
      varStationarityLhs (1 / 2) μStar fourTerminalNoiseVar tStar = 1 / 2 ∧
      3 ≤ (Finset.univ.filter fun i : Fin 4 ↦
        fourTerminalNoiseVar i ≤ Real.exp (-tStar) / (μStar * (1 / 2))).card ∧
      empExpect (fun i ↦ optimalPolicy (1 / 2) tStar μStar (fourTerminalNoiseVar i)) = 5 ∧
      dualOptimalValue (1 / 2) 20 fourTerminalNoiseVar =
        cvarPrimalOptimalValue 20 (1 / 2) fourTerminalNoiseVar ∧
      slaqOptimalValue 20 (1 / 2) fourTerminalNoiseVar =
        2 * dualFunc (1 / 2) 20 fourTerminalNoiseVar μStar ∧
      (∀ T : ℕ, T₀ ≤ T →
        ∀ tHatSeq : ℕ → ℝ,
          (∀ i : ℕ, 0 ≤ tHatSeq i ∧
            |tHatSeq i - optimalVar (1 / 2)
              (edgeWaterfillingTrajectory (1 / 2) 20 fourTerminalNoiseVar K_D
                (1 / Real.sqrt (T : ℝ)) K_D tHatSeq i)
              fourTerminalNoiseVar| ≤ 1 / Real.sqrt (T : ℝ)) →
          let μSeq := edgeWaterfillingTrajectory (1 / 2) 20 fourTerminalNoiseVar K_D
            (1 / Real.sqrt (T : ℝ)) K_D tHatSeq
          dualFunc (1 / 2) 20 fourTerminalNoiseVar (timeAvgDualIterate μSeq T) -
              cvarPrimalOptimalValue 20 (1 / 2) fourTerminalNoiseVar ≤
            (|K_D - μStar| ^ 2 + 4 * empExpect fourTerminalNoiseVar * K_VaR * K_D + K_g ^ 2) /
              (2 * Real.sqrt (T : ℝ))) := by
  have hN : 0 < (4 : ℕ) := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hαLt : (1 / 2 : ℝ) < 1 := by norm_num
  have hα1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hP : (0 : ℝ) < 20 := by norm_num
  have hSlater : slaterVector (N_U := 4) 20 (fun _ ↦ 0) := slaterVector_zero hN hP
  let K_D := dualBoundConst (1 / 2) 20 fourTerminalNoiseVar (fun _ ↦ 0) 0 1
  have hKDPos : 0 < K_D :=
    dualBoundConst_pos hN hα hα1 zero_lt_one fourTerminalNoiseVar_pos hSlater 0
  obtain ⟨μStar, hμStarPos, _, htStarPosOfLt, hGlobalMin, _, hStatEq, hTight, hStrong, _,
      hDualReal, _⟩ :=
    exists_dual_minimizer_and_strong_duality hN hα hα1 hP fourTerminalNoiseVar_pos
  have htStarPos : 0 < optimalVar (1 / 2) μStar fourTerminalNoiseVar := htStarPosOfLt hαLt
  have hMem : μStar ∈ optimalDualSet (1 / 2) 20 fourTerminalNoiseVar (fun _ ↦ 0) 0 1 :=
    optimal_dual_mem_optimalDualSet hN hα hα1 zero_lt_one hμStarPos fourTerminalNoiseVar_pos
      hSlater 0 (hGlobalMin 1 zero_lt_one)
  have hHalf : ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hStatHalf : varStationarityLhs (1 / 2) μStar fourTerminalNoiseVar
      (optimalVar (1 / 2) μStar fourTerminalNoiseVar) = 1 / 2 := by linarith
  have hCard := (card_equal_rate_ge_of_optimal (N_U := 4) (k := 2) hN (by norm_num) (by norm_num)
    hμStarPos fourTerminalNoiseVar_pos (by rw [hHalf]; exact hStatEq)).1
  rw [hHalf] at hCard
  have hSlaq := slaqOptimalValue_eq_mul_cvarPrimalOptimalValue (N_U := 4) (k := 2)
    hN (by norm_num) (by norm_num) hP.le fourTerminalNoiseVar_pos
  have hCeil : (Nat.ceil ((1 / 2 : ℝ) * (4 : ℕ)) : ℝ) = 2 := by norm_num
  dsimp only at hSlaq
  rw [hHalf, hCeil, hStrong] at hSlaq
  obtain ⟨K_VaR, K_g, T₀, hKVaRPos, hKgPos, hT₀Pos, hCor⟩ :=
    edgeWaterfilling_sqrt_budget_bound hN hα hα1 hP fourTerminalNoiseVar_pos hSlater 0
      zero_lt_one hμStarPos hGlobalMin (show K_D ∈ Set.Ioc 0 K_D from ⟨hKDPos, le_rfl⟩)
  refine ⟨μStar, optimalVar (1 / 2) μStar fourTerminalNoiseVar, K_D, K_VaR, K_g, T₀,
    hμStarPos, htStarPos, hKDPos, hKVaRPos, hKgPos, hT₀Pos, hMem, hStatHalf, hCard, ?_,
    hDualReal, hSlaq, hCor⟩
  have hAvg : (20 : ℝ) / ((4 : ℕ) : ℝ) = 5 := by norm_num
  linarith

end Papers.arxiv_2507_10838
