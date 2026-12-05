module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import Papers.arxiv_2510_08854.MethodologyILQR
public import Papers.arxiv_2510_08854.ACOCP
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# First-Hitting Horizon Sweep, Terminal Derivatives, Descent, and Exact LQ iLQR Convergence

Formalization of the convergence and optimality properties of the iterative Linear Quadratic
Regulator (iLQR) horizon sweep in Section 3 (`\label{sec:methodology}`, Methodology) of
Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman Sharma, and Suman Chakravorty,
*Optimal Control with Lyapunov Stability Guarantees for Space Applications* (`arXiv:2510.08854`),
verified under standard Lean axioms:

1. **First-hitting time horizon sweep**:
   `firstHittingTime` characterizing the minimal horizon $T$ entering the target sublevel set
   `Dynamics.hittingLevelSet W M`, the horizon-sweep infimum representation
   `acocpOptCost_eq_iInf_hitting_horizon` for `acocpOptCost`, and exact bridge identities and upper
   bounds relating `acocpCost` and `acocpOptCost` at `firstHittingTime` to `fhocpRegularizedCost`.
2. **Terminal cost first and second Fréchet derivatives**:
   `linearTerminalCostGradMap`, `linearTerminalCostHessMap`, `linearTerminalCost_hasFDerivAt`,
   `fderiv_linearTerminalCost`, and `linearTerminalCost_grad_hasFDerivAt` establishing
   $J_{x_T} = 2 P x_T$ and $J_{x_T x_T} = 2 P$ for symmetric terminal weights $P$.
3. **Feedforward descent and line-search cost reduction**:
   `ilqr_feedforward_descent` showing $Q_u \cdot k_t \le 0$ (strictly negative whenever $Q_u \ne 0$)
   for $Q_{uu} \succ 0$, and `ilqrQuadraticModel_lineSearch_reduction` proving the exact
   quadratic-model reduction $-\alpha(1 - \alpha/2)\,Q_u^\top Q_{uu}^{-1} Q_u$ along
   $\delta\mathbf{u} = \alpha k_t$ with strict decrease on $\alpha \in (0, 2)$.
4. **Multi-step LQ backward pass and one-iteration exact LQR convergence**:
   `ilqrLQBackwardHessian`, `ilqrLQBackwardGrad`, `ilqrLQFeedforwardSeq`, and
   `ilqrLQFeedbackSeq`, together with `ilqr_one_iteration_eq_lqrOptimal` proving that from any
   nominal control sequence $u_{\mathrm{nom}}$, one iLQR backward pass and unit-step ($\alpha = 1$)
   forward pass reproduce `Matrix.lqrOptimalTrajectory` and `Matrix.lqrOptimalControl` in a
   single iteration.
-/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2510_08854

/-! ### 1. First-Hitting Time Horizon Sweep -/

section FirstHittingSweep
variable {n m : Type*}

/-- Minimal horizon $T \in \mathbb{N}$ at which the rollout `Dynamics.autonomousRollout f x u T`
enters the sublevel set `Dynamics.hittingLevelSet W M`. -/
noncomputable def firstHittingTime (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (W : (n → ℝ) → ℝ) (M : ℝ) (x : n → ℝ) (u : ℕ → m → ℝ)
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M) : ℕ :=
  @Nat.find (fun T ↦ Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    (Classical.decPred _) h

/-- Definitional characterization of `firstHittingTime`. -/
theorem firstHittingTime_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (W : (n → ℝ) → ℝ) (M : ℝ) (x : n → ℝ) (u : ℕ → m → ℝ)
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M) :
    firstHittingTime f W M x u h =
      @Nat.find (fun T ↦ Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
        (Classical.decPred _) h := rfl

/-- At `firstHittingTime`, the rollout lies inside `Dynamics.hittingLevelSet W M`. -/
theorem firstHittingTime_mem {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {u : ℕ → m → ℝ}
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M) :
    Dynamics.autonomousRollout f x u (firstHittingTime f W M x u h) ∈
      Dynamics.hittingLevelSet W M :=
  @Nat.find_spec (fun T ↦ Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    (Classical.decPred _) h

/-- For every horizon `T` strictly smaller than `firstHittingTime`, the rollout has not yet
entered `Dynamics.hittingLevelSet W M`. -/
theorem not_mem_of_lt_firstHittingTime {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {u : ℕ → m → ℝ}
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    {T : ℕ} (hT : T < firstHittingTime f W M x u h) :
    Dynamics.autonomousRollout f x u T ∉ Dynamics.hittingLevelSet W M :=
  @Nat.find_min (fun T ↦ Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    (Classical.decPred _) h T hT

/-- `firstHittingTime` is at most any horizon `T` whose rollout belongs to
`Dynamics.hittingLevelSet W M`. -/
theorem firstHittingTime_le_of_mem {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {W : (n → ℝ) → ℝ} {M : ℝ} {x : n → ℝ} {u : ℕ → m → ℝ}
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    {T : ℕ} (hT : Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M) :
    firstHittingTime f W M x u h ≤ T :=
  @Nat.find_min' (fun T ↦ Dynamics.autonomousRollout f x u T ∈ Dynamics.hittingLevelSet W M)
    (Classical.decPred _) h T hT

/-- **Horizon-sweep characterization of `acocpOptCost`**: the optimal AC-OCP value equals the
infimum of `acocpCost f c P M x T u` over all horizons `T : ℕ` and control sequences
`u : ℕ → m → ℝ` reaching `terminalEllipsoid P M` at step `T`. -/
theorem acocpOptCost_eq_iInf_hitting_horizon [Fintype n]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (c : (n → ℝ) → (m → ℝ) → ℝ)
    (P : Matrix n n ℝ) (M : ℝ) (x : n → ℝ) :
    acocpOptCost f c P M x =
      sInf { r | ∃ (T : ℕ) (u : ℕ → m → ℝ),
        Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M ∧
          r = acocpCost f c P M x T u } := by
  rw [acocpOptCost_def, Dynamics.hittingLevelValue_def, terminalEllipsoid_def]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨T, u⟩, hTu, rfl⟩
    exact ⟨T, u, hTu, (acocpCost_def f c P M x T u).symm⟩
  · rintro ⟨T, u, hTu, rfl⟩
    exact ⟨(T, u), hTu, (acocpCost_def f c P M x T u).symm⟩

/-- At the first hitting time `T_hit = firstHittingTime f (linearTerminalCost P) M x u h'`,
`acocpCost` equals `fhocpRegularizedCost` at horizon `T_hit` plus the terminal sublevel slack
`M - linearTerminalCost P (x_{T_hit})`. -/
theorem acocpCost_firstHittingTime_eq_fhocpRegularizedCost_add_sub [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    {P : Matrix n n ℝ} {M : ℝ} {x : n → ℝ} {u : ℕ → m → ℝ}
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M) :
    let T_hit := firstHittingTime f (linearTerminalCost P) M x u (terminalEllipsoid_def P M ▸ h)
    acocpCost f c P M x T_hit u =
      fhocpRegularizedCost f c (linearTerminalCost P) T_hit x u +
        (M - linearTerminalCost P (Dynamics.autonomousRollout f x u T_hit)) := by
  intro T_hit
  rw [acocpCost_def]
  exact hittingCost_eq_fhocpRegularizedCost_add_sub_of_mem
    (firstHittingTime_mem (terminalEllipsoid_def P M ▸ h))

/-- When the rollout hits the sublevel boundary `linearTerminalCost P (x_{T_hit}) = M` at
`firstHittingTime`, `acocpCost` coincides identically with `fhocpRegularizedCost`. -/
theorem acocpCost_firstHittingTime_eq_fhocpRegularizedCost_of_eq [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    {P : Matrix n n ℝ} {M : ℝ} {x : n → ℝ} {u : ℕ → m → ℝ}
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M)
    (hW : linearTerminalCost P
      (Dynamics.autonomousRollout f x u
        (firstHittingTime f (linearTerminalCost P) M x u (terminalEllipsoid_def P M ▸ h))) = M) :
    let T_hit := firstHittingTime f (linearTerminalCost P) M x u (terminalEllipsoid_def P M ▸ h)
    acocpCost f c P M x T_hit u =
      fhocpRegularizedCost f c (linearTerminalCost P) T_hit x u := by
  intro T_hit
  rw [acocpCost_def]
  exact hittingCost_eq_fhocpRegularizedCost_of_eq hW

/-- Under nonnegative stage cost `c`, `acocpOptCost` is bounded above by the fixed-horizon
regularized cost `fhocpRegularizedCost` evaluated at `firstHittingTime` plus the terminal
sublevel slack `M - linearTerminalCost P (x_{T_hit})`. -/
theorem acocpOptCost_le_fhocpRegularizedCost_firstHittingTime_add_sub [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) {P : Matrix n n ℝ} {M : ℝ} {x : n → ℝ} {u : ℕ → m → ℝ}
    (h : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M) :
    let T_hit := firstHittingTime f (linearTerminalCost P) M x u (terminalEllipsoid_def P M ▸ h)
    acocpOptCost f c P M x ≤
      fhocpRegularizedCost f c (linearTerminalCost P) T_hit x u +
        (M - linearTerminalCost P (Dynamics.autonomousRollout f x u T_hit)) := by
  intro T_hit
  rw [acocpOptCost_def]
  exact hittingLevelValue_le_fhocpRegularizedCost_add_sub_of_mem hc
    (firstHittingTime_mem (terminalEllipsoid_def P M ▸ h))

end FirstHittingSweep

/-! ### 2. Terminal Value Fréchet Derivatives ($J_{x_T} = 2 P x_T$, $J_{x_T x_T} = 2 P$) -/

section TerminalDerivatives
variable {n : Type*} [Fintype n]

/-- Continuous linear functional $h \mapsto (2 P x) \cdot h$ representing the first Fréchet
derivative of `linearTerminalCost P` at `x`. -/
def linearTerminalCostGradMap (P : Matrix n n ℝ) (x : n → ℝ) : (n → ℝ) →L[ℝ] ℝ where
  toFun h := ((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ h
  map_add' h₁ h₂ := dotProduct_add _ h₁ h₂
  map_smul' c h := by simp [dotProduct_smul]
  cont := by
    unfold dotProduct
    fun_prop

/-- Definitional formula for `linearTerminalCostGradMap`. -/
theorem linearTerminalCostGradMap_def (P : Matrix n n ℝ) (x : n → ℝ) :
    (linearTerminalCostGradMap P x : (n → ℝ) → ℝ) = fun h ↦ ((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ h := rfl

/-- Pointwise evaluation of `linearTerminalCostGradMap`. -/
@[simp, grind =]
lemma linearTerminalCostGradMap_apply (P : Matrix n n ℝ) (x h : n → ℝ) :
    linearTerminalCostGradMap P x h = ((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ h := rfl

/-- Continuous linear operator $h \mapsto (2 P) h$ representing the second Fréchet derivative
(Hessian) of `linearTerminalCost P`. -/
def linearTerminalCostHessMap (P : Matrix n n ℝ) : (n → ℝ) →L[ℝ] (n → ℝ) where
  toFun h := ((2 : ℝ) • P) *ᵥ h
  map_add' h₁ h₂ := mulVec_add _ h₁ h₂
  map_smul' c h := mulVec_smul _ c h
  cont := by
    unfold Matrix.mulVec dotProduct
    fun_prop

/-- Definitional formula for `linearTerminalCostHessMap`. -/
theorem linearTerminalCostHessMap_def (P : Matrix n n ℝ) :
    (linearTerminalCostHessMap P : (n → ℝ) → (n → ℝ)) = fun h ↦ ((2 : ℝ) • P) *ᵥ h := rfl

/-- Pointwise evaluation of `linearTerminalCostHessMap`. -/
@[simp, grind =]
lemma linearTerminalCostHessMap_apply (P : Matrix n n ℝ) (h : n → ℝ) :
    linearTerminalCostHessMap P h = ((2 : ℝ) • P) *ᵥ h := rfl

/-- **Terminal value first derivative (`\label{sec:methodology}`, line 222)**: when `P` is
symmetric, `linearTerminalCost P` is Fréchet differentiable at every `x : n → ℝ` with derivative
$h \mapsto (2 P x) \cdot h$. -/
theorem linearTerminalCost_hasFDerivAt {P : Matrix n n ℝ} (hP : P.IsSymm) (x : n → ℝ) :
    HasFDerivAt (linearTerminalCost P) (linearTerminalCostGradMap P x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hxPh : ∀ h : n → ℝ, x ⬝ᵥ (P *ᵥ h) = (P *ᵥ x) ⬝ᵥ h := fun h ↦ by
    rw [dotProduct_mulVec, ← vecMul_transpose, hP.eq, dotProduct_comm]
  have hrem : ∀ h : n → ℝ,
      linearTerminalCost P (x + h) - linearTerminalCost P x - linearTerminalCostGradMap P x h =
        h ⬝ᵥ (P *ᵥ h) := by
    intro h
    rw [linearTerminalCost_def, linearTerminalCost_def, linearTerminalCostGradMap_apply,
      mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hxPh h,
      dotProduct_comm h (P *ᵥ x), smul_dotProduct, smul_eq_mul]
    ring
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := ∑ i : n, ∑ j : n, |P i j|
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hC1_pos : 0 < C + 1 := by linarith
  have hbound : ∀ h : n → ℝ, ‖h ⬝ᵥ (P *ᵥ h)‖ ≤ C * ‖h‖ ^ 2 := by
    intro h
    rw [Real.norm_eq_abs, dotProduct]
    calc
      |∑ i : n, h i * (P *ᵥ h) i| ≤ ∑ i : n, |h i * (P *ᵥ h) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : n, |h i| * |∑ j : n, P i j * h j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : n, ‖h‖ * (∑ j : n, |P i j| * ‖h‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul (norm_le_pi_norm h i) ?_ (abs_nonneg _) (norm_nonneg h)
        calc
          |∑ j : n, P i j * h j| ≤ ∑ j : n, |P i j * h j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : n, |P i j| * ‖h‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (abs_nonneg _)
      _ = C * ‖h‖ ^ 2 := by
        simp only [C, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
  refine Metric.eventually_nhds_iff.mpr ⟨c / (C + 1), div_pos hc hC1_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h1 : C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
  have h2 : C * ‖h‖ ≤ C * (c / (C + 1)) :=
    mul_le_mul_of_nonneg_left hh.le hC_nn
  have h3 : C * (c / (C + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ hC1_pos]
    nlinarith
  exact (hbound h).trans <| by
    rw [h1]
    exact mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg h)

/-- Explicit evaluation of `fderiv ℝ (linearTerminalCost P) x` when `P.IsSymm`. -/
theorem fderiv_linearTerminalCost {P : Matrix n n ℝ} (hP : P.IsSymm) (x h : n → ℝ) :
    fderiv ℝ (linearTerminalCost P) x h = ((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ h := by
  rw [(linearTerminalCost_hasFDerivAt hP x).fderiv, linearTerminalCostGradMap_apply]

/-- **Terminal value second derivative (`\label{sec:methodology}`, line 222)**: the gradient map
$x \mapsto 2 P x$ is Fréchet differentiable everywhere with derivative $h \mapsto (2 P) h$. -/
theorem linearTerminalCost_grad_hasFDerivAt (P : Matrix n n ℝ) (x : n → ℝ) :
    HasFDerivAt (fun z : n → ℝ ↦ (2 : ℝ) • (P *ᵥ z)) (linearTerminalCostHessMap P) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : n → ℝ,
      (2 : ℝ) • (P *ᵥ (x + h)) - (2 : ℝ) • (P *ᵥ x) - linearTerminalCostHessMap P h = 0 := by
    intro h
    rw [linearTerminalCostHessMap_apply, mulVec_add, smul_add, smul_mulVec]
    abel
  simp_rw [hrem]
  exact Asymptotics.isLittleO_zero _ _

end TerminalDerivatives

/-! ### 3. Feedforward Descent Direction and Line-Search Reduction -/

section FeedforwardDescent
variable {n m : Type*}

private lemma posDef_quad_pos {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) {v : k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma dotProduct_inv_eq_quad_feedforward [Fintype m] [DecidableEq m]
    (Q_u : m → ℝ) {Q_uu : Matrix m m ℝ} (hQuu : Q_uu.PosDef) :
    Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u) =
      ilqrFeedforwardGain Q_uu Q_u ⬝ᵥ (Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u) := by
  have hdet : IsUnit Q_uu.det := (isUnit_iff_isUnit_det _).mp hQuu.isUnit
  have hQuu_k : Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u = -Q_u := by
    rw [ilqrFeedforwardGain_def, mulVec_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [hQuu_k, ilqrFeedforwardGain_def, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]

/-- **Feedforward descent property**: whenever $Q_{uu} \succ 0$, the iLQR feedforward step
$k_t = -Q_{uu}^{-1} Q_u$ satisfies $Q_u \cdot k_t \le 0$, with strict inequality
$Q_u \cdot k_t < 0$ whenever $Q_u \ne 0$. -/
theorem ilqr_feedforward_descent [Fintype m] [DecidableEq m] (Q_u : m → ℝ)
    {Q_uu : Matrix m m ℝ} (hQuu : Q_uu.PosDef) :
    Q_u ⬝ᵥ ilqrFeedforwardGain Q_uu Q_u ≤ 0 ∧
      (Q_u ≠ 0 → Q_u ⬝ᵥ ilqrFeedforwardGain Q_uu Q_u < 0) := by
  have hdet : IsUnit Q_uu.det := (isUnit_iff_isUnit_det _).mp hQuu.isUnit
  have hQuu_k : Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u = -Q_u := by
    rw [ilqrFeedforwardGain_def, mulVec_neg, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hval : Q_u ⬝ᵥ ilqrFeedforwardGain Q_uu Q_u =
      -(ilqrFeedforwardGain Q_uu Q_u ⬝ᵥ (Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u)) := by
    rw [ilqrFeedforwardGain_def, dotProduct_neg,
      dotProduct_inv_eq_quad_feedforward Q_u hQuu, ilqrFeedforwardGain_def]
  have hnn : 0 ≤ ilqrFeedforwardGain Q_uu Q_u ⬝ᵥ (Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u) := by
    simpa only [star_trivial] using
      hQuu.posSemidef.dotProduct_mulVec_nonneg (ilqrFeedforwardGain Q_uu Q_u)
  refine ⟨by linarith, fun hQu ↦ ?_⟩
  have hk_ne : ilqrFeedforwardGain Q_uu Q_u ≠ 0 := by
    intro hk0
    apply hQu
    have hneg : -Q_u = 0 := by rw [← hQuu_k, hk0, mulVec_zero]
    exact neg_eq_zero.mp hneg
  linarith [posDef_quad_pos hQuu hk_ne]

/-- **Line-search quadratic model reduction**: evaluating `ilqrQuadraticModel` at $\delta x = 0$
and $\delta u = \alpha k_t$ yields $-\alpha(1 - \alpha/2)\,Q_u^\top Q_{uu}^{-1} Q_u$. -/
theorem ilqrQuadraticModel_lineSearch_reduction [Fintype n] [Fintype m] [DecidableEq m]
    (Q_x : n → ℝ) (Q_u : m → ℝ) (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ)
    {Q_uu : Matrix m m ℝ} (hQuu : Q_uu.PosDef) (alpha : ℝ) :
    ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu 0 (alpha • ilqrFeedforwardGain Q_uu Q_u) =
      -(alpha * (1 - alpha / 2)) * (Q_u ⬝ᵥ (Q_uu⁻¹ *ᵥ Q_u)) := by
  rw [ilqrQuadraticModel_def]
  simp only [mulVec_zero, dotProduct_zero, mul_zero, zero_add, add_zero, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← dotProduct_inv_eq_quad_feedforward Q_u hQuu, ilqrFeedforwardGain_def, dotProduct_neg]
  ring

/-- For every line-search step size $\alpha \in (0, 2)$ and non-stationary gradient $Q_u \ne 0$
with $Q_{uu} \succ 0$, the local quadratic model value at $(0, \alpha k_t)$ is strictly negative. -/
theorem ilqrQuadraticModel_lineSearch_neg_of_pos_lt_two [Fintype n] [Fintype m] [DecidableEq m]
    (Q_x : n → ℝ) {Q_u : m → ℝ} (hQu : Q_u ≠ 0) (Q_xx : Matrix n n ℝ) (Q_ux : Matrix m n ℝ)
    {Q_uu : Matrix m m ℝ} (hQuu : Q_uu.PosDef) {alpha : ℝ} (hα0 : 0 < alpha) (hα2 : alpha < 2) :
    ilqrQuadraticModel Q_x Q_u Q_xx Q_ux Q_uu 0 (alpha • ilqrFeedforwardGain Q_uu Q_u) < 0 := by
  rw [ilqrQuadraticModel_lineSearch_reduction Q_x Q_u Q_xx Q_ux hQuu alpha]
  have hdesc := (ilqr_feedforward_descent Q_u hQuu).2 hQu
  rw [ilqrFeedforwardGain_def, dotProduct_neg, neg_lt_zero] at hdesc
  have hcoeff : 0 < alpha * (1 - alpha / 2) := by nlinarith
  nlinarith

end FeedforwardDescent

/-! ### 4. Multi-Step LQ Backward Pass and One-Iteration Exact LQR Convergence -/

section LQOneStepConvergence
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Multi-step backward iLQR Hessian recursion at `k` steps from the terminal horizon `N` for
linear dynamics $(A, B)$ and quadratic cost $\frac{1}{2} x^\top Q x + \frac{1}{2} u^\top R u$
with terminal cost $x_N^\top P_f x_N$. -/
noncomputable def ilqrLQBackwardHessian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => (2 : ℝ) • Pf
  | k + 1 =>
      let Jxx := ilqrLQBackwardHessian A B Q R Pf k
      let Q_xx := ilqrQxx Q A Jxx
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu R B Jxx
      ilqrVxx Q_xx Q_ux Q_uu (ilqrFeedbackGain Q_uu Q_ux)

/-- At backward step `0`, `ilqrLQBackwardHessian` equals `(2 : ℝ) • Pf`. -/
@[simp, grind =]
lemma ilqrLQBackwardHessian_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) :
    ilqrLQBackwardHessian A B Q R Pf 0 = (2 : ℝ) • Pf := rfl

/-- One-step recursion for `ilqrLQBackwardHessian` at backward step `k + 1`. -/
@[simp, grind =]
lemma ilqrLQBackwardHessian_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (k : ℕ) :
    ilqrLQBackwardHessian A B Q R Pf (k + 1) =
      let Jxx := ilqrLQBackwardHessian A B Q R Pf k
      let Q_xx := ilqrQxx Q A Jxx
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu R B Jxx
      ilqrVxx Q_xx Q_ux Q_uu (ilqrFeedbackGain Q_uu Q_ux) := rfl

/-- Multi-step backward iLQR cost-to-go gradient recursion at `k` steps before horizon `N`
(corresponding to forward step `N - k`) along nominal trajectory `(x_nom, u_nom)`. -/
noncomputable def ilqrLQBackwardGrad (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => (2 : ℝ) • (Pf *ᵥ x_nom N)
  | k + 1 =>
      let t := N - (k + 1)
      let Jxx := ilqrLQBackwardHessian A B Q R Pf k
      let Jx := ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom k
      let Q_x := ilqrQx (Q *ᵥ x_nom t) A Jx
      let Q_u := ilqrQu R (u_nom t) B Jx
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu R B Jxx
      ilqrVx Q_x Q_u Q_ux Q_uu (ilqrFeedforwardGain Q_uu Q_u) (ilqrFeedbackGain Q_uu Q_ux)

/-- At backward step `0`, `ilqrLQBackwardGrad` equals `(2 : ℝ) • (Pf *ᵥ x_nom N)`. -/
@[simp, grind =]
lemma ilqrLQBackwardGrad_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) :
    ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom 0 = (2 : ℝ) • (Pf *ᵥ x_nom N) := rfl

/-- One-step recursion for `ilqrLQBackwardGrad` at backward step `k + 1`. -/
@[simp, grind =]
lemma ilqrLQBackwardGrad_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (k : ℕ) :
    ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom (k + 1) =
      let t := N - (k + 1)
      let Jxx := ilqrLQBackwardHessian A B Q R Pf k
      let Jx := ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom k
      let Q_x := ilqrQx (Q *ᵥ x_nom t) A Jx
      let Q_u := ilqrQu R (u_nom t) B Jx
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu R B Jxx
      ilqrVx Q_x Q_u Q_ux Q_uu (ilqrFeedforwardGain Q_uu Q_u) (ilqrFeedbackGain Q_uu Q_ux) := rfl

/-- Forward-indexed iLQR feedforward gain sequence `k_t` for `0 ≤ t < N` (and `0` for `t ≥ N`)
along nominal trajectory `(x_nom, u_nom)`. -/
noncomputable def ilqrLQFeedforwardSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) : m → ℝ :=
  if t < N then
    let Jxx := ilqrLQBackwardHessian A B Q R Pf (N - 1 - t)
    let Jx := ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom (N - 1 - t)
    let Q_u := ilqrQu R (u_nom t) B Jx
    let Q_uu := ilqrQuu R B Jxx
    ilqrFeedforwardGain Q_uu Q_u
  else 0

/-- Definitional formula for `ilqrLQFeedforwardSeq`. -/
theorem ilqrLQFeedforwardSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) (t : ℕ) :
    ilqrLQFeedforwardSeq A B Q R Pf N x_nom u_nom t =
      if t < N then
        let Jxx := ilqrLQBackwardHessian A B Q R Pf (N - 1 - t)
        let Jx := ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom (N - 1 - t)
        let Q_u := ilqrQu R (u_nom t) B Jx
        let Q_uu := ilqrQuu R B Jxx
        ilqrFeedforwardGain Q_uu Q_u
      else 0 := rfl

/-- For `t < N`, `ilqrLQFeedforwardSeq` evaluates to `-Q_{uu}^{-1} Q_u` at backward index
`N - 1 - t`. -/
@[simp, grind =]
lemma ilqrLQFeedforwardSeq_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ) {t : ℕ} (ht : t < N) :
    ilqrLQFeedforwardSeq A B Q R Pf N x_nom u_nom t =
      let Jxx := ilqrLQBackwardHessian A B Q R Pf (N - 1 - t)
      let Jx := ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom (N - 1 - t)
      let Q_u := ilqrQu R (u_nom t) B Jx
      let Q_uu := ilqrQuu R B Jxx
      ilqrFeedforwardGain Q_uu Q_u := by
  simp [ilqrLQFeedforwardSeq, ht]

/-- Forward-indexed iLQR feedback gain sequence `K_t` for `0 ≤ t < N` (and `0` for `t ≥ N`). -/
noncomputable def ilqrLQFeedbackSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (t : ℕ) : Matrix m n ℝ :=
  if t < N then
    let Jxx := ilqrLQBackwardHessian A B Q R Pf (N - 1 - t)
    let Q_ux := ilqrQux B Jxx A
    let Q_uu := ilqrQuu R B Jxx
    ilqrFeedbackGain Q_uu Q_ux
  else 0

/-- Definitional formula for `ilqrLQFeedbackSeq`. -/
theorem ilqrLQFeedbackSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (t : ℕ) :
    ilqrLQFeedbackSeq A B Q R Pf N t =
      if t < N then
        let Jxx := ilqrLQBackwardHessian A B Q R Pf (N - 1 - t)
        let Q_ux := ilqrQux B Jxx A
        let Q_uu := ilqrQuu R B Jxx
        ilqrFeedbackGain Q_uu Q_ux
      else 0 := rfl

/-- For `t < N`, `ilqrLQFeedbackSeq` evaluates to `-Q_{uu}^{-1} Q_{ux}` at backward index
`N - 1 - t`. -/
@[simp, grind =]
lemma ilqrLQFeedbackSeq_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) {t : ℕ} (ht : t < N) :
    ilqrLQFeedbackSeq A B Q R Pf N t =
      let Jxx := ilqrLQBackwardHessian A B Q R Pf (N - 1 - t)
      let Q_ux := ilqrQux B Jxx A
      let Q_uu := ilqrQuu R B Jxx
      ilqrFeedbackGain Q_uu Q_ux := by
  simp [ilqrLQFeedbackSeq, ht]

end LQOneStepConvergence

section PrivateLQHelpers
private lemma inv_two_smul_lq {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℝ}
    (hdet : IsUnit S.det) : ((2 : ℝ) • S)⁻¹ = (2 : ℝ)⁻¹ • S⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
    Matrix.nonsing_inv_mul S hdet]

private lemma half_smul_posSemidef {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ((1 / 2 : ℝ) • Q).PosSemidef :=
  hQ.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma half_smul_posDef {m : Type*} {R : Matrix m m ℝ} (hR : R.PosDef) :
    ((1 / 2 : ℝ) • R).PosDef :=
  hR.smul (by norm_num : (0 : ℝ) < 1 / 2)
end PrivateLQHelpers

section LQOneStepConvergenceProofs
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- At every backward step `k : ℕ`, `ilqrLQBackwardHessian A B Q R Pf k` equals twice the
`k`-th discrete-time Riccati iterate `Matrix.riccatiIter A B ((1 / 2 : ℝ) • Q)
  ((1 / 2 : ℝ) • R) Pf k`. -/
theorem ilqrLQBackwardHessian_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (k : ℕ) :
    ilqrLQBackwardHessian A B Q R Pf k =
      (2 : ℝ) • Matrix.riccatiIter A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) Pf k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ilqrLQBackwardHessian_succ, ih, Matrix.riccatiIter_succ]
    exact (ilqr_half_quadratic_matches_riccati A B Q hR
      (Matrix.posSemidef_riccatiIter A B (half_smul_posSemidef hQ) (half_smul_posDef hR) hPf k)).2

/-- Along any nominal rollout `x_nom = Matrix.controlTrajectory A B x₀ u_nom` and for every
backward step `k ≤ N`, `ilqrLQBackwardGrad` equals `2 P^{(k)} x_nom (N - k)`. -/
theorem ilqrLQBackwardGrad_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (hx_nom : x_nom = Matrix.controlTrajectory A B x₀ u_nom) {k : ℕ} (hk : k ≤ N) :
    ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom k =
      (2 : ℝ) • (Matrix.riccatiIter A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) Pf k *ᵥ
        x_nom (N - k)) := by
  let Qh := (1 / 2 : ℝ) • Q
  let Rh := (1 / 2 : ℝ) • R
  have hQh : Qh.PosSemidef := half_smul_posSemidef hQ
  have hRh : Rh.PosDef := half_smul_posDef hR
  induction k with
  | zero => simp [ilqrLQBackwardGrad_zero]
  | succ k ih =>
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    let t := N - (k + 1)
    have hNk : N - k = t + 1 := by omega
    let Pk := Matrix.riccatiIter A B Qh Rh Pf k
    have hPk_psd : Pk.PosSemidef := Matrix.posSemidef_riccatiIter A B hQh hRh hPf k
    have hPk_symm : Pk.IsSymm := hPk_psd.isHermitian.isSymm
    let Sk := Matrix.lqrControlHessian B Rh Pk
    have hSk_pos : Sk.PosDef := Matrix.posDef_lqrControlHessian B hRh hPk_psd
    have hSk_det : IsUnit Sk.det := (isUnit_iff_isUnit_det _).mp hSk_pos.isUnit
    have h2Q : (2 : ℝ) • Qh = Q := by dsimp only [Qh]; rw [smul_smul]; norm_num
    have h2R : (2 : ℝ) • Rh = R := by dsimp only [Rh]; rw [smul_smul]; norm_num
    have hx_step : x_nom (N - k) = A *ᵥ x_nom t + B *ᵥ u_nom t := by
      rw [hNk, hx_nom, Matrix.controlTrajectory_succ]
    have hJxx : ilqrLQBackwardHessian A B Q R Pf k = (2 : ℝ) • Pk :=
      ilqrLQBackwardHessian_eq_riccatiIter A B hQ hR hPf k
    have hJx : ilqrLQBackwardGrad A B Q R Pf N x_nom u_nom k =
        (2 : ℝ) • (Pk *ᵥ (A *ᵥ x_nom t + B *ᵥ u_nom t)) := by
      rw [ih hk', hx_step]
    have hQuu_eq : ilqrQuu R B ((2 : ℝ) • Pk) = (2 : ℝ) • Sk := by
      dsimp only [Sk]
      rw [ilqrQuu_def, ← h2R, Matrix.lqrControlHessian_def, Matrix.mul_smul,
        Matrix.smul_mul, smul_add]
    have hQuu_unit : IsUnit (ilqrQuu R B ((2 : ℝ) • Pk)) := by
      rw [hQuu_eq, isUnit_iff_isUnit_det, Matrix.det_smul]
      exact IsUnit.mul ((Ne.isUnit (by norm_num : (2 : ℝ) ≠ 0)).pow _) hSk_det
    have hQux_eq : ilqrQux B ((2 : ℝ) • Pk) A = (2 : ℝ) • (Bᵀ * Pk * A) := by
      rw [ilqrQux_def, Matrix.mul_smul, Matrix.smul_mul]
    have hQu_eq : ilqrQu R (u_nom t) B ((2 : ℝ) • (Pk *ᵥ (A *ᵥ x_nom t + B *ᵥ u_nom t))) =
        (2 : ℝ) • (Sk *ᵥ u_nom t + (Bᵀ * Pk * A) *ᵥ x_nom t) := by
      dsimp only [Sk]
      rw [ilqrQu_def, ← h2R, Matrix.lqrControlHessian_def]
      simp only [smul_mulVec, mulVec_smul, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
        smul_add, add_mulVec]
      abel
    have hQx_eq : ilqrQx (Q *ᵥ x_nom t) A ((2 : ℝ) • (Pk *ᵥ (A *ᵥ x_nom t + B *ᵥ u_nom t))) =
        (2 : ℝ) • ((Qh + Aᵀ * Pk * A) *ᵥ x_nom t + (Aᵀ * Pk * B) *ᵥ u_nom t) := by
      rw [ilqrQx_def, ← h2Q]
      simp only [smul_mulVec, mulVec_smul, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
        smul_add, add_mulVec]
      abel
    have hinvQu : (ilqrQuu R B ((2 : ℝ) • Pk))⁻¹ *ᵥ
        ilqrQu R (u_nom t) B ((2 : ℝ) • (Pk *ᵥ (A *ᵥ x_nom t + B *ᵥ u_nom t))) =
        u_nom t + Matrix.lqrGain A B Rh Pk *ᵥ x_nom t := by
      rw [hQuu_eq, inv_two_smul_lq hSk_det, hQu_eq, smul_mulVec, mulVec_smul, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
      simp only [Sk, mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul _ hSk_det, one_mulVec,
        Matrix.mul_assoc, Matrix.lqrGain_def]
    rw [ilqrLQBackwardGrad_succ]
    dsimp only
    rw [hJxx, hJx, ilqrVx_eq_schur _ _ _ hQuu_unit, hinvQu, hQx_eq, hQux_eq,
      Matrix.transpose_smul, smul_mulVec, ← smul_sub, Matrix.riccatiIter_succ,
      Matrix.riccatiStep_def, Matrix.lqrGain_def]
    congr 1
    have htr : (Bᵀ * Pk * A)ᵀ = Aᵀ * Pk * B := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPk_symm.eq, ← Matrix.mul_assoc]
    rw [htr, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_mulVec]
    simp only [Matrix.mul_assoc]
    change (Qh + Aᵀ * (Pk * A)) *ᵥ x_nom t + (Aᵀ * (Pk * B)) *ᵥ u_nom t -
        ((Aᵀ * (Pk * B)) *ᵥ u_nom t +
          (Aᵀ * (Pk * (B * ((B.lqrControlHessian Rh Pk)⁻¹ * (Bᵀ * (Pk * A)))))) *ᵥ x_nom t) =
      (Qh + Aᵀ * (Pk * A)) *ᵥ x_nom t -
        (Aᵀ * (Pk * (B * ((B.lqrControlHessian Rh Pk)⁻¹ * (Bᵀ * (Pk * A)))))) *ᵥ x_nom t
    abel

/-- At every step `t < N`, `ilqrLQFeedbackSeq A B Q R Pf N t` equals the negative finite-horizon
Kalman-LQR gain `-Matrix.lqrGain A B ((1 / 2 : ℝ) • R) (riccatiIter ... (N - 1 - t))`. -/
theorem ilqrLQFeedbackSeq_eq_neg_lqrGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) {t : ℕ} (ht : t < N) :
    ilqrLQFeedbackSeq A B Q R Pf N t =
      -(Matrix.lqrGain A B ((1 / 2 : ℝ) • R)
        (Matrix.riccatiIter A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) Pf (N - 1 - t))) := by
  rw [ilqrLQFeedbackSeq_of_lt A B Q R Pf N ht]
  dsimp only
  rw [ilqrLQBackwardHessian_eq_riccatiIter A B hQ hR hPf (N - 1 - t)]
  exact (ilqr_half_quadratic_matches_riccati A B Q hR
    (Matrix.posSemidef_riccatiIter A B (half_smul_posSemidef hQ) (half_smul_posDef hR)
      hPf (N - 1 - t))).1

/-- At every step `t < N` along `x_nom = Matrix.controlTrajectory A B x₀ u_nom`,
`ilqrLQFeedforwardSeq` cancels `u_nom t` and shifts the nominal state feedback:
$k_t = -u_{\mathrm{nom}}(t) - K^\star_{N - 1 - t} x_{\mathrm{nom}}(t)$. -/
theorem ilqrLQFeedforwardSeq_eq_sub_lqrGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (hx_nom : x_nom = Matrix.controlTrajectory A B x₀ u_nom) {t : ℕ} (ht : t < N) :
    ilqrLQFeedforwardSeq A B Q R Pf N x_nom u_nom t =
      -u_nom t - Matrix.lqrGain A B ((1 / 2 : ℝ) • R)
        (Matrix.riccatiIter A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) Pf (N - 1 - t)) *ᵥ
        x_nom t := by
  let Qh := (1 / 2 : ℝ) • Q
  let Rh := (1 / 2 : ℝ) • R
  let k := N - 1 - t
  have hkN : k ≤ N := by omega
  have hNk : N - k = t + 1 := by omega
  let Pk := Matrix.riccatiIter A B Qh Rh Pf k
  have hPk_psd : Pk.PosSemidef :=
    Matrix.posSemidef_riccatiIter A B (half_smul_posSemidef hQ) (half_smul_posDef hR) hPf k
  let Sk := Matrix.lqrControlHessian B Rh Pk
  have hSk_pos : Sk.PosDef := Matrix.posDef_lqrControlHessian B (half_smul_posDef hR) hPk_psd
  have hSk_det : IsUnit Sk.det := (isUnit_iff_isUnit_det _).mp hSk_pos.isUnit
  have h2R : (2 : ℝ) • Rh = R := by dsimp only [Rh]; rw [smul_smul]; norm_num
  have hx_step : x_nom (N - k) = A *ᵥ x_nom t + B *ᵥ u_nom t := by
    rw [hNk, hx_nom, Matrix.controlTrajectory_succ]
  have hQuu_eq : ilqrQuu R B ((2 : ℝ) • Pk) = (2 : ℝ) • Sk := by
    dsimp only [Sk]
    rw [ilqrQuu_def, ← h2R, Matrix.lqrControlHessian_def, Matrix.mul_smul,
      Matrix.smul_mul, smul_add]
  have hQu_eq : ilqrQu R (u_nom t) B ((2 : ℝ) • (Pk *ᵥ (A *ᵥ x_nom t + B *ᵥ u_nom t))) =
      (2 : ℝ) • (Sk *ᵥ u_nom t + (Bᵀ * Pk * A) *ᵥ x_nom t) := by
    dsimp only [Sk]
    rw [ilqrQu_def, ← h2R, Matrix.lqrControlHessian_def]
    simp only [smul_mulVec, mulVec_smul, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
      smul_add, add_mulVec]
    abel
  rw [ilqrLQFeedforwardSeq_of_lt A B Q R Pf N x_nom u_nom ht]
  dsimp only
  rw [ilqrLQBackwardHessian_eq_riccatiIter A B hQ hR hPf k,
    ilqrLQBackwardGrad_eq_riccatiIter A B hQ hR hPf N x₀ u_nom x_nom hx_nom hkN,
    hx_step, ilqrFeedforwardGain_def, hQuu_eq, inv_two_smul_lq hSk_det, hQu_eq,
    smul_mulVec, mulVec_smul, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  simp only [Sk, mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul _ hSk_det, one_mulVec,
    Matrix.mul_assoc, Matrix.lqrGain_def]
  abel

/-- **Exact one-iteration convergence of iLQR on linear-quadratic problems**: for any
`Q.PosSemidef`, `R.PosDef`, `Pf.PosSemidef`, horizon `N`, initial state `x₀`, and arbitrary
nominal control sequence `u_nom` with `x_nom = Matrix.controlTrajectory A B x₀ u_nom`, one
iLQR backward pass followed by one unit-step ($\alpha = 1$) forward pass produces the exact
finite-horizon LQR optimal trajectory `Matrix.lqrOptimalTrajectory` for every `t ≤ N` and the
exact finite-horizon LQR optimal control `Matrix.lqrOptimalControl` for every `t < N`. -/
theorem ilqr_one_iteration_eq_lqrOptimal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (u_nom : ℕ → m → ℝ) (x_nom : ℕ → n → ℝ)
    (hx_nom : x_nom = Matrix.controlTrajectory A B x₀ u_nom) :
    let k_ff := ilqrLQFeedforwardSeq A B Q R Pf N x_nom u_nom
    let K_fb := ilqrLQFeedbackSeq A B Q R Pf N
    (∀ t ≤ N,
      ilqrForwardRollout (fun x u ↦ A *ᵥ x + B *ᵥ u) x₀ u_nom x_nom k_ff K_fb 1 t =
        Matrix.lqrOptimalTrajectory A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) Pf N x₀ t) ∧
    (∀ t < N,
      ilqrForwardControlSeq (fun x u ↦ A *ᵥ x + B *ᵥ u) x₀ u_nom x_nom k_ff K_fb 1 t =
        Matrix.lqrOptimalControl A B ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • R) Pf N x₀ t) := by
  intro k_ff K_fb
  let Qh := (1 / 2 : ℝ) • Q
  let Rh := (1 / 2 : ℝ) • R
  have hstep_ctrl : ∀ (t : ℕ) (xt : n → ℝ), t < N →
      ilqrForwardControlStep u_nom x_nom k_ff K_fb 1 xt t =
        -(Matrix.lqrGain A B Rh (Matrix.riccatiIter A B Qh Rh Pf (N - 1 - t)) *ᵥ xt) := by
    intro t xt ht
    dsimp only [k_ff, K_fb]
    rw [ilqrForwardControlStep_apply, one_smul,
      ilqrLQFeedforwardSeq_eq_sub_lqrGain A B hQ hR hPf N x₀ u_nom x_nom hx_nom ht,
      ilqrLQFeedbackSeq_eq_neg_lqrGain A B hQ hR hPf N ht,
      neg_mulVec, mulVec_sub]
    abel
  have htraj : ∀ t ≤ N,
      ilqrForwardRollout (fun x u ↦ A *ᵥ x + B *ᵥ u) x₀ u_nom x_nom k_ff K_fb 1 t =
        Matrix.lqrOptimalTrajectory A B Qh Rh Pf N x₀ t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht_lt : t < N := Nat.lt_of_succ_le ht
      rw [ilqrForwardRollout_succ, hstep_ctrl t _ ht_lt, ih (Nat.le_of_lt ht_lt),
        Matrix.lqrOptimalTrajectory_succ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht_lt))]
  refine ⟨htraj, fun t ht ↦ ?_⟩
  rw [ilqrForwardControlSeq_apply, hstep_ctrl t _ ht, htraj t (Nat.le_of_lt ht),
    Matrix.lqrOptimalControl_of_lt A B Qh Rh Pf N x₀ ht]

end LQOneStepConvergenceProofs

/-! ### 5. Nonlinear iLQR Fixed-Point KKT Stationarity & First-Hitting Horizon Monotonicity -/

section FixedPointAndMonotonicity

variable {n m : Type*}

/-- **Discrete-time nonlinear Pontryagin / KKT stationarity at an iLQR fixed point**:
when a nominal trajectory `(x_nom, u_nom)` under nonlinear dynamics `f` (`x_{t+1} = f(x_t, u_t)`),
stage cost `l(x) + (1 / 2) uᵀ R u`, and terminal cost `x_Nᵀ P x_N` achieves zero feedforward gains
`k_t = 0` for all `t < N` (with positive-definite control Hessians `Q_{uu,t}`), the control
gradient vanishes (`Q_{u,t} = R u_t + B_tᵀ v_{t+1} = 0`) and `(x_nom, u_nom, lam_t := -v_t)`
satisfies the exact discrete-time nonlinear Pontryagin / KKT stationarity conditions (`main.tex`
§3): state feasibility, terminal costate `lam_N = -2 P x_N`, adjoint recursion
`lam_t = -(l_x t - A_tᵀ lam_{t+1})`, and Hamiltonian stationarity `R u_t - B_tᵀ lam_{t+1} = 0`. -/
theorem ilqr_fixedPoint_kkt_stationarity [Fintype n] [Fintype m] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (l_xx : ℕ → Matrix n n ℝ) (l_x : ℕ → n → ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (N : ℕ) (x_nom : ℕ → n → ℝ) (u_nom : ℕ → m → ℝ)
    (hx_dyn : ∀ t < N, x_nom (t + 1) = f (x_nom t) (u_nom t))
    (hQuu_pos : ∀ t < N, (ilqrQuu R (B t)
      (ilqrNonlinearVxx A B l_xx l_x R P N x_nom u_nom (t + 1))).PosDef)
    (hk_zero : ∀ t < N, ilqrNonlinearFeedforward A B l_xx l_x R P N x_nom u_nom t = 0) :
    let v := ilqrNonlinearVx A B l_xx l_x R P N x_nom u_nom
    let lam : ℕ → n → ℝ := fun t ↦ -v t
    (∀ t < N, ilqrQu R (u_nom t) (B t) (v (t + 1)) = 0) ∧
    (∀ t < N, x_nom (t + 1) = f (x_nom t) (u_nom t)) ∧
    lam N = -((2 : ℝ) • (P *ᵥ x_nom N)) ∧
    (∀ t < N, lam t = -(l_x t - (A t)ᵀ *ᵥ lam (t + 1))) ∧
    (∀ t < N, R *ᵥ u_nom t - (B t)ᵀ *ᵥ lam (t + 1) = 0) := by
  intro v lam
  have hQu_zero : ∀ t < N, ilqrQu R (u_nom t) (B t) (v (t + 1)) = 0 := by
    intro t ht
    let V' := ilqrNonlinearVxx A B l_xx l_x R P N x_nom u_nom (t + 1)
    let Q_uu := ilqrQuu R (B t) V'
    let Q_u := ilqrQu R (u_nom t) (B t) (v (t + 1))
    have hdet : IsUnit Q_uu.det := (isUnit_iff_isUnit_det _).mp (hQuu_pos t ht).isUnit
    have hk0 : ilqrFeedforwardGain Q_uu Q_u = 0 := hk_zero t ht
    have hmul : Q_uu *ᵥ ilqrFeedforwardGain Q_uu Q_u = -Q_u := by
      rw [ilqrFeedforwardGain_def, mulVec_neg, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    rw [hk0, mulVec_zero] at hmul
    exact neg_eq_zero.mp hmul.symm
  refine ⟨hQu_zero, hx_dyn, ?_, ?_, ?_⟩
  · simp [lam, v]
  · intro t ht
    have hvt : v t = ilqrQx (l_x t) (A t) (v (t + 1)) := by
      dsimp only [v]
      rw [ilqrNonlinearVx_step_of_lt A B l_xx l_x R P x_nom u_nom ht]
      dsimp only
      rw [show ilqrFeedforwardGain
        (ilqrQuu R (B t) (ilqrNonlinearVxx A B l_xx l_x R P N x_nom u_nom (t + 1)))
        (ilqrQu R (u_nom t) (B t) (v (t + 1))) = 0 from hk_zero t ht,
        hQu_zero t ht, ilqrVx_def]
      simp
    dsimp only [lam]
    rw [hvt, ilqrQx_def, mulVec_neg, sub_neg_eq_add]
  · intro t ht
    have hq := hQu_zero t ht
    rw [ilqrQu_def] at hq
    dsimp only [lam]
    rw [mulVec_neg, sub_neg_eq_add, hq]

/-- **Monotonicity of first-hitting horizon in target sublevel `M`**: if `M₁ ≤ M₂`,
any control sequence `u` reaching `terminalEllipsoid P M₁` from `x` also reaches
`terminalEllipsoid P M₂`, and its first-hitting time into `terminalEllipsoid P M₂` is at most
its first-hitting time into `terminalEllipsoid P M₁`. -/
theorem firstHittingTime_antitone_in_M [Fintype n]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (P : Matrix n n ℝ)
    {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (x : n → ℝ) (u : ℕ → m → ℝ)
    (h₁ : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M₁) :
    (∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M₂) ∧
    ∀ (h₂ : ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M₂),
      firstHittingTime f (linearTerminalCost P) M₂ x u (terminalEllipsoid_def P M₂ ▸ h₂) ≤
        firstHittingTime f (linearTerminalCost P) M₁ x u (terminalEllipsoid_def P M₁ ▸ h₁) := by
  have h_sub : ∀ T : ℕ,
      Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M₁ →
      Dynamics.autonomousRollout f x u T ∈ terminalEllipsoid P M₂ := by
    intro T hT
    rw [mem_terminalEllipsoid_iff] at hT ⊢
    exact hT.trans hM
  have ⟨T₀, hT₀⟩ := h₁
  refine ⟨⟨T₀, h_sub T₀ hT₀⟩, fun h₂ ↦ ?_⟩
  let T₁ := firstHittingTime f (linearTerminalCost P) M₁ x u (terminalEllipsoid_def P M₁ ▸ h₁)
  have hmem₁ : Dynamics.autonomousRollout f x u T₁ ∈ terminalEllipsoid P M₁ :=
    (congrArg (Dynamics.autonomousRollout f x u T₁ ∈ ·)
      (terminalEllipsoid_def P M₁)).mpr (firstHittingTime_mem _)
  have hmem₂ : Dynamics.autonomousRollout f x u T₁ ∈
      Dynamics.hittingLevelSet (linearTerminalCost P) M₂ :=
    (congrArg (Dynamics.autonomousRollout f x u T₁ ∈ ·)
      (terminalEllipsoid_def P M₂)).mp (h_sub T₁ hmem₁)
  exact firstHittingTime_le_of_mem (terminalEllipsoid_def P M₂ ▸ h₂) hmem₂

end FixedPointAndMonotonicity

end Papers.arxiv_2510_08854
