module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19378.PnpSplitPlus

/-!
# Adaptive Penalty Schedule, Non-Degenerate Restoration Witnesses, and Boundary Counterexamples

This module formalizes the primal/dual residuals (`\label{rem:adaptiveGamma}`, lines 409–415)
and adaptive penalty schedule (`\label{ssec:gamma}`, lines 598–605) of Alessandro Benfenati,
*Plug and Play Splitting
Techniques for Poisson Image Restoration* (`arXiv:2507.19378v2`), together with concrete
non-degenerate Poisson restoration witnesses and boundary counterexamples:

- **Primal and dual residuals (`primalResidual`, `dualResidual`)**:
  feasibility residual $p^k = M x^k - w^k + c$ and dual residual
  $s^k = \gamma^{-1} M^\top (w^k - w^{k-1})$.
- **Residual-coupled adaptive $\gamma$-scheduler (`adaptiveGammaStep`, `adaptiveGammaSeq`,
  `adaptiveResidualGammaSeq`, `IsAdaptivePnpSplitPlusTraj`)**:
  residual-balancing rule updating $\gamma^{k+1} \in \{\gamma^k / \alpha, \alpha \gamma^k,
  \gamma^k\}$ from $\|p^{k+1}\|$ and $\|s^{k+1}\|$ for $k \le k_{\max}$ and freezing
  $\gamma^{k+1} = \gamma^k$ for $k > k_{\max}$, finite-horizon stabilization, and convergence
  (`adaptivePnpSplitPlus_converges`, `adaptivePnpSplitPlus_converges_of_firmlyNonexpansive`).
- **Joint intended-domain non-vacuity (`nondegenerate_poisson_restoration_saddle_exists`,
  `nondegenerate_nonproximal_pnpSplitPlus_fixedPoint_exists`,
  `nondegenerate_adaptive_pnpSplitPlus_traj_exists`, `nondegenerate_pnpAdmm_traj_exists`)**:
  concrete $2 \times 2$ Poisson restoration witnesses with non-identity symmetric blur $H$,
  positive background $b$, and positive counts $g$.
- **Boundary counterexamples and non-proximal witness**:
  unboundedness/divergence without saddle or fixed points
  (`counterexample_unbounded_admm_without_saddle`,
  `counterexample_unbounded_pnpSplitPlus_without_fixedPoint`,
  `counterexample_divergent_proximal_pnpSplitPlus_without_saddle`), strictness of
  `IsFirmlyNonexpansive` over `proximalOp` (`counterexample_firmlyNonexpansive_not_proximal`), and
  Case-1 divergence/suboptimality of the literal source formulas
  (`counterexample_literal_alg4_without_b_shift_no_fixedPoint`,
  `counterexample_literal_alg3_without_beta_wrong_minimizer`,
  `counterexample_literal_gammaSchedule_and_pdRes`).

## Main declarations

- `primalResidual`, `dualResidual`, `primalResidual_eq_zero_iff_feasible`.
- `adaptiveGammaStep`, `adaptiveGammaSeq`, `adaptiveResidualGammaSeq`,
  `adaptiveResidualGammaSeq_eq_adaptiveGammaSeq`, `adaptiveResidualGammaSeq_pos`,
  `adaptiveResidualGammaSeq_eq_of_gt_kMax`, `IsAdaptivePnpSplitPlusTraj`,
  `IsAdaptivePnpSplitPlusTraj.tail_isPnpSplitPlusTraj`, `adaptivePnpSplitPlus_converges`,
  `adaptivePnpSplitPlus_converges_of_firmlyNonexpansive`.
- `nondegenerate_poisson_restoration_saddle_exists`,
  `nondegenerate_nonproximal_pnpSplitPlus_fixedPoint_exists`,
  `nondegenerate_adaptive_pnpSplitPlus_traj_exists`, `nondegenerate_pnpAdmm_traj_exists`.
- `counterexample_unbounded_admm_without_saddle`, `counterexample_firmlyNonexpansive_not_proximal`,
  `counterexample_unbounded_pnpSplitPlus_without_fixedPoint`,
  `counterexample_divergent_proximal_pnpSplitPlus_without_saddle`,
  `counterexample_literal_alg4_without_b_shift_no_fixedPoint`,
  `counterexample_literal_alg3_without_beta_wrong_minimizer`,
  `counterexample_literal_gammaSchedule_and_pdRes`.

## Source correspondence

- `\label{eq:pdRes}` (`PoissPnP.tex`, lines 409–415): `primalResidual`, `dualResidual`,
  `counterexample_literal_gammaSchedule_and_pdRes`.
- `\label{al:pidsplit+}` & `\label{al:pnpsplit+}` (`PoissPnP.tex`, lines 297–335):
  `IsAdaptivePnpSplitPlusTraj`, `counterexample_literal_alg4_without_b_shift_no_fixedPoint`,
  `counterexample_literal_alg3_without_beta_wrong_minimizer`.
- `\label{eq:gammaSchedule}` (`PoissPnP.tex`, lines 598–605): `adaptiveGammaStep`,
  `adaptiveGammaSeq`, `adaptiveResidualGammaSeq`, `adaptivePnpSplitPlus_converges`,
  `adaptivePnpSplitPlus_converges_of_firmlyNonexpansive`.
- `\label{al:Pnp}` (`PoissPnP.tex`, lines 209–222): `nondegenerate_pnpAdmm_traj_exists`.
- `\label{prp:convergence}` & `\label{prp:convpnp}` (`PoissPnP.tex`, lines 192–206 & 362–400):
  non-vacuity witnesses and unbounded/divergent/non-proximal counterexamples.
-/

public section

open Filter Set Real Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2507_19378

/-! ### Primal/Dual Residuals and Adaptive $\gamma$-Scheduler -/

section AdaptiveSchedule

/-- Primal feasibility residual $p^k = M x^k - w^k + c$ (`\label{eq:pdRes}`, line 412,
written in the sign convention $M x - w + c = 0$ of `\label{eq:augLagr}`, lines 252–258). -/
@[expose] def primalResidual {H₁ H₂ : Type*} [AddCommGroup H₂]
    (M : H₁ → H₂) (c : H₂) (x : H₁) (w : H₂) : H₂ :=
  M x - w + c

/-- Dual feasibility residual $s^k = \gamma^{-1} M^\top (w^k - w^{k-1})$
(`\label{eq:pdRes}`, line 413). -/
@[expose] noncomputable def dualResidual {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (M : H₁ →L[ℝ] H₂) (γ : ℝ) (wCurr wPrev : H₂) : H₁ :=
  γ⁻¹ • (M.adjoint (wCurr - wPrev))

/-- Vanishing of `primalResidual` characterizes primal constraint satisfaction `M x - w + c = 0`. -/
theorem primalResidual_eq_zero_iff_feasible {H₁ H₂ : Type*} [AddCommGroup H₂]
    (M : H₁ → H₂) (c : H₂) (x : H₁) (w : H₂) :
    primalResidual M c x w = 0 ↔ M x - w + c = 0 :=
  Iff.rfl

/-- One-step adaptive $\gamma$-scheduler (`\label{eq:gammaSchedule}`, lines 598–605, implementing
the residual-balancing decrease $\gamma^k / \alpha$ discussed at lines 608 and 651 when
$\|p^k\| > \mu \|s^k\|$ for $k \le k_{\max}$, increase $\alpha \gamma^k$ when
$\|s^k\| > \mu \|p^k\|$ for $k \le k_{\max}$, and constant $\gamma^k$ otherwise). -/
@[expose] noncomputable def adaptiveGammaStep (α μ : ℝ) (kMax : ℕ)
    (γ pNorm sNorm : ℝ) (k : ℕ) : ℝ :=
  if k ≤ kMax then
    if μ * sNorm < pNorm then γ / α
    else if μ * pNorm < sNorm then α * γ
    else γ
  else γ

/-- Recursive penalty sequence $\gamma^k$ generated by `adaptiveGammaStep` from initial $\gamma^0$
and sequences of primal and dual residual norms `pNorm k`, `sNorm k`. -/
@[expose] noncomputable def adaptiveGammaSeq (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (pNorm sNorm : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 =>
      adaptiveGammaStep α μ kMax
        (adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm k) (pNorm k) (sNorm k) k

@[simp]
theorem adaptiveGammaSeq_zero (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ) (pNorm sNorm : ℕ → ℝ) :
    adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm 0 = γ₀ :=
  rfl

@[simp]
theorem adaptiveGammaSeq_succ (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ) (pNorm sNorm : ℕ → ℝ) (k : ℕ) :
    adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm (k + 1) =
      adaptiveGammaStep α μ kMax
        (adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm k) (pNorm k) (sNorm k) k :=
  rfl

/-- Positivity of every iterate $\gamma^k$ when `0 < γ₀` and `0 < α`. -/
theorem adaptiveGammaSeq_pos {α μ γ₀ : ℝ} (hα : 0 < α) (hγ₀ : 0 < γ₀)
    (kMax : ℕ) (pNorm sNorm : ℕ → ℝ) (k : ℕ) :
    0 < adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm k := by
  induction k with
  | zero => exact hγ₀
  | succ k ih =>
      rw [adaptiveGammaSeq_succ, adaptiveGammaStep]
      split_ifs <;> positivity

/-- **Finite-horizon stabilization of the adaptive $\gamma$-schedule**:
for every $k \ge k_{\max} + 1$, $\gamma^k = \gamma^{k_{\max} + 1}$. -/
theorem adaptiveGammaSeq_eq_of_gt_kMax (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (pNorm sNorm : ℕ → ℝ) {k : ℕ} (hk : kMax + 1 ≤ k) :
    adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm k =
      adaptiveGammaSeq α μ kMax γ₀ pNorm sNorm (kMax + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, adaptiveGammaSeq_succ, adaptiveGammaStep,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ih (by omega)]

/-- Step-varying adaptive residual-coupled penalty sequence $\gamma^k$ combining `adaptiveGammaStep`
with the concrete primal residual `primalResidual (splitOp H) (splitShift b) (x (k + 1)) wCurr`
and dual residual `dualResidual (splitOp H) γk wCurr wPrev` (`\label{eq:pdRes}`, lines 409–415;
`\label{eq:gammaSchedule}`, lines 598–605). -/
@[expose] noncomputable def adaptiveResidualGammaSeq {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 =>
      let γk := adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k
      let wCurr := mkSplitBlock (w₁ (k + 1)) (w₂ (k + 1)) (w₃ (k + 1))
      let wPrev := mkSplitBlock (w₁ k) (w₂ k) (w₃ k)
      adaptiveGammaStep α μ kMax γk
        ‖primalResidual (splitOp H) (splitShift b) (x (k + 1)) wCurr‖
        ‖dualResidual (splitOp H) γk wCurr wPrev‖ k

@[simp]
theorem adaptiveResidualGammaSeq_zero {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)) :
    adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ 0 = γ₀ :=
  rfl

@[simp]
theorem adaptiveResidualGammaSeq_succ {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (k + 1) =
      adaptiveGammaStep α μ kMax
        (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k)
        ‖primalResidual (splitOp H) (splitShift b) (x (k + 1))
          (mkSplitBlock (w₁ (k + 1)) (w₂ (k + 1)) (w₃ (k + 1)))‖
        ‖dualResidual (splitOp H)
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k)
          (mkSplitBlock (w₁ (k + 1)) (w₂ (k + 1)) (w₃ (k + 1)))
          (mkSplitBlock (w₁ k) (w₂ k) (w₃ k))‖ k :=
  rfl

/-- Bridge expressing `adaptiveResidualGammaSeq` as an instance of `adaptiveGammaSeq` driven by the
trajectory's primal and dual residual norms. -/
theorem adaptiveResidualGammaSeq_eq_adaptiveGammaSeq {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k =
      adaptiveGammaSeq α μ kMax γ₀
        (fun j ↦ ‖primalResidual (splitOp H) (splitShift b) (x (j + 1))
          (mkSplitBlock (w₁ (j + 1)) (w₂ (j + 1)) (w₃ (j + 1)))‖)
        (fun j ↦ ‖dualResidual (splitOp H)
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ j)
          (mkSplitBlock (w₁ (j + 1)) (w₂ (j + 1)) (w₃ (j + 1)))
          (mkSplitBlock (w₁ j) (w₂ j) (w₃ j))‖) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [adaptiveResidualGammaSeq_succ, adaptiveGammaSeq_succ, ih]

/-- Positivity of every residual-coupled adaptive iterate `adaptiveResidualGammaSeq` when
`0 < γ₀` and `0 < α`. -/
theorem adaptiveResidualGammaSeq_pos {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {α μ γ₀ : ℝ} (hα : 0 < α) (hγ₀ : 0 < γ₀) (kMax : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k := by
  rw [adaptiveResidualGammaSeq_eq_adaptiveGammaSeq]
  exact adaptiveGammaSeq_pos hα hγ₀ kMax _ _ k

/-- **Finite-horizon stabilization of `adaptiveResidualGammaSeq`**:
for every $k \ge k_{\max} + 1$, $\gamma^k = \gamma^{k_{\max} + 1}$. -/
theorem adaptiveResidualGammaSeq_eq_of_gt_kMax {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : kMax + 1 ≤ k) :
    adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k =
      adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1) := by
  rw [adaptiveResidualGammaSeq_eq_adaptiveGammaSeq, adaptiveResidualGammaSeq_eq_adaptiveGammaSeq]
  exact adaptiveGammaSeq_eq_of_gt_kMax α μ kMax γ₀ _ _ hk

/-- Step-varying adaptive `PnPSplit+` trajectory predicate combining Algorithm 4
(`\label{al:pnpsplit+}`, lines 318–335) with the residual-coupled adaptive penalty schedule
`γk = adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k` (`\label{eq:pdRes}`, lines 409–415
& 598–605) for every iteration `k : ℕ`, entering both
the KL proximal step `w₁` and the parameter-dependent denoiser `D γk`. -/
@[expose] def IsAdaptivePnpSplitPlusTraj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin m → ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α μ : ℝ) (kMax : ℕ) (γ₀ : ℝ)
    (D : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n))
    (lam₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    let γk := adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ k
    x (k + 1) = deblurStepX H b (w₁ k) (lam₁ k) (w₂ k) (w₃ k) (lam₂ k) (lam₃ k) ∧
    w₁ (k + 1) = WithLp.toLp 2
      (proxKLVec γk g (Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k).ofLp) ∧
    w₂ (k + 1) = D γk (x (k + 1) + lam₂ k) ∧
    w₃ (k + 1) = WithLp.toLp 2 (projNonneg (x (k + 1) + lam₃ k).ofLp) ∧
    lam₁ (k + 1) = lam₁ k + Matrix.toEuclideanLin H (x (k + 1)) - w₁ (k + 1) + b ∧
    lam₂ (k + 1) = lam₂ k + x (k + 1) - w₂ (k + 1) ∧
    lam₃ (k + 1) = lam₃ k + x (k + 1) - w₃ (k + 1)

/-- After iteration `kMax + 1`, the residual-coupled adaptive penalty freezes at
`γ* = adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)`, so the shifted tail of
any `IsAdaptivePnpSplitPlusTraj` satisfies the fixed-parameter `IsPnpSplitPlusTraj` recurrence
with penalty `γ*` and denoiser `D γ*`. -/
theorem IsAdaptivePnpSplitPlusTraj.tail_isPnpSplitPlusTraj {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} {g : Fin m → ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {α μ : ℝ} {kMax : ℕ} {γ₀ : ℝ}
    {D : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAdaptivePnpSplitPlusTraj H g b α μ kMax γ₀ D
      x w₁ w₂ w₃ lam₁ lam₂ lam₃) :
    IsPnpSplitPlusTraj H g b
      (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))
      (D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)))
      (fun k ↦ x (k + (kMax + 1)))
      (fun k ↦ w₁ (k + (kMax + 1)))
      (fun k ↦ w₂ (k + (kMax + 1)))
      (fun k ↦ w₃ (k + (kMax + 1)))
      (fun k ↦ lam₁ (k + (kMax + 1)))
      (fun k ↦ lam₂ (k + (kMax + 1)))
      (fun k ↦ lam₃ (k + (kMax + 1))) := by
  intro k
  have hk_idx : k + 1 + (kMax + 1) = k + (kMax + 1) + 1 := Nat.add_right_comm k 1 (kMax + 1)
  have hγ_eq :
      adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (k + (kMax + 1)) =
        adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1) :=
    adaptiveResidualGammaSeq_eq_of_gt_kMax H b α μ kMax γ₀ x w₁ w₂ w₃
      (Nat.le_add_left (kMax + 1) k)
  simpa only [hk_idx, hγ_eq] using htraj (k + (kMax + 1))

/-- **Convergence of adaptive `PnPSplit+` after stabilization**:
if `0 < γ₀`, `0 < α`, and a sequence `(x, w₁, w₂, w₃, lam₁, lam₂, lam₃)` executes the step-varying
residual-coupled adaptive Algorithm 4 (`IsAdaptivePnpSplitPlusTraj`) for all `k : ℕ` with proximal
denoiser `fun γ ↦ proximalOp (β * R) (toNNReal γ)`, then the full sequence converges to a global
minimizer of the Setzer Poisson restoration problem. -/
theorem adaptivePnpSplitPlus_converges {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z))
    (hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      (β : EReal) * R q.1 ≤ (q.2 : EReal)})
    (hR_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * R z))
    {α μ γ₀ : ℝ} (hα : 0 < α) (hγ₀ : 0 < γ₀) (kMax : ℕ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsAdaptivePnpSplitPlusTraj H g b α μ kMax γ₀
      (fun γ ↦ VariationalAnalysis.proximalOp (fun z ↦ (β : EReal) * R z) (Real.toNNReal γ))
      x w₁ w₂ w₃ lam₁ lam₂ lam₃)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {wStar muStar : SplitBlockSpace m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun _ ↦ (0 : EReal))
      (fun z ↦ (1 : EReal) * splitPhi g β R z)
      (splitOp H) (-ContinuousLinearMap.id ℝ (SplitBlockSpace m n)) (-splitShift b)
      xStar wStar muStar) :
    ∃ (w₁Hat lam₁Hat : EuclideanSpace ℝ (Fin m))
      (w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)),
      let xHat := deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
      Tendsto w₁ atTop (𝓝 w₁Hat) ∧ Tendsto w₂ atTop (𝓝 w₂Hat) ∧ Tendsto w₃ atTop (𝓝 w₃Hat) ∧
      Tendsto lam₁ atTop (𝓝 lam₁Hat) ∧ Tendsto lam₂ atTop (𝓝 lam₂Hat) ∧
      Tendsto lam₃ atTop (𝓝 lam₃Hat) ∧ Tendsto x atTop (𝓝 xHat) ∧
      IsConstrainedSplitMin (fun _ ↦ (0 : EReal)) 1 (splitPhi g β R)
        (splitOp H) (splitShift b) xHat (mkSplitBlock w₁Hat w₂Hat w₃Hat) := by
  have hγ_pos : 0 < adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1) :=
    adaptiveResidualGammaSeq_pos H b hα hγ₀ kMax x w₁ w₂ w₃ (kMax + 1)
  obtain ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
      hw₁, hw₂, hw₃, hlam₁, hlam₂, hlam₃, hx, hmin⟩ :=
    pnpSplitPlus_converges H hg b β hR_prop hR_conv hR_lsc hγ_pos rfl
      htraj.tail_isPnpSplitPlusTraj hsad
  refine ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hw₁, (tendsto_add_atTop_iff_nat (kMax + 1)).mp hw₂,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hw₃,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hlam₁,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hlam₂,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hlam₃,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hx, hmin⟩

/-- **Convergence of adaptive `PnPSplit+` for arbitrary firmly nonexpansive denoisers**
(`\label{prp:convpnp}`, `PoissPnP.tex`, lines 362–400; `\label{eq:gammaSchedule}`,
lines 598–605): if `0 < γ₀`, `0 < α`, and a sequence `(x, w₁, w₂, w₃, lam₁, lam₂, lam₃)` executes
the step-varying residual-coupled adaptive Algorithm 4 (`IsAdaptivePnpSplitPlusTraj`) for all
`k : ℕ` with denoiser family `D : ℝ → E → E` such that `D γ*`
(where `γ* = adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)`) is firmly
nonexpansive and admits a fixed point, then the full sequence converges to a limit
`(xHat, (w₁Hat, w₂Hat, w₃Hat), (lam₁Hat, lam₂Hat, lam₃Hat))` with
`xHat = deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat` satisfying the consensus
equations, fixed-point equations at `γ*`, multiplier stationarity, nonnegativity, KL
subdifferential and orthant normal-cone inclusions, and the variational monotone inclusion
`0 ∈ Hᵀ ∂KL(H xHat + b, g) + A xHat + N_{≥ 0}(xHat)` for every maximal monotone operator `A`
with `resolvent A γ* = D γ*` (as well as the scaled relation when `resolvent A 1 = D γ*`). -/
theorem adaptivePnpSplitPlus_converges_of_firmlyNonexpansive {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    (b : EuclideanSpace ℝ (Fin m))
    {α μ γ₀ : ℝ} (hα : 0 < α) (hγ₀ : 0 < γ₀) (kMax : ℕ)
    {D : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hD : IsFirmlyNonexpansive
      (D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))))
    (htraj : IsAdaptivePnpSplitPlusTraj H g b α μ kMax γ₀ D
      x w₁ w₂ w₃ lam₁ lam₂ lam₃)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {w₁Star : EuclideanSpace ℝ (Fin m)}
    {w₂Star w₃Star : EuclideanSpace ℝ (Fin n)}
    {lam₁Star : EuclideanSpace ℝ (Fin m)}
    {lam₂Star lam₃Star : EuclideanSpace ℝ (Fin n)}
    (hfix_x : xStar = deblurStepX H b w₁Star lam₁Star w₂Star w₃Star lam₂Star lam₃Star)
    (hfix_w₁ : w₁Star = WithLp.toLp 2
      (proxKLVec (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) g
        (Matrix.toEuclideanLin H xStar + b + lam₁Star).ofLp))
    (hfix_w₂ : w₂Star =
      D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) (xStar + lam₂Star))
    (hfix_w₃ : w₃Star = WithLp.toLp 2 (projNonneg (xStar + lam₃Star).ofLp))
    (hfix_lam₁ : Matrix.toEuclideanLin H xStar - w₁Star + b = 0)
    (hfix_lam₂ : xStar - w₂Star = 0)
    (hfix_lam₃ : xStar - w₃Star = 0) :
    ∃ (w₁Hat lam₁Hat : EuclideanSpace ℝ (Fin m))
      (w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)),
      let xHat := deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
      Tendsto w₁ atTop (𝓝 w₁Hat) ∧ Tendsto w₂ atTop (𝓝 w₂Hat) ∧ Tendsto w₃ atTop (𝓝 w₃Hat) ∧
      Tendsto lam₁ atTop (𝓝 lam₁Hat) ∧ Tendsto lam₂ atTop (𝓝 lam₂Hat) ∧
      Tendsto lam₃ atTop (𝓝 lam₃Hat) ∧ Tendsto x atTop (𝓝 xHat) ∧
      w₁Hat = Matrix.toEuclideanLin H xHat + b ∧ w₂Hat = xHat ∧ w₃Hat = xHat ∧
      w₁Hat = WithLp.toLp 2
        (proxKLVec (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) g
          (Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp) ∧
      w₂Hat =
        D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) (xHat + lam₂Hat) ∧
      w₃Hat = WithLp.toLp 2 (projNonneg (xHat + lam₃Hat).ofLp) ∧
      Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat = 0 ∧
      xHat.ofLp ∈ nonnegOrthant n ∧
      (∀ i, 0 ≤ (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (∀ i, 0 < g i → 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i →
        ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ •
          lam₁Hat).ofLp i =
          1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₁Hat) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
          (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
          (Matrix.toEuclideanLin H xHat + b) ∧
      ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₃Hat) ∈
        VariationalAnalysis.convexNormalCone
          {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n} xHat ∧
      (∃ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MonotoneOperator.IsMaximalMonotone A ∧
        MonotoneOperator.resolvent A
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) =
          D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) ∧
        ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₂Hat) ∈
          A xHat ∧
        Matrix.toEuclideanLin Hᵀ
            ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₁Hat) +
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₂Hat +
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₃Hat = 0 ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd
            (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
                (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
                (Matrix.toEuclideanLin H u + b))
            (MonotoneOperator.opAdd A
              (VariationalAnalysis.convexNormalCone
                {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
            xHat) ∧
      (∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MonotoneOperator.IsMaximalMonotone A →
        MonotoneOperator.resolvent A
            (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) =
          D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) →
        ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₂Hat) ∈
          A xHat ∧
        Matrix.toEuclideanLin Hᵀ
            ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₁Hat) +
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₂Hat +
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₃Hat = 0 ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd
            (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
                (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
                (Matrix.toEuclideanLin H u + b))
            (MonotoneOperator.opAdd A
              (VariationalAnalysis.convexNormalCone
                {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
            xHat ∧
        ((∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) →
          (0 : EuclideanSpace ℝ (Fin n)) ∈
            MonotoneOperator.opAdd
              (MonotoneOperator.ofFun fun u ↦ WithLp.toLp 2
                (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H u + b).ofLp i)))
              (MonotoneOperator.opAdd A
                (VariationalAnalysis.convexNormalCone
                  {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
              xHat)) ∧
      (∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MonotoneOperator.IsMaximalMonotone A →
        MonotoneOperator.resolvent A 1 =
          D (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1)) →
        lam₂Hat ∈ A xHat ∧
        ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₂Hat) ∈
          MonotoneOperator.opSmul
            (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ A xHat ∧
        Matrix.toEuclideanLin Hᵀ
            ((adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₁Hat) +
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₂Hat +
          (adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1))⁻¹ • lam₃Hat = 0) := by
  have hγ_pos : 0 < adaptiveResidualGammaSeq H b α μ kMax γ₀ x w₁ w₂ w₃ (kMax + 1) :=
    adaptiveResidualGammaSeq_pos H b hα hγ₀ kMax x w₁ w₂ w₃ (kMax + 1)
  obtain ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
      hw₁, hw₂, hw₃, hlam₁, hlam₂, hlam₃, hx,
      hcon₁, hcon₂, hcon₃, hfp₁, hfp₂, hfp₃, hmult, hx_nn, hz_nn, hz_pos, hgrad,
      hsub_kl, hnc, hex_A, hfor_A, hfor_A1⟩ :=
    pnpSplitPlus_converges_of_firmlyNonexpansive H hg b hγ_pos hD
      htraj.tail_isPnpSplitPlusTraj hfix_x hfix_w₁ hfix_w₂ hfix_w₃
      hfix_lam₁ hfix_lam₂ hfix_lam₃
  exact ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hw₁, (tendsto_add_atTop_iff_nat (kMax + 1)).mp hw₂,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hw₃,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hlam₁,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hlam₂,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hlam₃,
    (tendsto_add_atTop_iff_nat (kMax + 1)).mp hx,
    hcon₁, hcon₂, hcon₃, hfp₁, hfp₂, hfp₃, hmult, hx_nn, hz_nn, hz_pos, hgrad,
    hsub_kl, hnc, hex_A, hfor_A, hfor_A1⟩

end AdaptiveSchedule

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-identity $2 \times 2$ symmetric doubly-stochastic blur kernel
$H_{\mathrm{blur}} = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$. -/
@[expose] noncomputable def sampleBlurMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

/-- **Joint intended-domain non-vacuity witness**:
on the concrete $2 \times 2$ Poisson restoration problem with non-identity blur `sampleBlurMat`,
strictly positive background $b = (1/4, 1/4)$, strictly positive observed counts $g = (1, 1)$,
and indicator regularizer $R = \iota_{\ge 0}$ ($\beta = 1$), the ground-truth image
$x^\star = (3/4, 3/4)$ satisfies $H_{\mathrm{blur}} x^\star + b = (1, 1) = g$ and forms an exact
splitting saddle point `(xStar, wStar, 0)` satisfying every hypothesis of
`pnpSplitPlus_converges`. -/
theorem nondegenerate_poisson_restoration_saddle_exists :
    let g : Fin 2 → ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    let R : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ VariationalAnalysis.charIndicator (nonnegOrthant 2) z.ofLp
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 3 / 4)
    let wStar : SplitBlockSpace 2 2 := mkSplitBlock (WithLp.toLp 2 g) xStar xStar
    (∀ i, 0 ≤ g i) ∧
    sampleBlurMat ≠ 1 ∧
    VariationalAnalysis.IsProperPotential (fun z ↦ (1 : EReal) * R z) ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | (1 : EReal) * R q.1 ≤ (q.2 : EReal)} ∧
    LowerSemicontinuous (fun z ↦ (1 : EReal) * R z) ∧
    ADMM.IsAdmmSaddlePoint (fun _ ↦ (0 : EReal))
      (fun z ↦ (1 : EReal) * splitPhi g 1 R z)
      (splitOp sampleBlurMat) (-ContinuousLinearMap.id ℝ (SplitBlockSpace 2 2)) (-splitShift b)
      xStar wStar 0 := by
  intro g b R xStar wStar
  have hg : ∀ i, 0 ≤ g i := fun _ ↦ zero_le_one
  have hH_ne : sampleBlurMat ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [sampleBlurMat] at h00; norm_num at h00
  have hxStar_mem : xStar.ofLp ∈ nonnegOrthant 2 := fun _ ↦ by norm_num
  have hR_eq : (fun z ↦ (1 : EReal) * R z) =
      fun z ↦ VariationalAnalysis.charIndicator (nonnegOrthant 2) z.ofLp := by ext z; simp [R]
  have hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (1 : EReal) * R z) := by
    rw [hR_eq, VariationalAnalysis.isProperPotential_iff]
    exact ⟨fun z ↦ VariationalAnalysis.charIndicator_ne_bot _ z.ofLp, ⟨xStar, by
      rw [VariationalAnalysis.charIndicator_of_mem hxStar_mem]; exact EReal.coe_ne_top _⟩⟩
  have hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ |
      (1 : EReal) * R q.1 ≤ (q.2 : EReal)} := by
    rw [show {q : EuclideanSpace ℝ (Fin 2) × ℝ | (1 : EReal) * R q.1 ≤ (q.2 : EReal)} =
        {q | VariationalAnalysis.charIndicator
          {z : EuclideanSpace ℝ (Fin 2) | z.ofLp ∈ nonnegOrthant 2} q.1 ≤ (q.2 : EReal)} by
      ext q; simp [R, VariationalAnalysis.charIndicator_def]]
    exact VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr
      fun _ hx _ hy _ _ ha hb hab ↦ convex_nonnegOrthant 2 hx hy ha hb hab
  have hR_lsc : LowerSemicontinuous (fun z ↦ (1 : EReal) * R z) := by
    rw [hR_eq]
    exact (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
      (isClosed_nonnegOrthant 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  have hHx_b : Matrix.toEuclideanLin sampleBlurMat xStar + b = WithLp.toLp 2 g := by
    apply WithLp.ofLp_injective; ext i
    simp only [PiLp.add_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, sampleBlurMat, xStar, b, g, Matrix.of_apply]
    fin_cases i <;> norm_num
  have hfeas : splitOp sampleBlurMat xStar +
      (-ContinuousLinearMap.id ℝ (SplitBlockSpace 2 2)) wStar = -splitShift b := by
    rw [splitOp_apply, neg_apply, ContinuousLinearMap.id_apply, splitShift_def]
    change mkSplitBlock (Matrix.toEuclideanLin sampleBlurMat xStar + -WithLp.toLp 2 g)
      (xStar + -xStar) (xStar + -xStar) = mkSplitBlock (-b) (-0) (-0)
    rw [← hHx_b]; congr 1 <;> abel
  refine ⟨hg, hH_ne, hR_prop, hR_conv, hR_lsc, ?_⟩
  rw [ADMM.isAdmmSaddlePoint_iff]
  refine ⟨fun mu ↦ ?_, fun u w ↦ ?_⟩
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def]
    simp only [inner_zero_left, EReal.coe_zero, add_zero, zero_add, EReal.coe_one, one_mul,
      splitPhi_def, wStar, splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock,
      splitBlock3_mkSplitBlock]
    dsimp only [R]
    rw [WithLp.ofLp_toLp, klPoissonEReal_of_pos (fun _ ↦ zero_lt_one), klPoisson_self,
      EReal.coe_zero, VariationalAnalysis.charIndicator_of_mem hxStar_mem, zero_add, zero_add]
    have h1_nn : (0 : EReal) ≤ klPoissonEReal g (splitBlock1 w).ofLp := by
      rw [klPoissonEReal_def]; refine Finset.sum_nonneg fun i _ ↦ ?_; rw [klScalarEReal_def]
      split_ifs with hgi0 hw0 hpos <;> first | exact le_top | exact EReal.coe_nonneg.mpr hw0 |
        exact EReal.coe_nonneg.mpr (Optimization.klDivergenceScalar_nonneg (hg i) hpos)
    exact add_nonneg (add_nonneg h1_nn (VariationalAnalysis.charIndicator_nonneg _ _))
      (VariationalAnalysis.charIndicator_nonneg _ _)

end NonVacuityWitness

/-! ### Boundary Counterexamples -/

section BoundaryCounterexamples

/-- **Counterexample 1 (`\label{prp:convergence}`, lines 192–206, & `\label{prp:convpnp}`,
lines 362–400: unboundedness without primal solution / saddle point)**:
on $H_1 = H_2 = \mathbb{R}$ with $\psi(x) = 0$, $\beta = 1$, $\varphi(w) = w$, $M = \mathrm{Id}$,
$c = 0$, and $\gamma = 1$, the trajectory $x^k = -k$, $w^k = -k$, $\lambda^k = 1$ satisfies every
update of Algorithm 1 (`IsAdmmTraj`) with continuous convex $\psi$ and continuous convex $\varphi$,
yet $\|w^k\| = k \to \infty$ (the sequences do not converge). -/
theorem counterexample_unbounded_admm_without_saddle :
    let ψ : ℝ → EReal := fun _ ↦ 0
    let φ : ℝ → EReal := fun w ↦ (w : EReal)
    let x : ℕ → ℝ := fun k ↦ -(k : ℝ)
    let w : ℕ → ℝ := fun k ↦ -(k : ℝ)
    let lam : ℕ → ℝ := fun _ ↦ 1
    ConvexOn ℝ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) ∧
    Convex ℝ {p : ℝ × ℝ | (1 : EReal) * φ p.1 ≤ (p.2 : EReal)} ∧
    IsAdmmTraj ψ 1 φ id 0 1 x w lam ∧
    ∀ B : ℝ, ∃ k : ℕ, B < ‖w k‖ := by
  intro ψ φ x w lam
  refine ⟨convexOn_const 0 convex_univ, ?_, fun k ↦ ?_, fun B ↦ ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, one_mul, φ, EReal.coe_le_coe_iff,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
    nlinarith
  · refine ⟨fun u ↦ ?_, fun z ↦ ?_, ?_⟩
    · simp only [ψ, x, w, lam, id_eq, zero_add, EReal.coe_le_coe_iff, Nat.cast_add, Nat.cast_one]
      norm_num
      nlinarith [sq_nonneg (u + (k : ℝ) + 1)]
    · simp only [φ, x, w, lam, id_eq, Nat.cast_add, Nat.cast_one, EReal.coe_one, one_mul,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      norm_num
      nlinarith [sq_nonneg (z + (k : ℝ) + 1)]
    · simp only [x, w, lam, id_eq, Nat.cast_add, Nat.cast_one]
      ring
  · obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, ?_⟩
    simp only [w, norm_neg, Real.norm_natCast]
    exact hN

/-- Linear rotation-contraction $D(x_0, x_1) = \frac{1}{2}(x_0 - x_1,\, x_0 + x_1)$ on
$\mathbb{R}^2$, equal to the resolvent $(I + A)^{-1}$ of the skew-symmetric monotone rotation
$A(x_0, x_1) = (x_1, -x_0)$. -/
@[expose] noncomputable def skewRotationDenoise :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![(x.ofLp 0 - x.ofLp 1) / 2, (x.ofLp 0 + x.ofLp 1) / 2]

/-- `skewRotationDenoise` is firmly nonexpansive on $\mathbb{R}^2$. -/
theorem isFirmlyNonexpansive_skewRotationDenoise :
    IsFirmlyNonexpansive skewRotationDenoise := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [skewRotationDenoise, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [show (((2 * ((x.ofLp 0 - x.ofLp 1) / 2) - x.ofLp 0) -
        (2 * ((y.ofLp 0 - y.ofLp 1) / 2) - y.ofLp 0)) ^ 2 +
      ((2 * ((x.ofLp 0 + x.ofLp 1) / 2) - x.ofLp 1) -
        (2 * ((y.ofLp 0 + y.ofLp 1) / 2) - y.ofLp 1)) ^ 2) =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 by ring]

/-- **Geometric non-proximal witness (`\label{prp:convpnp}`, lines 380–383)**:
`skewRotationDenoise` is firmly nonexpansive on $\mathbb{R}^2$, yet is **not** equal to
`VariationalAnalysis.proximalOp R τ` for any proper, lower semicontinuous, convex-epigraph
function `R : EuclideanSpace ℝ (Fin 2) → EReal` and any step size `0 < τ`. This shows that
`IsFirmlyNonexpansive` on $\mathbb{R}^2$ strictly generalizes `VariationalAnalysis.proximalOp`,
explaining why Proposition 2 (`\label{prp:convpnp}`, `PoissPnP.tex`, lines 380–383) treats $D$
as the resolvent $(I + A)^{-1}$ of a maximally monotone operator $A$ rather than
$\mathrm{prox}_{\gamma R}$. -/
theorem counterexample_firmlyNonexpansive_not_proximal :
    IsFirmlyNonexpansive skewRotationDenoise ∧
    ∀ (R : EuclideanSpace ℝ (Fin 2) → EReal) (τ : NNReal), 0 < τ →
      VariationalAnalysis.IsProperPotential R →
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | R q.1 ≤ (q.2 : EReal)} →
      LowerSemicontinuous R →
      VariationalAnalysis.proximalOp R τ ≠ skewRotationDenoise := by
  refine ⟨isFirmlyNonexpansive_skewRotationDenoise, fun R τ hτ hprop hconv hlsc hEq ↦ ?_⟩
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have h2τ_pos : 0 < 2 * (τ : ℝ) := by positivity
  have hmin : ∀ x y : EuclideanSpace ℝ (Fin 2),
      R (skewRotationDenoise x) +
          ((‖x - skewRotationDenoise x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        R y + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    intro x y
    have hm := (isAdmmWStep_iff_eq_proximalOp (β := 1)
      (by simpa using hprop) (by simpa using hconv) (by simpa using hlsc)
      hτ_pos x (skewRotationDenoise x)).mpr
      (by simp [Real.toNNReal_coe, hEq]) y
    simpa [div_eq_inv_mul, mul_comm, mul_left_comm] using hm
  have hR_ne_top : ∀ x : EuclideanSpace ℝ (Fin 2), R (skewRotationDenoise x) ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hprop.2
    intro x htop
    have hm := hmin x z₀
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hm
    exact absurd hm (not_le_of_gt (lt_top_iff_ne_top.mpr
      (EReal.add_ne_top hz₀ (EReal.coe_ne_top _))))
  set r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (R (skewRotationDenoise x)).toReal
  have hr_step : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (2 * (τ : ℝ)) * (r x - r y) ≤
        ‖x - skewRotationDenoise y‖ ^ 2 - ‖x - skewRotationDenoise x‖ ^ 2 := by
    intro x y
    have hm := hmin x (skewRotationDenoise y)
    rw [← EReal.coe_toReal (hR_ne_top x) (hprop.1 _),
      ← EReal.coe_toReal (hR_ne_top y) (hprop.1 _),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
    have hmul := mul_le_mul_of_nonneg_left hm h2τ_pos.le
    have h1 : (2 * (τ : ℝ)) * (r x + ‖x - skewRotationDenoise x‖ ^ 2 / (2 * (τ : ℝ))) =
        (2 * (τ : ℝ)) * r x + ‖x - skewRotationDenoise x‖ ^ 2 := by
      field_simp [h2τ_pos.ne']
    have h2 : (2 * (τ : ℝ)) * (r y + ‖x - skewRotationDenoise y‖ ^ 2 / (2 * (τ : ℝ))) =
        (2 * (τ : ℝ)) * r y + ‖x - skewRotationDenoise y‖ ^ 2 := by
      field_simp [h2τ_pos.ne']
    dsimp only [r] at h1 h2 ⊢
    linarith
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hnorm_u : ∀ a b : ℝ,
      ‖a • u - skewRotationDenoise (b • u)‖ ^ 2 = (b / 2) ^ 2 + (a - b / 2) ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, skewRotationDenoise, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hnorm_w₁ : ∀ a b : ℝ,
      ‖a • w₁ - skewRotationDenoise (b • w₁)‖ ^ 2 = a ^ 2 + (a - b) ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [w₁, skewRotationDenoise, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hu_low : -(1 / 20 : ℝ) ≤ (2 * (τ : ℝ)) * (r u - r 0) := by
    have hsum : (2 * (τ : ℝ)) * (r 0 - r u) ≤ ∑ k ∈ Finset.range 10,
        (‖((k : ℝ) / 10) • u - skewRotationDenoise ((((k + 1 : ℕ) : ℝ) / 10) • u)‖ ^ 2 -
         ‖((k : ℝ) / 10) • u - skewRotationDenoise (((k : ℝ) / 10) • u)‖ ^ 2) := by
      rw [show r 0 - r u = ∑ k ∈ Finset.range 10,
          (r (((k : ℝ) / 10) • u) - r ((((k + 1 : ℕ) : ℝ) / 10) • u)) by
        convert (Finset.sum_range_sub' (fun k : ℕ ↦ r (((k : ℝ) / 10) • u)) 10).symm using 2 <;>
          norm_num, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hr_step _ _
    simp only [hnorm_u, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero] at hsum
    norm_num at hsum; linarith
  have hw₁_up : (2 * (τ : ℝ)) * (r w₁ - r 0) ≤ 1 / 10 := by
    have hsum : (2 * (τ : ℝ)) * (r w₁ - r 0) ≤ ∑ k ∈ Finset.range 10,
        (‖(((k + 1 : ℕ) : ℝ) / 10) • w₁ - skewRotationDenoise (((k : ℝ) / 10) • w₁)‖ ^ 2 -
         ‖(((k + 1 : ℕ) : ℝ) / 10) • w₁ -
            skewRotationDenoise ((((k + 1 : ℕ) : ℝ) / 10) • w₁)‖ ^ 2) := by
      rw [show r w₁ - r 0 = ∑ k ∈ Finset.range 10,
          (r ((((k + 1 : ℕ) : ℝ) / 10) • w₁) - r (((k : ℝ) / 10) • w₁)) by
        convert (Finset.sum_range_sub (fun k : ℕ ↦ r (((k : ℝ) / 10) • w₁)) 10).symm using 2 <;>
          norm_num, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hr_step _ _
    simp only [hnorm_w₁, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero] at hsum
    norm_num at hsum; linarith
  have huw₁ : (2 * (τ : ℝ)) * (r u - r w₁) ≤ -(1 / 2) := by
    have h := hr_step u w₁
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simp only [u, w₁, skewRotationDenoise, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    norm_num at h; linarith
  linarith

private lemma fin1_eq_deblurStepX_iff (H : Matrix (Fin 1) (Fin 1) ℝ)
    (b w₁ lam₁ : EuclideanSpace ℝ (Fin 1)) (w₂ w₃ lam₂ lam₃ x : EuclideanSpace ℝ (Fin 1)) :
    x = deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃ ↔
      (H 0 0 ^ 2 + 2) * x.ofLp 0 =
        H 0 0 * (w₁.ofLp 0 - lam₁.ofLp 0 - b.ofLp 0) +
          (w₂.ofLp 0 - lam₂.ofLp 0) + (w₃.ofLp 0 - lam₃.ofLp 0) := by
  rw [← isMin_xSubproblem_iff_eq_deblurStepX H b w₁ lam₁ w₂ w₃ lam₂ lam₃ zero_lt_one x]
  set a : ℝ := H 0 0; set r₁ : ℝ := w₁.ofLp 0 - lam₁.ofLp 0 - b.ofLp 0
  set r₂ : ℝ := w₂.ofLp 0 - lam₂.ofLp 0; set r₃ : ℝ := w₃.ofLp 0 - lam₃.ofLp 0
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin 1),
      ‖splitOp H u - mkSplitBlock w₁ w₂ w₃ + mkSplitBlock lam₁ lam₂ lam₃ + splitShift b‖ ^ 2 =
        (a * u.ofLp 0 - r₁) ^ 2 + (u.ofLp 0 - r₂) ^ 2 + (u.ofLp 0 - r₃) ^ 2 := fun u ↦ by
    rw [splitOp_apply, splitShift_def, mkSplitBlock_sub, mkSplitBlock_add, mkSplitBlock_add,
      norm_sq_mkSplitBlock, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, add_zero]
    dsimp only [a, r₁, r₂, r₃]; ring_nf
  simp_rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / (2 * 1)), hnorm]
  have hpos : 0 < a ^ 2 + 2 := by positivity
  refine ⟨fun hmin ↦ ?_, fun heq u ↦ ?_⟩
  · let x₀ : ℝ := (a * r₁ + r₂ + r₃) / (a ^ 2 + 2)
    have hle := hmin (WithLp.toLp 2 ![x₀]); simp only [Matrix.cons_val_zero] at hle
    have hx₀ : (a ^ 2 + 2) * x₀ = a * r₁ + r₂ + r₃ := mul_div_cancel₀ _ hpos.ne'
    have hsq_le : (x.ofLp 0 - x₀) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
      (by linear_combination hle - 2 * (x.ofLp 0 - x₀) * hx₀) hpos
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))), hx₀]
  · have hid : ((a * u.ofLp 0 - r₁) ^ 2 + (u.ofLp 0 - r₂) ^ 2 + (u.ofLp 0 - r₃) ^ 2) -
        ((a * x.ofLp 0 - r₁) ^ 2 + (x.ofLp 0 - r₂) ^ 2 + (x.ofLp 0 - r₃) ^ 2) =
        (a ^ 2 + 2) * (u.ofLp 0 - x.ofLp 0) ^ 2 := by
      linear_combination 2 * (u.ofLp 0 - x.ofLp 0) * heq
    linarith [mul_nonneg hpos.le (sq_nonneg (u.ofLp 0 - x.ofLp 0))]

private lemma fin1_eq_iff {u v : EuclideanSpace ℝ (Fin 1)} : u = v ↔ u.ofLp 0 = v.ofLp 0 :=
  ⟨fun h ↦ by rw [h], fun h ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exact h)⟩

/-- **Unbounded `PnPSplit+` trajectory without fixed point (`\label{prp:convpnp}`,
lines 362–400)**: on `m = n = 1` with `H = 0`, `g = 0`, `b = 0`, `γ = 1`, and translation
denoiser `D u = u + ![1]`, `IsFirmlyNonexpansive D`, `D = resolvent A 1`,
`(deblurNormalMat H).PosDef`, no `PnPSplit+` fixed point exists, and the closed-form trajectory
satisfies `IsPnpSplitPlusTraj` while `‖x k‖, ‖w₂ k‖ → ∞`. -/
theorem counterexample_unbounded_pnpSplitPlus_without_fixedPoint :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 0
    let g : Fin 1 → ℝ := 0
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ u + WithLp.toLp 2 ![1]
    let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 ![if k ≤ 1 then 0 else (k : ℝ) / 2]
    let w₁ : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let w₂ : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 ![if k = 0 then 0 else if k = 1 then 1 else (k : ℝ) / 2]
    let w₃ : ℕ → EuclideanSpace ℝ (Fin 1) := x
    let lam₁ : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let lam₂ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![if k = 0 then 0 else -1]
    let lam₃ : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    (∀ i, 0 ≤ g i) ∧ IsFirmlyNonexpansive D ∧
    (∃ A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsMaximalMonotone A ∧ MonotoneOperator.resolvent A 1 = D) ∧
    (deblurNormalMat H).PosDef ∧ IsPnpSplitPlusTraj H g b 1 D x w₁ w₂ w₃ lam₁ lam₂ lam₃ ∧
    (¬ ∃ (xStar w₂Star w₃Star lam₂Star lam₃Star : EuclideanSpace ℝ (Fin 1))
        (w₁Star lam₁Star : EuclideanSpace ℝ (Fin 1)),
        xStar = deblurStepX H b w₁Star lam₁Star w₂Star w₃Star lam₂Star lam₃Star ∧
        w₁Star = WithLp.toLp 2
          (proxKLVec 1 g (Matrix.toEuclideanLin H xStar + b + lam₁Star).ofLp) ∧
        w₂Star = D (xStar + lam₂Star) ∧
        w₃Star = WithLp.toLp 2 (projNonneg (xStar + lam₃Star).ofLp) ∧
        Matrix.toEuclideanLin H xStar - w₁Star + b = 0 ∧
        xStar - w₂Star = 0 ∧ xStar - w₃Star = 0) ∧
    (∀ B : ℝ, ∃ k : ℕ, B < ‖x k‖ ∧ B < ‖w₂ k‖) := by
  intro H g b D x w₁ w₂ w₃ lam₁ lam₂ lam₃
  have hD : IsFirmlyNonexpansive D := by
    rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show (2 : ℝ) • D u - u - ((2 : ℝ) • D v - v) = u - v from by
        dsimp only [D]; simp only [smul_add]; module]
  refine ⟨fun _ ↦ le_rfl, hD, exists_isMaximalMonotone_resolvent_of_denoiser hD zero_lt_one,
    deblurNormalMat_posDef H, fun k ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun B ↦ ?_⟩
  · rw [fin1_eq_deblurStepX_iff]
    simp only [H, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, zero_mul, b, w₂, w₃, x, lam₂, lam₃, Pi.zero_apply, WithLp.ofLp_zero, sub_zero,
      Matrix.cons_val_zero]
    rcases k with _ | _ | k <;> [norm_num; norm_num; (simp [Nat.add_assoc]; ring)]
  · rw [fin1_eq_iff]; simp [w₁, proxKLVec_apply, proxKLScalar_zero_data, g, b, H, lam₁]
  · rw [fin1_eq_iff]; rcases k with _ | k <;> simp [w₂, D, x, lam₂]
  · rw [fin1_eq_iff]
    simp only [w₃, x, lam₃, Pi.zero_apply, add_zero, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      projNonneg_apply]
    exact (max_eq_right (by split_ifs <;> positivity)).symm
  · rw [fin1_eq_iff]; simp [lam₁, H, w₁, b]
  · rw [fin1_eq_iff]; rcases k with _ | k <;> simp [lam₂, x, w₂]
  · rw [fin1_eq_iff]; simp [lam₃, w₃]
  · rintro ⟨xStar, w₂Star, w₃Star, lam₂Star, lam₃Star, w₁Star, lam₁Star,
      hx, _, hw₂, hw₃, _, hl₂, hl₃⟩
    have hx2 : w₂Star = xStar := (sub_eq_zero.mp hl₂).symm
    have hx3 : w₃Star = xStar := (sub_eq_zero.mp hl₃).symm
    rw [fin1_eq_deblurStepX_iff] at hx
    simp only [H, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, zero_mul, hx2, hx3] at hx
    have hw2_0 := congrFun (congrArg WithLp.ofLp hw₂) 0
    have hw3_0 := congrFun (congrArg WithLp.ofLp hw₃) 0
    simp only [hx2, D, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero] at hw2_0
    simp only [hx3, projNonneg_apply, WithLp.ofLp_add, Pi.add_apply] at hw3_0
    have hl3_nonpos : lam₃Star.ofLp 0 ≤ 0 := by
      have := le_max_right 0 (xStar.ofLp 0 + lam₃Star.ofLp 0); linarith
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * max B 0)
    have hnorm : ∀ (v : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 ≤ r → v = WithLp.toLp 2 ![r] →
        ‖v‖ = r := fun v r hr hv ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, hv]
      simp [Real.norm_eq_abs, sq_abs]
    have hx_n : ‖x (N + 2)‖ = ((N + 2 : ℕ) : ℝ) / 2 :=
      hnorm _ _ (by positivity) (by simp [x, show ¬(N + 2 ≤ 1) by omega])
    have hw2_n : ‖w₂ (N + 2)‖ = ((N + 2 : ℕ) : ℝ) / 2 :=
      hnorm _ _ (by positivity) (by simp [w₂, show N + 2 ≠ 1 by omega])
    refine ⟨N + 2, ?_, ?_⟩ <;> [rw [hx_n]; rw [hw2_n]] <;>
      · push_cast; linarith [le_max_left B 0]

private structure DivProxState where
  (x w₂ w₃ lam₂ lam₃ w₁ lam₁ : EuclideanSpace ℝ (Fin 1))

private noncomputable def divProxSeq (H : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 1 → ℝ)
    (b : EuclideanSpace ℝ (Fin 1)) (D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    ℕ → DivProxState :=
  Nat.rec ⟨0, 0, 0, 0, 0, 0, 0⟩ fun _ s ↦
    let x1 := deblurStepX H b s.w₁ s.lam₁ s.w₂ s.w₃ s.lam₂ s.lam₃
    let w1' := WithLp.toLp 2 (proxKLVec 1 g (Matrix.toEuclideanLin H x1 + b + s.lam₁).ofLp)
    let w2' := D (x1 + s.lam₂)
    let w3' := WithLp.toLp 2 (projNonneg (x1 + s.lam₃).ofLp)
    ⟨x1, w2', w3', s.lam₂ + x1 - w2', s.lam₃ + x1 - w3', w1',
      s.lam₁ + Matrix.toEuclideanLin H x1 - w1' + b⟩

/-- **Divergent proximal `PnPSplit+` without saddle point (`\label{prp:convpnp}`,
lines 362–400)**: on `m = n = 1` with `H = !![1]`, `g = fun _ ↦ 1`, `b = ![1]`, `β = 1`, `γ = 1`,
and `R = ι_{= -1}`, no saddle point exists and the `proximalOp (1 * R) 1` trajectory fails to
converge (`w₂ (k + 1) = -1` forces `xHat = -1` while `w₃ (k + 1) ≥ 0` forces `xHat ≥ 0`). -/
theorem counterexample_divergent_proximal_pnpSplitPlus_without_saddle :
    let H : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let g : Fin 1 → ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let R : EuclideanSpace ℝ (Fin 1) → EReal :=
      VariationalAnalysis.charIndicator {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 = -1}
    let D := VariationalAnalysis.proximalOp (fun z ↦ (1 : EReal) * R z) (Real.toNNReal 1)
    (∀ i, 0 ≤ g i) ∧ VariationalAnalysis.IsProperPotential (fun z ↦ (1 : EReal) * R z) ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | (1 : EReal) * R q.1 ≤ (q.2 : EReal)} ∧
    LowerSemicontinuous (fun z ↦ (1 : EReal) * R z) ∧
    (¬ ∃ (xStar : EuclideanSpace ℝ (Fin 1)) (wStar muStar : SplitBlockSpace 1 1),
      ADMM.IsAdmmSaddlePoint (fun _ ↦ (0 : EReal))
        (fun z ↦ (1 : EReal) * splitPhi g 1 R z)
        (splitOp H) (-ContinuousLinearMap.id ℝ (SplitBlockSpace 1 1)) (-splitShift b)
        xStar wStar muStar) ∧
    (∃ (x w₂ w₃ lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin 1))
        (w₁ lam₁ : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsPnpSplitPlusTraj H g b 1 D x w₁ w₂ w₃ lam₁ lam₂ lam₃ ∧
      ¬ ∃ xHat w₂Hat w₃Hat lam₂Hat lam₃Hat,
        Tendsto x atTop (𝓝 xHat) ∧ Tendsto w₂ atTop (𝓝 w₂Hat) ∧
        Tendsto w₃ atTop (𝓝 w₃Hat) ∧ Tendsto lam₂ atTop (𝓝 lam₂Hat) ∧
        Tendsto lam₃ atTop (𝓝 lam₃Hat)) := by
  intro H g b R D
  set S : Set (EuclideanSpace ℝ (Fin 1)) := {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 = -1}
  set z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hS_eq : S = {z₀} := by
    ext z; simp only [S, z₀, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ fin1_eq_iff.mpr hz, fun hz ↦ by simp [hz]⟩
  have hz₀_mem : z₀ ∈ S := hS_eq ▸ rfl
  have h1R' : ∀ z, (1 : EReal) * R z = VariationalAnalysis.charIndicator S z := fun z ↦ by
    change (1 : EReal) * VariationalAnalysis.charIndicator S z = _; simp
  have hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (1 : EReal) * R z) := by
    rw [funext h1R', VariationalAnalysis.isProperPotential_iff]
    exact ⟨fun z ↦ VariationalAnalysis.charIndicator_ne_bot S z,
      ⟨z₀, by rw [VariationalAnalysis.charIndicator_of_mem hz₀_mem]; exact EReal.coe_ne_top 0⟩⟩
  have hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ |
      (1 : EReal) * R q.1 ≤ (q.2 : EReal)} := by
    simp only [h1R']
    exact VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (hS_eq ▸ convex_singleton z₀)
  have hR_lsc : LowerSemicontinuous (fun z ↦ (1 : EReal) * R z) := by
    rw [funext h1R']
    exact VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (hS_eq ▸ isClosed_singleton)
  have hD_const : ∀ v : EuclideanSpace ℝ (Fin 1), D v = z₀ := fun v ↦
    ((isAdmmWStep_iff_eq_proximalOp hR_prop hR_conv hR_lsc zero_lt_one v z₀).mp fun z ↦ by
      by_cases hz : z ∈ S
      · rw [show z = z₀ from by rwa [hS_eq, Set.mem_singleton_iff] at hz]
      · rw [EReal.coe_one, h1R' z, VariationalAnalysis.charIndicator_of_notMem hz,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top).symm
  refine ⟨fun _ ↦ zero_le_one, hR_prop, hR_conv, hR_lsc, ?_, ?_⟩
  · rintro ⟨xStar, wStar, muStar, hsad⟩
    rw [ADMM.isAdmmSaddlePoint_iff] at hsad
    set w₀ : SplitBlockSpace 1 1 := mkSplitBlock (WithLp.toLp 2 g) z₀ 0
    have hphi_lt : (1 : EReal) * splitPhi g 1 R w₀ < ⊤ := by
      rw [one_mul, splitPhi_def]
      simp only [w₀, splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock, splitBlock3_mkSplitBlock]
      rw [WithLp.ofLp_toLp, klPoissonEReal_of_pos (fun _ ↦ zero_lt_one), klPoisson_self,
        EReal.coe_zero, EReal.coe_one, h1R', VariationalAnalysis.charIndicator_of_mem hz₀_mem,
        zero_add, VariationalAnalysis.charIndicator_of_mem (show
          (0 : EuclideanSpace ℝ (Fin 1)).ofLp ∈ nonnegOrthant 1 from fun _ ↦ le_rfl), zero_add]
      exact EReal.coe_lt_top 0
    have hphi_ne_top : (1 : EReal) * splitPhi g 1 R wStar ≠ ⊤ := fun htop ↦ by
      have hmin := hsad.2 0 w₀
      simp only [ADMM.admmLagrangian_def, zero_add, htop,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hmin
      exact absurd hmin (EReal.add_ne_top hphi_lt.ne (EReal.coe_ne_top _))
    have hphi_ne_bot : (1 : EReal) * splitPhi g 1 R wStar ≠ ⊥ :=
      (isProperPotential_splitPhi hR_prop).1 wStar
    set r : SplitBlockSpace 1 1 :=
      splitOp H xStar + (-ContinuousLinearMap.id ℝ (SplitBlockSpace 1 1)) wStar - (-splitShift b)
    have hr0 : r = 0 := by
      have hmax := hsad.1 (muStar + r)
      simp only [ADMM.admmLagrangian_def, zero_add] at hmax
      rw [← EReal.coe_toReal hphi_ne_top hphi_ne_bot, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, inner_add_left] at hmax
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (by rw [← real_inner_self_eq_norm_sq]; linarith) (sq_nonneg _)))
    have hr_blocks : splitOp H xStar - wStar + splitShift b = 0 := by
      simpa [r, sub_eq_add_neg, add_assoc] using hr0
    rw [splitOp_apply, splitShift_def, ← mkSplitBlock_eta wStar, mkSplitBlock_sub,
      mkSplitBlock_add, mkSplitBlock_eq_zero_iff] at hr_blocks
    have hx2 : xStar = splitBlock2 wStar := sub_eq_zero.mp (by simpa using hr_blocks.2.1)
    have hx3 : xStar = splitBlock3 wStar := sub_eq_zero.mp (by simpa using hr_blocks.2.2)
    have hmem2 : splitBlock2 wStar ∈ S := by_contra fun hnot ↦ hphi_ne_top <| by
      rw [one_mul, splitPhi_def, EReal.coe_one, h1R',
        VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (klPoissonEReal_ne_bot g _),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
    have hmem3 : (splitBlock3 wStar).ofLp ∈ nonnegOrthant 1 := by_contra fun hnot ↦
      hphi_ne_top <| by
        rw [one_mul, splitPhi_def, EReal.coe_one, VariationalAnalysis.charIndicator_of_notMem hnot]
        exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
          ⟨klPoissonEReal_ne_bot g _, hR_prop.1 _⟩)
    rw [hS_eq, Set.mem_singleton_iff, ← hx2] at hmem2
    have hx_neg : xStar.ofLp 0 = -1 := by rw [hmem2]; simp [z₀]
    have hx_nn : 0 ≤ xStar.ofLp 0 := by rw [hx3]; exact hmem3 0
    linarith
  · set seq := divProxSeq H g b D
    refine ⟨fun k ↦ (seq k).x, fun k ↦ (seq k).w₂, fun k ↦ (seq k).w₃,
      fun k ↦ (seq k).lam₂, fun k ↦ (seq k).lam₃, fun k ↦ (seq k).w₁, fun k ↦ (seq k).lam₁,
      fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨xHat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat, hx, hw₂, hw₃, hlam₂, hlam₃⟩
    have hw2_eq : w₂Hat = z₀ := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hw₂)
      (tendsto_const_nhds.congr fun k ↦ (hD_const ((seq (k + 1)).x + (seq k).lam₂)).symm)
    have hdiff_lim : ∀ u v lam : ℕ → EuclideanSpace ℝ (Fin 1), ∀ uHat vHat lamHat,
        Tendsto u atTop (𝓝 uHat) → Tendsto v atTop (𝓝 vHat) → Tendsto lam atTop (𝓝 lamHat) →
        (∀ k, lam (k + 1) = lam k + u (k + 1) - v (k + 1)) → uHat = vHat :=
      fun u v lam uHat vHat lamHat hu hv hlam hrec ↦ sub_eq_zero.mp <| tendsto_nhds_unique
        (((tendsto_add_atTop_iff_nat 1).mpr hu).sub ((tendsto_add_atTop_iff_nat 1).mpr hv))
        (by simpa [show (fun k ↦ u (k + 1) - v (k + 1)) = fun k ↦ lam (k + 1) - lam k from
          funext fun k ↦ by rw [hrec k]; abel] using
          ((tendsto_add_atTop_iff_nat 1).mpr hlam).sub hlam)
    have hx_w2 := hdiff_lim _ _ _ _ _ _ hx hw₂ hlam₂ (fun _ ↦ rfl)
    have hx_w3 := hdiff_lim _ _ _ _ _ _ hx hw₃ hlam₃ (fun _ ↦ rfl)
    have hw3_nn : 0 ≤ w₃Hat.ofLp 0 := by
      refine ge_of_tendsto ((((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto).comp
        ((tendsto_add_atTop_iff_nat 1).mpr hw₃)) (Filter.Eventually.of_forall fun k ↦ ?_)
      change 0 ≤ (WithLp.toLp 2 (projNonneg ((seq (k + 1)).x + (seq k).lam₃).ofLp)).ofLp 0
      rw [WithLp.ofLp_toLp, projNonneg_apply]; exact le_max_left 0 _
    have hx_neg : xHat.ofLp 0 = -1 := by rw [hx_w2, hw2_eq]; simp [z₀]
    have hx_nn : 0 ≤ xHat.ofLp 0 := by rw [hx_w3]; exact hw3_nn
    linarith

/-- **Absence of fixed points when omitting `- b` in Algorithm 4's `x`-update
(`\label{al:pnpsplit+}`, line 324)**: on `m = n = 1` with `H = !![1]`, `g = fun _ ↦ 1`,
`b = ![1]`, and `γ = 1`, replacing `deblurStepX H b` by `deblurStepX H 0` yields zero fixed
points both without and with the `+ b` shift in the `λ₁`-update. -/
theorem counterexample_literal_alg4_without_b_shift_no_fixedPoint :
    let H : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let g : Fin 1 → ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (¬ ∃ (x w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin 1)) (w₁ lam₁ : EuclideanSpace ℝ (Fin 1)),
        x = deblurStepX H 0 w₁ lam₁ w₂ w₃ lam₂ lam₃ ∧
        w₁ = WithLp.toLp 2 (proxKLVec 1 g (Matrix.toEuclideanLin H x + b + lam₁).ofLp) ∧
        w₂ = x + lam₂ ∧ w₃ = WithLp.toLp 2 (projNonneg (x + lam₃).ofLp) ∧
        lam₁ = lam₁ + Matrix.toEuclideanLin H x - w₁ ∧
        lam₂ = lam₂ + x - w₂ ∧ lam₃ = lam₃ + x - w₃) ∧
    (¬ ∃ (x w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin 1)) (w₁ lam₁ : EuclideanSpace ℝ (Fin 1)),
        x = deblurStepX H 0 w₁ lam₁ w₂ w₃ lam₂ lam₃ ∧
        w₁ = WithLp.toLp 2 (proxKLVec 1 g (Matrix.toEuclideanLin H x + b + lam₁).ofLp) ∧
        w₂ = x + lam₂ ∧ w₃ = WithLp.toLp 2 (projNonneg (x + lam₃).ofLp) ∧
        lam₁ = lam₁ + Matrix.toEuclideanLin H x - w₁ + b ∧
        lam₂ = lam₂ + x - w₂ ∧ lam₃ = lam₃ + x - w₃) := by
  intro H g b
  have hCommon : ∀ (c : ℝ) (x w₁ lam₁ w₂ w₃ lam₂ lam₃ : EuclideanSpace ℝ (Fin 1)),
      x = deblurStepX H 0 w₁ lam₁ w₂ w₃ lam₂ lam₃ →
      w₁ = WithLp.toLp 2 (proxKLVec 1 g (Matrix.toEuclideanLin H x + b + lam₁).ofLp) →
      w₂ = x + lam₂ → w₃ = WithLp.toLp 2 (projNonneg (x + lam₃).ofLp) →
      lam₂ = lam₂ + x - w₂ → lam₃ = lam₃ + x - w₃ →
      w₁.ofLp 0 = x.ofLp 0 + c → 0 ≤ c → False := by
    intro c x w₁ lam₁ w₂ w₃ lam₂ lam₃ hx hw₁ hw₂ hw₃ hl₂ hl₃ hw1_eq hc0
    rw [fin1_eq_deblurStepX_iff] at hx
    simp only [H, Matrix.of_apply, Matrix.cons_val_fin_one, one_pow, WithLp.ofLp_zero,
      Pi.zero_apply, sub_zero, one_mul] at hx
    have h2 : w₂.ofLp 0 = x.ofLp 0 := by have h0 := congrArg (·.ofLp 0) hl₂; simp at h0; linarith
    have hl2_0 : lam₂.ofLp 0 = 0 := by have h0 := congrArg (·.ofLp 0) hw₂; simp at h0; linarith
    have h3 : w₃.ofLp 0 = x.ofLp 0 := by have h0 := congrArg (·.ofLp 0) hl₃; simp at h0; linarith
    have hp3 := congrArg (·.ofLp 0) hw₃
    change w₃.ofLp 0 = projNonneg (x + lam₃).ofLp 0 at hp3
    rw [projNonneg_apply, WithLp.ofLp_add, Pi.add_apply, h3] at hp3
    have hx_nn : 0 ≤ x.ofLp 0 := hp3 ▸ le_max_left 0 _
    have hl3_le : lam₃.ofLp 0 ≤ 0 := by have := le_max_right 0 (x.ofLp 0 + lam₃.ofLp 0); linarith
    have hl1_ge : c ≤ lam₁.ofLp 0 := by linarith
    have hq := proxKLScalar_quad_eq zero_le_one zero_le_one
      ((Matrix.toEuclideanLin H x + b + lam₁).ofLp 0)
    have hprox0 : proxKLScalar 1 1 ((Matrix.toEuclideanLin H x + b + lam₁).ofLp 0) =
        x.ofLp 0 + c := by rw [← hw1_eq]; exact (congrArg (·.ofLp 0) hw₁).symm
    have hc : (Matrix.toEuclideanLin H x + b + lam₁).ofLp 0 = x.ofLp 0 + 1 + lam₁.ofLp 0 := by
      simp [H, b, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [hprox0, hc] at hq
    nlinarith
  refine ⟨?_, ?_⟩ <;>
    rintro ⟨x, w₂, w₃, lam₂, lam₃, w₁, lam₁, hx, hw₁, hw₂, hw₃, hl₁, hl₂, hl₃⟩
  · have hw1_eq : w₁.ofLp 0 = x.ofLp 0 + 0 := by
      have h0 := congrArg (·.ofLp 0) hl₁
      simp [H, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h0; linarith
    exact hCommon 0 x w₁ lam₁ w₂ w₃ lam₂ lam₃ hx hw₁ hw₂ hw₃ hl₂ hl₃ hw1_eq le_rfl
  · have hw1_eq : w₁.ofLp 0 = x.ofLp 0 + 1 := by
      have h0 := congrArg (·.ofLp 0) hl₁
      simp [H, b, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h0; linarith
    exact hCommon 1 x w₁ lam₁ w₂ w₃ lam₂ lam₃ hx hw₁ hw₂ hw₃ hl₂ hl₃ hw1_eq zero_le_one

/-- **Suboptimal stationary point when omitting `β` in Algorithm 3's `w₂`-update
(`\label{al:pidsplit+}`, line 307)**: on `m = n = 1` with `H = !![1]`, `g = fun _ ↦ 4`,
`b = ![1]`, `β = 2`, `γ = 1`, and `R z = z₀`, the constant trajectory at `(1, 2, 1, 1, -1, 1, 0)`
satisfies literal Algorithm 3 without `β` (`IsPidSplitPlusTraj H g b 1 R 1 ...`), yet `![1]` fails
to minimize `setzerPrimalObj H g b β R` and `splitPhi g β R` is strictly smaller at `![0]` than
at `![1]`. -/
theorem counterexample_literal_alg3_without_beta_wrong_minimizer :
    let H : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let g : Fin 1 → ℝ := fun _ ↦ 4
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let β : ℝ := 2
    let R : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ (z.ofLp 0 : EReal)
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let w₁ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![2]
    let w₂ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let w₃ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let lam₁ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-1]
    let lam₂ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let lam₃ : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    IsPidSplitPlusTraj H g b 1 R 1 x w₁ w₂ w₃ lam₁ lam₂ lam₃ ∧
    (∃ u : EuclideanSpace ℝ (Fin 1),
      setzerPrimalObj H g b β R u < setzerPrimalObj H g b β R (WithLp.toLp 2 ![1])) ∧
    splitPhi g β R (mkSplitBlock (Matrix.toEuclideanLin H (WithLp.toLp 2 ![0]) + b)
      (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![0])) <
      splitPhi g β R (mkSplitBlock (Matrix.toEuclideanLin H (WithLp.toLp 2 ![1]) + b)
        (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1])) := by
  intro H g b β R x w₁ w₂ w₃ lam₁ lam₂ lam₃
  have hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (1 : EReal) * R z) := by
    rw [VariationalAnalysis.isProperPotential_iff]; exact ⟨fun z ↦ by simp [R], ⟨0, by simp [R]⟩⟩
  have hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ |
      (1 : EReal) * R q.1 ≤ (q.2 : EReal)} := fun p hp q hq a c ha hc _ ↦ by
    simp only [Set.mem_ofPred_eq, one_mul, R, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hp hq ⊢
    nlinarith
  have hR_lsc : LowerSemicontinuous (fun z ↦ (1 : EReal) * R z) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0 : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    simpa [R] using hcont.lowerSemicontinuous
  have hphi_lt : splitPhi g β R (mkSplitBlock (Matrix.toEuclideanLin H (WithLp.toLp 2 ![0]) + b)
      (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![0])) <
      splitPhi g β R (mkSplitBlock (Matrix.toEuclideanLin H (WithLp.toLp 2 ![1]) + b)
        (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1])) := by
    have hexp : (16 : ℝ) < Real.exp 3 :=
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num :
        (16 : ℝ) < ∑ i ∈ Finset.range 5, (3 : ℝ) ^ i / ↑i.factorial).trans_le
        (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    have hlog : 4 * Real.log 2 < 3 := by
      rw [show 4 * Real.log 2 = Real.log 16 from by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    have h41 : Real.log (4 / 1) = 2 * Real.log 2 := by
      rw [show (4 / 1 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [splitPhi_def, splitPhi_def]
    simp only [splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock, splitBlock3_mkSplitBlock,
      WithLp.ofLp_toLp,
      VariationalAnalysis.charIndicator_of_mem (show (WithLp.toLp 2 ![0] :
        EuclideanSpace ℝ (Fin 1)).ofLp ∈ nonnegOrthant 1 from fun i ↦ by fin_cases i; norm_num),
      VariationalAnalysis.charIndicator_of_mem (show (WithLp.toLp 2 ![1] :
        EuclideanSpace ℝ (Fin 1)).ofLp ∈ nonnegOrthant 1 from fun i ↦ by fin_cases i; norm_num),
      add_zero, klPoissonEReal_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hx0_1 : (Matrix.toEuclideanLin H (WithLp.toLp 2 ![0]) + b).ofLp 0 = 1 := by
      simp [H, b, Matrix.toLin'_apply]
    have hx1_2 : (Matrix.toEuclideanLin H (WithLp.toLp 2 ![1]) + b).ofLp 0 = 2 := by
      simp [H, b, Matrix.toLin'_apply]; norm_num
    rw [hx0_1, hx1_2, klScalarEReal_of_pos zero_lt_one, klScalarEReal_of_pos two_pos]
    simp only [Optimization.klDivergenceScalar_def, g, β, R, Matrix.cons_val_zero,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    rw [show (4 / 2 : ℝ) = 2 by norm_num, h41]; linarith
  refine ⟨fun k ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hphi_lt⟩
  · rw [fin1_eq_deblurStepX_iff]; simp [H, b, x, w₁, w₂, w₃, lam₁, lam₂, lam₃]; norm_num
  · rw [fin1_eq_iff]
    simp only [w₁, x, lam₁, b, g, H, proxKLVec_apply, proxKLScalar_def, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_fin_one, one_mul, WithLp.ofLp_add,
      Pi.add_apply]
    rw [show ((1 + 1 + -1 : ℝ) - 1) ^ 2 + 4 * 1 * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · exact (isAdmmWStep_iff_eq_proximalOp hR_prop hR_conv hR_lsc zero_lt_one
      (x (k + 1) + lam₂ k) (w₂ (k + 1))).mp fun z ↦ by
      have hnorm : ∀ u : EuclideanSpace ℝ (Fin 1),
          ‖x (k + 1) + lam₂ k - u‖ ^ 2 = (2 - u.ofLp 0) ^ 2 := fun u ↦ by
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Real.norm_eq_abs, sq_abs]; simp [x, lam₂]; ring
      rw [hnorm (w₂ (k + 1)), hnorm z]
      simp only [EReal.coe_one, one_mul, R, w₂, Matrix.cons_val_zero]
      rw [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (z.ofLp 0 - 1)]
  · rw [fin1_eq_iff]; simp [w₃, x, lam₃, projNonneg_apply]
  · rw [fin1_eq_iff]; simp [lam₁, H, x, w₁, b]; norm_num
  · rw [fin1_eq_iff]; simp [lam₂, x, w₂]
  · rw [fin1_eq_iff]; simp [lam₃, x, w₃]
  · by_contra hno; push Not at hno
    have hcon := (isSetzerPrimalMin_iff_isConstrainedSplitMin H g b β R (WithLp.toLp 2 ![1])).mp hno
    have hle := hcon.2 (WithLp.toLp 2 ![0]) (mkSplitBlock
      (Matrix.toEuclideanLin H (WithLp.toLp 2 ![0]) + b) (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![0]))
      (by rw [splitOp_apply, splitShift_def, mkSplitBlock_sub, mkSplitBlock_add,
        mkSplitBlock_eq_zero_iff]; refine ⟨?_, ?_, ?_⟩ <;> abel)
    simp only [zero_add, EReal.coe_one, one_mul] at hle; exact not_le_of_gt hphi_lt hle

/-- **Literal `\eqref{eq:gammaSchedule}` inversion and `\eqref{eq:pdRes}` sign mismatch**:
(1) the literal update `\eqref{eq:gammaSchedule}` (`lines 599–605`) printing `α / γ` instead of
`γ / α` strictly increases `γ` when `pNorm > μ * sNorm` at `γ₀ = 1` (`1 < 2`) and oscillates
`4, 1/2, 4` at `γ₀ = 4` (for `α = 2, μ = 2, kMax = 3, pNorm = 3, sNorm = 0`), and
(2) at the feasible saddle point `(xStar, w₁Star)` of
`nondegenerate_poisson_restoration_saddle_exists`, `primalResidual` vanishes whereas the literal
`- b` residual `H xStar - w₁Star - b` (`line 412`) is nonzero. -/
theorem counterexample_literal_gammaSchedule_and_pdRes :
    let literalStep : ℝ → ℝ → ℕ → ℝ → ℝ → ℝ → ℕ → ℝ := fun α μ kMax γ pNorm sNorm k ↦
      if k ≤ kMax then
        if μ * sNorm < pNorm then α / γ else if μ * pNorm < sNorm then α * γ else γ
      else γ
    let literalSeq : ℝ → ℝ → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
      fun α μ kMax γ₀ pNorm sNorm ↦
        Nat.rec γ₀ fun k γk ↦ literalStep α μ kMax γk (pNorm k) (sNorm k) k
    let pNorm : ℕ → ℝ := fun _ ↦ 3
    let sNorm : ℕ → ℝ := fun _ ↦ 0
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 3 / 4)
    let w₁Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    (1 : ℝ) < literalStep 2 2 3 1 3 0 0 ∧
    literalSeq 2 2 3 1 pNorm sNorm 0 = 1 ∧ literalSeq 2 2 3 1 pNorm sNorm 1 = 2 ∧
    literalSeq 2 2 3 4 pNorm sNorm 0 = 4 ∧ literalSeq 2 2 3 4 pNorm sNorm 1 = 1 / 2 ∧
    literalSeq 2 2 3 4 pNorm sNorm 2 = 4 ∧
    primalResidual (splitOp sampleBlurMat) (splitShift b) xStar
      (mkSplitBlock w₁Star xStar xStar) = 0 ∧
    Matrix.toEuclideanLin sampleBlurMat xStar -
      (WithLp.toLp 2 (fun _ ↦ 1)) - WithLp.toLp 2 (fun _ ↦ 1 / 4) ≠ 0 := by
  intro literalStep literalSeq pNorm sNorm xStar w₁Star b
  have h1 : literalSeq 2 2 3 4 pNorm sNorm 1 = 1 / 2 := by
    dsimp [literalSeq, literalStep, pNorm, sNorm]; norm_num
  have h2 : literalSeq 2 2 3 4 pNorm sNorm 2 = 4 := by
    change literalStep 2 2 3 (literalSeq 2 2 3 4 pNorm sNorm 1) (pNorm 1) (sNorm 1) 1 = 4
    rw [h1]; dsimp [literalStep, pNorm, sNorm]; norm_num
  refine ⟨by dsimp [literalStep]; norm_num, rfl,
    by dsimp [literalSeq, literalStep, pNorm, sNorm]; norm_num, rfl, h1, h2, ?_, fun h0 ↦ ?_⟩
  · rw [primalResidual_eq_zero_iff_feasible, splitOp_apply, splitShift_def, mkSplitBlock_sub,
      mkSplitBlock_add, mkSplitBlock_eq_zero_iff]
    refine ⟨WithLp.ofLp_injective 2 (by
      ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.add_apply,
        Pi.sub_apply, Pi.zero_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, sampleBlurMat, xStar, w₁Star, b, Matrix.of_apply]
      fin_cases i <;> norm_num), by abel, by abel⟩
  · have hc := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sampleBlurMat, xStar, Matrix.of_apply] at hc; norm_num at hc

end BoundaryCounterexamples

/-! ### Non-Proximal Firmly Nonexpansive `PnPSplit+` Fixed-Point Witness -/

section NonProximalWitness

/-- **Intended-domain non-vacuity witness for non-proximal firmly nonexpansive `PnPSplit+`**:
on the concrete $2 \times 2$ Poisson restoration problem with non-identity blur `sampleBlurMat`,
strictly positive observed counts $g = (1, 1)$, strictly positive background $b = (1, 1)$, and the
non-proximal firmly nonexpansive denoiser `skewRotationDenoise`, the tuple
`(xStar, w₁Star, w₂Star, w₃Star, lam₁Star, lam₂Star, lam₃Star) = (0, (1, 1), 0, 0, 0, 0, 0)`
simultaneously satisfies every fixed-point equation of Algorithm 4 (`IsPnpSplitPlusTraj`) for every
step size `0 < γ`. -/
theorem nondegenerate_nonproximal_pnpSplitPlus_fixedPoint_exists {γ : ℝ} (hγ : 0 < γ) :
    let g : Fin 2 → ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let w₁Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let w₂Star : EuclideanSpace ℝ (Fin 2) := 0
    let w₃Star : EuclideanSpace ℝ (Fin 2) := 0
    let lam₁Star : EuclideanSpace ℝ (Fin 2) := 0
    let lam₂Star : EuclideanSpace ℝ (Fin 2) := 0
    let lam₃Star : EuclideanSpace ℝ (Fin 2) := 0
    (∀ i, 0 < g i) ∧
    (∀ i, 0 < b.ofLp i) ∧
    sampleBlurMat ≠ 1 ∧
    IsFirmlyNonexpansive skewRotationDenoise ∧
    xStar = deblurStepX sampleBlurMat b w₁Star lam₁Star w₂Star w₃Star lam₂Star lam₃Star ∧
    w₁Star = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin sampleBlurMat xStar + b + lam₁Star).ofLp) ∧
    w₂Star = skewRotationDenoise (xStar + lam₂Star) ∧
    w₃Star = WithLp.toLp 2 (projNonneg (xStar + lam₃Star).ofLp) ∧
    Matrix.toEuclideanLin sampleBlurMat xStar - w₁Star + b = 0 ∧
    xStar - w₂Star = 0 ∧
    xStar - w₃Star = 0 := by
  intro g b xStar w₁Star w₂Star w₃Star lam₁Star lam₂Star lam₃Star
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_,
    isFirmlyNonexpansive_skewRotationDenoise, ?_, ?_, ?_, ?_, ?_, sub_self _, sub_self _⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [sampleBlurMat] at h00; norm_num at h00
  · apply WithLp.ofLp_injective; rw [deblurStepX_def]
    simp [xStar, w₁Star, w₂Star, w₃Star, lam₁Star, lam₂Star, lam₃Star, b]
  · apply WithLp.ofLp_injective; ext i
    simp only [WithLp.ofLp_toLp, proxKLVec_apply, proxKLScalar_def, xStar, w₁Star, lam₁Star, b, g,
      map_zero, zero_add, add_zero]
    rw [show (1 - γ) ^ 2 + 4 * γ * 1 = (1 + γ) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  · apply WithLp.ofLp_injective; ext i
    simp only [xStar, w₂Star, lam₂Star, add_zero, skewRotationDenoise, WithLp.ofLp_zero,
      WithLp.ofLp_toLp, Pi.zero_apply]
    fin_cases i <;> simp
  · apply WithLp.ofLp_injective; ext i; simp [xStar, w₃Star, lam₃Star, projNonneg_apply]
  · simp [xStar, w₁Star, b]

private structure AdaptiveWitnessState where
  (x w₁ w₂ w₃ lam₁ lam₂ lam₃ : EuclideanSpace ℝ (Fin 2))
  γ : ℝ

private noncomputable def adaptiveWitnessStep (g : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (s : AdaptiveWitnessState) : AdaptiveWitnessState :=
  let x1 := deblurStepX sampleBlurMat b s.w₁ s.lam₁ s.w₂ s.w₃ s.lam₂ s.lam₃
  let w1' := WithLp.toLp 2
    (proxKLVec s.γ g (Matrix.toEuclideanLin sampleBlurMat x1 + b + s.lam₁).ofLp)
  let w2' := skewRotationDenoise (x1 + s.lam₂)
  let w3' := WithLp.toLp 2 (projNonneg (x1 + s.lam₃).ofLp)
  let γ' := adaptiveGammaStep 2 2 0 s.γ
    ‖primalResidual (splitOp sampleBlurMat) (splitShift b) x1 (mkSplitBlock w1' w2' w3')‖
    ‖dualResidual (splitOp sampleBlurMat) s.γ (mkSplitBlock w1' w2' w3')
      (mkSplitBlock s.w₁ s.w₂ s.w₃)‖ k
  ⟨x1, w1', w2', w3', s.lam₁ + Matrix.toEuclideanLin sampleBlurMat x1 - w1' + b,
    s.lam₂ + x1 - w2', s.lam₃ + x1 - w3', γ'⟩

private noncomputable def adaptiveWitnessSeq (g : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    ℕ → AdaptiveWitnessState :=
  Nat.rec
    ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 (fun _ ↦ 1), 0, WithLp.toLp 2 ![-4, -4],
      0, 0, WithLp.toLp 2 ![-4, -4], 1⟩
    (adaptiveWitnessStep g b)

private lemma adaptiveWitnessSeq_gamma (g : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (adaptiveWitnessSeq g b k).γ =
      adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1
        (fun j ↦ (adaptiveWitnessSeq g b j).x) (fun j ↦ (adaptiveWitnessSeq g b j).w₁)
        (fun j ↦ (adaptiveWitnessSeq g b j).w₂) (fun j ↦ (adaptiveWitnessSeq g b j).w₃) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adaptiveResidualGammaSeq_succ, ← ih]; rfl

private lemma adaptiveWitnessSeq_isTraj (g : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    IsAdaptivePnpSplitPlusTraj sampleBlurMat g b 2 2 0 1 (fun _ ↦ skewRotationDenoise)
      (fun k ↦ (adaptiveWitnessSeq g b k).x) (fun k ↦ (adaptiveWitnessSeq g b k).w₁)
      (fun k ↦ (adaptiveWitnessSeq g b k).w₂) (fun k ↦ (adaptiveWitnessSeq g b k).w₃)
      (fun k ↦ (adaptiveWitnessSeq g b k).lam₁) (fun k ↦ (adaptiveWitnessSeq g b k).lam₂)
      (fun k ↦ (adaptiveWitnessSeq g b k).lam₃) := fun k ↦ by
  dsimp only
  rw [← adaptiveWitnessSeq_gamma g b k]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Concrete non-stationary adaptive `PnPSplit+` trajectory witness**:
starting from $x^0 = (1, 0) \neq 0$, $w_3^0 = \lambda_3^0 = (-4, -4)$ with non-identity blur
`sampleBlurMat`, positive data $g = (1, 1)$, positive background $b = (1, 1)$, adaptive parameters
$(\alpha, \mu, k_{\max}, \gamma_0) = (2, 2, 0, 1)$, and non-proximal denoiser
`skewRotationDenoise`, the residual-coupled trajectory visits $x^2 = (4/3, 4/3) \neq 0$, updates
$\gamma^1 = 2 \neq 1 = \gamma^0$ via the dual-residual trigger, and converges to a limit
satisfying Proposition 2. -/
theorem nondegenerate_adaptive_pnpSplitPlus_traj_exists :
    let g : Fin 2 → ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    ∃ (x w₂ w₃ lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin 2))
      (w₁ lam₁ : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < g i) ∧ (∀ i, 0 < b.ofLp i) ∧ sampleBlurMat ≠ 1 ∧
      IsFirmlyNonexpansive skewRotationDenoise ∧
      x 0 ≠ 0 ∧ (∃ k : ℕ, x (k + 1) ≠ 0) ∧
      adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃ (0 + 1) ≠ 1 ∧
      (∃ k ≤ 0,
        adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃ (k + 1) ≠
          adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃ k) ∧
      IsAdaptivePnpSplitPlusTraj sampleBlurMat g b 2 2 0 1
        (fun _ ↦ skewRotationDenoise) x w₁ w₂ w₃ lam₁ lam₂ lam₃ ∧
      ∃ (w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin 2)),
        let xHat := deblurStepX sampleBlurMat b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
        Tendsto x atTop (𝓝 xHat) ∧
        (∃ A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
          MonotoneOperator.IsMaximalMonotone A ∧
          MonotoneOperator.resolvent A
            (adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃ (0 + 1)) =
            skewRotationDenoise ∧
          (0 : EuclideanSpace ℝ (Fin 2)) ∈
            MonotoneOperator.opAdd
              (fun u ↦ Matrix.toEuclideanLin sampleBlurMatᵀ ''
                TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
                  (fun z : EuclideanSpace ℝ (Fin 2) ↦ klPoissonEReal g z.ofLp)
                  (Matrix.toEuclideanLin sampleBlurMat u + b))
              (MonotoneOperator.opAdd A
                (VariationalAnalysis.convexNormalCone
                  {z : EuclideanSpace ℝ (Fin 2) | z.ofLp ∈ nonnegOrthant 2}))
              xHat) := by
  intro g b
  set x := fun k ↦ (adaptiveWitnessSeq g b k).x
  set w₁ := fun k ↦ (adaptiveWitnessSeq g b k).w₁
  set w₂ := fun k ↦ (adaptiveWitnessSeq g b k).w₂
  set w₃ := fun k ↦ (adaptiveWitnessSeq g b k).w₃
  set lam₁ := fun k ↦ (adaptiveWitnessSeq g b k).lam₁
  set lam₂ := fun k ↦ (adaptiveWitnessSeq g b k).lam₂
  set lam₃ := fun k ↦ (adaptiveWitnessSeq g b k).lam₃
  set γSeq := adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃
  have hx0 : x 0 ≠ 0 := fun h0 ↦ by
    have hc := congrFun (congrArg WithLp.ofLp h0) 0; simp [x, adaptiveWitnessSeq] at hc
  have hx1 : x 1 = 0 := by
    apply WithLp.ofLp_injective
    simp [x, adaptiveWitnessSeq, adaptiveWitnessStep, deblurStepX_def, b]
  have hw1_1 : w₁ 1 = WithLp.toLp 2 (fun _ ↦ 1) := by
    apply WithLp.ofLp_injective; ext i
    change proxKLVec 1 g (Matrix.toEuclideanLin sampleBlurMat (x 1) + b + 0).ofLp i = _
    simp only [hx1, map_zero, zero_add, add_zero, proxKLVec_apply, proxKLScalar_def, b, g]
    rw [show (1 - 1 : ℝ) ^ 2 + 4 * 1 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hw2_1 : w₂ 1 = 0 := by
    change skewRotationDenoise (x 1 + 0) = 0; simp [hx1, skewRotationDenoise]
  have hw3_1 : w₃ 1 = 0 := by
    apply WithLp.ofLp_injective; ext i
    change projNonneg (x 1 + (adaptiveWitnessSeq g b 0).lam₃).ofLp i = 0
    have hl0 : (adaptiveWitnessSeq g b 0).lam₃ = WithLp.toLp 2 ![-4, -4] := rfl
    rw [hx1, zero_add, hl0, WithLp.ofLp_toLp, projNonneg_apply]; fin_cases i <;> norm_num
  have hl1_1 : lam₁ 1 = 0 := by
    change 0 + Matrix.toEuclideanLin sampleBlurMat (x 1) - w₁ 1 + b = 0
    rw [hx1, hw1_1]; simp [b]
  have hl2_1 : lam₂ 1 = 0 := by
    change (0 : EuclideanSpace ℝ (Fin 2)) + x 1 - w₂ 1 = 0; rw [hx1, hw2_1]; abel
  have hl3_1 : lam₃ 1 = WithLp.toLp 2 ![-4, -4] := by
    change (adaptiveWitnessSeq g b 0).lam₃ + x 1 - w₃ 1 = _
    rw [hx1, hw3_1]; simp [adaptiveWitnessSeq]
  have hγ0 : γSeq 0 = 1 := rfl
  have hγ1 : γSeq 1 = 2 := by
    have hp1 : primalResidual (splitOp sampleBlurMat) (splitShift b) (x 1)
        (mkSplitBlock (w₁ 1) (w₂ 1) (w₃ 1)) = 0 := by
      rw [primalResidual_eq_zero_iff_feasible, splitOp_apply, splitShift_def, mkSplitBlock_sub,
        mkSplitBlock_add, mkSplitBlock_eq_zero_iff, hx1, hw1_1, hw2_1, hw3_1]
      exact ⟨by simp [b], by abel, by abel⟩
    have hs1 : dualResidual (splitOp sampleBlurMat) 1 (mkSplitBlock (w₁ 1) (w₂ 1) (w₃ 1))
        (mkSplitBlock (w₁ 0) (w₂ 0) (w₃ 0)) = WithLp.toLp 2 ![4, 4] := by
      have hw0_1 : w₁ 0 = WithLp.toLp 2 (fun _ ↦ 1) := rfl
      have hw0_2 : w₂ 0 = 0 := rfl
      have hw0_3 : w₃ 0 = WithLp.toLp 2 ![-4, -4] := rfl
      rw [dualResidual, inv_one, one_smul, mkSplitBlock_sub,
        hw1_1, hw2_1, hw3_1, hw0_1, hw0_2, hw0_3]
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, splitOp_apply, inner_mkSplitBlock,
        sub_self, sub_self, zero_sub, inner_zero_right, inner_zero_right, zero_add, zero_add,
        inner_neg_right, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hs1_pos : 0 < ‖dualResidual (splitOp sampleBlurMat) 1
        (mkSplitBlock (w₁ 1) (w₂ 1) (w₃ 1)) (mkSplitBlock (w₁ 0) (w₂ 0) (w₃ 0))‖ := by
      rw [hs1, norm_pos_iff]; intro h0; simpa using congrFun (congrArg WithLp.ofLp h0) 0
    have hγ0' : adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃ 0 = 1 := rfl
    change adaptiveResidualGammaSeq sampleBlurMat b 2 2 0 1 x w₁ w₂ w₃ (0 + 1) = 2
    rw [adaptiveResidualGammaSeq_succ]; simp only [Nat.zero_add]
    rw [hγ0', hp1, norm_zero]; dsimp only [adaptiveGammaStep]
    split_ifs <;> first | omega | linarith [norm_nonneg (dualResidual (splitOp sampleBlurMat) 1
      (mkSplitBlock (w₁ 1) (w₂ 1) (w₃ 1)) (mkSplitBlock (w₁ 0) (w₂ 0) (w₃ 0))), hs1_pos]
  have hx2_ne : x 2 ≠ 0 := fun h0 ↦ by
    have hmul := deblurNormalMat_mulVec_deblurStepX sampleBlurMat b
      (w₁ 1) (lam₁ 1) (w₂ 1) (w₃ 1) (lam₂ 1) (lam₃ 1)
    change deblurNormalMat sampleBlurMat *ᵥ (x 2).ofLp = _ at hmul
    rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero, hw1_1, hl1_1, hw2_1, hl2_1, hw3_1, hl3_1]
      at hmul
    have hc := congrFun hmul 0; simp [b] at hc
  have hγ_pos : 0 < γSeq (0 + 1) := by change 0 < γSeq 1; rw [hγ1]; exact two_pos
  obtain ⟨hg, hb, hH, hD, hfx, hfw1, hfw2, hfw3, hfl1, hfl2, hfl3⟩ :=
    nondegenerate_nonproximal_pnpSplitPlus_fixedPoint_exists hγ_pos
  obtain ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
      _, _, _, _, _, _, hx_lim, _, _, _, _, _, _, _, _, _, _, _, _, _, hex_A, _, _⟩ :=
    adaptivePnpSplitPlus_converges_of_firmlyNonexpansive sampleBlurMat (fun i ↦ (hg i).le)
      b two_pos one_pos 0 (D := fun _ ↦ skewRotationDenoise) hD
      (adaptiveWitnessSeq_isTraj g b) hfx hfw1 hfw2 hfw3 hfl1 hfl2 hfl3
  obtain ⟨A, hA, hDA, _, _, hincl⟩ := hex_A
  refine ⟨x, w₂, w₃, lam₂, lam₃, w₁, lam₁, hg, hb, hH, hD, hx0, ⟨1, hx2_ne⟩,
    by change γSeq 1 ≠ 1; rw [hγ1]; norm_num,
    ⟨0, le_rfl, by change γSeq 1 ≠ γSeq 0; rw [hγ1, hγ0]; norm_num⟩,
    adaptiveWitnessSeq_isTraj g b, w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
    hx_lim, ⟨A, hA, hDA, hincl⟩⟩

private structure PnpAdmmWitnessState where
  (x w lam : EuclideanSpace ℝ (Fin 2))

private noncomputable def pnpAdmmWitnessSeq : ℕ → PnpAdmmWitnessState :=
  Nat.rec ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], 0⟩ fun _ s ↦
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x1 := s.w - s.lam - c
    let w1 := skewRotationDenoise (x1 + s.lam + c)
    ⟨x1, w1, s.lam + x1 - w1 + c⟩

/-- **Non-degenerate witness for Algorithm 2 (`IsPnPAdmmTraj`)**:
constructs an explicit `IsPnPAdmmTraj` trajectory on `EuclideanSpace ℝ (Fin 2)` with the
non-proximal firmly nonexpansive denoiser `skewRotationDenoise` and nonzero initial point. -/
theorem nondegenerate_pnpAdmm_traj_exists :
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∃ x w lam : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 ≠ 0 ∧ IsFirmlyNonexpansive skewRotationDenoise ∧
      IsPnPAdmmTraj ψ M c 1 skewRotationDenoise x w lam := by
  intro ψ M c
  refine ⟨fun k ↦ (pnpAdmmWitnessSeq k).x, fun k ↦ (pnpAdmmWitnessSeq k).w,
    fun k ↦ (pnpAdmmWitnessSeq k).lam, fun h0 ↦ by
      have hc := congrFun (congrArg WithLp.ofLp h0) 0; simp [pnpAdmmWitnessSeq] at hc,
    isFirmlyNonexpansive_skewRotationDenoise, fun k ↦ ⟨fun u ↦ ?_, rfl, rfl⟩⟩
  have hz : M (pnpAdmmWitnessSeq (k + 1)).x - (pnpAdmmWitnessSeq k).w +
      (pnpAdmmWitnessSeq k).lam + c = 0 := by dsimp only [M, pnpAdmmWitnessSeq, id_eq]; abel
  simp only [ψ, zero_add, hz, norm_zero, sq, mul_zero, EReal.coe_zero, EReal.coe_nonneg]
  positivity

end NonProximalWitness

end Papers.arxiv_2507_19378
