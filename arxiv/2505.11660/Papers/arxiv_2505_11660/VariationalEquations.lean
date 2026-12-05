module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lifset and Ryan P. Russell,
   "Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing",
   arXiv:2505.11660 (v1), https://arxiv.org/abs/2505.11660, DOI:
   https://doi.org/10.2514/1.G009348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Papers.arxiv_2505_11660.MultiArcAveraging

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Arc Averaged Variational Equations, STM Sensitivity, and BVP Metrics

Formalizes the state transition matrix (STM) variational equations for multi-arc averaged
dynamics and the GTO-to-GEO boundary-value problem diagnostics of Lifset and Russell (2026),
*Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing*
(`arXiv:2505.11660v1`):

* 18-dimensional combined state-costate vector $\mathbf{y} = [\mathbf{x}^T, \bm{\lambda}^T]^T$
  and flipped vector $\mathbf{y}^F = [\bm{\lambda}^T, \mathbf{x}^T]^T$ (`sec:variational`,
  Eq. 41).
* State transition matrix variational differential equation $\dot{\Phi}(\tau) =
  (d\dot{\mathbf{y}}/d\mathbf{y})\Phi(\tau)$ with $\Phi(0) = \mathbf{I}_{18\times 18}$ (Eq. 40)
  and linear flow propagation theorem.
* Exact total derivative $d\dot{\tilde{\mathbf{y}}}/d\tilde{\mathbf{y}}$ of the multi-arc
  averaged dynamics accounting for quadrature node sensitivities $dL_i/d\tilde{\mathbf{y}}$ and
  Leibniz boundary second derivatives (Eq. 42), proved equal to the derivative of Eqs. (31)–(32).
* Boundary value problem objective $Z(\bm{\lambda}_0) = \|\mathbf{x}_f - \mathbf{x}_{\mathrm{GEO}}
  \|^2 + \lambda_{m,f}^2 + \lambda_{L,f}^2$ (`sec:GTOtoGEO`, Eq. 48) and trajectory/STM
  relative error metrics (Eqs. 49–50).

## Main declarations

* `augmentedStateCostate18`, `flippedStateCostate18`: 18-dimensional state-costate vectors
  (Eq. 41).
* `stmVariationalRHS`, `IsStateTransitionMatrix`, `stm_propagates_linear_variation`:
  STM variational ODE and linearized flow propagation (Eq. 40).
* `quadratureNodeSensitivity`, `multiArcAveragedDynamics18`, `multiArcVariationalJacobian`,
  `hasDerivAt_multiArcAveragedDynamics18`: exact multi-arc variational Jacobian formula and its
  differentiation proof (Eq. 42).
* `bvpObjectiveCost`, `rmsRelativeDifference`, `stmRelativeError`: BVP objective and validation
  error metrics (Eqs. 48–50).

## Source correspondence

* `sec:variational`, Eqs. (40)–(42), `sec:GTOtoGEO`, Eqs. (48)–(50), and Tables 2–3 in
  `main_updated.tex`.
-/

namespace Papers.arxiv_2505_11660

noncomputable section

public section

/-! ### 1. 18-Dimensional Combined State-Costate Vector and STM ODE (Eqs. 40–41) -/

/-- Combined 18-dimensional state-costate vector `\mathbf{y} = [\mathbf{x}^T, \bm{\lambda}^T]^T`
(Eq. 41). -/
def augmentedStateCostate18 (x9 lam9 : Fin 9 → ℝ) : Fin 18 → ℝ :=
  Fin.append x9 lam9

/-- Flipped 18-dimensional costate-state vector
`\mathbf{y}^F = [\bm{\lambda}^T, \mathbf{x}^T]^T` (Eq. 41). -/
def flippedStateCostate18 (x9 lam9 : Fin 9 → ℝ) : Fin 18 → ℝ :=
  Fin.append lam9 x9

/-- Symplectic sign `\epsilon_a \in \{+1, -1\}` unifying `\dot{\mathbf{x}} = +\partial\tilde{H}/
\partial\bm{\lambda}` (`a < 9`) and `\dot{\bm{\lambda}} = -\partial\tilde{H}/\partial\mathbf{x}`
(`a \ge 9`). -/
def symplecticSign18 (a : Fin 18) : ℝ :=
  if (a : ℕ) < 9 then 1 else -1

/-- Right-hand side `\dot{\Phi}(\tau) = \mathbf{A}(\tau) \Phi(\tau)` of the matrix variational
differential equation (Eq. 40). -/
def stmVariationalRHS (A Φ : Matrix (Fin 18) (Fin 18) ℝ) : Matrix (Fin 18) (Fin 18) ℝ :=
  A * Φ

/-- Predicate stating that `\Phi : \mathbb{R} \to \mathbb{R}^{18 \times 18}` is the state
transition matrix solving `\dot{\Phi}(\tau) = \mathbf{A}(\tau) \Phi(\tau)` with
`\Phi(0) = \mathbf{I}_{18}` entrywise (Eq. 40). -/
def IsStateTransitionMatrix (A Φ : ℝ → Matrix (Fin 18) (Fin 18) ℝ) : Prop :=
  Φ 0 = 1 ∧ ∀ (τ : ℝ) (i j : Fin 18),
    HasDerivAt (fun s ↦ Φ s i j) (stmVariationalRHS (A τ) (Φ τ) i j) τ

/-- Linear flow propagation (Eq. 40): if `\Phi` is the state transition matrix for `\mathbf{A}`,
then `\delta \mathbf{y}(\tau) = \Phi(\tau) \delta \mathbf{y}_0` satisfies the linearized
variational ODE `\delta \dot{\mathbf{y}}(\tau) = \mathbf{A}(\tau) \delta \mathbf{y}(\tau)` with
`\delta \mathbf{y}(0) = \delta \mathbf{y}_0`. -/
theorem stm_propagates_linear_variation {A Φ : ℝ → Matrix (Fin 18) (Fin 18) ℝ}
    (hSTM : IsStateTransitionMatrix A Φ) (dy₀ : Fin 18 → ℝ) :
    (Matrix.mulVec (Φ 0) dy₀ = dy₀) ∧
      ∀ τ : ℝ, HasDerivAt (fun s ↦ Matrix.mulVec (Φ s) dy₀)
        (Matrix.mulVec (A τ) (Matrix.mulVec (Φ τ) dy₀)) τ := by
  refine ⟨?_, ?_⟩
  · rw [hSTM.1, Matrix.one_mulVec]
  · intro τ
    have hcomp : HasDerivAt (fun s ↦ Matrix.mulVec (Φ s) dy₀)
        (Matrix.mulVec (stmVariationalRHS (A τ) (Φ τ)) dy₀) τ := by
      rw [hasDerivAt_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦ (hSTM.2 τ i j).mul_const (dy₀ j)
    simpa [stmVariationalRHS, Matrix.mulVec_mulVec] using hcomp

/-! ### 2. Multi-Arc Averaged Variational Jacobian (Eq. 42) -/

/-- Sensitivity `dL_i / dy_b = \frac{1}{2}(dL_j^*/dy_b - dL_{j-1}^*/dy_b) z_i +
\frac{1}{2}(dL_j^*/dy_b + dL_{j-1}^*/dy_b)` of the `i`-th Gauss–Legendre quadrature node on arc
`j` with respect to component `y_b` (Eq. 42). -/
def quadratureNodeSensitivity (n : ℕ) (i : Fin (n + 1)) (dLa dLb : ℝ) : ℝ :=
  (1 / 2) * (dLb - dLa) * gaussLegendreStdNode n i + (1 / 2) * (dLb + dLa)

/-- Unified 18-component multi-arc averaged dynamics `\dot{\tilde{y}}_a(y)` combining
Eqs. (31)–(32) across `M` arcs with fixed quadrature counts `nArc`. -/
def multiArcAveragedDynamics18 {M : ℕ} (nArc : Fin M → ℕ)
    (LStar : Fin (M + 1) → ℝ → ℝ)
    (dLStarDyF : Fin (M + 1) → Fin 18 → ℝ → ℝ)
    (sH : Fin M → ℝ → ℝ → ℝ)
    (g : Fin M → Fin 18 → ℝ → ℝ → ℝ)
    (a : Fin 18) (y : ℝ) : ℝ :=
  symplecticSign18 a * (1 / (2 * Real.pi)) * ∑ j : Fin M,
    let la := LStar j.castSucc y
    let lb := LStar j.succ y
    let quad := ((lb - la) / 2) * ∑ i : Fin (nArc j + 1),
      gaussLegendreStdWeight (nArc j) i *
        g j a y (((lb - la) / 2) * gaussLegendreStdNode (nArc j) i + (la + lb) / 2)
    let bdry := dLStarDyF j.succ a y * sH j y lb - dLStarDyF j.castSucc a y * sH j y la
    quad + bdry

/-- Multi-arc averaged variational Jacobian entry `(d\dot{\tilde{y}}_a / d\tilde{y}_b)` from
Eq. (42), capturing arc-length variation, quadrature-node sensitivity `dL_i/dy`, second
partial derivatives of `s_j H_j`, and Leibniz boundary second derivatives. -/
def multiArcVariationalJacobian {M : ℕ} (nArc : Fin M → ℕ)
    (LStar dLStarDy : Fin (M + 1) → ℝ → ℝ)
    (dLStarDyF d2LStarDyDyF d2LStarDLDyF : Fin (M + 1) → Fin 18 → ℝ → ℝ)
    (sH dsHDy dsHDL : Fin M → ℝ → ℝ → ℝ)
    (g dgDy dgDL : Fin M → Fin 18 → ℝ → ℝ → ℝ)
    (a : Fin 18) (y : ℝ) : ℝ :=
  symplecticSign18 a * (1 / (2 * Real.pi)) * ∑ j : Fin M,
    let la := LStar j.castSucc y
    let lb := LStar j.succ y
    let dla := dLStarDy j.castSucc y
    let dlb := dLStarDy j.succ y
    let term1 := (1 / 2) * (dlb - dla) * ∑ i : Fin (nArc j + 1),
      gaussLegendreStdWeight (nArc j) i *
        g j a y (((lb - la) / 2) * gaussLegendreStdNode (nArc j) i + (la + lb) / 2)
    let term2 := (1 / 2) * (lb - la) * ∑ i : Fin (nArc j + 1),
      let Li := ((lb - la) / 2) * gaussLegendreStdNode (nArc j) i + (la + lb) / 2
      let dLi := quadratureNodeSensitivity (nArc j) i dla dlb
      gaussLegendreStdWeight (nArc j) i * (dgDy j a y Li + dLi * dgDL j a y Li)
    let term3 :=
      (d2LStarDyDyF j.succ a y + dlb * d2LStarDLDyF j.succ a y) * sH j y lb -
      (d2LStarDyDyF j.castSucc a y + dla * d2LStarDLDyF j.castSucc a y) * sH j y la
    let term4 :=
      dLStarDyF j.succ a y * (dsHDy j y lb + dlb * dsHDL j y lb) -
      dLStarDyF j.castSucc a y * (dsHDy j y la + dla * dsHDL j y la)
    term1 + term2 + term3 + term4

/-- Exact variational Jacobian theorem (Eq. 42): differentiating `multiArcAveragedDynamics18`
with respect to state/costate coordinate `y` yields `multiArcVariationalJacobian`. -/
theorem hasDerivAt_multiArcAveragedDynamics18 {M : ℕ} (nArc : Fin M → ℕ)
    {LStar dLStarDy : Fin (M + 1) → ℝ → ℝ}
    {dLStarDyF d2LStarDyDyF d2LStarDLDyF : Fin (M + 1) → Fin 18 → ℝ → ℝ}
    {sH dsHDy dsHDL : Fin M → ℝ → ℝ → ℝ}
    {g dgDy dgDL : Fin M → Fin 18 → ℝ → ℝ → ℝ}
    (a : Fin 18) (y₀ : ℝ)
    (hLStar : ∀ k, HasDerivAt (LStar k) (dLStarDy k y₀) y₀)
    (hdLStarDyF : ∀ k, HasDerivAt (dLStarDyF k a)
      (d2LStarDyDyF k a y₀ + dLStarDy k y₀ * d2LStarDLDyF k a y₀) y₀)
    (hsH : ∀ (j : Fin M) (L : ℝ → ℝ) (dL : ℝ), HasDerivAt L dL y₀ →
      HasDerivAt (fun y ↦ sH j y (L y)) (dsHDy j y₀ (L y₀) + dL * dsHDL j y₀ (L y₀)) y₀)
    (hg : ∀ (j : Fin M) (L : ℝ → ℝ) (dL : ℝ), HasDerivAt L dL y₀ →
      HasDerivAt (fun y ↦ g j a y (L y)) (dgDy j a y₀ (L y₀) + dL * dgDL j a y₀ (L y₀)) y₀) :
    HasDerivAt (multiArcAveragedDynamics18 nArc LStar dLStarDyF sH g a)
      (multiArcVariationalJacobian nArc LStar dLStarDy dLStarDyF d2LStarDyDyF d2LStarDLDyF
        sH dsHDy dsHDL g dgDy dgDL a y₀) y₀ := by
  unfold multiArcAveragedDynamics18 multiArcVariationalJacobian
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ ↦ ?_)
  set la₀ := LStar j.castSucc y₀
  set lb₀ := LStar j.succ y₀
  set dla₀ := dLStarDy j.castSucc y₀
  set dlb₀ := dLStarDy j.succ y₀
  have hlen : HasDerivAt (fun y ↦ (LStar j.succ y - LStar j.castSucc y) / 2)
      ((1 / 2) * (dlb₀ - dla₀)) y₀ := by
    convert ((hLStar j.succ).sub (hLStar j.castSucc)).div_const 2 using 1
    ring
  have hquad_sum : HasDerivAt
      (fun y ↦ ∑ i : Fin (nArc j + 1), gaussLegendreStdWeight (nArc j) i *
        g j a y (((LStar j.succ y - LStar j.castSucc y) / 2) * gaussLegendreStdNode (nArc j) i +
          (LStar j.castSucc y + LStar j.succ y) / 2))
      (∑ i : Fin (nArc j + 1), gaussLegendreStdWeight (nArc j) i *
        (dgDy j a y₀ (((lb₀ - la₀) / 2) * gaussLegendreStdNode (nArc j) i + (la₀ + lb₀) / 2) +
          quadratureNodeSensitivity (nArc j) i dla₀ dlb₀ *
            dgDL j a y₀ (((lb₀ - la₀) / 2) * gaussLegendreStdNode (nArc j) i + (la₀ + lb₀) / 2)))
      y₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_mul _ ?_
    let LiFn : ℝ → ℝ := fun y ↦
      ((LStar j.succ y - LStar j.castSucc y) / 2) * gaussLegendreStdNode (nArc j) i +
        (LStar j.castSucc y + LStar j.succ y) / 2
    have hLi : HasDerivAt LiFn (quadratureNodeSensitivity (nArc j) i dla₀ dlb₀) y₀ := by
      have hmid : HasDerivAt (fun y ↦ (LStar j.castSucc y + LStar j.succ y) / 2)
          ((dla₀ + dlb₀) / 2) y₀ :=
        ((hLStar j.castSucc).add (hLStar j.succ)).div_const 2
      convert (hlen.mul_const (gaussLegendreStdNode (nArc j) i)).add hmid using 1
      unfold quadratureNodeSensitivity
      ring
    exact hg j LiFn (quadratureNodeSensitivity (nArc j) i dla₀ dlb₀) hLi
  have hquad : HasDerivAt
      (fun y ↦ ((LStar j.succ y - LStar j.castSucc y) / 2) *
        ∑ i : Fin (nArc j + 1), gaussLegendreStdWeight (nArc j) i *
          g j a y (((LStar j.succ y - LStar j.castSucc y) / 2) * gaussLegendreStdNode (nArc j) i +
            (LStar j.castSucc y + LStar j.succ y) / 2))
      ((1 / 2) * (dlb₀ - dla₀) *
          ∑ i : Fin (nArc j + 1), gaussLegendreStdWeight (nArc j) i *
            g j a y₀ (((lb₀ - la₀) / 2) * gaussLegendreStdNode (nArc j) i + (la₀ + lb₀) / 2) +
        (1 / 2) * (lb₀ - la₀) *
          ∑ i : Fin (nArc j + 1),
            let Li := ((lb₀ - la₀) / 2) * gaussLegendreStdNode (nArc j) i + (la₀ + lb₀) / 2
            let dLi := quadratureNodeSensitivity (nArc j) i dla₀ dlb₀
            gaussLegendreStdWeight (nArc j) i * (dgDy j a y₀ Li + dLi * dgDL j a y₀ Li))
      y₀ := by
    convert hlen.mul hquad_sum using 1
    dsimp only [la₀, lb₀, dla₀, dlb₀]
    ring
  have hb_top := (hdLStarDyF j.succ).mul (hsH j (LStar j.succ) dlb₀ (hLStar j.succ))
  have hb_bot := (hdLStarDyF j.castSucc).mul (hsH j (LStar j.castSucc) dla₀ (hLStar j.castSucc))
  have hbdry : HasDerivAt
      (fun y ↦ dLStarDyF j.succ a y * sH j y (LStar j.succ y) -
        dLStarDyF j.castSucc a y * sH j y (LStar j.castSucc y))
      (((d2LStarDyDyF j.succ a y₀ + dlb₀ * d2LStarDLDyF j.succ a y₀) * sH j y₀ lb₀ -
          (d2LStarDyDyF j.castSucc a y₀ + dla₀ * d2LStarDLDyF j.castSucc a y₀) * sH j y₀ la₀) +
        (dLStarDyF j.succ a y₀ * (dsHDy j y₀ lb₀ + dlb₀ * dsHDL j y₀ lb₀) -
          dLStarDyF j.castSucc a y₀ * (dsHDy j y₀ la₀ + dla₀ * dsHDL j y₀ la₀)))
      y₀ := by
    convert hb_top.sub hb_bot using 1
    dsimp only [la₀, lb₀, dla₀, dlb₀]
    ring
  convert hquad.add hbdry using 1
  dsimp only [la₀, lb₀, dla₀, dlb₀]
  ring

/-! ### 3. BVP Objective, Trajectory/STM Error Metrics, and GTO-to-GEO Checks (Eqs. 48–50) -/

/-- Boundary value problem shooting objective
`Z(\bm{\lambda}_0) = \|\mathbf{x}_f - \mathbf{x}_{\mathrm{GEO}}\|^2 + \lambda_{m,f}^2 +
\lambda_{L,f}^2` (Eq. 48). -/
def bvpObjectiveCost (x_f x_GEO : Fin 6 → ℝ) (lamM_f lamL_f : ℝ) : ℝ :=
  (∑ i : Fin 6, (x_f i - x_GEO i) ^ 2) + lamM_f ^ 2 + lamL_f ^ 2

theorem bvpObjectiveCost_nonneg (x_f x_GEO : Fin 6 → ℝ) (lamM_f lamL_f : ℝ) :
    0 ≤ bvpObjectiveCost x_f x_GEO lamM_f lamL_f := by
  unfold bvpObjectiveCost
  have hsum : 0 ≤ ∑ i : Fin 6, (x_f i - x_GEO i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

theorem bvpObjectiveCost_eq_zero_iff (x_f x_GEO : Fin 6 → ℝ) (lamM_f lamL_f : ℝ) :
    bvpObjectiveCost x_f x_GEO lamM_f lamL_f = 0 ↔
      x_f = x_GEO ∧ lamM_f = 0 ∧ lamL_f = 0 := by
  unfold bvpObjectiveCost
  have hsum_nonneg : 0 ≤ ∑ i : Fin 6, (x_f i - x_GEO i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h0
    have hsum0 : ∑ i : Fin 6, (x_f i - x_GEO i) ^ 2 = 0 := by
      nlinarith [sq_nonneg lamM_f, sq_nonneg lamL_f]
    have hlamM0 : lamM_f = 0 := by nlinarith [sq_nonneg lamL_f]
    have hlamL0 : lamL_f = 0 := by nlinarith [sq_nonneg lamM_f]
    have hx : x_f = x_GEO := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact ⟨hx, hlamM0, hlamL0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Root-mean-square normalized trajectory difference across all 18 states and costates (Eq. 49):
`\mathrm{difference}(\tau) = \sqrt{\sum_{i=1}^{18} \left[ \frac{y_{\mathrm{avg},i}(\tau) -
y_{\mathrm{unavg},i}(\tau)}{\max(1, \max_\tau |y_{\mathrm{unavg},i}|)} \right]^2}`. -/
def rmsRelativeDifference (yAvg yUnavg maxAbsUnavg : Fin 18 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 18, ((yAvg i - yUnavg i) / max 1 (maxAbsUnavg i)) ^ 2)

theorem rmsRelativeDifference_nonneg (yAvg yUnavg maxAbsUnavg : Fin 18 → ℝ) :
    0 ≤ rmsRelativeDifference yAvg yUnavg maxAbsUnavg :=
  Real.sqrt_nonneg _

theorem rmsRelativeDifference_self (y maxAbs : Fin 18 → ℝ) :
    rmsRelativeDifference y y maxAbs = 0 := by
  unfold rmsRelativeDifference
  simp

/-- Entrywise normalized STM relative error against complex-step truth (Eq. 50):
`(\text{relative error})_{i,j} = \frac{|A_{i,j} - B_{i,j}|}{\max(1, \max_k |B_{i,k}|,
\max_k |B_{k,j}|)}`. -/
def stmRelativeError (A B : Matrix (Fin 18) (Fin 18) ℝ) (i j : Fin 18) : ℝ :=
  let rowMax := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |B i k|
  let colMax := Finset.univ.sup' Finset.univ_nonempty fun k ↦ |B k j|
  |A i j - B i j| / max 1 (max rowMax colMax)

theorem stmRelativeError_nonneg (A B : Matrix (Fin 18) (Fin 18) ℝ) (i j : Fin 18) :
    0 ≤ stmRelativeError A B i j := by
  unfold stmRelativeError
  positivity

theorem stmRelativeError_self (A : Matrix (Fin 18) (Fin 18) ℝ) (i j : Fin 18) :
    stmRelativeError A A i j = 0 := by
  unfold stmRelativeError
  simp

/-- Target GEO orbital geometry verification (Section 5.2, Table 2): on circular equatorial GEO
(`e = 0, i = 0, a = 42165`), the modified equinoctial parameters satisfy `f = g = h = k = 0`,
`p = a`, `w = 1`, and the `J_2` perturbation acceleration is purely radial
(`\gamma_T = \gamma_N = 0`). -/
theorem geo_target_orbital_properties (aGEO μ J2 R_E L : ℝ) :
    let q := equinoctialOfKeplerian aGEO 0 0 0 0 L
    q 0 = aGEO ∧ q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0 ∧ q 4 = 0 ∧
      equinoctialW (q 1) (q 2) L = 1 ∧
      j2PerturbationRTN μ J2 R_E (q 0) (q 1) (q 2) (q 3) (q 4) L 1 = 0 ∧
      j2PerturbationRTN μ J2 R_E (q 0) (q 1) (q 2) (q 3) (q 4) L 2 = 0 := by
  dsimp only
  simp [equinoctialOfKeplerian_zero, equinoctialOfKeplerian_one, equinoctialOfKeplerian_two,
    equinoctialOfKeplerian_three, equinoctialOfKeplerian_four, equinoctialW_def]

end

end

end Papers.arxiv_2505_11660
