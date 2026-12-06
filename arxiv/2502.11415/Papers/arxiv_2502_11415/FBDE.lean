module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Sun, Xianping Wu, Xun Li, "Weak
   Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control",
   arXiv:2502.11415, https://arxiv.org/abs/2502.11415. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11415.Basic

/-!
# Forward-Backward Difference Equations for Discrete-Time LQ Control

Discrete-time co-state dynamics and necessary first-order optimality conditions (forward-backward
difference equations and equilibrium conditions) for open-loop and closed-loop solutions of
indefinite linear-quadratic optimal control problems (`arXiv:2502.11415v1`, Section II,
Lemmas 1 and 2).

## Main declarations

- `LQSystem.costateAux`, `LQSystem.costateTraj`: backward co-state sequence $\lambda_t$ with
  terminal condition $\lambda_{N-1} = H x_N$ and recursion
  $\lambda_{t-1} = Q_t x_t + S_t^\top u_t + A_t^\top \lambda_t$.
- `LQSystem.costBilinear_eq_sum_costateTraj`: variational representation of the bilinear cost
  form $B(x_0, u; w) = \sum_{t=0}^{N-1} w_t^\top (R_t u_t + S_t x_t + B_t^\top \lambda_t)$.
- `LQSystem.openLoop_fbde_necessary`: Lemma 1.
- `LQSystem.closedLoop_fbde_necessary`: Lemma 2.

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section II:
- Lemma 1: `LQSystem.openLoop_fbde_necessary`.
- Lemma 2: `LQSystem.closedLoop_fbde_necessary`.
-/

public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2502_11415

section MatrixHelpers

private lemma dotProduct_transpose_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (u : m → ℝ) (x : n → ℝ) :
    u ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

end MatrixHelpers

namespace LQSystem

variable {n m : Type*} [Fintype n] [Fintype m] {N : ℕ}

section FBDE

/-- Backward auxiliary co-state sequence $p_t$ ($0 \le t \le N$) defined by $p_N = H x_N$ and
$p_t = Q_t x_t + S_t^\top u_t + A_t^\top p_{t+1}$, so that the paper's $\lambda_t$ ($t < N$) is
$p_{t+1}$. -/
@[expose]
def costateAux (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | t =>
    if h : t < N then
      have : N - (t + 1) < N - t := by omega
      sys.Q t *ᵥ sys.stateTraj x₀ u t + (sys.S t)ᵀ *ᵥ u t +
        (sys.A t)ᵀ *ᵥ sys.costateAux x₀ u (t + 1)
    else
      sys.H *ᵥ sys.stateTraj x₀ u N
termination_by t => N - t

/-- Co-state trajectory $\lambda_t$ ($t < N$) satisfying $\lambda_{N-1} = H x_N$ and
$\lambda_{t-1} = Q_t x_t + S_t^\top u_t + A_t^\top \lambda_t$. -/
@[expose]
def costateTraj (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : n → ℝ :=
  sys.costateAux x₀ u (t + 1)

/-- Definitional unfolding of `LQSystem.costateTraj`. -/
theorem costateTraj_def (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    sys.costateTraj x₀ u t = sys.costateAux x₀ u (t + 1) := rfl

/-- Terminal condition $\lambda_{N-1} = H x_N$ when $N \ge 1$. -/
theorem costateTraj_terminal (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (hN : 1 ≤ N) :
    sys.costateTraj x₀ u (N - 1) = sys.H *ᵥ sys.stateTraj x₀ u N := by
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN
  simp only [costateTraj, hsub]
  rw [costateAux, dite_eq_right]
  intro hlt
  omega

/-- Backward co-state recursion $\lambda_{t-1} = Q_t x_t + S_t^\top u_t + A_t^\top \lambda_t$ for
$1 \le t < N$. -/
theorem costateTraj_backward (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t < N) :
    sys.costateTraj x₀ u (t - 1) =
      sys.Q t *ᵥ sys.stateTraj x₀ u t + (sys.S t)ᵀ *ᵥ u t +
        (sys.A t)ᵀ *ᵥ sys.costateTraj x₀ u t := by
  have hsub : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  simp only [costateTraj, hsub]
  rw [costateAux, dite_eq_left]
  exact htN

/-- One-step recursion for `LQSystem.costateAux` at $t < N$. -/
theorem costateAux_step (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    {t : ℕ} (ht : t < N) :
    sys.costateAux x₀ u t =
      sys.Q t *ᵥ sys.stateTraj x₀ u t + (sys.S t)ᵀ *ᵥ u t +
        (sys.A t)ᵀ *ᵥ sys.costateAux x₀ u (t + 1) := by
  rw [costateAux, dite_eq_left]
  exact ht

/-- Terminal value of `LQSystem.costateAux` at $t = N$. -/
theorem costateAux_end (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.costateAux x₀ u N = sys.H *ᵥ sys.stateTraj x₀ u N := by
  rw [costateAux, dite_eq_right]
  intro hlt
  omega

/-- Telescoping variational identity expressing `costBilinear` via the co-state `costateTraj`. -/
theorem costBilinear_eq_sum_costateTraj (sys : LQSystem n m N) (x₀ : n → ℝ)
    (u w : ℕ → m → ℝ) :
    sys.costBilinear x₀ u w =
      ∑ t ∈ Finset.range N,
        w t ⬝ᵥ (sys.R t *ᵥ u t + sys.S t *ᵥ sys.stateTraj x₀ u t +
          (sys.B t)ᵀ *ᵥ sys.costateTraj x₀ u t) := by
  have htele :
      (∑ t ∈ Finset.range N,
          (sys.stateTraj 0 w (t + 1) ⬝ᵥ sys.costateAux x₀ u (t + 1) -
            sys.stateTraj 0 w t ⬝ᵥ sys.costateAux x₀ u t)) =
        sys.stateTraj 0 w N ⬝ᵥ sys.costateAux x₀ u N -
          sys.stateTraj 0 w 0 ⬝ᵥ sys.costateAux x₀ u 0 :=
    Finset.sum_range_sub (fun t ↦ sys.stateTraj 0 w t ⬝ᵥ sys.costateAux x₀ u t) N
  have hstep : ∀ t ∈ Finset.range N,
      sys.stateTraj 0 w (t + 1) ⬝ᵥ sys.costateAux x₀ u (t + 1) -
        sys.stateTraj 0 w t ⬝ᵥ sys.costateAux x₀ u t =
      w t ⬝ᵥ ((sys.B t)ᵀ *ᵥ sys.costateTraj x₀ u t) -
        sys.stateTraj x₀ u t ⬝ᵥ (sys.Q t *ᵥ sys.stateTraj 0 w t) -
        u t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj 0 w t) := by
    intro t ht
    have htN : t < N := Finset.mem_range.mp ht
    rw [stateTraj_succ, costateAux_step sys x₀ u htN, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm _ (sys.costateAux x₀ u (t + 1)),
      dotProduct_comm _ (sys.costateAux x₀ u (t + 1)),
      dotProduct_transpose_mul_mulVec (sys.A t) (sys.costateAux x₀ u (t + 1))
        (sys.stateTraj 0 w t),
      dotProduct_transpose_mul_mulVec (sys.B t) (sys.costateAux x₀ u (t + 1)) (w t),
      dotProduct_transpose_mul_mulVec (sys.S t) (u t) (sys.stateTraj 0 w t),
      (sys.hQ t htN).dotProduct_mulVec_comm]
    simp only [costateTraj]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    costateAux_end, stateTraj_zero, zero_dotProduct, sub_zero,
    sys.hH.dotProduct_mulVec_comm] at htele
  have hrearr :
      sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj 0 w N) +
        (∑ t ∈ Finset.range N, sys.stateTraj x₀ u t ⬝ᵥ (sys.Q t *ᵥ sys.stateTraj 0 w t)) +
        (∑ t ∈ Finset.range N, u t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj 0 w t)) =
      ∑ t ∈ Finset.range N, w t ⬝ᵥ ((sys.B t)ᵀ *ᵥ sys.costateTraj x₀ u t) := by
    linarith
  simp only [costBilinear_def, Finset.sum_add_distrib]
  have hRs : ∀ t ∈ Finset.range N, u t ⬝ᵥ (sys.R t *ᵥ w t) = w t ⬝ᵥ (sys.R t *ᵥ u t) :=
    fun t ht ↦ (sys.hR t (Finset.mem_range.mp ht)).dotProduct_mulVec_comm
  rw [Finset.sum_congr rfl hRs]
  have hsum_eq :
      (∑ t ∈ Finset.range N, w t ⬝ᵥ (sys.R t *ᵥ u t + sys.S t *ᵥ sys.stateTraj x₀ u t +
        (sys.B t)ᵀ *ᵥ sys.costateTraj x₀ u t)) =
      (∑ t ∈ Finset.range N, w t ⬝ᵥ (sys.R t *ᵥ u t)) +
        (∑ t ∈ Finset.range N, w t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj x₀ u t)) +
        (∑ t ∈ Finset.range N, w t ⬝ᵥ ((sys.B t)ᵀ *ᵥ sys.costateTraj x₀ u t)) := by
    simp only [dotProduct_add, Finset.sum_add_distrib]
  linarith

/-- **Lemma 1**: If $\bar{u}$ is open-loop optimal for initial state $x_0$,
then the state $x_t$ and co-state $\lambda_t = \mathrm{costateTraj}\ x_0\ \bar{u}\ t$ satisfy the
stationarity equation $R_t \bar{u}_t + S_t x_t + B_t^\top \lambda_t = 0$ for all $t < N$ along with
the backward co-state equation and terminal condition $\lambda_{N-1} = H x_N$. -/
theorem openLoop_fbde_necessary (sys : LQSystem n m N) (x₀ : n → ℝ)
    {ubar : ℕ → m → ℝ} (hubar : sys.IsOpenLoopOptimal x₀ ubar) :
    (∀ _ : 1 ≤ N, sys.costateTraj x₀ ubar (N - 1) = sys.H *ᵥ sys.stateTraj x₀ ubar N) ∧
    (∀ t, 1 ≤ t → t < N →
      sys.costateTraj x₀ ubar (t - 1) =
        sys.Q t *ᵥ sys.stateTraj x₀ ubar t + (sys.S t)ᵀ *ᵥ ubar t +
          (sys.A t)ᵀ *ᵥ sys.costateTraj x₀ ubar t) ∧
    (∀ t < N,
      sys.R t *ᵥ ubar t + sys.S t *ᵥ sys.stateTraj x₀ ubar t +
        (sys.B t)ᵀ *ᵥ sys.costateTraj x₀ ubar t = 0) := by
  refine ⟨fun hN ↦ sys.costateTraj_terminal x₀ ubar hN,
    fun t ht1 htN ↦ sys.costateTraj_backward x₀ ubar ht1 htN, fun t htN ↦ ?_⟩
  have hbilin : ∀ w : ℕ → m → ℝ, sys.costBilinear x₀ ubar w = 0 := by
    intro w
    have hquad : ∀ η : ℝ, 0 ≤ 2 * η * sys.costBilinear x₀ ubar w + η ^ 2 * sys.cost 0 w := by
      intro η
      have hmin := hubar (ubar + η • w)
      have htr : ∀ s, sys.stateTraj 0 (η • w) s = η • sys.stateTraj 0 w s := fun s ↦ by
        simpa using sys.stateTraj_smul η 0 w s
      have hsmul : sys.costBilinear x₀ ubar (η • w) = η * sys.costBilinear x₀ ubar w := by
        simp only [costBilinear_def, htr, Pi.smul_apply, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      rw [sys.cost_add_eq, hsmul, sys.cost_zero_smul] at hmin
      linarith
    by_contra hne
    set b := sys.costBilinear x₀ ubar w
    set a := sys.cost 0 w
    set η := -b / (|a| + 1)
    have hden : 0 < |a| + 1 := by positivity
    have hη_sq : η ^ 2 * |a| ≤ b ^ 2 / (|a| + 1) := by
      have h1 : η ^ 2 = b ^ 2 / (|a| + 1) ^ 2 := by
        simp only [η]
        field_simp
      rw [h1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg a, sq_nonneg b]
    have hη_lin : 2 * η * b = -2 * b ^ 2 / (|a| + 1) := by
      simp only [η]
      field_simp
    have ha_le : η ^ 2 * a ≤ η ^ 2 * |a| :=
      mul_le_mul_of_nonneg_left (le_abs_self a) (sq_nonneg η)
    have hval := hquad η
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
    have hneg : -2 * b ^ 2 / (|a| + 1) + b ^ 2 / (|a| + 1) < 0 := by
      rw [← add_div]
      exact div_neg_of_neg_of_pos (by linarith : -2 * b ^ 2 + b ^ 2 < 0) hden
    linarith
  ext i
  classical
  let w : ℕ → m → ℝ := fun s ↦ if s = t then Pi.single i 1 else 0
  have hw := hbilin w
  rw [sys.costBilinear_eq_sum_costateTraj,
    Finset.sum_eq_single t
      (fun s _ hst ↦ by simp [w, hst])
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr htN)))] at hw
  simpa [w] using hw

/-- **Lemma 2**: If $(K^*, v^*)$ is a closed-loop optimal solution, then for
every $x_0 \in \mathbb{R}^n$, the closed-loop trajectory $x^*_t$ and co-state
$\lambda^*_t = \mathrm{costateTraj}\ x_0\ (K^* x^* + v^*)\ t$ satisfy the closed-loop FBDEs and
equilibrium condition $(R_t K^*_t + S_t) x^*_t + R_t v^*_t + B_t^\top \lambda^*_t = 0$. -/
theorem closedLoop_fbde_necessary (sys : LQSystem n m N)
    {Kstar : ℕ → Matrix m n ℝ} {vstar : ℕ → m → ℝ}
    (hcl : sys.IsClosedLoopOptimal Kstar vstar) (x₀ : n → ℝ) :
    let ustar := sys.closedLoopControl Kstar vstar x₀
    let xstar := sys.closedLoopTraj Kstar vstar x₀
    let lam := sys.costateTraj x₀ ustar
    (∀ _ : 1 ≤ N, lam (N - 1) = sys.H *ᵥ xstar N) ∧
    (∀ t, 1 ≤ t → t < N →
      lam (t - 1) =
        (sys.Q t + (sys.S t)ᵀ * Kstar t) *ᵥ xstar t + (sys.S t)ᵀ *ᵥ vstar t +
          (sys.A t)ᵀ *ᵥ lam t) ∧
    (∀ t < N,
      (sys.R t * Kstar t + sys.S t) *ᵥ xstar t + sys.R t *ᵥ vstar t +
        (sys.B t)ᵀ *ᵥ lam t = 0) := by
  have hop := (sys.isClosedLoopOptimal_iff_forall_control Kstar vstar).mp hcl x₀
  rcases sys.openLoop_fbde_necessary x₀ hop with ⟨hterm, hback, heq⟩
  dsimp only
  have hx : ∀ t, sys.stateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t =
      sys.closedLoopTraj Kstar vstar x₀ t :=
    sys.stateTraj_closedLoopControl Kstar vstar x₀
  refine ⟨fun hN ↦ ?_, fun t ht1 htN ↦ ?_, fun t htN ↦ ?_⟩
  · have h1 := hterm hN
    simpa only [hx] using h1
  · have hb := hback t ht1 htN
    simp only [hx, closedLoopControl_def, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_add] at hb ⊢
    rw [hb]
    abel
  · have he := heq t htN
    simp only [hx, closedLoopControl_def, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_add] at he ⊢
    rw [← he]
    abel

end FBDE

end LQSystem

end Papers.arxiv_2502_11415
