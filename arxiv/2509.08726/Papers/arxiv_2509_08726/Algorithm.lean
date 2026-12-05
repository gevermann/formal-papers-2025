module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_08726.AccGossip
public import Papers.arxiv_2509_08726.Smoothness

/-!
# Decentralized Normalized Stochastic Gradient Descent (DNSGD) and Trajectory Bounds

Formalization of Algorithm 2 (DNSGD) and its deterministic trajectory invariants and recursions
from Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, *Decentralized Stochastic Nonconvex
Optimization under the $(L_0,L_1)$-Smoothness* (`arXiv:2509.08726`,
`sample-sigconf.tex`):

- Initialization, normalized local search directions, mini-batch gradient aggregation,
  Chebyshev-accelerated consensus and gradient-tracking updates, and full trajectory
  `Papers.arxiv_2509_08726.dnsgdTrajectory`.
- Gradient-tracking mean invariant
  `Papers.arxiv_2509_08726.dnsgdTrajectory_mean_tracker_eq_mean_grad` (Appendix A, Lemma 3).
- Mean-iterate displacement bound `norm_dnsgdTrajectory_mean_x_sub_le` and gradient recursion
  `Papers.arxiv_2509_08726.norm_gradient_dnsgdTrajectory_mean_x_succ_le`.
- Iterate consensus-error recursion
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_x_consensus_succ_le` and geometric bound
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_x_consensus_le`,
  plus coordinate trust-region membership
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_x_coord_sub_mean_le_inv`.
- Deterministic one-step global objective descent bound
  `Papers.arxiv_2509_08726.globalObj_dnsgdTrajectory_mean_succ_le`
  and deterministic one-step gradient-tracker consensus recursion
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_v_consensus_succ_le`.

## Main declarations

- **Algorithm definitions**: `Papers.arxiv_2509_08726.dnsgdInitGrad`,
  `Papers.arxiv_2509_08726.dnsgdInitGrad_def`,
  `Papers.arxiv_2509_08726.dnsgdNormalizedDir`,
  `Papers.arxiv_2509_08726.dnsgdNormalizedDir_def`,
  `Papers.arxiv_2509_08726.dnsgdBatchGrad`,
  `Papers.arxiv_2509_08726.dnsgdBatchGrad_def`,
  `Papers.arxiv_2509_08726.dnsgdNextState`,
  `Papers.arxiv_2509_08726.dnsgdNextState_def`,
  `Papers.arxiv_2509_08726.dnsgdNextGradTracker`,
  `Papers.arxiv_2509_08726.dnsgdNextGradTracker_def`,
  `Papers.arxiv_2509_08726.dnsgdTrajectory`,
  `Papers.arxiv_2509_08726.dnsgdTrajectory_zero`,
  `Papers.arxiv_2509_08726.dnsgdTrajectory_succ`,
  `Papers.arxiv_2509_08726.gradVec`,
  `Papers.arxiv_2509_08726.gradVec_def`.
- **Invariants & deterministic bounds**:
  `Papers.arxiv_2509_08726.dnsgdTrajectory_mean_tracker_eq_mean_grad`,
  `Papers.arxiv_2509_08726.dnsgdTrajectory_mean_x_succ`,
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_mean_x_sub_le`,
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_mean_x_sub_sq_le`,
  `Papers.arxiv_2509_08726.norm_gradient_dnsgdTrajectory_mean_x_succ_le`,
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_x_consensus_succ_le`,
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_x_consensus_le`,
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_x_coord_sub_mean_le_inv`,
  `Papers.arxiv_2509_08726.globalObj_dnsgdTrajectory_mean_succ_le`,
  `Papers.arxiv_2509_08726.norm_gradVec_sub_le_of_localL0L1Smooth`,
  `Papers.arxiv_2509_08726.norm_dnsgdTrajectory_v_consensus_succ_le`.

## Source correspondence

`sample-sigconf.tex`:
- `\label{alg:DNSGD}` (lines 282--309): `dnsgdInitGrad`, `dnsgdNormalizedDir`, `dnsgdBatchGrad`,
  `dnsgdNextState`, `dnsgdNextGradTracker`, `dnsgdTrajectory`.
- Appendix A Lemma 3 (lines 856--866): `dnsgdTrajectory_mean_tracker_eq_mean_grad`.
- `\label{lem:diff-bar-x}` (lines 898--920): `dnsgdTrajectory_mean_x_succ`,
  `norm_dnsgdTrajectory_mean_x_sub_le`, `norm_dnsgdTrajectory_mean_x_sub_sq_le`.
- `\label{lem:recursion-grad}` (lines 924--944): `norm_gradient_dnsgdTrajectory_mean_x_succ_le`.
- `\label{lem:recursion-X}` (lines 455--465, 1039--1076):
  `norm_dnsgdTrajectory_x_consensus_succ_le`, `norm_dnsgdTrajectory_x_consensus_le`.
- `\label{eq:bound-xti-barx}` (lines 1111--1118): `norm_dnsgdTrajectory_x_coord_sub_mean_le_inv`.
- `\label{eq:descent-mean-2}` (lines 951--983): `globalObj_dnsgdTrajectory_mean_succ_le`.
- `\label{eq:recursion-v}` & `\label{eq:diff-grad-2}` (lines 1080--1154): `gradVec`,
  `norm_gradVec_sub_le_of_localL0L1Smooth`, `norm_dnsgdTrajectory_v_consensus_succ_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2509_08726

/-! ### DNSGD Algorithm Definitions -/

section AlgorithmDefs

/-- Initial mini-batch stochastic gradient matrix `G⁰` across agents `i : ι` evaluated at the
shared initial point `x₀ : E` over `b` samples `ξ₀ : ι → Fin b → Ξ`. -/
noncomputable def dnsgdInitGrad {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → Ξ → E) (x₀ : E) (b : ℕ)
    (ξ₀ : ι → Fin b → Ξ) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i : ι ↦ TauCeti.finiteMean ℝ fun k : Fin b ↦ gradF i x₀ (ξ₀ i k)

/-- Definitional unfolding of `Papers.arxiv_2509_08726.dnsgdInitGrad`. -/
theorem dnsgdInitGrad_def {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → Ξ → E) (x₀ : E) (b : ℕ)
    (ξ₀ : ι → Fin b → Ξ) :
    dnsgdInitGrad gradF x₀ b ξ₀ =
      WithLp.toLp 2 fun i : ι ↦ TauCeti.finiteMean ℝ fun k : Fin b ↦ gradF i x₀ (ξ₀ i k) := rfl

/-- Row-wise normalized search direction `U^t` with `i`-th row `normalizedVec (V i)`. -/
noncomputable def dnsgdNormalizedDir {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i : ι ↦ normalizedVec (V i)

/-- Definitional unfolding of `Papers.arxiv_2509_08726.dnsgdNormalizedDir`. -/
theorem dnsgdNormalizedDir_def {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : PiLp 2 fun _ : ι ↦ E) :
    dnsgdNormalizedDir V = WithLp.toLp 2 fun i : ι ↦ normalizedVec (V i) := rfl

/-- Mini-batch stochastic gradient matrix `G` at state `X` over `b` samples `ξ`. -/
noncomputable def dnsgdBatchGrad {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → Ξ → E) (X : PiLp 2 fun _ : ι ↦ E) (b : ℕ)
    (ξ : ι → Fin b → Ξ) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i : ι ↦ TauCeti.finiteMean ℝ fun k : Fin b ↦ gradF i (X i) (ξ i k)

/-- Definitional unfolding of `Papers.arxiv_2509_08726.dnsgdBatchGrad`. -/
theorem dnsgdBatchGrad_def {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → Ξ → E) (X : PiLp 2 fun _ : ι ↦ E) (b : ℕ)
    (ξ : ι → Fin b → Ξ) :
    dnsgdBatchGrad gradF X b ξ =
      WithLp.toLp 2 fun i : ι ↦ TauCeti.finiteMean ℝ fun k : Fin b ↦ gradF i (X i) (ξ i k) := rfl

/-- One DNSGD state update `X^{t+1} = AccGossip (X^t - η • U^t) W K`. -/
noncomputable def dnsgdNextState {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (η : ℝ) (K : ℕ) (X V : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  Matrix.accGossip W hW (X - η • dnsgdNormalizedDir V) K

/-- Definitional unfolding of `Papers.arxiv_2509_08726.dnsgdNextState`. -/
theorem dnsgdNextState_def {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (η : ℝ) (K : ℕ) (X V : PiLp 2 fun _ : ι ↦ E) :
    dnsgdNextState W hW η K X V = Matrix.accGossip W hW (X - η • dnsgdNormalizedDir V) K := rfl

/-- One DNSGD gradient-tracking update `V^{t+1} = AccGossip (V^t + G^{t+1} - G^t) W K`. -/
noncomputable def dnsgdNextGradTracker {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (K : ℕ) (V Gprev Gnext : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  Matrix.accGossip W hW (V + Gnext - Gprev) K

/-- Definitional unfolding of `Papers.arxiv_2509_08726.dnsgdNextGradTracker`. -/
theorem dnsgdNextGradTracker_def {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (K : ℕ) (V Gprev Gnext : PiLp 2 fun _ : ι ↦ E) :
    dnsgdNextGradTracker W hW K V Gprev Gnext =
      Matrix.accGossip W hW (V + Gnext - Gprev) K := rfl

/-- Full DNSGD trajectory `t ↦ (X^t, V^t, G^t)` starting from consensus state `X^0 = 1 x₀`,
initial mini-batch gradient `G^0`, and `V^0 = AccGossip G^0 W K_hat`. -/
noncomputable def dnsgdTrajectory {ι E Ξ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ)
    (ξ : ℕ → ι → Fin b → Ξ) :
    ℕ → (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E) × (PiLp 2 fun _ : ι ↦ E)
  | 0 =>
    let X₀ : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ x₀
    let G₀ := dnsgdInitGrad gradF x₀ b (ξ 0)
    (X₀, Matrix.accGossip W hW G₀ K_hat, G₀)
  | t + 1 =>
    let s := dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t
    let X₁ := dnsgdNextState W hW η K s.1 s.2.1
    let G₁ := dnsgdBatchGrad gradF X₁ b (ξ (t + 1))
    (X₁, dnsgdNextGradTracker W hW K s.2.1 s.2.2 G₁, G₁)

@[simp]
theorem dnsgdTrajectory_zero {ι E Ξ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ)
    (ξ : ℕ → ι → Fin b → Ξ) :
    dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ 0 =
      (WithLp.toLp 2 fun _ ↦ x₀,
        Matrix.accGossip W hW (dnsgdInitGrad gradF x₀ b (ξ 0)) K_hat,
        dnsgdInitGrad gradF x₀ b (ξ 0)) := rfl

@[simp]
theorem dnsgdTrajectory_succ {ι E Ξ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (gradF : ι → E → Ξ → E) (x₀ : E) (η : ℝ) (K_hat K b : ℕ)
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1) =
      let s := dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t
      let X₁ := dnsgdNextState W hW η K s.1 s.2.1
      let G₁ := dnsgdBatchGrad gradF X₁ b (ξ (t + 1))
      (X₁, dnsgdNextGradTracker W hW K s.2.1 s.2.2 G₁, G₁) := rfl

/-- Stacked exact local gradient vector `∇ f(X) = [∇ f_1(X_1), ..., ∇ f_m(X_m)]`. -/
noncomputable def gradVec {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : ι → E → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i : ι ↦ gradient (f i) (X i)

/-- Definitional unfolding of `Papers.arxiv_2509_08726.gradVec`. -/
theorem gradVec_def {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : ι → E → ℝ)
    (X : PiLp 2 fun _ : ι ↦ E) :
    gradVec f X = WithLp.toLp 2 fun i : ι ↦ gradient (f i) (X i) := rfl

end AlgorithmDefs

/-! ### Deterministic Trajectory Invariants and Step Recursions -/

section DeterministicInvariants

variable {ι E Ξ : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
private theorem finiteMean_const [Nonempty ι] (x : E) :
    TauCeti.finiteMean ℝ (fun _ : ι ↦ x) = x := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- **Gradient-tracking mean preservation:** at every round `t : ℕ` of DNSGD, the network mean of
the gradient tracker `V^t` equals the network mean of the stochastic gradient `G^t`. -/
theorem dnsgdTrajectory_mean_tracker_eq_mean_grad (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    (η : ℝ) (K_hat K b : ℕ) (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1 =
      TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.2 := by
  induction t with
  | zero =>
    rw [dnsgdTrajectory_zero]
    exact finiteMean_accGossip_of_networkMixing G hW _ K_hat
  | succ t ih =>
    rw [dnsgdTrajectory_succ]
    dsimp only
    rw [dnsgdNextGradTracker_def, finiteMean_accGossip_of_networkMixing G hW]
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [PiLp.sub_apply, PiLp.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      smul_sub, smul_add, ← TauCeti.finiteMean_eq_inv_smul_sum, ih]
    abel

/-- **Mean-iterate update identity:** `\bar{x}^{t+1} = \bar{x}^t - η \bar{u}^t`. -/
theorem dnsgdTrajectory_mean_x_succ (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    (η : ℝ) (K_hat K b : ℕ) (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1 =
      TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1 -
        η • TauCeti.finiteMean ℝ
          (dnsgdNormalizedDir (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1) := by
  rw [dnsgdTrajectory_succ]
  dsimp only
  rw [dnsgdNextState_def, finiteMean_accGossip_of_networkMixing G hW,
    TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
    smul_sub, smul_comm (Fintype.card ι : ℝ)⁻¹ η]

/-- **Mean-iterate displacement bound:** `‖\bar{x}^{t+1} - \bar{x}^t‖ ≤ |η|` (and `≤ η` when
`0 ≤ η`). -/
theorem norm_dnsgdTrajectory_mean_x_sub_le (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (K_hat K b : ℕ) (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    ‖TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1 -
        TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1‖ ≤ η := by
  rw [dnsgdTrajectory_mean_x_succ G hW, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη]
  have hmean_le : ‖TauCeti.finiteMean ℝ
      (dnsgdNormalizedDir (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1)‖ ≤ 1 := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι,
              dnsgdNormalizedDir (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1 i‖
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
              ‖dnsgdNormalizedDir (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1 i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
        _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ norm_normalizedVec_le_one _)
              (inv_nonneg.2 (Nat.cast_nonneg _))
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hcard]
  exact mul_le_of_le_one_right hη hmean_le

/-- **Squared mean-iterate displacement bound:** `‖\bar{x}^{t+1} - \bar{x}^t‖² ≤ η²`. -/
theorem norm_dnsgdTrajectory_mean_x_sub_sq_le (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (K_hat K b : ℕ) (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    ‖TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1 -
        TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1‖ ^ 2 ≤ η ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) hη).2
    (norm_dnsgdTrajectory_mean_x_sub_le G hW gradF x₀ hη K_hat K b ξ t)

/-- **Mean-gradient one-step growth bound:** under local `(L₀, L₁)`-smoothness, bounded gradient
dissimilarity `ζ`, `0 ≤ η`, and `L₁ * η ≤ 1`,
`‖∇ f(\bar{x}^{t+1})‖ ≤ (L₀ + L₁ * ζ) * η + (1 + L₁ * η) * ‖∇ f(\bar{x}^t)‖`. -/
theorem norm_gradient_dnsgdTrajectory_mean_x_succ_le [CompleteSpace E]
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ} (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ] (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (hL₁η : L₁ * η ≤ 1) (K_hat K b : ℕ) (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    let xbar₀ := TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    let xbar₁ := TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1
    ‖gradient (globalObj f) xbar₁‖ ≤
      (L₀ + L₁ * ζ) * η + (1 + L₁ * η) * ‖gradient (globalObj f) xbar₀‖ := by
  intro xbar₀ xbar₁
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hdisp := norm_dnsgdTrajectory_mean_x_sub_le G hW gradF x₀ hη K_hat K b ξ t
  have hrad : L₁ * ‖xbar₀ - xbar₁‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hdisp hglob.nonneg_right).trans hL₁η
  have hlip := hglob.norm_gradient_sub_le hrad
  rw [norm_sub_rev (gradient (globalObj f) xbar₀), norm_sub_rev xbar₀] at hlip
  calc ‖gradient (globalObj f) xbar₁‖
      = ‖(gradient (globalObj f) xbar₁ - gradient (globalObj f) xbar₀) +
          gradient (globalObj f) xbar₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradient (globalObj f) xbar₁ - gradient (globalObj f) xbar₀‖ +
          ‖gradient (globalObj f) xbar₀‖ := norm_add_le _ _
    _ ≤ ((L₀ + L₁ * ζ) + L₁ * ‖gradient (globalObj f) xbar₀‖) * ‖xbar₁ - xbar₀‖ +
          ‖gradient (globalObj f) xbar₀‖ := by gcongr
    _ ≤ ((L₀ + L₁ * ζ) + L₁ * ‖gradient (globalObj f) xbar₀‖) * η +
          ‖gradient (globalObj f) xbar₀‖ := by
        gcongr
        have := hglob.nonneg_left
        have := hglob.nonneg_right
        positivity
    _ = (L₀ + L₁ * ζ) * η + (1 + L₁ * η) * ‖gradient (globalObj f) xbar₀‖ := by ring

/-- **One-step state consensus recursion (`lem:recursion-X` part 1):**
`‖X^{t+1} - 1 \bar{x}^{t+1}‖ ≤ ρ * (‖X^t - 1 \bar{x}^t‖ + card ι * η)`. -/
theorem norm_dnsgdTrajectory_x_consensus_succ_le (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (K_hat K b : ℕ) (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    let X₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    let X₁ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1
    let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
    ‖X₁ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₁)‖ ≤
      ρ * (‖X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)‖ + (Fintype.card ι : ℝ) * η) := by
  intro X₀ X₁ ρ
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  let V₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1
  let U₀ := dnsgdNormalizedDir V₀
  let Y := X₀ - η • U₀
  have hX₁ : X₁ = Matrix.accGossip W hW Y K := rfl
  have hmeanY : TauCeti.finiteMean ℝ Y = TauCeti.finiteMean ℝ X₀ - η • TauCeti.finiteMean ℝ U₀ := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum,
      TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [Y, PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
      smul_sub, smul_comm (Fintype.card ι : ℝ)⁻¹ η]
  have hmeanX₁ : TauCeti.finiteMean ℝ X₁ = TauCeti.finiteMean ℝ Y :=
    finiteMean_accGossip_of_networkMixing G hW Y K
  have hcontract := norm_accGossip_sub_mean_le_of_networkMixing G hW Y K
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  have hU_sq : ‖U₀‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖U₀.ofLp i‖ ^ 2
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 : ‖U₀.ofLp i‖ ≤ 1 := norm_normalizedVec_le_one (V₀.ofLp i)
          nlinarith [norm_nonneg (U₀.ofLp i)]
      _ = (Fintype.card ι : ℝ) := by simp
  have hU_center_sq : ‖U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀)‖ ^ 2 ≤
      ((Fintype.card ι : ℝ)) ^ 2 := by
    have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.2 Fintype.card_pos
    calc ‖U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀)‖ ^ 2
        ≤ ‖U₀‖ ^ 2 := lem_vector_mean U₀
      _ ≤ (Fintype.card ι : ℝ) := hU_sq
      _ ≤ ((Fintype.card ι : ℝ)) ^ 2 := by nlinarith
  have hU_center : ‖U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀)‖ ≤
      (Fintype.card ι : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 hU_center_sq
  have hY_split : Y - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ Y) =
      (X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)) -
        η • (U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀)) := by
    ext i
    change Y.ofLp i - TauCeti.finiteMean ℝ Y.ofLp =
      (X₀.ofLp i - TauCeti.finiteMean ℝ X₀.ofLp) -
        η • (U₀.ofLp i - TauCeti.finiteMean ℝ U₀.ofLp)
    rw [hmeanY]
    change (X₀.ofLp i - η • U₀.ofLp i) -
        (TauCeti.finiteMean ℝ X₀.ofLp - η • TauCeti.finiteMean ℝ U₀.ofLp) =
      (X₀.ofLp i - TauCeti.finiteMean ℝ X₀.ofLp) -
        η • (U₀.ofLp i - TauCeti.finiteMean ℝ U₀.ofLp)
    rw [smul_sub]
    abel
  have hY_bd : ‖Y - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ Y)‖ ≤
      ‖X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)‖ + (Fintype.card ι : ℝ) * η := by
    rw [hY_split]
    calc ‖(X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)) -
            η • (U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀))‖
        ≤ ‖X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)‖ +
            ‖η • (U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀))‖ := norm_sub_le _ _
      _ = ‖X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)‖ +
            η * ‖U₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ U₀)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      _ ≤ ‖X₀ - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X₀)‖ + (Fintype.card ι : ℝ) * η := by
          linarith [mul_le_mul_of_nonneg_left hU_center hη]
  rw [hmeanX₁, hX₁]
  exact hcontract.trans (mul_le_mul_of_nonneg_left hY_bd hρ_nn)

/-- **Uniform state consensus bound (`lem:recursion-X` part 2):** when `ρ < 1`,
`‖X^t - 1 \bar{x}^t‖ ≤ ρ * card ι * η / (1 - ρ)` for all `t : ℕ`. -/
theorem norm_dnsgdTrajectory_x_consensus_le (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (K_hat K b : ℕ)
    (hρ : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K < 1)
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    let X := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
    ‖X - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X)‖ ≤
      ρ * (Fintype.card ι : ℝ) * η / (1 - ρ) := by
  intro X ρ
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ
  induction t with
  | zero =>
    have hzero : (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ 0).1 -
        WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
          (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ 0).1) = 0 := by
      ext i
      exact sub_eq_zero.2 (finiteMean_const x₀).symm
    dsimp only [X]
    rw [hzero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hρ_nn (Nat.cast_nonneg _)) hη) h1ρ.le
  | succ t ih =>
    have hstep := norm_dnsgdTrajectory_x_consensus_succ_le G hW gradF x₀ hη K_hat K b ξ t
    dsimp only [X] at ih ⊢
    calc ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1)‖
        ≤ ρ * (‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1 -
              WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
                (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1)‖ +
            (Fintype.card ι : ℝ) * η) := hstep
      _ ≤ ρ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ) + (Fintype.card ι : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (add_le_add_left ih _) hρ_nn
      _ = ρ * (Fintype.card ι : ℝ) * η / (1 - ρ) := by
          field_simp [h1ρ.ne']
          ring

/-- **Trust-region membership for individual agent iterates (`eq:bound-xti-barx`):** when
`ρ ≤ 1 / (1 + card ι * η * L₁)` with `0 ≤ L₁` and `0 ≤ η`, every coordinate satisfies
`L₁ * ‖X^t_i - \bar{x}^t‖ ≤ 1`. -/
theorem norm_dnsgdTrajectory_x_coord_sub_mean_le_inv (G : SimpleGraph ι) {W : Matrix ι ι ℝ}
    [IsNetworkMixingMatrix G W] (hW : W.IsHermitian) (gradF : ι → E → Ξ → E) (x₀ : E)
    {η L₁ : ℝ} (hη : 0 ≤ η) (hL₁ : 0 ≤ L₁) (K_hat K b : ℕ)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) (i : ι) :
    let X := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    L₁ * ‖X i - TauCeti.finiteMean ℝ X‖ ≤ 1 := by
  intro X
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  rcases eq_or_lt_of_le hL₁ with rfl | hL₁_pos
  · simp
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hconst : ∀ s : ℕ, (dnsgdTrajectory W hW gradF x₀ 0 K_hat K b ξ s).1 =
        WithLp.toLp 2 fun _ : ι ↦ x₀ := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [dnsgdTrajectory_succ]
        dsimp only
        rw [dnsgdNextState_def, ih, zero_smul, sub_zero]
        ext j
        have h0 := norm_accGossip_sub_mean_le_of_networkMixing G hW
          (WithLp.toLp 2 fun _ : ι ↦ x₀) K
        dsimp only at h0
        have hself : (WithLp.toLp 2 fun _ : ι ↦ x₀) -
            WithLp.toLp 2
              (fun _ : ι ↦ TauCeti.finiteMean ℝ (WithLp.toLp 2 fun _ : ι ↦ x₀)) = 0 := by
          ext k; exact sub_eq_zero.2 (finiteMean_const x₀).symm
        rw [hself, norm_zero, mul_zero] at h0
        have heq := sub_eq_zero.1 (norm_le_zero_iff.1 h0)
        simpa [finiteMean_const] using
          congrFun (congrArg (fun z : PiLp 2 fun _ : ι ↦ E ↦ z.ofLp) heq) j
    change L₁ * ‖(dnsgdTrajectory W hW gradF x₀ 0 K_hat K b ξ t).1.ofLp i -
        TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ 0 K_hat K b ξ t).1.ofLp‖ ≤ 1
    rw [hconst t]
    simp [finiteMean_const]
  let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hterm_pos : 0 < (Fintype.card ι : ℝ) * η * L₁ := by positivity
  have hden : 0 < 1 + (Fintype.card ι : ℝ) * η * L₁ := by linarith
  have hρ_lt_one : ρ < 1 := hρ_le.trans_lt ((div_lt_one hden).2 (by linarith))
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ_lt_one
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  have hcoord_le : ‖X i - TauCeti.finiteMean ℝ X‖ ≤
      ‖X - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X)‖ :=
    PiLp.norm_apply_le (X - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X)) i
  have hcons := norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη_pos.le K_hat K b hρ_lt_one ξ t
  have hfrac : ρ * ((Fintype.card ι : ℝ) * η * L₁) ≤ 1 - ρ := by
    have hmul := (le_div_iff₀ hden).1 hρ_le
    linarith
  calc L₁ * ‖X i - TauCeti.finiteMean ℝ X‖
      ≤ L₁ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left (hcoord_le.trans hcons) hL₁_pos.le
    _ = (ρ * ((Fintype.card ι : ℝ) * η * L₁)) / (1 - ρ) := by ring
    _ ≤ (1 - ρ) / (1 - ρ) := div_le_div_of_nonneg_right hfrac h1ρ.le
    _ = 1 := div_self h1ρ.ne'

/-- **Deterministic one-step objective descent bound (`eq:descent-mean-2`):** under local
`(L₀, L₁)`-smoothness, bounded gradient dissimilarity `ζ`, `0 ≤ η`, and `2 * L₁ * η ≤ 1`,
`f(\bar{x}^{t+1}) - f(\bar{x}^t)` is bounded pointwise by the gradient error, consensus error,
and step-size terms. -/
theorem globalObj_dnsgdTrajectory_mean_succ_le [CompleteSpace E]
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ} (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ] (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (h2L₁η : 2 * L₁ * η ≤ 1) (K_hat K b : ℕ)
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    let X₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    let V₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1
    let X₁ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1
    let xbar₀ := TauCeti.finiteMean ℝ X₀
    let xbar₁ := TauCeti.finiteMean ℝ X₁
    let vbar₀ := TauCeti.finiteMean ℝ V₀
    let Lf := L₀ + L₁ * ζ
    globalObj f xbar₁ - globalObj f xbar₀ ≤
      2 * η * ‖gradient (globalObj f) xbar₀ - vbar₀‖ -
        η * (1 - η * L₁ / 2) * ‖gradient (globalObj f) xbar₀‖ +
        (η / Real.sqrt (Fintype.card ι)) * ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ +
        η ^ 2 * Lf / 2 := by
  intro X₀ V₀ X₁ xbar₀ xbar₁ vbar₀ Lf
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have hLf_nn : 0 ≤ Lf := hglob.nonneg_left
  have hdisp := norm_dnsgdTrajectory_mean_x_sub_le G hW gradF x₀ hη K_hat K b ξ t
  have hdisp_sq := norm_dnsgdTrajectory_mean_x_sub_sq_le G hW gradF x₀ hη K_hat K b ξ t
  have hrad : L₁ * ‖xbar₁ - xbar₀‖ ≤ 1 := by
    calc L₁ * ‖xbar₁ - xbar₀‖ ≤ L₁ * η := mul_le_mul_of_nonneg_left hdisp hL₁_nn
      _ ≤ 2 * L₁ * η := by nlinarith
      _ ≤ 1 := h2L₁η
  have hquad := lem_sym_smooth hf (ζ := ζ) hrad
  set g₀ := gradient (globalObj f) xbar₀
  set ubar₀ := TauCeti.finiteMean ℝ (dnsgdNormalizedDir V₀)
  have hx_upd : xbar₁ - xbar₀ = -(η • ubar₀) := by
    dsimp only [xbar₁, xbar₀, ubar₀, X₁, X₀, V₀]
    rw [dnsgdTrajectory_mean_x_succ G hW]
    abel
  have hinner1 : ⟪g₀, xbar₁ - xbar₀⟫_ℝ =
      ⟪g₀ - vbar₀, xbar₁ - xbar₀⟫_ℝ - η * ⟪vbar₀, ubar₀⟫_ℝ := by
    have hsplit : ⟪g₀, xbar₁ - xbar₀⟫_ℝ =
        ⟪g₀ - vbar₀, xbar₁ - xbar₀⟫_ℝ + ⟪vbar₀, xbar₁ - xbar₀⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    have hneg : ⟪vbar₀, -(η • ubar₀)⟫_ℝ = -(η * ⟪vbar₀, ubar₀⟫_ℝ) := by
      rw [inner_neg_right, real_inner_smul_right]
    rw [hsplit, hx_upd, hneg]
    ring
  have hcs1 : ⟪g₀ - vbar₀, xbar₁ - xbar₀⟫_ℝ ≤ η * ‖g₀ - vbar₀‖ := by
    calc ⟪g₀ - vbar₀, xbar₁ - xbar₀⟫_ℝ
        ≤ ‖g₀ - vbar₀‖ * ‖xbar₁ - xbar₀‖ := real_inner_le_norm _ _
      _ ≤ ‖g₀ - vbar₀‖ * η := mul_le_mul_of_nonneg_left hdisp (norm_nonneg _)
      _ = η * ‖g₀ - vbar₀‖ := mul_comm _ _
  have hnorm_vbar : ‖g₀‖ - ‖g₀ - vbar₀‖ ≤ ‖vbar₀‖ := by
    have htri : ‖g₀‖ ≤ ‖g₀ - vbar₀‖ + ‖vbar₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (g₀ - vbar₀) vbar₀
    linarith
  have hinner2 : ‖vbar₀‖ - TauCeti.finiteMean ℝ (fun i ↦ ‖vbar₀ - V₀ i‖) ≤ ⟪vbar₀, ubar₀⟫_ℝ := by
    simpa [vbar₀, ubar₀, dnsgdNormalizedDir_def] using lem_inner_normalized_sub_ge (V₀.ofLp)
  have hmean_v : TauCeti.finiteMean ℝ (fun i ↦ ‖vbar₀ - V₀ i‖) ≤
      ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ / Real.sqrt (Fintype.card ι) := by
    have hrew : (fun i : ι ↦ ‖vbar₀ - V₀ i‖) =
        fun i : ι ↦ ‖(V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)).ofLp i‖ := by
      ext i
      change ‖vbar₀ - V₀.ofLp i‖ = ‖V₀.ofLp i - vbar₀‖
      exact norm_sub_rev _ _
    rw [hrew]
    exact finiteMean_norm_le_div_sqrt_card_piLp (V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀))
  have hquad_term : ((Lf + L₁ * ‖g₀‖) / 2) * ‖xbar₁ - xbar₀‖ ^ 2 ≤
      η ^ 2 * Lf / 2 + η * (η * L₁ / 2) * ‖g₀‖ := by
    have hcoef_nn : 0 ≤ (Lf + L₁ * ‖g₀‖) / 2 := by positivity
    calc ((Lf + L₁ * ‖g₀‖) / 2) * ‖xbar₁ - xbar₀‖ ^ 2
        ≤ ((Lf + L₁ * ‖g₀‖) / 2) * η ^ 2 :=
          mul_le_mul_of_nonneg_left hdisp_sq hcoef_nn
      _ = η ^ 2 * Lf / 2 + η * (η * L₁ / 2) * ‖g₀‖ := by ring
  calc globalObj f xbar₁ - globalObj f xbar₀
      ≤ ⟪g₀, xbar₁ - xbar₀⟫_ℝ + ((Lf + L₁ * ‖g₀‖) / 2) * ‖xbar₁ - xbar₀‖ ^ 2 := by
        linarith [hquad]
    _ = ⟪g₀ - vbar₀, xbar₁ - xbar₀⟫_ℝ - η * ⟪vbar₀, ubar₀⟫_ℝ +
          ((Lf + L₁ * ‖g₀‖) / 2) * ‖xbar₁ - xbar₀‖ ^ 2 := by rw [hinner1]
    _ ≤ η * ‖g₀ - vbar₀‖ -
          η * (‖g₀‖ - ‖g₀ - vbar₀‖ -
            ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ / Real.sqrt (Fintype.card ι)) +
          (η ^ 2 * Lf / 2 + η * (η * L₁ / 2) * ‖g₀‖) := by
        have hv_comb : ‖g₀‖ - ‖g₀ - vbar₀‖ -
            ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ / Real.sqrt (Fintype.card ι) ≤
            ⟪vbar₀, ubar₀⟫_ℝ := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hv_comb hη]
    _ = 2 * η * ‖gradient (globalObj f) xbar₀ - vbar₀‖ -
          η * (1 - η * L₁ / 2) * ‖gradient (globalObj f) xbar₀‖ +
          (η / Real.sqrt (Fintype.card ι)) * ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ +
          η ^ 2 * Lf / 2 := by ring

/-- **Local gradient drift bound (`eq:diff-grad-2`):** under local `(L₀, L₁)`-smoothness and
bounded gradient dissimilarity `ζ`, when `L₁ * η ≤ 1` and `L₁ * ‖X^s_i - \bar{x}^s‖ ≤ 1` for
`s ∈ {t, t + 1}`,
`‖∇ f(X^{t+1}) - ∇ f(X^t)‖ ≤ (M₂ + M₃ * ‖∇ f(\bar{x}^t)‖) * (‖X^t - 1 \bar{x}^t‖ + card ι * η)`. -/
theorem norm_gradVec_sub_le_of_localL0L1Smooth [CompleteSpace E]
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ} (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ] (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (hL₁η : L₁ * η ≤ 1) (K_hat K b : ℕ)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    let X₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    let X₁ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1
    let xbar₀ := TauCeti.finiteMean ℝ X₀
    let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
    let Lf := L₀ + L₁ * ζ
    let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
    let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
    ‖gradVec f X₁ - gradVec f X₀‖ ≤
      (M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) *
        (‖X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀)‖ + (Fintype.card ι : ℝ) * η) := by
  intro X₀ X₁ xbar₀ ρ Lf M₂ M₃
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₀_nn : 0 ≤ L₀ := (hf (Classical.arbitrary ι)).nonneg_left
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have hLf_nn : 0 ≤ Lf := hglob.nonneg_left
  have hζ_nn : 0 ≤ ζ := (HasBoundedGradDissimilarity.nonneg (f := f) (ζ := ζ))
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  let xbar₁ := TauCeti.finiteMean ℝ X₁
  let A₀ : ℝ := Lf + L₁ * ‖gradient (globalObj f) xbar₀‖
  let A₁ : ℝ := Lf + L₁ * ‖gradient (globalObj f) xbar₁‖
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hgrad_xbar_bd : ∀ s : ℕ, ∀ i : ι,
      L₀ + L₁ * ‖gradient (f i) (TauCeti.finiteMean ℝ
        (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ s).1)‖ ≤
      Lf + L₁ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ
        (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ s).1)‖ := fun s i ↦ by
    set xb := TauCeti.finiteMean ℝ (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ s).1
    have htri : ‖gradient (f i) xb‖ ≤ ζ + ‖gradient (globalObj f) xb‖ := by
      have h1 : ‖gradient (f i) xb‖ ≤
          ‖gradient (f i) xb - gradient (globalObj f) xb‖ + ‖gradient (globalObj f) xb‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (gradient (f i) xb - gradient (globalObj f) xb) (gradient (globalObj f) xb)
      linarith [HasBoundedGradDissimilarity.norm_gradient_sub_le (f := f) (ζ := ζ) i xb]
    calc L₀ + L₁ * ‖gradient (f i) xb‖
        ≤ L₀ + L₁ * (ζ + ‖gradient (globalObj f) xb‖) := by gcongr
      _ = Lf + L₁ * ‖gradient (globalObj f) xb‖ := by dsimp only [Lf]; ring
  have hcoord_bd : ∀ i : ι,
      ‖gradient (f i) (X₁ i) - gradient (f i) (X₀ i)‖ ≤
        A₁ * ‖X₁ i - xbar₁‖ + A₀ * ‖xbar₁ - xbar₀‖ + A₀ * ‖X₀ i - xbar₀‖ := fun i ↦ by
    have hrad₁ : L₁ * ‖xbar₁ - X₁ i‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact norm_dnsgdTrajectory_x_coord_sub_mean_le_inv G hW gradF x₀ hη hL₁_nn K_hat K b
        hρ_le ξ (t + 1) i
    have hrad₀ : L₁ * ‖xbar₀ - X₀ i‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact norm_dnsgdTrajectory_x_coord_sub_mean_le_inv G hW gradF x₀ hη hL₁_nn K_hat K b
        hρ_le ξ t i
    have hdisp := norm_dnsgdTrajectory_mean_x_sub_le G hW gradF x₀ hη K_hat K b ξ t
    have hrad_mean : L₁ * ‖xbar₁ - xbar₀‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hdisp hL₁_nn).trans hL₁η
    have h1 : ‖gradient (f i) (X₁ i) - gradient (f i) xbar₁‖ ≤ A₁ * ‖X₁ i - xbar₁‖ := by
      rw [norm_sub_rev (gradient (f i) (X₁ i)), norm_sub_rev (X₁ i)]
      exact ((hf i).norm_gradient_sub_le hrad₁).trans
        (mul_le_mul_of_nonneg_right (hgrad_xbar_bd (t + 1) i) (norm_nonneg _))
    have h2 : ‖gradient (f i) xbar₁ - gradient (f i) xbar₀‖ ≤ A₀ * ‖xbar₁ - xbar₀‖ := by
      calc ‖gradient (f i) xbar₁ - gradient (f i) xbar₀‖
          = ‖gradient (f i) xbar₀ - gradient (f i) xbar₁‖ := norm_sub_rev _ _
        _ ≤ (L₀ + L₁ * ‖gradient (f i) xbar₀‖) * ‖xbar₀ - xbar₁‖ :=
            (hf i).norm_gradient_sub_le (by rwa [norm_sub_rev])
        _ = (L₀ + L₁ * ‖gradient (f i) xbar₀‖) * ‖xbar₁ - xbar₀‖ := by rw [norm_sub_rev]
        _ ≤ A₀ * ‖xbar₁ - xbar₀‖ :=
            mul_le_mul_of_nonneg_right (hgrad_xbar_bd t i) (norm_nonneg _)
    have h3 : ‖gradient (f i) xbar₀ - gradient (f i) (X₀ i)‖ ≤ A₀ * ‖X₀ i - xbar₀‖ := by
      calc ‖gradient (f i) xbar₀ - gradient (f i) (X₀ i)‖
          ≤ (L₀ + L₁ * ‖gradient (f i) xbar₀‖) * ‖xbar₀ - X₀ i‖ :=
            (hf i).norm_gradient_sub_le hrad₀
        _ = (L₀ + L₁ * ‖gradient (f i) xbar₀‖) * ‖X₀ i - xbar₀‖ := by rw [norm_sub_rev]
        _ ≤ A₀ * ‖X₀ i - xbar₀‖ :=
            mul_le_mul_of_nonneg_right (hgrad_xbar_bd t i) (norm_nonneg _)
    have htri3 : ‖gradient (f i) (X₁ i) - gradient (f i) (X₀ i)‖ ≤
        ‖gradient (f i) (X₁ i) - gradient (f i) xbar₁‖ +
          ‖gradient (f i) xbar₁ - gradient (f i) xbar₀‖ +
          ‖gradient (f i) xbar₀ - gradient (f i) (X₀ i)‖ := by
      calc ‖gradient (f i) (X₁ i) - gradient (f i) (X₀ i)‖
          = ‖(gradient (f i) (X₁ i) - gradient (f i) xbar₁) +
              ((gradient (f i) xbar₁ - gradient (f i) xbar₀) +
                (gradient (f i) xbar₀ - gradient (f i) (X₀ i)))‖ := by
            congr 1; abel
        _ ≤ ‖gradient (f i) (X₁ i) - gradient (f i) xbar₁‖ +
              ‖(gradient (f i) xbar₁ - gradient (f i) xbar₀) +
                (gradient (f i) xbar₀ - gradient (f i) (X₀ i))‖ := norm_add_le _ _
        _ ≤ ‖gradient (f i) (X₁ i) - gradient (f i) xbar₁‖ +
              ‖gradient (f i) xbar₁ - gradient (f i) xbar₀‖ +
              ‖gradient (f i) xbar₀ - gradient (f i) (X₀ i)‖ := by
            linarith [norm_add_le (gradient (f i) xbar₁ - gradient (f i) xbar₀)
              (gradient (f i) xbar₀ - gradient (f i) (X₀ i))]
    linarith
  have hsq_coord : ∀ i : ι,
      ‖gradient (f i) (X₁ i) - gradient (f i) (X₀ i)‖ ^ 2 ≤
        3 * (A₁ ^ 2 * ‖X₁ i - xbar₁‖ ^ 2 +
          A₀ ^ 2 * ‖xbar₁ - xbar₀‖ ^ 2 + A₀ ^ 2 * ‖X₀ i - xbar₀‖ ^ 2) := fun i ↦ by
    have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc ‖gradient (f i) (X₁ i) - gradient (f i) (X₀ i)‖ ^ 2
        ≤ (A₁ * ‖X₁ i - xbar₁‖ + A₀ * ‖xbar₁ - xbar₀‖ + A₀ * ‖X₀ i - xbar₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hcoord_bd i) 2
      _ ≤ 3 * ((A₁ * ‖X₁ i - xbar₁‖) ^ 2 +
            (A₀ * ‖xbar₁ - xbar₀‖) ^ 2 + (A₀ * ‖X₀ i - xbar₀‖) ^ 2) := h3sq _ _ _
      _ = 3 * (A₁ ^ 2 * ‖X₁ i - xbar₁‖ ^ 2 +
            A₀ ^ 2 * ‖xbar₁ - xbar₀‖ ^ 2 + A₀ ^ 2 * ‖X₀ i - xbar₀‖ ^ 2) := by ring
  let D₀ : ℝ := ‖X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀)‖
  let D₁ : ℝ := ‖X₁ - WithLp.toLp 2 (fun _ ↦ xbar₁)‖
  let S : ℝ := D₀ + (Fintype.card ι : ℝ) * η
  have hS_nn : 0 ≤ S := by positivity
  have hD₁_le : D₁ ≤ ρ * S :=
    norm_dnsgdTrajectory_x_consensus_succ_le G hW gradF x₀ hη K_hat K b ξ t
  have hA₁_le : A₁ ≤ Lf + Lf * L₁ * η + L₁ * (1 + L₁ * η) * ‖gradient (globalObj f) xbar₀‖ := by
    have hg1 := norm_gradient_dnsgdTrajectory_mean_x_succ_le G hW hf (ζ := ζ) gradF x₀ hη hL₁η
      K_hat K b ξ t
    dsimp only [A₁, xbar₁]
    calc Lf + L₁ * ‖gradient (globalObj f) xbar₁‖
        ≤ Lf + L₁ * (Lf * η + (1 + L₁ * η) * ‖gradient (globalObj f) xbar₀‖) := by gcongr
      _ = Lf + Lf * L₁ * η + L₁ * (1 + L₁ * η) * ‖gradient (globalObj f) xbar₀‖ := by ring
  have hM_comb : 3 * A₁ * ρ + 3 * A₀ ≤ M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖ := by
    dsimp only [M₂, M₃, A₀]
    calc 3 * A₁ * ρ + 3 * (Lf + L₁ * ‖gradient (globalObj f) xbar₀‖)
        ≤ 3 * (Lf + Lf * L₁ * η + L₁ * (1 + L₁ * η) * ‖gradient (globalObj f) xbar₀‖) * ρ +
            3 * (Lf + L₁ * ‖gradient (globalObj f) xbar₀‖) := by gcongr
      _ = (3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η) +
            (3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁) * ‖gradient (globalObj f) xbar₀‖ := by ring
  have hdisp_sq := norm_dnsgdTrajectory_mean_x_sub_sq_le G hW gradF x₀ hη K_hat K b ξ t
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.2 Fintype.card_pos
  have hnorm_sq : ‖gradVec f X₁ - gradVec f X₀‖ ^ 2 ≤
      ((M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) * S) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum_le : ∑ i : ι, ‖(gradVec f X₁ - gradVec f X₀).ofLp i‖ ^ 2 ≤
        3 * A₁ ^ 2 * D₁ ^ 2 + 3 * A₀ ^ 2 * ((Fintype.card ι : ℝ) * η ^ 2) +
          3 * A₀ ^ 2 * D₀ ^ 2 := by
      calc ∑ i : ι, ‖(gradVec f X₁ - gradVec f X₀).ofLp i‖ ^ 2
          ≤ ∑ i : ι, (3 * A₁ ^ 2 * ‖X₁ i - xbar₁‖ ^ 2 +
              3 * A₀ ^ 2 * ‖xbar₁ - xbar₀‖ ^ 2 + 3 * A₀ ^ 2 * ‖X₀ i - xbar₀‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ (hsq_coord i).trans_eq (by ring)
        _ = 3 * A₁ ^ 2 * (∑ i : ι, ‖X₁ i - xbar₁‖ ^ 2) +
              3 * A₀ ^ 2 * (∑ _i : ι, ‖xbar₁ - xbar₀‖ ^ 2) +
              3 * A₀ ^ 2 * (∑ i : ι, ‖X₀ i - xbar₀‖ ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 3 * A₁ ^ 2 * D₁ ^ 2 + 3 * A₀ ^ 2 * ((Fintype.card ι : ℝ) * η ^ 2) +
              3 * A₀ ^ 2 * D₀ ^ 2 := by
            have hD1_eq : ∑ i : ι, ‖X₁ i - xbar₁‖ ^ 2 = D₁ ^ 2 := by
              have h : D₁ ^ 2 = ∑ i : ι,
                  ‖(X₁ - WithLp.toLp 2 (fun _ ↦ xbar₁)).ofLp i‖ ^ 2 :=
                PiLp.norm_sq_eq_of_L2 (β := fun _ : ι ↦ E) (X₁ - WithLp.toLp 2 (fun _ ↦ xbar₁))
              simpa [PiLp.sub_apply, PiLp.toLp_apply] using h.symm
            have hD0_eq : ∑ i : ι, ‖X₀ i - xbar₀‖ ^ 2 = D₀ ^ 2 := by
              have h : D₀ ^ 2 = ∑ i : ι,
                  ‖(X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀)).ofLp i‖ ^ 2 :=
                PiLp.norm_sq_eq_of_L2 (β := fun _ : ι ↦ E) (X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀))
              simpa [PiLp.sub_apply, PiLp.toLp_apply] using h.symm
            have hm_eq : ∑ _i : ι, ‖xbar₁ - xbar₀‖ ^ 2 ≤ (Fintype.card ι : ℝ) * η ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_left hdisp_sq (Nat.cast_nonneg _)
            rw [hD1_eq, hD0_eq]
            gcongr
    have hD1_sq : D₁ ^ 2 ≤ (ρ * S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD₁_le 2
    have hS_terms : ((Fintype.card ι : ℝ) * η ^ 2) + D₀ ^ 2 ≤ S ^ 2 := by
      have hm_le : (Fintype.card ι : ℝ) * η ^ 2 ≤ ((Fintype.card ι : ℝ) * η) ^ 2 := by
        nlinarith only [hcard_ge_one, sq_nonneg η]
      have hD0_nn : 0 ≤ D₀ := norm_nonneg _
      have hm_nn : 0 ≤ (Fintype.card ι : ℝ) * η := by positivity
      calc (Fintype.card ι : ℝ) * η ^ 2 + D₀ ^ 2
          ≤ ((Fintype.card ι : ℝ) * η) ^ 2 + D₀ ^ 2 := by linarith
        _ ≤ (D₀ + (Fintype.card ι : ℝ) * η) ^ 2 := by nlinarith only [hD0_nn, hm_nn]
        _ = S ^ 2 := rfl
    have h9 : 3 * A₁ ^ 2 * (ρ * S) ^ 2 + 3 * A₀ ^ 2 * S ^ 2 ≤
        ((3 * A₁ * ρ + 3 * A₀) * S) ^ 2 := by
      have hpos : 0 ≤ 18 * A₁ * ρ * A₀ * S ^ 2 := by positivity
      calc 3 * A₁ ^ 2 * (ρ * S) ^ 2 + 3 * A₀ ^ 2 * S ^ 2
          ≤ 3 * A₁ ^ 2 * (ρ * S) ^ 2 + 3 * A₀ ^ 2 * S ^ 2 +
              6 * (A₁ * ρ * S) ^ 2 + 6 * (A₀ * S) ^ 2 + 18 * A₁ * ρ * A₀ * S ^ 2 := by
            nlinarith only [sq_nonneg (A₁ * ρ * S), sq_nonneg (A₀ * S), hpos]
        _ = ((3 * A₁ * ρ + 3 * A₀) * S) ^ 2 := by ring
    have h10 : ((3 * A₁ * ρ + 3 * A₀) * S) ^ 2 ≤
        ((M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) * S) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hM_comb hS_nn) 2
    calc ∑ i : ι, ‖(gradVec f X₁ - gradVec f X₀).ofLp i‖ ^ 2
        ≤ 3 * A₁ ^ 2 * D₁ ^ 2 + 3 * A₀ ^ 2 * ((Fintype.card ι : ℝ) * η ^ 2) +
            3 * A₀ ^ 2 * D₀ ^ 2 := hsum_le
      _ ≤ 3 * A₁ ^ 2 * (ρ * S) ^ 2 + 3 * A₀ ^ 2 * S ^ 2 := by
          have : 3 * A₀ ^ 2 * ((Fintype.card ι : ℝ) * η ^ 2) + 3 * A₀ ^ 2 * D₀ ^ 2 ≤
              3 * A₀ ^ 2 * S ^ 2 := by
            calc 3 * A₀ ^ 2 * ((Fintype.card ι : ℝ) * η ^ 2) + 3 * A₀ ^ 2 * D₀ ^ 2
                = 3 * A₀ ^ 2 * (((Fintype.card ι : ℝ) * η ^ 2) + D₀ ^ 2) := by ring
              _ ≤ 3 * A₀ ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left hS_terms (by positivity)
          linarith [mul_le_mul_of_nonneg_left hD1_sq (by positivity : 0 ≤ 3 * A₁ ^ 2)]
      _ ≤ ((3 * A₁ * ρ + 3 * A₀) * S) ^ 2 := h9
      _ ≤ ((M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) * S) ^ 2 := h10
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hnorm_sq

/-- **Deterministic one-step gradient-tracker consensus bound (`eq:recursion-v`):**
`‖V^{t+1} - 1 \bar{v}^{t+1}‖` is bounded pointwise in terms of `‖V^t - 1 \bar{v}^t‖`, the
gradient drift `(M₂ + M₃ ‖∇ f(\bar{x}^t)‖) (‖X^t - 1 \bar{x}^t‖ + card ι * η)`, and the
stochastic gradient noise norms `‖G^{t+1} - ∇ f(X^{t+1})‖ + ‖G^t - ∇ f(X^t)‖`. -/
theorem norm_dnsgdTrajectory_v_consensus_succ_le [CompleteSpace E]
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ} (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ] (gradF : ι → E → Ξ → E) (x₀ : E)
    {η : ℝ} (hη : 0 ≤ η) (hL₁η : L₁ * η ≤ 1) (K_hat K b : ℕ)
    (hρ_le : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      1 / (1 + (Fintype.card ι : ℝ) * η * L₁))
    (ξ : ℕ → ι → Fin b → Ξ) (t : ℕ) :
    let X₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).1
    let V₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.1
    let G₀ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ t).2.2
    let X₁ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).1
    let V₁ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).2.1
    let G₁ := (dnsgdTrajectory W hW gradF x₀ η K_hat K b ξ (t + 1)).2.2
    let xbar₀ := TauCeti.finiteMean ℝ X₀
    let vbar₀ := TauCeti.finiteMean ℝ V₀
    let vbar₁ := TauCeti.finiteMean ℝ V₁
    let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
    let Lf := L₀ + L₁ * ζ
    let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
    let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
    ‖V₁ - WithLp.toLp 2 (fun _ ↦ vbar₁)‖ ≤
      ρ * (‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ +
        (M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) *
          (‖X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀)‖ + (Fintype.card ι : ℝ) * η) +
        ‖G₁ - gradVec f X₁‖ + ‖G₀ - gradVec f X₀‖) := by
  intro X₀ V₀ G₀ X₁ V₁ G₁ xbar₀ vbar₀ vbar₁ ρ Lf M₂ M₃
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  let Z := V₀ + G₁ - G₀
  have hV₁ : V₁ = Matrix.accGossip W hW Z K := rfl
  have hmeanV₁ : vbar₁ = TauCeti.finiteMean ℝ Z :=
    finiteMean_accGossip_of_networkMixing G hW Z K
  have hcontract := norm_accGossip_sub_mean_le_of_networkMixing G hW Z K
  have hZ_split : Z - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ Z) =
      (V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)) +
        ((G₁ - G₀) - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (G₁ - G₀))) := by
    ext i
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [Z, vbar₀, PiLp.sub_apply, PiLp.add_apply,
      TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      smul_add, smul_sub]
    abel
  have hZ_bd : ‖Z - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ Z)‖ ≤
      ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ +
        (M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) *
          (‖X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀)‖ + (Fintype.card ι : ℝ) * η) +
        ‖G₁ - gradVec f X₁‖ + ‖G₀ - gradVec f X₀‖ := by
    rw [hZ_split]
    have hcenter := norm_sub_finiteMean_le (G₁ - G₀)
    have hG_split : G₁ - G₀ =
        (gradVec f X₁ - gradVec f X₀) + ((G₁ - gradVec f X₁) - (G₀ - gradVec f X₀)) := by
      abel
    have hG_tri : ‖G₁ - G₀‖ ≤
        ‖gradVec f X₁ - gradVec f X₀‖ + ‖G₁ - gradVec f X₁‖ + ‖G₀ - gradVec f X₀‖ := by
      calc ‖G₁ - G₀‖
          = ‖(gradVec f X₁ - gradVec f X₀) + ((G₁ - gradVec f X₁) - (G₀ - gradVec f X₀))‖ := by
            rw [hG_split]
        _ ≤ ‖gradVec f X₁ - gradVec f X₀‖ +
              ‖(G₁ - gradVec f X₁) - (G₀ - gradVec f X₀)‖ := norm_add_le _ _
        _ ≤ ‖gradVec f X₁ - gradVec f X₀‖ + ‖G₁ - gradVec f X₁‖ + ‖G₀ - gradVec f X₀‖ := by
            linarith [norm_sub_le (G₁ - gradVec f X₁) (G₀ - gradVec f X₀)]
    have hdrift := norm_gradVec_sub_le_of_localL0L1Smooth G hW hf (ζ := ζ) gradF x₀
      hη hL₁η K_hat K b hρ_le ξ t
    calc ‖(V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)) +
            ((G₁ - G₀) - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (G₁ - G₀)))‖
        ≤ ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ +
            ‖(G₁ - G₀) - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (G₁ - G₀))‖ :=
          norm_add_le _ _
      _ ≤ ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ + ‖G₁ - G₀‖ := by linarith [hcenter]
      _ ≤ ‖V₀ - WithLp.toLp 2 (fun _ ↦ vbar₀)‖ +
            (M₂ + M₃ * ‖gradient (globalObj f) xbar₀‖) *
              (‖X₀ - WithLp.toLp 2 (fun _ ↦ xbar₀)‖ + (Fintype.card ι : ℝ) * η) +
            ‖G₁ - gradVec f X₁‖ + ‖G₀ - gradVec f X₀‖ := by linarith [hG_tri, hdrift]
  change ‖V₁ - WithLp.toLp 2 (fun _ ↦ vbar₁)‖ ≤ _
  rw [hV₁, hmeanV₁]
  exact hcontract.trans (mul_le_mul_of_nonneg_left hZ_bd hρ_nn)

end DeterministicInvariants

end Papers.arxiv_2509_08726
