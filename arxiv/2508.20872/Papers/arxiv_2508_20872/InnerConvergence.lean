module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meggie Marschner, Mathias Staudigl,
   "Tikhonov regularized exterior penalty methods for hierarchical variational inequalities",
   arXiv:2508.20872, https://arxiv.org/abs/2508.20872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20872.Algorithm

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inner-Loop Convergence of the `IKM` Double-Loop Method

Formalization of Section 4.1 of Marschner and Staudigl (`arXiv:2508.20872`):

Under bounded relaxation parameters $0 < \underline{\theta} \le \theta_k \le 1$, monotone
inertial parameters $0 \le \tau_{k-1} \le \tau_k \le \bar{\tau} < 1$, step sizes ensuring
uniform Lyapunov contraction $2 q_k^2 \le \bar{q} < 1$ (so
$Q_k = 1 - \theta_k + 2 \theta_k q_k^2 \le \bar{Q} < 1$), parameter inequality
`\label{ass:parameterineq}`, and square-summable perturbations
$(\theta_k \delta_k)_k \in \ell^2_+(\mathbb{N})$, the Lyapunov sequence
$$V_k = \|v^k - \bar{u}\|^2 - \tau_{k-1}\|v^{k-1} - \bar{u}\|^2 +
\lambda_{k-1}(1 - \tau_{k-1})\|v^k - v^{k-1}\|^2$$
satisfies $V_{k+1} \le Q_k V_k + 2\theta_k \|\delta_k\|^2$, yielding
$\sum_{k=0}^\infty \|v^k - \bar{u}_{\alpha,\beta}(w)\|^2 < \infty$ and strong convergence
$(z^k, v^k) \to (\bar{u}_{\alpha,\beta}(w), \bar{u}_{\alpha,\beta}(w))$.

## Main declarations

- `Papers.arxiv_2508_20872.ikmQ`, `Papers.arxiv_2508_20872.ikmPerturbEnergy`,
  `Papers.arxiv_2508_20872.ikmLambda`, `Papers.arxiv_2508_20872.ikmParamIneq`,
  `Papers.arxiv_2508_20872.ikmLyapunov`.
- `Papers.arxiv_2508_20872.ikmLyapunov_succ_le`: one-step Lyapunov descent inequality
  $V_{k+1} \le Q_k V_k + E(\delta_k)$.
- `Papers.arxiv_2508_20872.summable_ikmV_sub_auxSol_sq`: square-summability of
  $\|v^k - \bar{u}_{\alpha,\beta}(w)\|^2$.
- `Papers.arxiv_2508_20872.tendsto_ikmV_and_ikmZ_of_inexact`,
  `Papers.arxiv_2508_20872.tendsto_ikmV_and_ikmZ_of_exact`: strong convergence of $(z^k, v^k)$
  to $\bar{u}_{\alpha,\beta}(w)$.

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.20872`, Section 4.1):
- `\label{ass:parameterineq}`, `\label{eq:parameterineq}`: `ikmParamIneq`.
- `\label{th:MainInexact}`: `ikmLyapunov`, `ikmLyapunov_succ_le`, `summable_ikmV_sub_auxSol_sq`,
  `tendsto_ikmV_and_ikmZ_of_inexact`, `tendsto_ikmV_and_ikmZ_of_exact`.

## Formalization Notes

- In `\label{th:MainInexact}`, $Q_k = 1 - \theta_k + 2\theta_k q_k^2 < 1$ requires $2q_k^2 < 1$
  bounded uniformly away from $1$ (together with $\underline{\theta} > 0$ and $\bar{\tau} < 1$);
  when $L_{\alpha,\beta} \ge \sqrt{2}\alpha$, we have $q_k^2 \ge \frac{1}{2}$ for all $\gamma_k$,
  and without a uniform contraction bound $Q_k \le \bar{Q} < 1$, inner iterates need not converge
  to $\bar{u}_{\alpha,\beta}(w)$.
-/

@[expose] public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_20872

section InnerLoopConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-loop Lyapunov contraction factor
$Q_k = 1 - \theta_k + 2 \theta_k q_k(\alpha, \beta)^2$. -/
noncomputable def ikmQ (α : ℝ) (L_F L_G : ℝ≥0) (β : ℝ) (γ θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - θ k + 2 * θ k * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2

/-- Definitional unfolding of `ikmQ`. -/
theorem ikmQ_def (α : ℝ) (L_F L_G : ℝ≥0) (β : ℝ) (γ θ : ℕ → ℝ) (k : ℕ) :
    ikmQ α L_F L_G β γ θ k =
      1 - θ k + 2 * θ k * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 := rfl

/-- Nonnegativity of `ikmQ` whenever $0 \le \theta_k \le 1$. -/
theorem ikmQ_nonneg (α : ℝ) (L_F L_G : ℝ≥0) (β : ℝ) (γ θ : ℕ → ℝ) {k : ℕ}
    (hθ₀ : 0 ≤ θ k) (hθ₁ : θ k ≤ 1) :
    0 ≤ ikmQ α L_F L_G β γ θ k := by
  dsimp only [ikmQ]
  have h1 : 0 ≤ 1 - θ k := sub_nonneg.mpr hθ₁
  have h2 : 0 ≤ 2 * θ k * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 := by
    positivity
  linarith

/-- Uniform upper bound $Q_k \le 1 - \underline{\theta}(1 - \bar{q}) < 1$ when
$0 < \underline{\theta} \le \theta_k$ and $2 q_k^2 \le \bar{q} < 1$. -/
theorem ikmQ_le_of_contraction_sq_le (α : ℝ) (L_F L_G : ℝ≥0) (β : ℝ) (γ θ : ℕ → ℝ)
    {θ_low q_bar : ℝ} (hq_lt : q_bar < 1) {k : ℕ} (hθ_low : θ_low ≤ θ k) (hθ_pos : 0 < θ k)
    (hq_le : 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ q_bar) :
    ikmQ α L_F L_G β γ θ k ≤ 1 - θ_low * (1 - q_bar) := by
  dsimp only [ikmQ]
  have h1 : 2 * θ k * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ θ k * q_bar := by
    have heq : 2 * θ k * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 =
        θ k * (2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hq_le hθ_pos.le
  have h2 : θ_low * (1 - q_bar) ≤ θ k * (1 - q_bar) :=
    mul_le_mul_of_nonneg_right hθ_low (sub_pos.mpr hq_lt).le
  linarith

/-- Perturbation energy $E(\delta_k) = 2 \theta_k \|\delta_k\|^2$. -/
noncomputable def ikmPerturbEnergy (θ : ℕ → ℝ) (δ : ℕ → H) (k : ℕ) : ℝ :=
  2 * θ k * ‖δ k‖ ^ 2

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `ikmPerturbEnergy`. -/
theorem ikmPerturbEnergy_def (θ : ℕ → ℝ) (δ : ℕ → H) (k : ℕ) :
    ikmPerturbEnergy θ δ k = 2 * θ k * ‖δ k‖ ^ 2 := rfl

omit [InnerProductSpace ℝ H] in
/-- Nonnegativity of `ikmPerturbEnergy` whenever $0 \le \theta_k$. -/
theorem ikmPerturbEnergy_nonneg (θ : ℕ → ℝ) (δ : ℕ → H) {k : ℕ} (hθ : 0 ≤ θ k) :
    0 ≤ ikmPerturbEnergy θ δ k := by
  dsimp only [ikmPerturbEnergy]
  positivity

/-- Summability of `ikmPerturbEnergy` from $(\theta_k \delta_k)_k \in \ell^2_+(\mathbb{N})$ and a
positive lower bound $0 < \underline{\theta} \le \theta_k$. -/
theorem summable_ikmPerturbEnergy {θ : ℕ → ℝ} {δ : ℕ → H} {θ_low : ℝ} (hθ_pos : 0 < θ_low)
    (hθ_low : ∀ k, θ_low ≤ θ k) (hδ_sum : Summable (fun k ↦ ‖θ k • δ k‖ ^ 2)) :
    Summable (ikmPerturbEnergy θ δ) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ ikmPerturbEnergy_nonneg θ δ (hθ_pos.le.trans (hθ_low k))) (fun k ↦ ?_)
    (hδ_sum.mul_left (2 / θ_low))
  dsimp only [ikmPerturbEnergy]
  have hθk : 0 < θ k := hθ_pos.trans_le (hθ_low k)
  rw [norm_smul, Real.norm_of_nonneg hθk.le, mul_pow]
  have hle : θ_low * (θ k * ‖δ k‖ ^ 2) ≤ θ k * (θ k * ‖δ k‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (hθ_low k) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ_pos]
  linarith

/-- Relaxation multiplier $\lambda_k = \frac{1 - \theta_k}{\theta_k}$. -/
noncomputable def ikmLambda (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - θ k) / θ k

/-- Definitional unfolding of `ikmLambda`. -/
theorem ikmLambda_def (θ : ℕ → ℝ) (k : ℕ) :
    ikmLambda θ k = (1 - θ k) / θ k := rfl

/-- Parameter inequality expression from Assumption `\ref{ass:parameterineq}`:
$Q_k \tau_k (1 + \tau_k) + \lambda_k \tau_k (1 - \tau_k) - Q_k \lambda_{k-1} (1 - \tau_{k-1})$. -/
noncomputable def ikmParamIneq (α : ℝ) (L_F L_G : ℝ≥0) (β : ℝ) (γ τ θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ikmQ α L_F L_G β γ θ k * τ k * (1 + τ k) + ikmLambda θ k * τ k * (1 - τ k) -
    ikmQ α L_F L_G β γ θ k * ikmLambda θ (k - 1) * (1 - τ (k - 1))

/-- Definitional unfolding of `ikmParamIneq`. -/
theorem ikmParamIneq_def (α : ℝ) (L_F L_G : ℝ≥0) (β : ℝ) (γ τ θ : ℕ → ℝ) (k : ℕ) :
    ikmParamIneq α L_F L_G β γ τ θ k =
      ikmQ α L_F L_G β γ θ k * τ k * (1 + τ k) + ikmLambda θ k * τ k * (1 - τ k) -
        ikmQ α L_F L_G β γ θ k * ikmLambda θ (k - 1) * (1 - τ (k - 1)) := rfl

/-- Inner-loop Lyapunov functional for $k \ge 1$:
$V_k = \|v^k - \bar{u}\|^2 - \tau_{k-1}\|v^{k-1} - \bar{u}\|^2 +
\lambda_{k-1}(1 - \tau_{k-1})\|v^k - v^{k-1}\|^2$. -/
noncomputable def ikmLyapunov (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) : ℝ :=
  ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2 -
    τ (k - 1) * ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1) - auxSol A F G α β w‖ ^ 2 +
    ikmLambda θ (k - 1) * (1 - τ (k - 1)) *
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1)‖ ^ 2

/-- Definitional unfolding of `ikmLyapunov`. -/
theorem ikmLyapunov_def (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) :
    ikmLyapunov A F G α β w γ τ θ δ v₀ v₁ k =
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2 -
        τ (k - 1) * ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1) - auxSol A F G α β w‖ ^ 2 +
        ikmLambda θ (k - 1) * (1 - τ (k - 1)) *
          ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k -
            ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1)‖ ^ 2 := rfl

/-- Lower bound $V_k \ge \|v^k - \bar{u}\|^2 - \bar{\tau}\|v^{k-1} - \bar{u}\|^2$ for $k \ge 1$
when $\theta_{k-1} \in (0, 1]$ and $\tau_{k-1} \le \bar{\tau} \le 1$. -/
theorem norm_sub_sq_sub_le_ikmLyapunov (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) {k : ℕ}
    (hθ₀ : 0 < θ (k - 1)) (hθ₁ : θ (k - 1) ≤ 1)
    {τ_high : ℝ} (hτ_le : τ (k - 1) ≤ τ_high) (hτ_one : τ (k - 1) ≤ 1) :
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2 -
        τ_high * ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1) - auxSol A F G α β w‖ ^ 2 ≤
      ikmLyapunov A F G α β w γ τ θ δ v₀ v₁ k := by
  dsimp only [ikmLyapunov, ikmLambda]
  have hlam_nn : 0 ≤ (1 - θ (k - 1)) / θ (k - 1) :=
    div_nonneg (sub_nonneg.mpr hθ₁) hθ₀.le
  have hdiff_nn : 0 ≤ ((1 - θ (k - 1)) / θ (k - 1)) * (1 - τ (k - 1)) *
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1)‖ ^ 2 := by
    have h1 : 0 ≤ 1 - τ (k - 1) := sub_nonneg.mpr hτ_one
    positivity
  have htau_mul : τ (k - 1) *
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1) - auxSol A F G α β w‖ ^ 2 ≤
      τ_high * ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1) - auxSol A F G α β w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτ_le (sq_nonneg _)
  linarith

/-- **One-step Lyapunov descent inequality** (`root.tex` Section 4.1):
$V_{k+1} \le Q_k V_k + E(\delta_k)$ for all $k \ge 1$ whenever $Q_k \le 1$. -/
theorem ikmLyapunov_succ_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ} (hk : 1 ≤ k)
    (hθ_pos : 0 < θ k) (hθ_le : θ k ≤ 1)
    (hτ_nn : 0 ≤ τ k) (hτ_mono : τ (k - 1) ≤ τ k) (hγ_pos : 0 < γ k)
    (hQ_le : ikmQ α L_F L_G β γ θ k ≤ 1)
    (hparam : ikmParamIneq α L_F L_G β γ τ θ k ≤ 0) :
    ikmLyapunov A F G α β w γ τ θ δ v₀ v₁ (k + 1) ≤
      ikmQ α L_F L_G β γ θ k * ikmLyapunov A F G α β w γ τ θ δ v₀ v₁ k +
        ikmPerturbEnergy θ δ k := by
  set v : ℕ → H := ikmV A F G α β w γ τ θ δ v₀ v₁
  set z : ℕ → H := ikmZ A F G α β w γ τ θ δ v₀ v₁
  set u_bar : H := auxSol A F G α β w
  set q_k : ℝ := fbContractionRate α (tikhonovLip L_F L_G α β) (γ k)
  set Q_k : ℝ := ikmQ α L_F L_G β γ θ k
  set lam_k : ℝ := ikmLambda θ k
  set T_tilde : H := fbStep A F G α β (γ k) w (z k) + δ k
  have hv_succ : v (k + 1) - u_bar = (z k - u_bar) + (-θ k) • (z k - T_tilde) := by
    dsimp only [v, z, T_tilde]
    rw [ikmV_succ_eq_of_one_le A F G α β w γ τ θ δ v₀ v₁ hk, neg_smul, sub_smul, one_smul, smul_sub]
    abel
  have hstep1 : ‖v (k + 1) - u_bar‖ ^ 2 =
      (1 - θ k) * ‖z k - u_bar‖ ^ 2 - θ k * (1 - θ k) * ‖z k - T_tilde‖ ^ 2 +
        θ k * ‖T_tilde - u_bar‖ ^ 2 := by
    rw [hv_succ, norm_add_smul_sq]
    have hrew : (z k - u_bar) - (z k - T_tilde) = T_tilde - u_bar := by abel
    rw [hrew]
    ring
  have hz_eq : z k - u_bar = (v k - u_bar) + τ k • (v k - v (k - 1)) := by
    dsimp only [v, z]
    rw [ikmZ_eq_of_one_le A F G α β w γ τ θ δ v₀ v₁ hk]
    abel
  have hstep2 : ‖z k - u_bar‖ ^ 2 =
      (1 + τ k) * ‖v k - u_bar‖ ^ 2 + τ k * (1 + τ k) * ‖v k - v (k - 1)‖ ^ 2 -
        τ k * ‖v (k - 1) - u_bar‖ ^ 2 := by
    rw [hz_eq, norm_add_smul_sq]
    have hrew : (v k - u_bar) - (v k - v (k - 1)) = v (k - 1) - u_bar := by abel
    rw [hrew]
  have hstep3 : θ k * ‖T_tilde - u_bar‖ ^ 2 ≤
      2 * θ k * q_k ^ 2 * ‖z k - u_bar‖ ^ 2 + 2 * θ k * ‖δ k‖ ^ 2 := by
    have hyoung := (norm_add_sq_bounds (fbStep A F G α β (γ k) w (z k) - u_bar) (δ k)
      zero_lt_one).2
    have hrew : (fbStep A F G α β (γ k) w (z k) - u_bar) + δ k = T_tilde - u_bar := by
      dsimp only [T_tilde]; abel
    rw [hrew] at hyoung
    have hcontr : ‖fbStep A F G α β (γ k) w (z k) - u_bar‖ ≤ q_k * ‖z k - u_bar‖ := by
      have hfix : fbStep A F G α β (γ k) w u_bar = u_bar :=
        fbStep_auxSol_eq hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ_pos w
      dsimp only [u_bar, q_k, z] at hfix ⊢
      conv_lhs => rw [← hfix]
      exact norm_fbStep_sub_le hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ_pos w _ _
    have hcontr_sq : ‖fbStep A F G α β (γ k) w (z k) - u_bar‖ ^ 2 ≤
        q_k ^ 2 * ‖z k - u_bar‖ ^ 2 := by
      have h0 := norm_nonneg (fbStep A F G α β (γ k) w (z k) - u_bar)
      have hq0 : 0 ≤ q_k := Real.sqrt_nonneg _
      nlinarith
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    have h2div : (1 + 1 / (1 : ℝ)) = 2 := by norm_num
    rw [h2, h2div] at hyoung
    have hbound1 : ‖T_tilde - u_bar‖ ^ 2 ≤ 2 * q_k ^ 2 * ‖z k - u_bar‖ ^ 2 + 2 * ‖δ k‖ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound1 hθ_pos.le
    linarith
  have hres_norm : ‖v (k + 1) - z k‖ ^ 2 = θ k ^ 2 * ‖z k - T_tilde‖ ^ 2 := by
    have hdiff := ikmV_succ_sub_ikmZ_eq A F G α β w γ τ θ δ v₀ v₁ hk
    have hrew : v (k + 1) - z k = (-θ k) • (z k - T_tilde) := by
      dsimp only [v, z, T_tilde] at hdiff ⊢
      rw [hdiff, neg_smul, ← smul_neg]
      congr 1
      abel
    rw [hrew, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hstep4 : -(θ k * (1 - θ k) * ‖z k - T_tilde‖ ^ 2) ≤
      -(lam_k * (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2) +
        lam_k * τ k * (1 - τ k) * ‖v k - v (k - 1)‖ ^ 2 := by
    have hvz : v (k + 1) - z k = (v (k + 1) - v k) + (-τ k) • (v k - v (k - 1)) := by
      dsimp only [v, z]
      rw [ikmZ_eq_of_one_le A F G α β w γ τ θ δ v₀ v₁ hk, neg_smul]
      abel
    have hexp : ‖v (k + 1) - z k‖ ^ 2 =
        (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 - τ k * (1 - τ k) * ‖v k - v (k - 1)‖ ^ 2 +
          τ k * ‖(v (k + 1) - v k) - (v k - v (k - 1))‖ ^ 2 := by
      rw [hvz, norm_add_smul_sq]
      ring
    have hrem_nn : 0 ≤ τ k * ‖(v (k + 1) - v k) - (v k - v (k - 1))‖ ^ 2 :=
      mul_nonneg hτ_nn (sq_nonneg _)
    have hvz_ge : (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 - τ k * (1 - τ k) * ‖v k - v (k - 1)‖ ^ 2 ≤
        ‖v (k + 1) - z k‖ ^ 2 := by linarith
    have hlam_nn : 0 ≤ lam_k := div_nonneg (sub_nonneg.mpr hθ_le) hθ_pos.le
    have hmul := mul_le_mul_of_nonneg_left hvz_ge hlam_nn
    have hlam_eq : lam_k * ‖v (k + 1) - z k‖ ^ 2 = θ k * (1 - θ k) * ‖z k - T_tilde‖ ^ 2 := by
      rw [hres_norm]
      dsimp only [lam_k, ikmLambda]
      field_simp [hθ_pos.ne']
    linarith
  have hQ_nn : 0 ≤ Q_k := ikmQ_nonneg α L_F L_G β γ θ hθ_pos.le hθ_le
  have hQ_comb : (1 - θ k) * ‖z k - u_bar‖ ^ 2 + 2 * θ k * q_k ^ 2 * ‖z k - u_bar‖ ^ 2 =
      Q_k * ‖z k - u_bar‖ ^ 2 := by
    dsimp only [Q_k, ikmQ, q_k]
    ring
  have hQ_sub : Q_k * ‖z k - u_bar‖ ^ 2 =
      Q_k * (1 + τ k) * ‖v k - u_bar‖ ^ 2 +
        Q_k * τ k * (1 + τ k) * ‖v k - v (k - 1)‖ ^ 2 -
        Q_k * τ k * ‖v (k - 1) - u_bar‖ ^ 2 := by
    rw [hstep2]
    ring
  have hcomb : ‖v (k + 1) - u_bar‖ ^ 2 + lam_k * (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 ≤
      Q_k * (1 + τ k) * ‖v k - u_bar‖ ^ 2 - Q_k * τ k * ‖v (k - 1) - u_bar‖ ^ 2 +
        (Q_k * τ k * (1 + τ k) + lam_k * τ k * (1 - τ k)) * ‖v k - v (k - 1)‖ ^ 2 +
        2 * θ k * ‖δ k‖ ^ 2 := by
    linarith
  have hcoef1 : Q_k * (1 + τ k) - τ k ≤ Q_k := by nlinarith
  have hcoef2 : -(Q_k * τ k) ≤ -(Q_k * τ (k - 1)) := by nlinarith
  have hcoef3 : Q_k * τ k * (1 + τ k) + lam_k * τ k * (1 - τ k) ≤
      Q_k * ikmLambda θ (k - 1) * (1 - τ (k - 1)) := by
    have hp : Q_k * τ k * (1 + τ k) + lam_k * τ k * (1 - τ k) -
        Q_k * ikmLambda θ (k - 1) * (1 - τ (k - 1)) ≤ 0 := hparam
    linarith
  have hterm1 : (Q_k * (1 + τ k) - τ k) * ‖v k - u_bar‖ ^ 2 ≤ Q_k * ‖v k - u_bar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg _)
  have hterm2 : -(Q_k * τ k) * ‖v (k - 1) - u_bar‖ ^ 2 ≤
      -(Q_k * τ (k - 1)) * ‖v (k - 1) - u_bar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg _)
  have hterm3 : (Q_k * τ k * (1 + τ k) + lam_k * τ k * (1 - τ k)) * ‖v k - v (k - 1)‖ ^ 2 ≤
      (Q_k * ikmLambda θ (k - 1) * (1 - τ (k - 1))) * ‖v k - v (k - 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef3 (sq_nonneg _)
  dsimp only [ikmLyapunov, ikmPerturbEnergy]
  change ‖v (k + 1) - u_bar‖ ^ 2 - τ k * ‖v k - u_bar‖ ^ 2 +
      lam_k * (1 - τ k) * ‖v (k + 1) - v k‖ ^ 2 ≤
    Q_k * (‖v k - u_bar‖ ^ 2 - τ (k - 1) * ‖v (k - 1) - u_bar‖ ^ 2 +
      ikmLambda θ (k - 1) * (1 - τ (k - 1)) * ‖v k - v (k - 1)‖ ^ 2) +
    2 * θ k * ‖δ k‖ ^ 2
  linarith

/-- **Inner-loop square-summability (`\label{th:MainInexact}`, part 1)**: under uniform Lyapunov
contraction ($2 q_k^2 \le \bar{q} < 1$), $0 < \underline{\theta} \le \theta_k \le 1$,
$0 \le \tau_{k-1} \le \tau_k \le \bar{\tau} < 1$, Assumption `\label{ass:parameterineq}`, and
$(\theta_k \delta_k)_k \in \ell^2_+(\mathbb{N})$, the squared residual norm series
$\sum_{k=0}^\infty \|v^k - \bar{u}_{\alpha,\beta}(w)\|^2$ is summable. -/
theorem summable_ikmV_sub_auxSol_sq [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} {δ : ℕ → H} (v₀ v₁ : H)
    {θ_low : ℝ} (hθ_low_pos : 0 < θ_low) (hθ_low : ∀ k, θ_low ≤ θ k) (hθ_le : ∀ k, θ k ≤ 1)
    {τ_high : ℝ} (hτ_nn : ∀ k, 0 ≤ τ k) (hτ_mono : Monotone τ)
    (hτ_high : ∀ k, τ k ≤ τ_high) (hτ_lt : τ_high < 1)
    (hγ_pos : ∀ k, 0 < γ k)
    {q_bar : ℝ} (hq_lt : q_bar < 1)
    (hq_le : ∀ k, 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ q_bar)
    (hparam : ∀ k, 1 ≤ k → ikmParamIneq α L_F L_G β γ τ θ k ≤ 0)
    (hδ_sum : Summable (fun k ↦ ‖θ k • δ k‖ ^ 2)) :
    Summable (fun k ↦ ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2) := by
  let V : ℕ → ℝ := ikmLyapunov A F G α β w γ τ θ δ v₀ v₁
  let Q : ℕ → ℝ := ikmQ α L_F L_G β γ θ
  let E : ℕ → ℝ := ikmPerturbEnergy θ δ
  let Q_bar : ℝ := 1 - θ_low * (1 - q_bar)
  have hQ_bar_lt : Q_bar < 1 := by
    have h1 : 0 < θ_low * (1 - q_bar) := mul_pos hθ_low_pos (sub_pos.mpr hq_lt)
    linarith
  have hQ_nn : ∀ k, 0 ≤ Q k := fun k ↦
    ikmQ_nonneg α L_F L_G β γ θ (hθ_low_pos.le.trans (hθ_low k)) (hθ_le k)
  have hQ_le : ∀ k, Q k ≤ Q_bar := fun k ↦
    ikmQ_le_of_contraction_sq_le α L_F L_G β γ θ hq_lt (hθ_low k)
      (hθ_low_pos.trans_le (hθ_low k)) (hq_le k)
  have hE_nn : ∀ k, 0 ≤ E k := fun k ↦
    ikmPerturbEnergy_nonneg θ δ (hθ_low_pos.le.trans (hθ_low k))
  have hE_sum : Summable E := summable_ikmPerturbEnergy hθ_low_pos hθ_low hδ_sum
  have hV_rec : ∀ k : ℕ, V (k + 2) ≤ Q (k + 1) * V (k + 1) + E (k + 1) := fun k ↦
    ikmLyapunov_succ_le hA hF_mono hF_lip hG_mono hG_lip hα hβ w (Nat.succ_pos k)
      (hθ_low_pos.trans_le (hθ_low (k + 1))) (hθ_le (k + 1)) (hτ_nn (k + 1))
      (hτ_mono (Nat.sub_le (k + 1) 1)) (hγ_pos (k + 1))
      ((hQ_le (k + 1)).trans hQ_bar_lt.le) (hparam (k + 1) (Nat.succ_pos k))
  have hV_shift_sum : Summable (fun k ↦ max (V (k + 1)) 0) :=
    summable_posPart_of_le_mul_add (fun k ↦ hQ_nn (k + 1)) (fun k ↦ hQ_le (k + 1)) hQ_bar_lt
      (fun k ↦ hE_nn (k + 1)) ((summable_nat_add_iff 1).mpr hE_sum) hV_rec
  let C : ℕ → ℝ := fun k ↦ if k = 0 then 0 else V k
  have hC_sum : Summable (fun k ↦ max (C k) 0) := by
    rw [← summable_nat_add_iff 1]
    exact hV_shift_sum.congr fun k ↦ by simp [C]
  have hτ_high_nn : 0 ≤ τ_high := (hτ_nn 0).trans (hτ_high 0)
  have hw_rec : ∀ k : ℕ,
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β w‖ ^ 2 -
        τ_high * ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2 ≤ C (k + 1) := by
    intro k
    simpa [C, V] using norm_sub_sq_sub_le_ikmLyapunov A F G α β w γ τ θ δ v₀ v₁ (k := k + 1)
      (hθ_low_pos.trans_le (hθ_low k)) (hθ_le k) (hτ_high k) ((hτ_high k).trans hτ_lt.le)
  exact summable_of_sub_smul_le hτ_high_nn hτ_lt (fun _ ↦ sq_nonneg _) hw_rec hC_sum

/-- **Strong convergence of the inexact `IKM` inner loop**: under the
assumptions of `summable_ikmV_sub_auxSol_sq`, both $v^k \to \bar{u}_{\alpha,\beta}(w)$ and
$z^k \to \bar{u}_{\alpha,\beta}(w)$ strongly in $H$, and
$\sum_{k=0}^\infty \|v^k - \bar{u}_{\alpha,\beta}(w)\|^2 < \infty$. -/
theorem tendsto_ikmV_and_ikmZ_of_inexact [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} {δ : ℕ → H} (v₀ v₁ : H)
    {θ_low : ℝ} (hθ_low_pos : 0 < θ_low) (hθ_low : ∀ k, θ_low ≤ θ k) (hθ_le : ∀ k, θ k ≤ 1)
    {τ_high : ℝ} (hτ_nn : ∀ k, 0 ≤ τ k) (hτ_mono : Monotone τ)
    (hτ_high : ∀ k, τ k ≤ τ_high) (hτ_lt : τ_high < 1)
    (hγ_pos : ∀ k, 0 < γ k)
    {q_bar : ℝ} (hq_lt : q_bar < 1)
    (hq_le : ∀ k, 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ q_bar)
    (hparam : ∀ k, 1 ≤ k → ikmParamIneq α L_F L_G β γ τ θ k ≤ 0)
    (hδ_sum : Summable (fun k ↦ ‖θ k • δ k‖ ^ 2)) :
    Summable (fun k ↦ ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2) ∧
      Tendsto (ikmV A F G α β w γ τ θ δ v₀ v₁) atTop (𝓝 (auxSol A F G α β w)) ∧
      Tendsto (ikmZ A F G α β w γ τ θ δ v₀ v₁) atTop (𝓝 (auxSol A F G α β w)) := by
  have hsum := summable_ikmV_sub_auxSol_sq hA hF_mono hF_lip hG_mono hG_lip hα hβ w v₀ v₁
    hθ_low_pos hθ_low hθ_le hτ_nn hτ_mono hτ_high hτ_lt hγ_pos hq_lt hq_le hparam hδ_sum
  have hv_sq_zero :
      Tendsto (fun k ↦ ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ^ 2)
        atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hv_norm_zero :
      Tendsto (fun k ↦ ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖)
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hv_sq_zero
  have hv_lim : Tendsto (ikmV A F G α β w γ τ θ δ v₀ v₁) atTop (𝓝 (auxSol A F G α β w)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hv_norm_zero
  have hz_lim : Tendsto (ikmZ A F G α β w γ τ θ δ v₀ v₁) atTop (𝓝 (auxSol A F G α β w)) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    have hv_shift :
        Tendsto (fun k ↦ ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β w‖)
          atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hv_norm_zero
    have hbound_lim :
        Tendsto (fun k ↦
          2 * ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β w‖ +
            ‖ikmV A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖) atTop (𝓝 0) := by
      simpa using (hv_shift.const_mul 2).add hv_norm_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [ikmZ_succ]
    set u_bar := auxSol A F G α β w
    set vk := ikmV A F G α β w γ τ θ δ v₀ v₁ k
    set vk1 := ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1)
    have hrew : (vk1 + τ (k + 1) • (vk1 - vk)) - u_bar =
        (vk1 - u_bar) + τ (k + 1) • ((vk1 - u_bar) - (vk - u_bar)) := by
      rw [sub_sub_sub_cancel_right]
      abel
    have htau1 : ‖τ (k + 1) • ((vk1 - u_bar) - (vk - u_bar))‖ ≤
        ‖vk1 - u_bar‖ + ‖vk - u_bar‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hτ_nn (k + 1))]
      have htau_le_one : τ (k + 1) ≤ 1 := (hτ_high (k + 1)).trans hτ_lt.le
      calc τ (k + 1) * ‖(vk1 - u_bar) - (vk - u_bar)‖
          ≤ 1 * ‖(vk1 - u_bar) - (vk - u_bar)‖ :=
            mul_le_mul_of_nonneg_right htau_le_one (norm_nonneg _)
        _ = ‖(vk1 - u_bar) - (vk - u_bar)‖ := one_mul _
        _ ≤ ‖vk1 - u_bar‖ + ‖vk - u_bar‖ := norm_sub_le _ _
    rw [hrew]
    calc ‖(vk1 - u_bar) + τ (k + 1) • ((vk1 - u_bar) - (vk - u_bar))‖
        ≤ ‖vk1 - u_bar‖ + ‖τ (k + 1) • ((vk1 - u_bar) - (vk - u_bar))‖ := norm_add_le _ _
      _ ≤ ‖vk1 - u_bar‖ + (‖vk1 - u_bar‖ + ‖vk - u_bar‖) := add_le_add le_rfl htau1
      _ = 2 * ‖vk1 - u_bar‖ + ‖vk - u_bar‖ := by ring
  exact ⟨hsum, hv_lim, hz_lim⟩

/-- Exact inner-loop specialization of `tendsto_ikmV_and_ikmZ_of_inexact` ($\delta_k \equiv 0$). -/
theorem tendsto_ikmV_and_ikmZ_of_exact [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} (v₀ v₁ : H)
    {θ_low : ℝ} (hθ_low_pos : 0 < θ_low) (hθ_low : ∀ k, θ_low ≤ θ k) (hθ_le : ∀ k, θ k ≤ 1)
    {τ_high : ℝ} (hτ_nn : ∀ k, 0 ≤ τ k) (hτ_mono : Monotone τ)
    (hτ_high : ∀ k, τ k ≤ τ_high) (hτ_lt : τ_high < 1)
    (hγ_pos : ∀ k, 0 < γ k)
    {q_bar : ℝ} (hq_lt : q_bar < 1)
    (hq_le : ∀ k, 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ q_bar)
    (hparam : ∀ k, 1 ≤ k → ikmParamIneq α L_F L_G β γ τ θ k ≤ 0) :
    Summable (fun k ↦ ‖ikmV A F G α β w γ τ θ (fun _ ↦ 0) v₀ v₁ k - auxSol A F G α β w‖ ^ 2) ∧
      Tendsto (ikmV A F G α β w γ τ θ (fun _ ↦ 0) v₀ v₁) atTop (𝓝 (auxSol A F G α β w)) ∧
      Tendsto (ikmZ A F G α β w γ τ θ (fun _ ↦ 0) v₀ v₁) atTop (𝓝 (auxSol A F G α β w)) :=
  tendsto_ikmV_and_ikmZ_of_inexact hA hF_mono hF_lip hG_mono hG_lip hα hβ w v₀ v₁
    hθ_low_pos hθ_low hθ_le hτ_nn hτ_mono hτ_high hτ_lt hγ_pos hq_lt hq_le hparam
    (by simp)

end InnerLoopConvergence

end Papers.arxiv_2508_20872
