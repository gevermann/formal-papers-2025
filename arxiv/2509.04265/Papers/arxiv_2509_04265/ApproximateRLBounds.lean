module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Jing Liu, Weiping Ding,
   Zhongwei Shen, Isao Ishikawa, "Reinforcement-Learning-Guided Data-Driven Estimation of
   Spectral Properties of Stochastic Koopman Semigroups", arXiv:2509.04265,
   https://arxiv.org/abs/2509.04265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence and Error Bounds for DQN-SDMD and PPO-SDMD

Formalization of Sections 5.2, 5.3 and Appendices A.5, B.2, B.3, B.4, B.5 of Xu et al.
(`arXiv:2509.04265`), under standard Lean axioms:

- **Assumption 5.1 (`UniformSDMDError`)**: uniform non-expansiveness and operator-norm error
  bounds $\|\mathcal{K}_i\| \le 1$, $\|\widehat{\mathcal{K}}_i\| \le 1$, and
  $\|\mathcal{K}_i - \widehat{\mathcal{K}}_i\| \le \varepsilon_{\mathrm{sdmd}}$.
- **Appendix A.5 (`invOneSubSmul`, `norm_invOneSubSmul_le`, `linearValueWeight_eq_invOneSubSmul`)**:
  Neumann-series invertibility $(I - \gamma M)^{-1} = \sum_{n=0}^\infty (\gamma M)^n$ and
  norm bound $\|(I - \gamma M)^{-1}\| \le (1 - \gamma)^{-1}$ for $\|M\| \le 1$, $0 \le \gamma < 1$.
- **Section 5.2 & Appendices B.2–B.3 (`bellmanTarget_estimation_error`,
  `dqnSDMD_performance_bound`)**: Lemma B.1 Bellman target estimation error and Theorem 5.6
  DQN-SDMD asymptotic performance bound.
- **Section 5.3 & Appendices B.4–B.5 (`sdmd_value_estimation_error`,
  `approxPolicyIteration_limsup_bound`, `ppoSDMD_performance_bound`)**: resolvent perturbation
  identity, Lemma B.2 linear value-function estimation bound, approximate policy iteration
  limsup bound, and Theorem 5.8 PPO-SDMD asymptotic performance bound.
-/

public section

namespace Papers.arxiv_2509_04265

open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace
open Filter ProbabilityTheory

/-! ## Assumption 5.1: Uniform SDMD Operator Error -/

/-- Assumption 5.1 (Uniform SDMD operator error): on `K, K_hat : ι → R`, both exact and SDMD
operators are non-expansive (`≤ 1`) with uniform error `≤ ε_sdmd`. -/
def UniformSDMDError {ι R : Type*} [NormedAddCommGroup R] (K K_hat : ι → R) (ε_sdmd : ℝ) : Prop :=
  (∀ i, ‖K i‖ ≤ 1) ∧ (∀ i, ‖K_hat i‖ ≤ 1) ∧ (∀ i, ‖K i - K_hat i‖ ≤ ε_sdmd)

/-- Characterization of `UniformSDMDError`. -/
@[simp, grind =] theorem uniformSDMDError_iff {ι R : Type*} [NormedAddCommGroup R]
    (K K_hat : ι → R) (ε_sdmd : ℝ) :
    UniformSDMDError K K_hat ε_sdmd ↔
      (∀ i, ‖K i‖ ≤ 1) ∧ (∀ i, ‖K_hat i‖ ≤ 1) ∧ (∀ i, ‖K i - K_hat i‖ ≤ ε_sdmd) := Iff.rfl

/-- Under `UniformSDMDError`, every exact operator is non-expansive. -/
theorem UniformSDMDError.exact_norm_le {ι R : Type*} [NormedAddCommGroup R]
    {K K_hat : ι → R} {ε_sdmd : ℝ} (h : UniformSDMDError K K_hat ε_sdmd) (i : ι) : ‖K i‖ ≤ 1 :=
  h.1 i

/-- Under `UniformSDMDError`, every SDMD approximate operator is non-expansive. -/
theorem UniformSDMDError.approx_norm_le {ι R : Type*} [NormedAddCommGroup R]
    {K K_hat : ι → R} {ε_sdmd : ℝ} (h : UniformSDMDError K K_hat ε_sdmd) (i : ι) :
    ‖K_hat i‖ ≤ 1 := h.2.1 i

/-- Under `UniformSDMDError`, each operator error is bounded by `ε_sdmd`. -/
theorem UniformSDMDError.error_norm_le {ι R : Type*} [NormedAddCommGroup R]
    {K K_hat : ι → R} {ε_sdmd : ℝ} (h : UniformSDMDError K K_hat ε_sdmd) (i : ι) :
    ‖K i - K_hat i‖ ≤ ε_sdmd := h.2.2 i

/-- On a nonempty index type, `UniformSDMDError` implies `0 ≤ ε_sdmd`. -/
theorem UniformSDMDError.nonneg {ι R : Type*} [Nonempty ι] [NormedAddCommGroup R]
    {K K_hat : ι → R} {ε_sdmd : ℝ} (h : UniformSDMDError K K_hat ε_sdmd) : 0 ≤ ε_sdmd := by
  obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg (K i - K_hat i)).trans (h.error_norm_le i)

/-! ## Appendix A.5: Neumann Series Invertibility and Linear Bellman Fixed Point -/

section NeumannSeries

/-- For `0 ≤ γ` and `‖M‖ ≤ 1`, `‖γ • M‖ ≤ γ`. -/
theorem norm_smul_le_discount {R : Type*} [NormedRing R] [Module ℝ R] [IsBoundedSMul ℝ R]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {M : R} (hM : ‖M‖ ≤ 1) : ‖γ • M‖ ≤ γ :=
  (norm_smul_le γ M).trans (by
    rw [Real.norm_of_nonneg hγ₀]; simpa using mul_le_mul_of_nonneg_left hM hγ₀)

/-- For `0 ≤ γ < 1` and `‖M‖ ≤ 1`, `‖γ • M‖ < 1`. -/
theorem norm_smul_lt_one {R : Type*} [NormedRing R] [Module ℝ R] [IsBoundedSMul ℝ R]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : R} (hM : ‖M‖ ≤ 1) : ‖γ • M‖ < 1 :=
  (norm_smul_le_discount hγ₀ hM).trans_lt hγ₁

variable {R : Type*} [NormedRing R] [CompleteSpace R] [Module ℝ R] [IsBoundedSMul ℝ R]

/-- Neumann-series inverse $(1 - \gamma M)^{-1} = \sum_{n=0}^{\infty} (\gamma M)^n$. -/
@[expose] noncomputable def invOneSubSmul (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : R) (hM : ‖M‖ ≤ 1) : R := ↑(Units.oneSub (γ • M) (norm_smul_lt_one hγ₀ hγ₁ hM))⁻¹

/-- Series expansion $(1 - \gamma M)^{-1} = \sum_{n=0}^{\infty} (\gamma M)^n$. -/
theorem invOneSubSmul_eq_tsum (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : R) (hM : ‖M‖ ≤ 1) :
    invOneSubSmul γ hγ₀ hγ₁ M hM = ∑' n : ℕ, (γ • M) ^ n := rfl

/-- Right-inverse identity $(1 - \gamma M)(1 - \gamma M)^{-1} = 1$. -/
@[simp] theorem one_sub_smul_mul_invOneSubSmul (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : R) (hM : ‖M‖ ≤ 1) : (1 - γ • M) * invOneSubSmul γ hγ₀ hγ₁ M hM = 1 :=
  (Units.oneSub (γ • M) (norm_smul_lt_one hγ₀ hγ₁ hM)).val_inv

/-- Left-inverse identity $(1 - \gamma M)^{-1}(1 - \gamma M) = 1$. -/
@[simp] theorem invOneSubSmul_mul_one_sub_smul (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : R) (hM : ‖M‖ ≤ 1) : invOneSubSmul γ hγ₀ hγ₁ M hM * (1 - γ • M) = 1 :=
  (Units.oneSub (γ • M) (norm_smul_lt_one hγ₀ hγ₁ hM)).inv_val

/-- Neumann-series norm bound $\|(1 - \gamma M)^{-1}\| \le (1 - \gamma)^{-1}$. -/
theorem norm_invOneSubSmul_le (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : R) (hM : ‖M‖ ≤ 1)
    (h1 : ‖(1 : R)‖ ≤ 1 := by exact norm_one.le) : ‖invOneSubSmul γ hγ₀ hγ₁ M hM‖ ≤ (1 - γ)⁻¹ := by
  rw [invOneSubSmul_eq_tsum]
  refine tsum_of_norm_bounded (hasSum_geometric_of_lt_one hγ₀ hγ₁) fun n ↦ ?_
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih (norm_smul_le_discount hγ₀ hM) (norm_nonneg _) (pow_nonneg hγ₀ n))

/-- Ring-element linear Bellman fixed-point solution (Appendix A.5). -/
theorem linearValueWeight_eq_invOneSubSmul {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {M_π : R} (hM : ‖M_π‖ ≤ 1) {w_π r_π : R} (hw : (1 - γ • M_π) * w_π = r_π) :
    w_π = invOneSubSmul γ hγ₀ hγ₁ M_π hM * r_π := by
  calc w_π = (invOneSubSmul γ hγ₀ hγ₁ M_π hM * (1 - γ • M_π)) * w_π := by
        rw [invOneSubSmul_mul_one_sub_smul, one_mul]
    _ = invOneSubSmul γ hγ₀ hγ₁ M_π hM * r_π := by rw [mul_assoc, hw]

/-- Resolvent difference identity $(1 - \gamma \widehat{M})^{-1} - (1 - \gamma M)^{-1} =
(1 - \gamma \widehat{M})^{-1} (\gamma (\widehat{M} - M)) (1 - \gamma M)^{-1}$. -/
theorem invOneSubSmul_sub_invOneSubSmul (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {M M_hat : R} (hM : ‖M‖ ≤ 1) (hM_hat : ‖M_hat‖ ≤ 1) :
    invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat - invOneSubSmul γ hγ₀ hγ₁ M hM =
      invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat * (γ • (M_hat - M)) *
        invOneSubSmul γ hγ₀ hγ₁ M hM := by
  have hdiff : (1 - γ • M) - (1 - γ • M_hat) = γ • (M_hat - M) := by rw [smul_sub]; abel
  calc invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat - invOneSubSmul γ hγ₀ hγ₁ M hM
    _ = invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat * ((1 - γ • M) * invOneSubSmul γ hγ₀ hγ₁ M hM) -
          (invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat * (1 - γ • M_hat)) *
            invOneSubSmul γ hγ₀ hγ₁ M hM := by
        rw [one_sub_smul_mul_invOneSubSmul, invOneSubSmul_mul_one_sub_smul, mul_one, one_mul]
    _ = invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat * ((1 - γ • M) - (1 - γ • M_hat)) *
          invOneSubSmul γ hγ₀ hγ₁ M hM := by simp only [mul_sub, sub_mul, mul_assoc]
    _ = invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat * (γ • (M_hat - M)) *
          invOneSubSmul γ hγ₀ hγ₁ M hM := by rw [hdiff]

end NeumannSeries

/-- Operator-action linear Bellman fixed-point solution (Appendix A.5) on a Banach space `E`. -/
theorem clm_linearValueWeight_eq_invOneSubSmul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {M_π : E →L[ℝ] E} (hM : ‖M_π‖ ≤ 1) {w_π r_π : E} (hw : (1 - γ • M_π) w_π = r_π) :
    w_π = invOneSubSmul γ hγ₀ hγ₁ M_π hM r_π := by
  calc w_π = (invOneSubSmul γ hγ₀ hγ₁ M_π hM * (1 - γ • M_π)) w_π := by
        rw [invOneSubSmul_mul_one_sub_smul]; rfl
    _ = invOneSubSmul γ hγ₀ hγ₁ M_π hM r_π := by
        change invOneSubSmul γ hγ₀ hγ₁ M_π hM ((1 - γ • M_π) w_π) = _; rw [hw]

/-! ## General Limsup Contraction and Norm Helpers -/

private lemma eventually_lt_of_limsup_lt_of_bdd {u : ℕ → ℝ} {B a : ℝ}
    (huB : ∀ k, u k ≤ B) (h : Filter.limsup u Filter.atTop < a) :
    ∀ᶠ k in Filter.atTop, u k < a :=
  eventually_lt_of_limsup_lt h ⟨B, eventually_atTop.mpr ⟨0, fun k _ ↦ huB k⟩⟩

private lemma limsup_le_of_contraction_recurrence {δ u : ℕ → ℝ} {γ η ε_opt B Bu : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ₀ : ∀ k, 0 ≤ δ k) (hδB : ∀ k, δ k ≤ B)
    (huB : ∀ k, u k ≤ Bu) (hu : Filter.limsup u Filter.atTop ≤ ε_opt)
    (hrec : ∀ k, δ (k + 1) ≤ γ * δ k + η + u k) :
    Filter.limsup δ Filter.atTop ≤ (η + ε_opt) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hbdd : IsBoundedUnder (· ≤ ·) atTop δ := ⟨B, eventually_atTop.mpr ⟨0, fun k _ ↦ hδB k⟩⟩
  refine (Filter.limsup_le_iff (isCoboundedUnder_le_of_le atTop hδ₀) hbdd).mpr fun c hc ↦ ?_
  set c₀ : ℝ := (c + (η + ε_opt) / (1 - γ)) / 2
  have hc₀_gt : (η + ε_opt) / (1 - γ) < c₀ := by dsimp [c₀]; linarith
  have hc₀_lt : c₀ < c := by dsimp [c₀]; linarith
  have hc_mul : η + ε_opt < c₀ * (1 - γ) := (div_lt_iff₀ h1γ).mp hc₀_gt
  set ε' : ℝ := (c₀ - γ * c₀ - η + ε_opt) / 2
  have hε_opt_lt : ε_opt < ε' := by dsimp [ε']; linarith
  have hslack : 0 < c₀ - (γ * c₀ + η + ε') := by dsimp [ε']; linarith
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (eventually_lt_of_limsup_lt_of_bdd huB (hu.trans_lt hε_opt_lt))
  have hiter : ∀ m : ℕ, δ (N + m) ≤ c₀ + γ ^ m * |δ N - c₀| := by
    intro m; induction m with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith [le_abs_self (δ N - c₀)]
    | succ m ih =>
      have hstep := hrec (N + m); have hu_m : u (N + m) ≤ ε' := (hN (N + m) (by omega)).le
      have hγ_ih : γ * δ (N + m) ≤ γ * (c₀ + γ ^ m * |δ N - c₀|) :=
        mul_le_mul_of_nonneg_left ih hγ₀
      rw [show N + (m + 1) = N + m + 1 by omega]
      calc δ (N + m + 1) ≤ γ * δ (N + m) + η + u (N + m) := hstep
        _ ≤ γ * (c₀ + γ ^ m * |δ N - c₀|) + η + ε' := by linarith
        _ = (γ * c₀ + η + ε') + γ ^ (m + 1) * |δ N - c₀| := by rw [pow_succ']; ring
        _ ≤ c₀ + γ ^ (m + 1) * |δ N - c₀| := by linarith
  have h_pow : Tendsto (fun m : ℕ ↦ γ ^ m * |δ N - c₀|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const |δ N - c₀|
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp ((tendsto_order.mp h_pow).2 (c - c₀) (sub_pos.mpr hc₀_lt))
  refine eventually_atTop.mpr ⟨N + M, fun k hk ↦ ?_⟩
  have h1 := hiter (k - N); have h2 := hM (k - N) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at h1; linarith

private lemma sub_apply_le_norm {α : Type*} [Fintype α] (f g : α → ℝ) (x : α) :
    f x - g x ≤ ‖f - g‖ := (le_abs_self ((f - g) x)).trans (norm_le_pi_norm (f - g) x)

/-! ## Section 5.2 & Appendices B.2–B.3: DQN-SDMD Performance Bound -/

section DQNSDMD

/-- Exact action-conditioned Koopman operator
$(\mathcal{K}_a f)(s) = \sum_{s'} P(s' \mid s, a) f(s')$. -/
@[expose] def exactCondExpOp {S A : Type*} [Fintype S] (P : S → A → PMF S) (a : A)
    (f : S → ℝ) (s : S) : ℝ := ∑ s' : S, (P s a s').toReal * f s'

/-- Evaluation formula for `exactCondExpOp`. -/
@[simp, grind =] theorem exactCondExpOp_apply {S A : Type*} [Fintype S] (P : S → A → PMF S) (a : A)
    (f : S → ℝ) (s : S) : exactCondExpOp P a f s = ∑ s' : S, (P s a s').toReal * f s' := rfl

/-- Expected discounted return $J(v) = \sum_{s \in S} \mu_0(s)\,v(s)$ from
$\mu_0 : \mathrm{PMF}\ S$. -/
@[expose] def expectedReturn {S : Type*} [Fintype S] (μ₀ : PMF S) (v : S → ℝ) : ℝ :=
  ∑ s : S, (μ₀ s).toReal * v s

/-- Evaluation formula for `expectedReturn`. -/
@[simp, grind =] theorem expectedReturn_apply {S : Type*} [Fintype S] (μ₀ : PMF S) (v : S → ℝ) :
    expectedReturn μ₀ v = ∑ s : S, (μ₀ s).toReal * v s := rfl

/-- Monotonicity of `expectedReturn` in the value function. -/
theorem expectedReturn_mono {S : Type*} [Fintype S] (μ₀ : PMF S) {v w : S → ℝ} (hvw : v ≤ w) :
    expectedReturn μ₀ v ≤ expectedReturn μ₀ w :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hvw s) ENNReal.toReal_nonneg

/-- Upper bound `expectedReturn μ₀ v - expectedReturn μ₀ w ≤ ‖v - w‖`. -/
theorem expectedReturn_sub_le_norm {S : Type*} [Fintype S] (μ₀ : PMF S) (v w : S → ℝ) :
    expectedReturn μ₀ v - expectedReturn μ₀ w ≤ ‖v - w‖ := by
  calc expectedReturn μ₀ v - expectedReturn μ₀ w
    _ = ∑ s : S, (μ₀ s).toReal * (v s - w s) := by
        simp only [expectedReturn_apply, ← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ s : S, (μ₀ s).toReal * ‖v - w‖ := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (sub_apply_le_norm v w s) ENNReal.toReal_nonneg
    _ = ‖v - w‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

section NonemptyActionDQN

/-- State-wise action maximization $f_Q(s) = \max_{a \in A} Q(s, a)$. -/
@[expose] def maxActionVal {S A : Type*} [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a))

/-- Evaluation formula for `maxActionVal`. -/
@[simp, grind =] theorem maxActionVal_apply {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) :
    maxActionVal Q s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) := rfl

/-- Supremum-norm non-expansiveness $\| \max_{a} Q(s, a) \|_\infty \le \|Q\|_\infty$. -/
theorem norm_maxActionVal_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (Q : S × A → ℝ) :
    ‖maxActionVal Q‖ ≤ ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦
    (le_abs_self (Q (s, a))).trans (norm_le_pi_norm Q (s, a))⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h1 : -‖Q‖ ≤ Q (s, a₀) := neg_le_of_abs_le (norm_le_pi_norm Q (s, a₀))
  have h2 : Q (s, a₀) ≤ maxActionVal Q s := Finset.le_sup' (fun a ↦ Q (s, a)) (Finset.mem_univ a₀)
  linarith

/-- Supremum-norm Lipschitz bound for `maxActionVal`. -/
theorem norm_maxActionVal_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Q₁ Q₂ : S × A → ℝ) : ‖maxActionVal Q₁ - maxActionVal Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  have hpt : ∀ (X Y : S × A → ℝ) (s : S), maxActionVal X s - maxActionVal Y s ≤ ‖X - Y‖ := by
    intro X Y s
    have hsup : maxActionVal X s ≤ maxActionVal (X - Y) s + maxActionVal Y s :=
      Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by
        have h1 : (X - Y) (s, a) ≤ maxActionVal (X - Y) s :=
          Finset.le_sup' (fun b ↦ (X - Y) (s, b)) (Finset.mem_univ a)
        have h2 : Y (s, a) ≤ maxActionVal Y s :=
          Finset.le_sup' (fun b ↦ Y (s, b)) (Finset.mem_univ a)
        have heq : X (s, a) = (X - Y) (s, a) + Y (s, a) := by simp
        linarith
    have hnorm : maxActionVal (X - Y) s ≤ ‖X - Y‖ :=
      (le_abs_self _).trans ((norm_le_pi_norm (maxActionVal (X - Y)) s).trans
        (norm_maxActionVal_le (X - Y)))
    linarith
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Q₁ - Q₂))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hsym := hpt Q₂ Q₁ s; rw [norm_sub_rev] at hsym; exact ⟨by linarith, hpt Q₁ Q₂ s⟩

/-- Exact state-action Bellman optimality operator $(\mathcal{T} Q)(s, a)$. -/
@[expose] def exactQBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ bellmanActionVal P r γ (maxActionVal Q) sa.1 sa.2

/-- Evaluation formula for `exactQBellmanOp`. -/
@[simp, grind =] theorem exactQBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    exactQBellmanOp P r γ Q sa = bellmanActionVal P r γ (maxActionVal Q) sa.1 sa.2 := rfl

/-- SDMD-induced approximate state-action Bellman operator $(\widehat{\mathcal{T}} Q)(s, a)$. -/
@[expose] def approxQBellmanOp {S A : Type*} [Fintype A] [Nonempty A]
    (K_hat : A → (S → ℝ) → (S → ℝ)) (r : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ r sa.1 sa.2 + γ * K_hat sa.2 (maxActionVal Q) sa.1

/-- Evaluation formula for `approxQBellmanOp`. -/
@[simp, grind =] theorem approxQBellmanOp_apply {S A : Type*} [Fintype A] [Nonempty A]
    (K_hat : A → (S → ℝ) → (S → ℝ)) (r : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    approxQBellmanOp K_hat r γ Q sa = r sa.1 sa.2 + γ * K_hat sa.2 (maxActionVal Q) sa.1 := rfl

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Supremum-norm $\gamma$-contraction bound
$\|\mathcal{T} Q_1 - \mathcal{T} Q_2\|_\infty \le \gamma \|Q_1 - Q_2\|_\infty$. -/
theorem norm_exactQBellmanOp_sub_le (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖exactQBellmanOp P r γ Q₁ - exactQBellmanOp P r γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun ⟨s, a⟩ ↦ ?_
  have hdiff : exactQBellmanOp P r γ Q₁ (s, a) - exactQBellmanOp P r γ Q₂ (s, a) =
      γ * ∑ s' : S, (P s a s').toReal * (maxActionVal Q₁ s' - maxActionVal Q₂ s') := by
    simp only [exactQBellmanOp_apply, bellmanActionVal_def]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (γ * ·) (Finset.sum_congr rfl fun s' _ ↦ by ring)
  rw [Pi.sub_apply, hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc |∑ s' : S, (P s a s').toReal * (maxActionVal Q₁ s' - maxActionVal Q₂ s')|
    _ ≤ ∑ s' : S, |(P s a s').toReal * (maxActionVal Q₁ s' - maxActionVal Q₂ s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, (P s a s').toReal * |maxActionVal Q₁ s' - maxActionVal Q₂ s'| :=
        Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (P s a s').toReal * ‖maxActionVal Q₁ - maxActionVal Q₂‖ :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (maxActionVal Q₁ - maxActionVal Q₂) s') ENNReal.toReal_nonneg
    _ = ‖maxActionVal Q₁ - maxActionVal Q₂‖ := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ ≤ ‖Q₁ - Q₂‖ := norm_maxActionVal_sub_le Q₁ Q₂

/-- For $0 \le \gamma < 1$, `exactQBellmanOp P r γ` is a $\gamma$-contraction on `S × A → ℝ`. -/
theorem contractingWith_exactQBellmanOp (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (exactQBellmanOp P r γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (exactQBellmanOp P r γ Q₁) (exactQBellmanOp P r γ Q₂) ≤ γ * dist Q₁ Q₂
  simpa only [dist_eq_norm] using norm_exactQBellmanOp_sub_le P r hγ₀ Q₁ Q₂

/-- Unique optimal state-action value function $Q^* \in \mathbb{R}^{S \times A}$. -/
noncomputable def optQVal (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (contractingWith_exactQBellmanOp P r hγ₀ hγ₁).fixedPoint (exactQBellmanOp P r γ)

/-- State-action Bellman optimality fixed-point equation $\mathcal{T} Q^* = Q^*$. -/
@[simp, grind =] theorem exactQBellmanOp_optQVal (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    exactQBellmanOp P r γ (optQVal P r hγ₀ hγ₁) = optQVal P r hγ₀ hγ₁ :=
  (contractingWith_exactQBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of `optQVal` among fixed points of `exactQBellmanOp`. -/
theorem optQVal_unique (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : exactQBellmanOp P r γ Q = Q) : Q = optQVal P r hγ₀ hγ₁ :=
  (contractingWith_exactQBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hQ

/-- Characterization $Q^*(s, a) = R(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^*(s')$. -/
theorem optQVal_eq_bellmanActionVal_optValue (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optQVal P r hγ₀ hγ₁ (s, a) = bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) s a := by
  let Q_star : S × A → ℝ := fun sa ↦ bellmanActionVal P r γ (optValue P r hγ₀ hγ₁) sa.1 sa.2
  have hmax : maxActionVal Q_star = optValue P r hγ₀ hγ₁ := by
    ext s'; simpa [Q_star, maxActionVal_apply, optBellmanOp_apply] using
      congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁) s'
  have hfp : exactQBellmanOp P r γ Q_star = Q_star := by
    ext ⟨s', a'⟩; simp [Q_star, exactQBellmanOp_apply, hmax]
  exact congr_fun (optQVal_unique P r hγ₀ hγ₁ hfp).symm (s, a)

/-- State-wise maximum of $Q^*$ equals the optimal state value $V^*$. -/
@[simp] theorem maxActionVal_optQVal (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    maxActionVal (optQVal P r hγ₀ hγ₁) = optValue P r hγ₀ hγ₁ := by
  ext s; simp [maxActionVal_apply, optBellmanOp_apply, optQVal_eq_bellmanActionVal_optValue,
    ← congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁) s]

/-- **Lemma B.1**:
$\|\mathcal{T} Q_k - \widehat{\mathcal{T}} Q_k\|_\infty \le
\gamma Q_{\max} \varepsilon_{\mathrm{sdmd}}$ when $f_k(s) = \max_{a'} Q_k(s, a') \in \mathrm{Obs}$
and $\|Q_k\|_\infty \le Q_{\max}$. -/
theorem bellmanTarget_estimation_error (P : S → A → PMF S)
    (K_hat : A → (S → ℝ) → (S → ℝ)) (r : S → A → ℝ) {γ ε_sdmd Q_max : ℝ}
    (hγ₀ : 0 ≤ γ) (hε : 0 ≤ ε_sdmd) (Obs : Set (S → ℝ))
    (hK : ∀ a, ∀ f ∈ Obs, ‖exactCondExpOp P a f - K_hat a f‖ ≤ ε_sdmd * ‖f‖)
    {Q_k : S × A → ℝ} (hf : maxActionVal Q_k ∈ Obs) (hQ : ‖Q_k‖ ≤ Q_max) :
    ‖exactQBellmanOp P r γ Q_k - approxQBellmanOp K_hat r γ Q_k‖ ≤ γ * Q_max * ε_sdmd := by
  have hfk_le : ‖maxActionVal Q_k‖ ≤ Q_max := (norm_maxActionVal_le Q_k).trans hQ
  have hQmax_nonneg : 0 ≤ Q_max := (norm_nonneg (maxActionVal Q_k)).trans hfk_le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ ?_
  have hdiff : exactQBellmanOp P r γ Q_k (s, a) - approxQBellmanOp K_hat r γ Q_k (s, a) =
      γ * (exactCondExpOp P a (maxActionVal Q_k) s - K_hat a (maxActionVal Q_k) s) := by
    simp only [exactQBellmanOp_apply, approxQBellmanOp_apply, bellmanActionVal_def,
      exactCondExpOp_apply]; ring
  rw [Pi.sub_apply, hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
  calc γ * |exactCondExpOp P a (maxActionVal Q_k) s - K_hat a (maxActionVal Q_k) s|
    _ ≤ γ * ‖exactCondExpOp P a (maxActionVal Q_k) - K_hat a (maxActionVal Q_k)‖ :=
        mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (exactCondExpOp P a (maxActionVal Q_k) - K_hat a (maxActionVal Q_k)) s)
          hγ₀
    _ ≤ γ * (ε_sdmd * ‖maxActionVal Q_k‖) :=
        mul_le_mul_of_nonneg_left (hK a (maxActionVal Q_k) hf) hγ₀
    _ ≤ γ * (ε_sdmd * Q_max) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfk_le hε) hγ₀
    _ = γ * Q_max * ε_sdmd := by ring

/-- One-step approximate Q-iteration error recurrence:
$\|Q^* - Q_{k+1}\|_\infty \le \gamma \|Q^* - Q_k\|_\infty + \eta + \|e_k\|_\infty$. -/
theorem norm_optQVal_sub_iterate_le (P : S → A → PMF S)
    (K_hat : A → (S → ℝ) → (S → ℝ)) (r : S → A → ℝ)
    {γ η : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q e : ℕ → S × A → ℝ}
    (hstep : ∀ k, Q (k + 1) = approxQBellmanOp K_hat r γ (Q k) + e k)
    (htarget : ∀ k, ‖exactQBellmanOp P r γ (Q k) - approxQBellmanOp K_hat r γ (Q k)‖ ≤ η)
    (k : ℕ) :
    ‖optQVal P r hγ₀ hγ₁ - Q (k + 1)‖ ≤ γ * ‖optQVal P r hγ₀ hγ₁ - Q k‖ + η + ‖e k‖ := by
  have heq : optQVal P r hγ₀ hγ₁ - Q (k + 1) =
      (exactQBellmanOp P r γ (optQVal P r hγ₀ hγ₁) - exactQBellmanOp P r γ (Q k)) +
        (exactQBellmanOp P r γ (Q k) - approxQBellmanOp K_hat r γ (Q k)) - e k := by
    rw [exactQBellmanOp_optQVal, hstep k]; abel
  have h1 := norm_sub_le
    ((exactQBellmanOp P r γ (optQVal P r hγ₀ hγ₁) - exactQBellmanOp P r γ (Q k)) +
      (exactQBellmanOp P r γ (Q k) - approxQBellmanOp K_hat r γ (Q k))) (e k)
  have h2 := norm_add_le
    (exactQBellmanOp P r γ (optQVal P r hγ₀ hγ₁) - exactQBellmanOp P r γ (Q k))
    (exactQBellmanOp P r γ (Q k) - approxQBellmanOp K_hat r γ (Q k))
  have h3 := norm_exactQBellmanOp_sub_le P r hγ₀ (optQVal P r hγ₀ hγ₁) (Q k)
  have h4 := htarget k; rw [heq]; linarith

/-- Asymptotic Q-function error bound (Appendix B.3):
$\limsup_{k \to \infty} \|Q^* - Q_k\|_\infty \le
(\gamma Q_{\max} \varepsilon_{\mathrm{sdmd}} + \varepsilon_{\mathrm{opt}}) / (1 - \gamma)$. -/
theorem limsup_norm_optQVal_sub_le (P : S → A → PMF S)
    (K_hat : A → (S → ℝ) → (S → ℝ)) (r : S → A → ℝ)
    {γ ε_sdmd Q_max ε_opt : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε : 0 ≤ ε_sdmd)
    (Obs : Set (S → ℝ))
    (hK : ∀ a, ∀ f ∈ Obs, ‖exactCondExpOp P a f - K_hat a f‖ ≤ ε_sdmd * ‖f‖)
    {Q e : ℕ → S × A → ℝ} (hf : ∀ k, maxActionVal (Q k) ∈ Obs) (hQ : ∀ k, ‖Q k‖ ≤ Q_max)
    (hstep : ∀ k, Q (k + 1) = approxQBellmanOp K_hat r γ (Q k) + e k)
    (he : Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ ε_opt) :
    Filter.limsup (fun k ↦ ‖optQVal P r hγ₀ hγ₁ - Q k‖) Filter.atTop ≤
      (γ * Q_max * ε_sdmd + ε_opt) / (1 - γ) := by
  have he_bdd : ∀ k, ‖e k‖ ≤ Q_max + ‖exactQBellmanOp P r γ (Q k)‖ + γ * Q_max * ε_sdmd := by
    intro k
    have heq : e k = Q (k + 1) - exactQBellmanOp P r γ (Q k) +
        (exactQBellmanOp P r γ (Q k) - approxQBellmanOp K_hat r γ (Q k)) := by
      rw [hstep k]; abel
    rw [heq]
    have h1 := norm_add_le (Q (k + 1) - exactQBellmanOp P r γ (Q k))
      (exactQBellmanOp P r γ (Q k) - approxQBellmanOp K_hat r γ (Q k))
    have h2 := norm_sub_le (Q (k + 1)) (exactQBellmanOp P r γ (Q k))
    have h3 := bellmanTarget_estimation_error P K_hat r hγ₀ hε Obs hK (hf k) (hQ k)
    linarith [hQ (k + 1)]
  have hT_bdd : ∀ k, ‖exactQBellmanOp P r γ (Q k)‖ ≤
      ‖exactQBellmanOp P r γ 0‖ + γ * Q_max := by
    intro k
    have h1 := norm_sub_norm_le (exactQBellmanOp P r γ (Q k)) (exactQBellmanOp P r γ 0)
    have h2 : ‖exactQBellmanOp P r γ (Q k) - exactQBellmanOp P r γ 0‖ ≤ γ * Q_max :=
      (norm_exactQBellmanOp_sub_le P r hγ₀ (Q k) 0).trans
        (mul_le_mul_of_nonneg_left (by simpa using hQ k) hγ₀)
    linarith
  exact limsup_le_of_contraction_recurrence
    (Bu := Q_max + (‖exactQBellmanOp P r γ 0‖ + γ * Q_max) + γ * Q_max * ε_sdmd)
    hγ₀ hγ₁ (fun k ↦ norm_nonneg (optQVal P r hγ₀ hγ₁ - Q k))
    (fun k ↦ (norm_sub_le _ _).trans (add_le_add_right (hQ k) ‖optQVal P r hγ₀ hγ₁‖))
    (fun k ↦ by linarith [he_bdd k, hT_bdd k]) he
    (fun k ↦ norm_optQVal_sub_iterate_le P K_hat r hγ₀ hγ₁ hstep
      (fun j ↦ bellmanTarget_estimation_error P K_hat r hγ₀ hε Obs hK (hf j) (hQ j)) k)

/-- Performance-loss inequality for a greedy policy $\pi_k$ w.r.t. $Q_k$:
$0 \le J(\pi^*) - J(\pi_k) \le \frac{2}{1 - \gamma} \|Q^* - Q_k\|_\infty$. -/
theorem expectedReturn_sub_greedy_le (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : PMF S)
    {Q_k : S × A → ℝ} {π_k : S → A}
    (hgreedy : ∀ s a, Q_k (s, a) ≤ Q_k (s, π_k s)) :
    0 ≤ expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
          expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ π_k) ∧
    expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
        expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ π_k) ≤
      (2 / (1 - γ)) * ‖optQVal P r hγ₀ hγ₁ - Q_k‖ := by
  set V_star := optValue P r hγ₀ hγ₁; set V_pi := policyValue P r hγ₀ hγ₁ π_k
  set Q_star := optQVal P r hγ₀ hγ₁; set ε := ‖Q_star - Q_k‖
  have hV_le : V_pi ≤ V_star := policyValue_le_optValue P r hγ₀ hγ₁ π_k
  refine ⟨sub_nonneg.mpr (expectedReturn_mono μ₀ hV_le), ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpt : ∀ s : S, V_star s - V_pi s ≤ 2 * ε + γ * ‖V_star - V_pi‖ := by
    intro s; let a_star : A := greedyPolicy P r γ V_star s
    have hVstar_s : V_star s = Q_star (s, a_star) := by
      have h1 : V_star s = optBellmanOp P r γ V_star s :=
        congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁).symm s
      rw [h1, optBellmanOp_apply, ← bellmanActionVal_greedyPolicy P r γ V_star s]
      exact (optQVal_eq_bellmanActionVal_optValue P r hγ₀ hγ₁ s a_star).symm
    have hVpi_s : V_pi s = bellmanActionVal P r γ V_pi s (π_k s) := by
      simpa [V_pi, policyBellmanOp_apply] using
        congr_fun (policyBellmanOp_policyValue P r hγ₀ hγ₁ π_k).symm s
    have hq1 : Q_star (s, a_star) - Q_k (s, a_star) ≤ ε := sub_apply_le_norm Q_star Q_k (s, a_star)
    have hq2 : Q_k (s, π_k s) - Q_star (s, π_k s) ≤ ε := by
      have h := sub_apply_le_norm Q_k Q_star (s, π_k s); rwa [norm_sub_rev] at h
    have hQstar_pi : Q_star (s, π_k s) = bellmanActionVal P r γ V_star s (π_k s) :=
      optQVal_eq_bellmanActionVal_optValue P r hγ₀ hγ₁ s (π_k s)
    have hdiff_bell : bellmanActionVal P r γ V_star s (π_k s) -
        bellmanActionVal P r γ V_pi s (π_k s) ≤ γ * ‖V_star - V_pi‖ := by
      have heq : bellmanActionVal P r γ V_star s (π_k s) -
          bellmanActionVal P r γ V_pi s (π_k s) =
          γ * ∑ s' : S, (P s (π_k s) s').toReal * (V_star s' - V_pi s') := by
        simp only [bellmanActionVal_def]
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg (γ * ·) (Finset.sum_congr rfl fun s' _ ↦ by ring)
      rw [heq]; refine mul_le_mul_of_nonneg_left ?_ hγ₀
      calc ∑ s' : S, (P s (π_k s) s').toReal * (V_star s' - V_pi s')
        _ ≤ ∑ s' : S, (P s (π_k s) s').toReal * ‖V_star - V_pi‖ := Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (sub_apply_le_norm V_star V_pi s') ENNReal.toReal_nonneg
        _ = ‖V_star - V_pi‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    linarith [hVstar_s, hq1, hgreedy s a_star, hq2, hQstar_pi, hVpi_s, hdiff_bell]
  have hnorm_V : ‖V_star - V_pi‖ ≤ 2 * ε + γ * ‖V_star - V_pi‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hV_le s))]; exact hpt s
  have hnorm_bound : ‖V_star - V_pi‖ ≤ (2 / (1 - γ)) * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]; linarith
  exact (expectedReturn_sub_le_norm μ₀ V_star V_pi).trans hnorm_bound

/-- **Theorem 5.6 (`\label{thm:convergence_dqn}`, `\eqref{eq:j_error_bound}`)**:
asymptotic performance bound for DQN-SDMD:
$\limsup_{k \to \infty} (J(\pi^*) - J(\pi_k)) \le
2 (\gamma Q_{\max} \varepsilon_{\mathrm{sdmd}} + \varepsilon_{\mathrm{opt}}) / (1 - \gamma)^2$. -/
theorem dqnSDMD_performance_bound (P : S → A → PMF S)
    (K_hat : A → (S → ℝ) → (S → ℝ)) (r : S → A → ℝ)
    {γ ε_sdmd Q_max ε_opt : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε : 0 ≤ ε_sdmd)
    (μ₀ : PMF S) (Obs : Set (S → ℝ))
    (hK : ∀ a, ∀ f ∈ Obs, ‖exactCondExpOp P a f - K_hat a f‖ ≤ ε_sdmd * ‖f‖)
    {Q e : ℕ → S × A → ℝ} {π : ℕ → S → A}
    (hf : ∀ k, maxActionVal (Q k) ∈ Obs) (hQ : ∀ k, ‖Q k‖ ≤ Q_max)
    (hstep : ∀ k, Q (k + 1) = approxQBellmanOp K_hat r γ (Q k) + e k)
    (he : Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ ε_opt)
    (hgreedy : ∀ k s a, Q k (s, a) ≤ Q k (s, π k s)) :
    Filter.limsup (fun k ↦ expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
        expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ (π k))) Filter.atTop ≤
      2 * (γ * Q_max * ε_sdmd + ε_opt) / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlimQ := limsup_norm_optQVal_sub_le P K_hat r hγ₀ hγ₁ hε Obs hK hf hQ hstep he
  set C : ℝ := 2 / (1 - γ); have hC : 0 ≤ C := by positivity
  set B_d : ℝ := ‖optQVal P r hγ₀ hγ₁‖ + Q_max
  set d : ℕ → ℝ := fun k ↦ ‖optQVal P r hγ₀ hγ₁ - Q k‖
  set J_loss : ℕ → ℝ := fun k ↦ expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
    expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ (π k))
  have hJ_le : ∀ k, J_loss k ≤ C * d k := fun k ↦
    (expectedReturn_sub_greedy_le P r hγ₀ hγ₁ μ₀ (hgreedy k)).2
  have hd_le_B : ∀ k, d k ≤ B_d := fun k ↦
    (norm_sub_le _ _).trans (add_le_add_right (hQ k) ‖optQVal P r hγ₀ hγ₁‖)
  have hJ_bdd : IsBoundedUnder (· ≤ ·) atTop J_loss :=
    ⟨C * B_d, eventually_atTop.mpr
      ⟨0, fun k _ ↦ (hJ_le k).trans (mul_le_mul_of_nonneg_left (hd_le_B k) hC)⟩⟩
  have hJ_cobdd : IsCoboundedUnder (· ≤ ·) atTop J_loss :=
    isCoboundedUnder_le_of_le atTop fun k ↦
      (expectedReturn_sub_greedy_le P r hγ₀ hγ₁ μ₀ (hgreedy k)).1
  have htarget_eq : C * ((γ * Q_max * ε_sdmd + ε_opt) / (1 - γ)) =
      2 * (γ * Q_max * ε_sdmd + ε_opt) / (1 - γ) ^ 2 := by dsimp [C]; field_simp
  rw [← htarget_eq]
  refine (Filter.limsup_le_iff hJ_cobdd hJ_bdd).mpr fun c hc ↦ ?_
  have hC_pos : 0 < C := by positivity
  have hc' : (γ * Q_max * ε_sdmd + ε_opt) / (1 - γ) < c / C := (lt_div_iff₀' hC_pos).mpr hc
  have hd_ev : ∀ᶠ k in atTop, d k < c / C :=
    eventually_lt_of_limsup_lt_of_bdd hd_le_B (hlimQ.trans_lt hc')
  exact hd_ev.mono fun k hk ↦ (hJ_le k).trans_lt ((lt_div_iff₀' hC_pos).mp hk)

end NonemptyActionDQN

end DQNSDMD

/-! ## Section 5.3 & Appendices B.4–B.5: PPO-SDMD Performance Bound -/

section PPOSDMD

/-- **Lemma B.2**:
$\|\widehat{V}^\pi - V^\pi\|_\infty \le
\frac{\gamma C_g W_{\max}}{1 - \gamma} \varepsilon_{\mathrm{sdmd}}$ for linear value functions
$V^\pi(s) = \langle w_\pi, \mathbf{g}(s) \rangle$ and
$\widehat{V}^\pi(s) = \langle \widehat{w}_\pi, \mathbf{g}(s) \rangle$. -/
theorem sdmd_value_estimation_error {S : Type*} [Fintype S] {N : ℕ}
    {γ ε_sdmd C_g W_max : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hCg : 0 ≤ C_g)
    (g : S → EuclideanSpace ℝ (Fin N)) (hg : ∀ s, ‖g s‖ ≤ C_g)
    {M M_hat : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hM : ‖M‖ ≤ 1) (hM_hat : ‖M_hat‖ ≤ 1) (hM_err : ‖M_hat - M‖ ≤ ε_sdmd)
    (r_π : EuclideanSpace ℝ (Fin N)) {w w_hat : EuclideanSpace ℝ (Fin N)}
    (hw_eq : w = invOneSubSmul γ hγ₀ hγ₁ M hM r_π)
    (hw_hat_eq : w_hat = invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat r_π) (hw_norm : ‖w‖ ≤ W_max)
    {V V_hat : S → ℝ} (hV : ∀ s, V s = inner ℝ w (g s))
    (hV_hat : ∀ s, V_hat s = inner ℝ w_hat (g s)) :
    ‖V_hat - V‖ ≤ (γ * C_g * W_max / (1 - γ)) * ε_sdmd := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hε : 0 ≤ ε_sdmd := (norm_nonneg (M_hat - M)).trans hM_err
  have hW : 0 ≤ W_max := (norm_nonneg w).trans hw_norm
  have hw_diff : w_hat - w = invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat (γ • (M_hat - M) w) := by
    rw [hw_hat_eq, hw_eq, ← sub_apply, invOneSubSmul_sub_invOneSubSmul γ hγ₀ hγ₁ hM hM_hat]; rfl
  have hw_diff_norm : ‖w_hat - w‖ ≤ (γ * W_max / (1 - γ)) * ε_sdmd := by
    rw [hw_diff]
    calc ‖invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat (γ • (M_hat - M) w)‖
      _ ≤ ‖invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat‖ * ‖γ • (M_hat - M) w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - γ)⁻¹ * (γ * (‖M_hat - M‖ * ‖w‖)) := by
          refine mul_le_mul
            (norm_invOneSubSmul_le γ hγ₀ hγ₁ M_hat hM_hat ContinuousLinearMap.norm_id_le) ?_
            (norm_nonneg _) (inv_nonneg.mpr h1γ.le)
          rw [norm_smul, Real.norm_of_nonneg hγ₀]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hγ₀
      _ ≤ (1 - γ)⁻¹ * (γ * (ε_sdmd * W_max)) := by gcongr
      _ = (γ * W_max / (1 - γ)) * ε_sdmd := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_
  rw [Pi.sub_apply, hV_hat s, hV s, ← inner_sub_left, Real.norm_eq_abs]
  calc |inner ℝ (w_hat - w) (g s)|
    _ ≤ ‖w_hat - w‖ * ‖g s‖ := abs_real_inner_le_norm (w_hat - w) (g s)
    _ ≤ ((γ * W_max / (1 - γ)) * ε_sdmd) * C_g :=
        mul_le_mul hw_diff_norm (hg s) (norm_nonneg _) (by positivity)
    _ = (γ * C_g * W_max / (1 - γ)) * ε_sdmd := by ring

section ApproximatePolicyIteration

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Approximate policy iteration bound with raw policy-improvement slack `ε_raw`:
$\limsup_{k \to \infty} (J(\pi^*) - J(\pi_k)) \le
\frac{2 \gamma \tau + \varepsilon_{\mathrm{raw}}}{(1 - \gamma)^2}$. -/
theorem approxPolicyIteration_limsup_bound_raw (P : S → A → PMF S) (r : S → A → ℝ)
    {γ τ ε_raw : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : PMF S)
    {π : ℕ → S → A} {V_hat : ℕ → S → ℝ}
    (h_eval : ∀ k, ‖V_hat k - policyValue P r hγ₀ hγ₁ (π k)‖ ≤ τ)
    (h_imp : ∀ k s, optBellmanOp P r γ (V_hat k) s -
      policyBellmanOp P r γ (π (k + 1)) (V_hat k) s ≤ ε_raw) :
    Filter.limsup (fun k ↦ expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
        expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ (π k))) Filter.atTop ≤
      (2 * γ * τ + ε_raw) / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set V_star := optValue P r hγ₀ hγ₁; set V : ℕ → S → ℝ := fun k ↦ policyValue P r hγ₀ hγ₁ (π k)
  set η : ℝ := 2 * γ * τ + ε_raw; have hτ : 0 ≤ τ := (norm_nonneg _).trans (h_eval 0)
  obtain ⟨s₀, _⟩ := μ₀.support_nonempty
  have hη : 0 ≤ η := by
    have h0 : 0 ≤ optBellmanOp P r γ (V_hat 0) s₀ -
        policyBellmanOp P r γ (π 1) (V_hat 0) s₀ :=
      sub_nonneg.mpr (policyBellmanOp_le_optBellmanOp P r γ (π 1) (V_hat 0) s₀)
    linarith [h_imp 0 s₀, mul_nonneg hγ₀ hτ]
  have hbell_gap : ∀ k s,
      optBellmanOp P r γ (V k) s - policyBellmanOp P r γ (π (k + 1)) (V k) s ≤ η := by
    intro k s
    have h1 : optBellmanOp P r γ (V k) s - optBellmanOp P r γ (V_hat k) s ≤ γ * τ :=
      (sub_apply_le_norm _ _ s).trans ((norm_optBellmanOp_sub_le P r hγ₀ (V k) (V_hat k)).trans
        (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (h_eval k) hγ₀))
    have h2 : policyBellmanOp P r γ (π (k + 1)) (V_hat k) s -
        policyBellmanOp P r γ (π (k + 1)) (V k) s ≤ γ * τ :=
      (sub_apply_le_norm _ _ s).trans ((norm_policyBellmanOp_sub_le P r hγ₀ (π (k + 1)) _ _).trans
        (mul_le_mul_of_nonneg_left (h_eval k) hγ₀))
    linarith [h1, h_imp k s, h2]
  have hVk_sub_succ : ∀ k s, V k s - V (k + 1) s ≤ η / (1 - γ) := by
    intro k s; set b : ℝ := η / (1 - γ); have hb : (1 - γ) * b = η := mul_div_cancel₀ η h1γ.ne'
    have hsubharm : V k - Function.const S b ≤
        policyBellmanOp P r γ (π (k + 1)) (V k - Function.const S b) := by
      intro s'
      have heq : V k - Function.const S b = V k + Function.const S (-b) := by
        ext x; simp [sub_eq_add_neg]
      simp only [Pi.sub_apply, Function.const_apply]
      rw [heq, policyBellmanOp_add_const, Pi.add_apply, Function.const_apply]
      have hVk_fp : V k s' ≤ optBellmanOp P r γ (V k) s' := by
        have hfp : policyBellmanOp P r γ (π k) (V k) s' = V k s' :=
          congr_fun (policyBellmanOp_policyValue P r hγ₀ hγ₁ (π k)) s'
        rw [← hfp]; exact policyBellmanOp_le_optBellmanOp P r γ (π k) (V k) s'
      linarith [hbell_gap k s', hb]
    have hle := le_policyValue_of_le_policyBellmanOp P r hγ₀ hγ₁ (π (k + 1)) hsubharm s
    simp only [Pi.sub_apply, Function.const_apply] at hle; linarith
  have hrec : ∀ k, ‖V_star - V (k + 1)‖ ≤ γ * ‖V_star - V k‖ + η / (1 - γ) := by
    intro k; have hle_star : V (k + 1) ≤ V_star := policyValue_le_optValue P r hγ₀ hγ₁ (π (k + 1))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hle_star s))]
    let d_star : S → A := greedyPolicy P r γ V_star
    have hVstar_eq : V_star s = policyBellmanOp P r γ d_star V_star s := by
      have h1 : V_star s = optBellmanOp P r γ V_star s :=
        congr_fun (optBellmanOp_optValue P r hγ₀ hγ₁).symm s
      rw [h1]; exact (congr_fun (isGreedyPolicy_iff.mp
        (isGreedyPolicy_greedyPolicy P r γ V_star)) s).symm
    have hVsucc_eq : V (k + 1) s = policyBellmanOp P r γ (π (k + 1)) (V (k + 1)) s :=
      congr_fun (policyBellmanOp_policyValue P r hγ₀ hγ₁ (π (k + 1))).symm s
    have ht1 : policyBellmanOp P r γ d_star V_star s -
        policyBellmanOp P r γ d_star (V k) s ≤ γ * ‖V_star - V k‖ :=
      (sub_apply_le_norm _ _ s).trans (norm_policyBellmanOp_sub_le P r hγ₀ d_star V_star (V k))
    have ht2 : policyBellmanOp P r γ d_star (V k) s ≤ optBellmanOp P r γ (V k) s :=
      policyBellmanOp_le_optBellmanOp P r γ d_star (V k) s
    have ht4 : policyBellmanOp P r γ (π (k + 1)) (V k) s -
        policyBellmanOp P r γ (π (k + 1)) (V (k + 1)) s ≤ γ * (η / (1 - γ)) := by
      have heq : policyBellmanOp P r γ (π (k + 1)) (V k) s -
          policyBellmanOp P r γ (π (k + 1)) (V (k + 1)) s =
          γ * ∑ s' : S, (P s (π (k + 1) s) s').toReal * (V k s' - V (k + 1) s') := by
        simp only [policyBellmanOp_apply, bellmanActionVal_def]
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg (γ * ·) (Finset.sum_congr rfl fun s' _ ↦ by ring)
      rw [heq]; refine mul_le_mul_of_nonneg_left ?_ hγ₀
      calc ∑ s' : S, (P s (π (k + 1) s) s').toReal * (V k s' - V (k + 1) s')
        _ ≤ ∑ s' : S, (P s (π (k + 1) s) s').toReal * (η / (1 - γ)) := Finset.sum_le_sum
            fun s' _ ↦ mul_le_mul_of_nonneg_left (hVk_sub_succ k s') ENNReal.toReal_nonneg
        _ = η / (1 - γ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have h_eta : η + γ * (η / (1 - γ)) = η / (1 - γ) := by field_simp; ring
    linarith [hVstar_eq, hVsucc_eq, ht1, ht2, hbell_gap k s, ht4, h_eta]
  have hV_bdd : ∀ k, ‖V_star - V k‖ ≤ ‖V_star - V 0‖ + η / (1 - γ) ^ 2 := by
    intro k; induction k with
    | zero => exact le_add_of_nonneg_right (by positivity)
    | succ k ih =>
      have h1 := hrec k
      have h_id : γ * (η / (1 - γ) ^ 2) + η / (1 - γ) = η / (1 - γ) ^ 2 := by field_simp; ring
      have h_start : γ * ‖V_star - V 0‖ ≤ ‖V_star - V 0‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hγ₁.le
      have h_mul : γ * ‖V_star - V k‖ ≤ γ * (‖V_star - V 0‖ + η / (1 - γ) ^ 2) :=
        mul_le_mul_of_nonneg_left ih hγ₀
      linarith
  have hlim_V : Filter.limsup (fun k ↦ ‖V_star - V k‖) Filter.atTop ≤ η / (1 - γ) ^ 2 := by
    rw [← show (η / (1 - γ) + 0) / (1 - γ) = η / (1 - γ) ^ 2 by rw [add_zero, div_div, sq]]
    exact limsup_le_of_contraction_recurrence (Bu := (0 : ℝ)) hγ₀ hγ₁
      (fun k ↦ norm_nonneg _) hV_bdd (fun _ ↦ le_rfl) (by simp) (fun k ↦ by simpa using hrec k)
  set J_loss : ℕ → ℝ := fun k ↦ expectedReturn μ₀ V_star - expectedReturn μ₀ (V k)
  have hJ_le : ∀ k, J_loss k ≤ ‖V_star - V k‖ := fun k ↦ expectedReturn_sub_le_norm μ₀ V_star (V k)
  have hJ_nonneg : ∀ k, 0 ≤ J_loss k := fun k ↦
    sub_nonneg.mpr (expectedReturn_mono μ₀ (policyValue_le_optValue P r hγ₀ hγ₁ (π k)))
  have hJ_bdd : IsBoundedUnder (· ≤ ·) atTop J_loss :=
    ⟨‖V_star - V 0‖ + η / (1 - γ) ^ 2,
      eventually_atTop.mpr ⟨0, fun k _ ↦ (hJ_le k).trans (hV_bdd k)⟩⟩
  refine (Filter.limsup_le_iff (isCoboundedUnder_le_of_le atTop hJ_nonneg) hJ_bdd).mpr fun c hc ↦ ?_
  have hd_ev : ∀ᶠ k in atTop, ‖V_star - V k‖ < c :=
    eventually_lt_of_limsup_lt_of_bdd hV_bdd (hlim_V.trans_lt hc)
  exact hd_ev.mono fun k hk ↦ (hJ_le k).trans_lt hk

/-- Approximate policy iteration bound (Appendix B.5) with normalized improvement error:
$\limsup_{k \to \infty} (J(\pi^*) - J(\pi_k)) \le
\frac{2 \gamma}{(1 - \gamma)^2} (\tau + \varepsilon_{\mathrm{ppo}})$. -/
theorem approxPolicyIteration_limsup_bound (P : S → A → PMF S) (r : S → A → ℝ)
    {γ τ ε_ppo : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : PMF S)
    {π : ℕ → S → A} {V_hat : ℕ → S → ℝ}
    (h_eval : ∀ k, ‖V_hat k - policyValue P r hγ₀ hγ₁ (π k)‖ ≤ τ)
    (h_imp : ∀ k s, optBellmanOp P r γ (V_hat k) s -
      policyBellmanOp P r γ (π (k + 1)) (V_hat k) s ≤ 2 * γ * ε_ppo) :
    Filter.limsup (fun k ↦ expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
        expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ (π k))) Filter.atTop ≤
      (2 * γ / (1 - γ) ^ 2) * (τ + ε_ppo) := by
  have hraw := approxPolicyIteration_limsup_bound_raw P r hγ₀ hγ₁ μ₀ h_eval h_imp
  have heq : (2 * γ * τ + 2 * γ * ε_ppo) / (1 - γ) ^ 2 =
      (2 * γ / (1 - γ) ^ 2) * (τ + ε_ppo) := by ring
  rwa [heq] at hraw

/-- **Theorem 5.8 (`\label{thm:convergence_ppo}`, `\eqref{eq:ppo_error_bound}`)**:
asymptotic performance bound for PPO-SDMD:
$\limsup_{k \to \infty} (J(\pi^*) - J(\pi_k)) \le
\frac{2 \gamma}{(1 - \gamma)^2}
\left(\frac{\gamma C_g W_{\max}}{1 - \gamma} \varepsilon_{\mathrm{sdmd}} +
\varepsilon_{\mathrm{ppo}}\right)$. -/
theorem ppoSDMD_performance_bound {N : ℕ} (P : S → A → PMF S) (r : S → A → ℝ)
    {γ ε_sdmd C_g W_max ε_ppo : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hCg : 0 ≤ C_g)
    (μ₀ : PMF S) (g : S → EuclideanSpace ℝ (Fin N)) (hg : ∀ s, ‖g s‖ ≤ C_g)
    {M M_hat : ℕ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hM : ∀ k, ‖M k‖ ≤ 1) (hM_hat : ∀ k, ‖M_hat k‖ ≤ 1)
    (hM_err : ∀ k, ‖M_hat k - M k‖ ≤ ε_sdmd)
    (r_π : ℕ → EuclideanSpace ℝ (Fin N))
    {w w_hat : ℕ → EuclideanSpace ℝ (Fin N)}
    (hw_eq : ∀ k, w k = invOneSubSmul γ hγ₀ hγ₁ (M k) (hM k) (r_π k))
    (hw_hat_eq : ∀ k, w_hat k = invOneSubSmul γ hγ₀ hγ₁ (M_hat k) (hM_hat k) (r_π k))
    (hw_norm : ∀ k, ‖w k‖ ≤ W_max)
    {π : ℕ → S → A} {V_hat : ℕ → S → ℝ}
    (hV_eq : ∀ k s, policyValue P r hγ₀ hγ₁ (π k) s = inner ℝ (w k) (g s))
    (hV_hat_eq : ∀ k s, V_hat k s = inner ℝ (w_hat k) (g s))
    (h_imp : ∀ k s, optBellmanOp P r γ (V_hat k) s -
      policyBellmanOp P r γ (π (k + 1)) (V_hat k) s ≤ 2 * γ * ε_ppo) :
    Filter.limsup (fun k ↦ expectedReturn μ₀ (optValue P r hγ₀ hγ₁) -
        expectedReturn μ₀ (policyValue P r hγ₀ hγ₁ (π k))) Filter.atTop ≤
      (2 * γ / (1 - γ) ^ 2) * ((γ * C_g * W_max / (1 - γ)) * ε_sdmd + ε_ppo) :=
  approxPolicyIteration_limsup_bound P r hγ₀ hγ₁ μ₀
    (fun k ↦ sdmd_value_estimation_error hγ₀ hγ₁ hCg g hg (hM k) (hM_hat k) (hM_err k)
      (r_π k) (hw_eq k) (hw_hat_eq k) (hw_norm k) (hV_eq k) (hV_hat_eq k))
    h_imp

end ApproximatePolicyIteration

end PPOSDMD

/-! ## Joint-Hypothesis Non-Vacuity Witness on `Fin 2` -/

/-- Non-degenerate joint-hypothesis witness on `S = Fin 2`, `A = Fin 2`, and
`EuclideanSpace ℝ (Fin 2)` with `0 < γ < 1`, `0 < ε_sdmd`, `0 < Q_max`, `0 < C_g`, and
`0 < W_max` satisfying Assumption 5.1, Lemma B.1, Theorem 5.6, Lemma B.2, and Theorem 5.8. -/
theorem exists_nondegenerate_sdmd_mdp_witness :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ)
      (γ ε_sdmd Q_max ε_opt C_g W_max ε_ppo : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
      (K_exact K_hat : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)))
      (Q e : ℕ → Fin 2 × Fin 2 → ℝ) (π_dqn : ℕ → Fin 2 → Fin 2)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (M M_hat : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (r_π w w_hat : EuclideanSpace ℝ (Fin 2))
      (V V_hat : Fin 2 → ℝ) (π_ppo : ℕ → Fin 2 → Fin 2),
      0 < γ ∧ γ < 1 ∧ 0 < ε_sdmd ∧ 0 < Q_max ∧ 0 < C_g ∧ 0 < W_max ∧
      UniformSDMDError K_exact K_hat ε_sdmd ∧ (∀ k, ‖Q k‖ ≤ Q_max) ∧
      (∀ k, Q (k + 1) = approxQBellmanOp (fun a f ↦ K_hat a f) r γ (Q k) + e k) ∧
      Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ ε_opt ∧
      (∀ k s a, Q k (s, a) ≤ Q k (s, π_dqn k s)) ∧ (∀ s, ‖g s‖ ≤ C_g) ∧
      UniformSDMDError (fun _ : Unit ↦ M) (fun _ : Unit ↦ M_hat) ε_sdmd ∧
      (∃ hM : ‖M‖ ≤ 1, w = invOneSubSmul γ hγ₀ hγ₁ M hM r_π) ∧
      (∃ hM_hat : ‖M_hat‖ ≤ 1, w_hat = invOneSubSmul γ hγ₀ hγ₁ M_hat hM_hat r_π) ∧
      ‖w‖ ≤ W_max ∧ (∀ s, V s = inner ℝ w (g s)) ∧ (∀ s, V_hat s = inner ℝ w_hat (g s)) ∧
      (∀ k s, optBellmanOp P r γ (policyValue P r hγ₀ hγ₁ (π_ppo k)) s -
        policyBellmanOp P r γ (π_ppo (k + 1)) (policyValue P r hγ₀ hγ₁ (π_ppo k)) s ≤
          2 * γ * ε_ppo) := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let r : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let K_lin : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := fun a ↦
    { toFun := exactCondExpOp P a
      map_add' := fun f g ↦ by ext s; simp [exactCondExpOp_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext s; simp only [exactCondExpOp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦ by ring }
  let K_exact : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := fun a ↦ (K_lin a).toContinuousLinearMap
  let K_hat : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := fun a ↦ (3 / 4 : ℝ) • K_exact a
  have hK_norm : ∀ a, ‖K_exact a‖ ≤ 1 := fun a ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun s ↦ ?_
    have heval : exactCondExpOp P a f s = f a := by
      simp only [exactCondExpOp_apply, P, PMF.pure_apply, Fin.sum_univ_two]; fin_cases a <;> simp
    change |exactCondExpOp P a f s| ≤ ‖f‖; rw [heval]; exact norm_le_pi_norm f a
  have hK_hat_norm : ∀ a, ‖K_hat a‖ ≤ 1 := fun a ↦ by
    dsimp [K_hat]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hK_norm a]
  have hK_err : ∀ a, ‖K_exact a - K_hat a‖ ≤ 1 / 4 := fun a ↦ by
    have heq : K_exact a - K_hat a = (1 / 4 : ℝ) • K_exact a := by dsimp [K_hat]; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hK_norm a]
  have hoptV : optValue P r hγ₀ hγ₁ = fun _ ↦ 2 := by
    symm; refine optValue_unique P r hγ₀ hγ₁ ?_; ext s; rw [optBellmanOp_apply]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · fin_cases a <;> simp [bellmanActionVal_def, P, r, PMF.pure_apply]; norm_num
    · have h1 := Finset.le_sup' (fun a ↦ bellmanActionVal P r (1 / 2) (fun _ ↦ 2) s a)
        (Finset.mem_univ (1 : Fin 2))
      have h2 : bellmanActionVal P r (1 / 2) (fun _ ↦ 2) s 1 = 2 := by
        simp [bellmanActionVal_def, P, r, PMF.pure_apply]; norm_num
      linarith
  have hoptQ : ∀ s a, optQVal P r hγ₀ hγ₁ (s, a) = if a = 1 then 2 else 1 := fun s a ↦ by
    rw [optQVal_eq_bellmanActionVal_optValue, hoptV]
    fin_cases a <;> simp [bellmanActionVal_def, P, r, PMF.pure_apply]; norm_num
  let Q : ℕ → Fin 2 × Fin 2 → ℝ := fun _ ↦ optQVal P r hγ₀ hγ₁
  let e : ℕ → Fin 2 × Fin 2 → ℝ := fun k ↦
    Q (k + 1) - approxQBellmanOp (fun a f ↦ K_hat a f) r (1 / 2) (Q k)
  have hQ_norm : ∀ k, ‖Q k‖ ≤ 2 := fun k ↦ by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun ⟨s, a⟩ ↦ ?_
    dsimp [Q]; rw [hoptQ]; fin_cases a <;> norm_num
  have he_norm : ∀ k, ‖e k‖ ≤ 1 / 4 := fun k ↦ by
    have h0 := bellmanTarget_estimation_error P (fun a f ↦ K_hat a f) r hγ₀
      (by norm_num : (0 : ℝ) ≤ 1 / 4) Set.univ
      (fun a f _ ↦ (ContinuousLinearMap.le_opNorm (K_exact a - K_hat a) f).trans
        (mul_le_mul_of_nonneg_right (hK_err a) (norm_nonneg f)))
      (Set.mem_univ _) (hQ_norm 0)
    have heq : e k = exactQBellmanOp P r (1 / 2) (Q 0) -
        approxQBellmanOp (fun a f ↦ K_hat a f) r (1 / 2) (Q 0) := by
      dsimp [e, Q]; rw [exactQBellmanOp_optQVal]
    rw [heq]; linarith
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun s ↦ EuclideanSpace.single s 1
  have hg_norm : ∀ s, ‖g s‖ ≤ 1 := fun s ↦ by simp [g, PiLp.norm_single]
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • 1
  let M_hat : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • 1
  have h1_norm : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hM : ‖M‖ ≤ 1 := by dsimp [M]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hM_hat : ‖M_hat‖ ≤ 1 := by
    dsimp [M_hat]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hM_err : ‖M_hat - M‖ ≤ 1 / 4 := by
    have heq : M_hat - M = (-1 / 4 : ℝ) •
        (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by dsimp [M_hat, M]; module
    rw [heq, norm_smul, Real.norm_eq_abs]; norm_num at *
  let r_π : EuclideanSpace ℝ (Fin 2) := g 0 + g 1
  let w : EuclideanSpace ℝ (Fin 2) := invOneSubSmul (1 / 2) hγ₀ hγ₁ M hM r_π
  let w_hat : EuclideanSpace ℝ (Fin 2) := invOneSubSmul (1 / 2) hγ₀ hγ₁ M_hat hM_hat r_π
  have hw_norm : ‖w‖ ≤ 4 := by
    have hr_norm : ‖r_π‖ ≤ 2 :=
      (norm_add_le (g 0) (g 1)).trans (by linarith [hg_norm 0, hg_norm 1])
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (norm_invOneSubSmul_le (1 / 2) hγ₀ hγ₁ M hM ContinuousLinearMap.norm_id_le)
        hr_norm (norm_nonneg _) (by norm_num)).trans (by norm_num))
  let π_opt : Fin 2 → Fin 2 := fun _ ↦ 1
  have hpi_val : policyValue P r hγ₀ hγ₁ π_opt = optValue P r hγ₀ hγ₁ := by
    rw [hoptV]; symm; refine policyValue_unique P r hγ₀ hγ₁ π_opt ?_; ext s
    simp [policyBellmanOp_apply, bellmanActionVal_def, π_opt, P, r, PMF.pure_apply]; norm_num
  have he_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖e k‖) :=
    ⟨1 / 4, eventually_atTop.mpr ⟨0, fun k _ ↦ he_norm k⟩⟩
  refine ⟨P, r, 1 / 2, 1 / 4, 2, 1 / 4, 1, 4, 1 / 8, hγ₀, hγ₁, K_exact, K_hat, Q, e,
    fun _ ↦ 1, g, M, M_hat, r_π, w, w_hat, fun s ↦ inner ℝ w (g s),
    fun s ↦ inner ℝ w_hat (g s), fun _ ↦ π_opt, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨hK_norm, hK_hat_norm, hK_err⟩, hQ_norm, fun k ↦ by dsimp [e]; abel, ?_,
    fun k s a ↦ by dsimp [Q]; rw [hoptQ, hoptQ]; fin_cases a <;> norm_num,
    hg_norm, ⟨fun _ ↦ hM, fun _ ↦ hM_hat, fun _ ↦ by rw [norm_sub_rev]; exact hM_err⟩,
    ⟨hM, rfl⟩, ⟨hM_hat, rfl⟩, hw_norm, fun _ ↦ rfl, fun _ ↦ rfl, fun k s ↦ ?_⟩
  · refine (Filter.limsup_le_iff
      (isCoboundedUnder_le_of_le atTop fun k ↦ norm_nonneg (e k)) he_bdd).mpr fun c hc ↦ ?_
    exact eventually_atTop.mpr ⟨0, fun k _ ↦ (he_norm k).trans_lt hc⟩
  · rw [hpi_val, optBellmanOp_optValue, ← hpi_val, policyBellmanOp_policyValue]; norm_num

end Papers.arxiv_2509_04265

end
