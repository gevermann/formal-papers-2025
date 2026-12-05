module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04662.RobustTDError

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Pathwise Drift Bounds and Markovian Bias Bound for Robust-TD

This module formalizes the deterministic pathwise drift bounds and the Markovian bias
expectation bound via splitting and conditional Markov mixing of Sreejeet Maity and Aritra Mitra,
*Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental Limits*
(`Main.tex`, `arXiv:2502.04662v1`).

## Main declarations

- `Papers.arxiv_2502_04662.driftScaleConst`, `Papers.arxiv_2502_04662.driftConst`,
  `Papers.arxiv_2502_04662.norm_robustTDIter_le_of_Icc`,
  `Papers.arxiv_2502_04662.norm_robustTDIter_sub_lag_le`,
  `Papers.arxiv_2502_04662.norm_robustTDIter_sub_lag_sq_le`,
  `Papers.arxiv_2502_04662.tdErrorSq_burnIn_add_lag_le`:
  deterministic pathwise drift and initial post-lag MSE bounds.
- `Papers.arxiv_2502_04662.condExp_pair_succ_onlineHuberTDLaw`,
  `Papers.arxiv_2502_04662.markovBiasConst`,
  `Papers.arxiv_2502_04662.integral_markovBiasTerm_le`,
  `Papers.arxiv_2502_04662.integral_markovBiasTerm_le_onlineHuberTDLaw`:
  conditional two-step transition identity and Markovian bias expectation bound.

## Source correspondence

- `\label{lemm:drift}`, `\label{eqn:drift_int2}` (`Main.tex:884–925`):
  `norm_robustTDIter_le_of_Icc`, `norm_robustTDIter_sub_lag_le`,
  `norm_robustTDIter_sub_lag_sq_le`, `tdErrorSq_burnIn_add_lag_le`.
- `\label{lemm:mixing}` (`Main.tex:929–991`):
  `condExp_pair_succ_onlineHuberTDLaw`, `markovBiasConst`, `integral_markovBiasTerm_le`,
  `integral_markovBiasTerm_le_onlineHuberTDLaw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix InnerProductSpace Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

private lemma int_abs_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (B : ℝ) (hbd : ∀ ω, |f ω| ≤ B) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B <| .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd ω)

/-! ### 1. Pathwise Drift Bounds -/

section DriftBounds

/-- Linear drift scale constant `6 * C + 11`. -/
def driftScaleConst (C : ℝ) : ℝ :=
  6 * C + 11

lemma driftScaleConst_def (C : ℝ) : driftScaleConst C = 6 * C + 11 := by
  rfl

/-- Quadratic drift constant `2 * (6 * C + 11) ^ 2`. -/
def driftConst (C : ℝ) : ℝ :=
  2 * driftScaleConst C ^ 2

lemma driftConst_def (C : ℝ) : driftConst C = 2 * driftScaleConst C ^ 2 := by
  rfl

lemma driftConst_nonneg (C : ℝ) : 0 ≤ driftConst C := by
  rw [driftConst_def]
  positivity

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le_two ?_
  rw [← Real.exp_nat_mul]
  norm_num
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

private lemma one_add_two_mul_pow_le_two {α : ℝ} (hα : 0 ≤ α) {τPrime ℓ : ℕ}
    (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hℓ : ℓ ≤ τPrime) :
    (1 + 2 * α) ^ ℓ ≤ 2 := by
  have h1 : 1 + 2 * α ≤ Real.exp (2 * α) := by
    linarith [Real.add_one_le_exp (2 * α)]
  have h2 : (1 + 2 * α) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * (2 * α)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h1 ℓ
  have hℓ_le : (ℓ : ℝ) ≤ (τPrime : ℝ) := by exact_mod_cast hℓ
  have hexp : (ℓ : ℝ) * (2 * α) ≤ 1 / 4 := by nlinarith
  exact h2.trans ((Real.exp_le_exp.mpr hexp).trans exp_quarter_le_two)

private lemma norm_sub_le_sum_range {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → E)
    (m : ℕ) : ∀ d : ℕ, ‖f (m + d) - f m‖ ≤ ∑ j ∈ range d, ‖f (m + j + 1) - f (m + j)‖
  | 0 => by simp
  | d + 1 => by
      have htri : ‖f (m + (d + 1)) - f m‖ ≤
          ‖f (m + d + 1) - f (m + d)‖ + ‖f (m + d) - f m‖ := by
        simpa [Nat.add_assoc, sub_add_sub_cancel] using
          norm_add_le (f (m + d + 1) - f (m + d)) (f (m + d) - f m)
      rw [sum_range_succ]
      linarith [norm_sub_le_sum_range f m d]

variable {S : Type*} {K : ℕ}

private lemma norm_robustTDIter_add_le {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime : ℕ} {σ₁ ε : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin K)) {s : ℕ → S} {rTilde : ℕ → ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hα : 0 ≤ α) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hb : ∀ k ≥ TBar,
      ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde k‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (m : ℕ) (hm : TBar ≤ m) :
    ∀ j : ℕ, j ≤ τPrime →
      ‖robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde (m + j)‖ ≤
        2 * ‖robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde m‖ +
          (1 / 4) * ((2 * C + 1) * Real.sqrt (K : ℝ) * σ) := by
  let θ := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
  let B_b : ℝ := (2 * C * Real.sqrt (K : ℝ) + 1) * σ
  have hBb_nn : 0 ≤ B_b := by positivity
  have hstep_ind : ∀ j : ℕ,
      ‖θ (m + j)‖ ≤
        (1 + 2 * α) ^ j * ‖θ m‖ + (α * B_b) * ∑ ℓ ∈ range j, (1 + 2 * α) ^ ℓ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hsucc : θ (m + j + 1) =
          θ (m + j) + α • (tdMatrix ϕ γ (s (m + j)) (s (m + j + 1)) (θ (m + j)) +
            robustRewardVec ϕ C τMix T σ₁ ε s rTilde (m + j)) := by
        simpa [θ, robustTDDirection_def] using
          robustTDIter_succ_of_ge ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde (by omega : TBar ≤ m + j)
      have hA : ‖tdMatrix ϕ γ (s (m + j)) (s (m + j + 1)) (θ (m + j))‖ ≤ 2 * ‖θ (m + j)‖ :=
        ((tdMatrix ϕ γ _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_tdMatrix_le_two hϕ hγ0 hγ1 _ _) (norm_nonneg _))
      have h1 : ‖θ (m + j + 1)‖ ≤ (1 + 2 * α) * ‖θ (m + j)‖ + α * B_b := by
        rw [hsucc]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
        have htri := (norm_add_le _ _).trans (add_le_add hA (hb (m + j) (by omega)))
        nlinarith [mul_le_mul_of_nonneg_left htri hα]
      have hsum_id : (1 + 2 * α) * (∑ ℓ ∈ range j, (1 + 2 * α) ^ ℓ) + 1 =
          ∑ ℓ ∈ range (j + 1), (1 + 2 * α) ^ ℓ := by
        rw [mul_sum, sum_range_succ', pow_zero]
        refine congrArg (· + 1) (sum_congr rfl fun ℓ _ ↦ ?_)
        rw [← pow_succ']
      calc
        ‖θ (m + (j + 1))‖ = ‖θ (m + j + 1)‖ := by rw [Nat.add_assoc]
        _ ≤ (1 + 2 * α) * ‖θ (m + j)‖ + α * B_b := h1
        _ ≤ (1 + 2 * α) * ((1 + 2 * α) ^ j * ‖θ m‖ +
              (α * B_b) * ∑ ℓ ∈ range j, (1 + 2 * α) ^ ℓ) + α * B_b :=
            add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl
        _ = (1 + 2 * α) ^ (j + 1) * ‖θ m‖ +
              (α * B_b) * ∑ ℓ ∈ range (j + 1), (1 + 2 * α) ^ ℓ := by
            rw [← hsum_id, pow_succ']; ring
  intro j hj
  have hpow : (1 + 2 * α) ^ j ≤ 2 := one_add_two_mul_pow_le_two hα hατ hj
  have hsum : ∑ ℓ ∈ range j, (1 + 2 * α) ^ ℓ ≤ 2 * (τPrime : ℝ) := by
    refine (sum_le_sum fun ℓ hℓ ↦
      one_add_two_mul_pow_le_two hα hατ ((mem_range.mp hℓ).le.trans hj)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    have hj_le : (j : ℝ) ≤ (τPrime : ℝ) := by exact_mod_cast hj
    nlinarith
  have hK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hK))
  have hBb_le : B_b ≤ (2 * C + 1) * Real.sqrt (K : ℝ) * σ := by
    dsimp only [B_b]; nlinarith [hK1, hC, hσ]
  have hαB : α * B_b * ∑ ℓ ∈ range j, (1 + 2 * α) ^ ℓ ≤ (1 / 4) * B_b := by
    calc
      α * B_b * ∑ ℓ ∈ range j, (1 + 2 * α) ^ ℓ ≤ α * B_b * (2 * (τPrime : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hα hBb_nn)
      _ = 2 * (α * (τPrime : ℝ)) * B_b := by ring
      _ ≤ 2 * (1 / 8) * B_b := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hατ zero_le_two) hBb_nn
      _ = (1 / 4) * B_b := by ring
  exact (hstep_ind j).trans (add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (hαB.trans (by linarith)))

/-- Intermediate drift norm bound on the lag interval `[t - τPrime, t]`. -/
theorem norm_robustTDIter_le_of_Icc {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime t k : ℕ} {σ₁ ε : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin K)) {s : ℕ → S} {rTilde : ℕ → ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hα : 0 ≤ α) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hb : ∀ r ≥ TBar,
      ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde r‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (ht : TBar + τPrime ≤ t) (hk1 : t - τPrime ≤ k) (hk2 : k ≤ t) :
    ‖robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde k‖ ≤
      2 * ‖robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde (t - τPrime)‖ +
        (1 / 4) * ((2 * C + 1) * Real.sqrt (K : ℝ) * σ) := by
  have hk_eq : k = (t - τPrime) + (k - (t - τPrime)) := by omega
  rw [hk_eq]
  exact norm_robustTDIter_add_le hϕ θ₀ hγ0 hγ1 hα hατ hK hC hσ hb (t - τPrime) (by omega)
    (k - (t - τPrime)) (by omega)

/-- Linear pathwise drift bound $\Vert \theta_t - \theta_{t-\tau'} \Vert_2 \le
8\alpha\tau'\Vert \theta_t - \theta^* \Vert_2 +
(6C + 11)\alpha\tau'\sqrt{K}\sigma$. -/
theorem norm_robustTDIter_sub_lag_le {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime t : ℕ} {σ₁ ε : ℝ}
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {s : ℕ → S} {rTilde : ℕ → ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hα : 0 ≤ α) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hθStar : ‖θStar‖ ≤ σ) (hb : ∀ r ≥ TBar,
      ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde r‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (ht : TBar + τPrime ≤ t) :
    let θ := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
    ‖θ t - θ (t - τPrime)‖ ≤
      8 * α * (τPrime : ℝ) * ‖θ t - θStar‖ +
        driftScaleConst C * α * (τPrime : ℝ) * Real.sqrt (K : ℝ) * σ := by
  intro θ
  let m := t - τPrime
  have hm_eq : m + τPrime = t := by omega
  have hK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hK))
  have hBb_le : (2 * C * Real.sqrt (K : ℝ) + 1) * σ ≤ (2 * C + 1) * Real.sqrt (K : ℝ) * σ := by
    nlinarith [hK1, hC, hσ]
  let B_s : ℝ := (2 * C + 1) * Real.sqrt (K : ℝ) * σ
  have hstep : ∀ j ∈ range τPrime,
      ‖θ (m + j + 1) - θ (m + j)‖ ≤ α * (4 * ‖θ m‖ + (3 / 2) * B_s) := by
    intro j hj
    have hj_lt : j < τPrime := mem_range.mp hj
    have hsucc : θ (m + j + 1) - θ (m + j) =
        α • (tdMatrix ϕ γ (s (m + j)) (s (m + j + 1)) (θ (m + j)) +
          robustRewardVec ϕ C τMix T σ₁ ε s rTilde (m + j)) := by
      have hsuc := robustTDIter_succ_of_ge ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
        (by omega : TBar ≤ m + j)
      change θ (m + j + 1) = θ (m + j) + α • _ at hsuc
      rw [hsuc, add_sub_cancel_left, robustTDDirection_def]
    have hA : ‖tdMatrix ϕ γ (s (m + j)) (s (m + j + 1)) (θ (m + j))‖ ≤ 2 * ‖θ (m + j)‖ :=
      ((tdMatrix ϕ γ _ _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_tdMatrix_le_two hϕ hγ0 hγ1 _ _) (norm_nonneg _))
    have hθj := norm_robustTDIter_add_le hϕ θ₀ hγ0 hγ1 hα hατ hK hC hσ hb m (by omega) j hj_lt.le
    have htri := (norm_add_le _ _).trans (add_le_add hA ((hb (m + j) (by omega)).trans hBb_le))
    rw [hsucc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (by linarith) hα
  have hsum : ‖θ t - θ m‖ ≤ α * (τPrime : ℝ) * (4 * ‖θ m‖ + (3 / 2) * B_s) := by
    rw [← hm_eq]
    refine (norm_sub_le_sum_range θ m τPrime).trans ?_
    refine (sum_le_sum hstep).trans_eq ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  have hm_tri : ‖θ m‖ ≤ ‖θ t - θ m‖ + ‖θ t‖ := by
    have h := norm_sub_le (θ t) (θ t - θ m)
    simpa using h.trans_eq (add_comm _ _)
  have hre : ‖θ t - θ m‖ ≤
      (1 / 2 : ℝ) * ‖θ t - θ m‖ + 4 * α * (τPrime : ℝ) * ‖θ t‖ +
        (3 / 2 : ℝ) * α * (τPrime : ℝ) * B_s := by
    have hατ_nn : 0 ≤ α * (τPrime : ℝ) := mul_nonneg hα (Nat.cast_nonneg _)
    calc
      ‖θ t - θ m‖ ≤ 4 * (α * (τPrime : ℝ)) * ‖θ m‖ + (3 / 2) * (α * (τPrime : ℝ)) * B_s := by
        linarith only [hsum]
      _ ≤ 4 * (α * (τPrime : ℝ)) * (‖θ t - θ m‖ + ‖θ t‖) +
            (3 / 2) * (α * (τPrime : ℝ)) * B_s := by gcongr
      _ ≤ 4 * (1 / 8) * ‖θ t - θ m‖ + 4 * (α * (τPrime : ℝ)) * ‖θ t‖ +
            (3 / 2) * (α * (τPrime : ℝ)) * B_s := by
        have h1 : 4 * (α * (τPrime : ℝ)) * ‖θ t - θ m‖ ≤ 4 * (1 / 8) * ‖θ t - θ m‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hατ (by norm_num)) (norm_nonneg _)
        linarith
      _ = (1 / 2 : ℝ) * ‖θ t - θ m‖ + 4 * α * (τPrime : ℝ) * ‖θ t‖ +
            (3 / 2 : ℝ) * α * (τPrime : ℝ) * B_s := by ring
  have hθt_tri : ‖θ t‖ ≤ ‖θ t - θStar‖ + Real.sqrt (K : ℝ) * σ := by
    have htri : ‖θ t‖ ≤ ‖θ t - θStar‖ + ‖θStar‖ := norm_le_norm_sub_add _ _
    nlinarith [hθStar, hK1, hσ]
  have hατ_nn : 0 ≤ α * (τPrime : ℝ) := mul_nonneg hα (Nat.cast_nonneg _)
  have h8 : ‖θ t - θ m‖ ≤ 8 * α * (τPrime : ℝ) * ‖θ t‖ + 3 * α * (τPrime : ℝ) * B_s := by
    linarith
  have hfin : 8 * α * (τPrime : ℝ) * ‖θ t‖ + 3 * α * (τPrime : ℝ) * B_s ≤
      8 * α * (τPrime : ℝ) * ‖θ t - θStar‖ +
        driftScaleConst C * α * (τPrime : ℝ) * Real.sqrt (K : ℝ) * σ := by
    rw [driftScaleConst_def]
    have hmul : 8 * (α * (τPrime : ℝ)) * ‖θ t‖ ≤
        8 * (α * (τPrime : ℝ)) * (‖θ t - θStar‖ + Real.sqrt (K : ℝ) * σ) :=
      mul_le_mul_of_nonneg_left hθt_tri (by positivity)
    dsimp only [B_s] at *
    linarith [hmul]
  exact h8.trans hfin

/-- Squared pathwise drift bound $\Vert \theta_t - \theta_{t-\tau'} \Vert_2^2 \le
128\alpha^2 \tau'^2 d_t + \mathrm{driftConst}(C) \alpha^2 \tau'^2 K \sigma^2$. -/
theorem norm_robustTDIter_sub_lag_sq_le {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime t : ℕ} {σ₁ ε : ℝ}
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {s : ℕ → S} {rTilde : ℕ → ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hα : 0 ≤ α) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hθStar : ‖θStar‖ ≤ σ) (hb : ∀ r ≥ TBar,
      ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde r‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (ht : TBar + τPrime ≤ t) :
    let θ := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
    ‖θ t - θ (t - τPrime)‖ ^ 2 ≤
      128 * α ^ 2 * (τPrime : ℝ) ^ 2 * tdErrorSq (θ t) θStar +
        driftConst C * α ^ 2 * (τPrime : ℝ) ^ 2 * (K : ℝ) * σ ^ 2 := by
  intro θ
  have hlin := norm_robustTDIter_sub_lag_le hϕ θ₀ θStar hγ0 hγ1 hα hατ hK hC hσ hθStar hb ht
  dsimp only at hlin
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have h2ab : (8 * α * (τPrime : ℝ) * ‖θ t - θStar‖ +
      driftScaleConst C * α * (τPrime : ℝ) * Real.sqrt (K : ℝ) * σ) ^ 2 ≤
      2 * (8 * α * (τPrime : ℝ) * ‖θ t - θStar‖) ^ 2 +
        2 * (driftScaleConst C * α * (τPrime : ℝ) * Real.sqrt (K : ℝ) * σ) ^ 2 := by
    nlinarith [sq_nonneg (8 * α * (τPrime : ℝ) * ‖θ t - θStar‖ -
      driftScaleConst C * α * (τPrime : ℝ) * Real.sqrt (K : ℝ) * σ)]
  refine (hsq.trans h2ab).trans_eq ?_
  rw [driftConst_def, tdErrorSq_def, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  ring

/-- Initial post-lag squared error bound $d_{\bar{T}+\tau'} \le (2C + 4)^2 K \sigma^2$. -/
theorem tdErrorSq_burnIn_add_lag_le {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime : ℕ} {σ₁ ε : ℝ}
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {s : ℕ → S} {rTilde : ℕ → ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hα : 0 ≤ α) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hθStar : ‖θStar‖ ≤ σ) (hθ₀ : ‖θ₀‖ ≤ σ) (hb : ∀ r ≥ TBar,
      ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde r‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ) :
    let θ := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
    tdErrorSq (θ (TBar + τPrime)) θStar ≤ (2 * C + 4) ^ 2 * (K : ℝ) * σ ^ 2 := by
  intro θ
  have hK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hK))
  have hlag : ‖θ (TBar + τPrime)‖ ≤
      2 * ‖θ₀‖ + (1 / 4) * ((2 * C + 1) * Real.sqrt (K : ℝ) * σ) := by
    have h0 := norm_robustTDIter_add_le hϕ θ₀ hγ0 hγ1 hα hατ hK hC hσ hb TBar le_rfl τPrime le_rfl
    simpa [θ, robustTDIter_eq_init_of_le] using h0
  have hnorm : ‖θ (TBar + τPrime) - θStar‖ ≤ (2 * C + 4) * Real.sqrt (K : ℝ) * σ := by
    have htri := norm_sub_le (θ (TBar + τPrime)) θStar
    have hθ₀K : ‖θ₀‖ ≤ Real.sqrt (K : ℝ) * σ := by nlinarith [hθ₀, hK1, hσ]
    have hθSK : ‖θStar‖ ≤ Real.sqrt (K : ℝ) * σ := by nlinarith [hθStar, hK1, hσ]
    have hC1 : 0 ≤ (2 * C + 1) * Real.sqrt (K : ℝ) * σ := by positivity
    linarith
  rw [tdErrorSq_def]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]

end DriftBounds

/-! ### 2. Markovian Bias Bound -/

section MarkovBiasBounds

private lemma markovKernel_pow_singleton {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    ∀ (d : ℕ) (u v : S), (markovKernel hP ^ d) u {v} = ENNReal.ofReal ((P ^ d) u v)
  | 0, u, v => by
      rw [pow_zero, show (1 : Kernel S S) u = Measure.dirac u from Kernel.id_apply u, pow_zero,
        Matrix.one_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases h : u = v <;> simp [h]
  | k + 1, u, v => by
      rw [add_comm k 1, Kernel.pow_add, pow_one, Kernel.comp_apply,
        Measure.bind_apply (measurableSet_singleton v) (Kernel.aemeasurable _), lintegral_fintype]
      simp_rw [markovKernel_apply_singleton, markovKernel_pow_singleton hP k]
      rw [add_comm 1 k, pow_succ, Matrix.mul_apply,
        ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg ((hP.pow k).nonneg u z) (hP.nonneg z v)]
      exact sum_congr rfl fun z _ ↦ by rw [ENNReal.ofReal_mul ((hP.pow k).nonneg u z), mul_comm]

private lemma integral_indicator_pair_markovChainLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (s₁ u v : S) (d : ℕ) :
    ∫ traj, (if traj d = u ∧ traj (d + 1) = v then (1 : ℝ) else 0)
        ∂(markovChainLaw (Measure.dirac s₁) (markovKernel hP)) =
      (P ^ d) s₁ u * P u v := by
  let μ := markovChainLaw (Measure.dirac s₁) (markovKernel hP)
  have hpair_meas : Measurable (fun traj : ℕ → S ↦ (traj d, traj (d + 1))) :=
    (measurable_pi_apply d).prodMk (measurable_pi_apply (d + 1))
  have hind : (fun traj : ℕ → S ↦ if traj d = u ∧ traj (d + 1) = v then (1 : ℝ) else 0) =
      ((fun traj : ℕ → S ↦ (traj d, traj (d + 1))) ⁻¹' ({(u, v)} : Set (S × S))).indicator
        (fun _ ↦ 1) := by
    ext traj
    by_cases h1 : traj d = u <;> by_cases h2 : traj (d + 1) = v <;> simp [h1, h2]
  have hmeas_uv : ((μ.map fun x ↦ x d) ⊗ₘ markovKernel hP) {(u, v)} =
      ENNReal.ofReal ((P ^ d) s₁ u * P u v) := by
    rw [Measure.compProd_apply (measurableSet_singleton (u, v)), lintegral_fintype]
    have hterm (a : S) :
        markovKernel hP a (Prod.mk a ⁻¹' ({(u, v)} : Set (S × S))) * ((μ.map fun x ↦ x d) {a}) =
          if a = u then ENNReal.ofReal ((P ^ d) s₁ u * P u v) else 0 := by
      by_cases ha : a = u
      · subst ha
        have hfib : Prod.mk a ⁻¹' ({(a, v)} : Set (S × S)) = {v} := by ext b; simp
        have hmap_eval : (μ.map fun x ↦ x d) {a} = ENNReal.ofReal ((P ^ d) s₁ a) := by
          rw [Measure.markovChainLaw_map_eval,
            Measure.bind_apply (measurableSet_singleton a) (Kernel.aemeasurable _),
            lintegral_dirac' _ Measurable.of_discrete, markovKernel_pow_singleton hP]
        simp only [hfib, hmap_eval, markovKernel_apply_singleton, ↓reduceIte]
        rw [mul_comm, ← ENNReal.ofReal_mul ((hP.pow d).nonneg s₁ a)]
      · have hfib : Prod.mk a ⁻¹' ({(u, v)} : Set (S × S)) = ∅ := by ext b; simp [ha]
        simp [hfib, ha]
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
    simp
  rw [hind, integral_indicator (hpair_meas (measurableSet_singleton (u, v))), setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def,
    ← Measure.map_apply hpair_meas (measurableSet_singleton (u, v)),
    markovChainLaw_map_pair_succ (Measure.dirac s₁) (markovKernel hP) d, hmeas_uv,
    ENNReal.toReal_ofReal (mul_nonneg ((hP.pow d).nonneg s₁ u) (hP.nonneg u v))]

/-- Conditional two-step Markov transition identity under `onlineHuberTDLaw` given the history
`tdHistorySigma`. -/
theorem condExp_pair_succ_onlineHuberTDLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {D Q : S → Measure ℝ} (hD_prob : ∀ x,
      IsProbabilityMeasure (D x)) (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k d : ℕ) (u v : S) :
    (onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1)[fun ω ↦
        if trajState ω (k + d) = u ∧ trajState ω (k + d + 1) = v then (1 : ℝ) else 0 |
        tdHistorySigma (fun n ω ↦ trajState ω n) (fun n ω ↦ trajObsReward ω n) k] =ᵐ[
      onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1]
      fun ω ↦ (P ^ d) (trajState ω k) u * P u v := by
  let f : (ℕ → S) → ℝ := fun traj ↦ if traj d = u ∧ traj (d + 1) = v then (1 : ℝ) else 0
  have hsu : MeasurableSet {traj : ℕ → S | traj d = u} :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ S) d) (measurableSet_singleton u)
  have hsv : MeasurableSet {traj : ℕ → S | traj (d + 1) = v} :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ S) (d + 1)) (measurableSet_singleton v)
  have hf_meas : Measurable f := .ite (hsu.inter hsv) measurable_const measurable_const
  have hf_bd : ∀ traj, |f traj| ≤ 1 := fun traj ↦ by dsimp [f]; split_ifs <;> norm_num
  filter_upwards [condExp_futureState_onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1 k
    hf_meas hf_bd] with ω hω
  simpa [f, Nat.add_assoc] using
    hω.trans (integral_indicator_pair_markovChainLaw hP (trajState ω k) u v d)

/-- Explicit Markovian bias universal constant `2 * (605 + 5 * driftConst C)`. -/
def markovBiasConst (C : ℝ) : ℝ :=
  2 * (605 + 5 * driftConst C)

lemma markovBiasConst_def (C : ℝ) : markovBiasConst C = 2 * (605 + 5 * driftConst C) := by
  rfl

lemma markovBiasConst_pos (C : ℝ) : 0 < markovBiasConst C := by
  rw [markovBiasConst_def]
  have := driftConst_nonneg C
  positivity

private lemma pathwise_T1_T3_T4_le {S : Type*} [Fintype S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ}
    {τMix T TBar τPrime t : ℕ} {σ₁ ε : ℝ} (θ₀ θStar : EuclideanSpace ℝ (Fin K))
    {s : ℕ → S} {rTilde : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα : 0 < α)
    (hτPrime : 1 ≤ τPrime) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hσ : 0 ≤ σ) (hθStar : ‖θStar‖ ≤ σ) (hb : ∀ r ≥ TBar,
      ‖robustRewardVec ϕ C τMix T σ₁ ε s rTilde r‖ ≤ (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (ht : TBar + τPrime ≤ t) :
    let θ := robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde
    let θ_lag := θ (t - τPrime)
    let A_t := tdMatrix ϕ γ (s t) (s (t + 1))
    let A_bar := steadyTDMatrix P π ϕ γ
    let T₁ := ⟪θ t - θ_lag, (A_t - A_bar) (θ t)⟫_ℝ
    let T₃ := ⟪θ_lag - θStar, A_t (θ t - θ_lag)⟫_ℝ
    let T₄ := ⟪θ_lag - θStar, A_bar (θ_lag - θ t)⟫_ℝ
    T₁ + T₃ + T₄ ≤
      596 * α * (τPrime : ℝ) * tdErrorSq (θ t) θStar +
        (16 + (9 / 2) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
  intro θ θ_lag A_t A_bar T₁ T₃ T₄
  have hτ_pos : (0 : ℝ) < (τPrime : ℝ) := by exact_mod_cast (by omega : 0 < τPrime)
  have hη : 0 < α * (τPrime : ℝ) := mul_pos hα hτ_pos
  have hAt : ‖A_t‖ ≤ 2 := norm_tdMatrix_le_two hϕ hγ0 hγ1 (s t) (s (t + 1))
  have hAbar : ‖A_bar‖ ≤ 2 := norm_steadyTDMatrix_le_two hP hπ_prob hϕ hγ0 hγ1
  have hdrift := norm_robustTDIter_sub_lag_sq_le hϕ θ₀ θStar hγ0 hγ1 hα.le hατ hK hC hσ hθStar hb ht
  dsimp only at hdrift
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hσK : σ ^ 2 ≤ (K : ℝ) * σ ^ 2 := le_mul_of_one_le_left (sq_nonneg σ) hK1
  have ham (c a b : ℝ) (hc : 0 < c) : 2 * a * b ≤ c * a ^ 2 + b ^ 2 / c :=
    le_of_mul_le_mul_left (by
      rw [mul_add, mul_div_cancel₀ _ hc.ne']
      nlinarith [sq_nonneg (c * a - b)]) hc
  have hT1 : T₁ ≤ (1 / (2 * (α * τPrime))) * ‖θ t - θ_lag‖ ^ 2 +
      16 * (α * τPrime) * tdErrorSq (θ t) θStar + 16 * (α * τPrime) * (K : ℝ) * σ ^ 2 := by
    have h1 : T₁ ≤ (1 / 2) * ((α * τPrime) * ‖(A_t - A_bar) (θ t)‖ ^ 2 +
        ‖θ t - θ_lag‖ ^ 2 / (α * τPrime)) := by
      have hcs := real_inner_le_norm (θ t - θ_lag) ((A_t - A_bar) (θ t))
      have ham1 := ham (α * τPrime) ‖(A_t - A_bar) (θ t)‖ ‖θ t - θ_lag‖ hη
      linarith
    have hdiff_sq : ‖(A_t - A_bar) (θ t)‖ ^ 2 ≤ 16 * ‖θ t‖ ^ 2 := by
      have hn : ‖(A_t - A_bar) (θ t)‖ ≤ 4 * ‖θ t‖ := by
        have hsub : ‖(A_t - A_bar) (θ t)‖ ≤ ‖A_t (θ t)‖ + ‖A_bar (θ t)‖ := by
          simpa [sub_apply] using norm_sub_le (A_t (θ t)) (A_bar (θ t))
        linarith [(A_t.le_opNorm (θ t)).trans (mul_le_mul_of_nonneg_right hAt (norm_nonneg _)),
          (A_bar.le_opNorm (θ t)).trans (mul_le_mul_of_nonneg_right hAbar (norm_nonneg _))]
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
    have hθt_sq : ‖θ t‖ ^ 2 ≤ 2 * tdErrorSq (θ t) θStar + 2 * σ ^ 2 := by
      have htri : ‖θ t‖ ≤ ‖θ t - θStar‖ + ‖θStar‖ := norm_le_norm_sub_add _ _
      rw [tdErrorSq_def]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖θ t - θStar‖ - ‖θStar‖),
        pow_le_pow_left₀ (norm_nonneg _) hθStar 2]
    have h2 : (1 / 2) * ((α * τPrime) * ‖(A_t - A_bar) (θ t)‖ ^ 2) ≤
        16 * (α * τPrime) * tdErrorSq (θ t) θStar + 16 * (α * τPrime) * (K : ℝ) * σ ^ 2 := by
      nlinarith [hdiff_sq, hθt_sq, hσK, hη]
    have hdiv : (1 / 2 : ℝ) * (‖θ t - θ_lag‖ ^ 2 / (α * τPrime)) =
        (1 / (2 * (α * τPrime))) * ‖θ t - θ_lag‖ ^ 2 := by ring
    linarith [h1, h2, hdiv]
  have hlag_sq : ‖θ_lag - θStar‖ ^ 2 ≤ 2 * tdErrorSq (θ t) θStar + 2 * ‖θ t - θ_lag‖ ^ 2 := by
    have htri : ‖θ_lag - θStar‖ ≤ ‖θ t - θStar‖ + ‖θ t - θ_lag‖ := by
      rw [norm_sub_rev (θ t) θ_lag]
      simpa [sub_add_sub_cancel] using (norm_add_le (θ_lag - θ t) (θ t - θStar)).trans_eq
        (add_comm _ _)
    rw [tdErrorSq_def]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖θ t - θStar‖ - ‖θ t - θ_lag‖)]
  have hT34 (M : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) (hM : ‖M‖ ≤ 2)
      (v : EuclideanSpace ℝ (Fin K)) (hv : ‖v‖ = ‖θ t - θ_lag‖) :
      ⟪θ_lag - θStar, M v⟫_ℝ ≤
        2 * (α * τPrime) * tdErrorSq (θ t) θStar +
          (2 * (α * τPrime) + 1 / (α * τPrime)) * ‖θ t - θ_lag‖ ^ 2 := by
    have h1 := (real_inner_le_norm (θ_lag - θStar) (M v)).trans
      (mul_le_mul_of_nonneg_left ((M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM
        (norm_nonneg v))) (norm_nonneg _))
    rw [hv] at h1
    have h1' : ⟪θ_lag - θStar, M v⟫_ℝ ≤ 2 * ‖θ_lag - θStar‖ * ‖θ t - θ_lag‖ :=
      h1.trans_eq (by ring)
    have h2 := ham (α * τPrime) ‖θ_lag - θStar‖ ‖θ t - θ_lag‖ hη
    have h3 : (α * τPrime) * ‖θ_lag - θStar‖ ^ 2 ≤
        (α * τPrime) * (2 * tdErrorSq (θ t) θStar + 2 * ‖θ t - θ_lag‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlag_sq hη.le
    have hcomb : ⟪θ_lag - θStar, M v⟫_ℝ ≤
        (α * τPrime) * (2 * tdErrorSq (θ t) θStar + 2 * ‖θ t - θ_lag‖ ^ 2) +
          ‖θ t - θ_lag‖ ^ 2 / (α * τPrime) := by
      linarith only [h1', h2, h3]
    exact hcomb.trans_eq (by ring)
  have hT3 := hT34 A_t hAt (θ t - θ_lag) rfl
  have hT4 := hT34 A_bar hAbar (θ_lag - θ t) (norm_sub_rev θ_lag (θ t))
  have hcoeff : (1 / (2 * (α * τPrime))) + 2 * (2 * (α * τPrime) + 1 / (α * τPrime)) ≤
      9 / (2 * (α * τPrime)) := by
    have h1 : 4 * (α * τPrime) ≤ 2 / (α * τPrime) := by
      have : 2 * (α * τPrime) ^ 2 ≤ 1 := by nlinarith [hατ, hη]
      exact (le_div_iff₀ hη).mpr (by nlinarith)
    linarith [show (1 / (2 * (α * τPrime))) + 2 * (2 * (α * τPrime) + 1 / (α * τPrime)) =
      4 * (α * τPrime) + 5 / (2 * (α * τPrime)) by ring,
      show 2 / (α * τPrime) + 5 / (2 * (α * τPrime)) = 9 / (2 * (α * τPrime)) by ring]
  have hcoeff_mul :
      ((1 / (2 * (α * τPrime))) + 2 * (2 * (α * τPrime) + 1 / (α * τPrime))) *
          ‖θ t - θ_lag‖ ^ 2 ≤
        (9 / (2 * (α * τPrime))) * ‖θ t - θ_lag‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have h596 : (9 / (2 * (α * τPrime))) * ‖θ t - θ_lag‖ ^ 2 ≤
      576 * (α * τPrime) * tdErrorSq (θ t) θStar +
        (9 / 2) * driftConst C * (α * τPrime) * (K : ℝ) * σ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ 9 / (2 * (α * τPrime)))
    refine hmul.trans_eq ?_
    field_simp [hη.ne']
    ring
  linarith

private lemma condExp_T2_integral_eq {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) (γ : ℝ) (τPrime t : ℕ)
    (θStar : EuclideanSpace ℝ (Fin K)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ}
    (hs : ∀ k, Measurable (s k)) (hr : ∀ k, Measurable (rTilde k)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτPrime : 1 ≤ τPrime)
    (X : Ω → EuclideanSpace ℝ (Fin K))
    (hX_meas : Measurable[tdHistorySigma s rTilde (t - τPrime)] X)
    {B : ℝ} (hB0 : 0 ≤ B) (hX_bd : ∀ ω, ‖X ω‖ ≤ B)
    (hMarkov : ∀ u v : S,
      μ[fun ω ↦ if s t ω = u ∧ s (t + 1) ω = v then (1 : ℝ) else 0 |
          tdHistorySigma s rTilde (t - τPrime + 1)] =ᵐ[μ]
        fun ω ↦ (P ^ (τPrime - 1)) (s (t - τPrime + 1) ω) u * P u v) :
    let m := t - τPrime
    ∫ ω, ⟪X ω - θStar,
        (tdMatrix ϕ γ (s t ω) (s (t + 1) ω) - steadyTDMatrix P π ϕ γ) (X ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪X ω - θStar,
        (condExpectedTDMatrix P ϕ γ τPrime (s m ω) (s (m + 1) ω) - steadyTDMatrix P π ϕ γ)
          (X ω)⟫_ℝ ∂μ := by
  intro m
  let d := τPrime - 1
  have hd1 : d + 1 = τPrime := by omega
  have hm_le_succ : tdHistorySigma s rTilde m ≤ tdHistorySigma s rTilde (m + 1) :=
    tdHistorySigma_mono s rTilde (Nat.le_succ m)
  have hm_le : tdHistorySigma s rTilde (m + 1) ≤ ‹MeasurableSpace Ω› :=
    tdHistorySigma_le hs hr (m + 1)
  have hX_m1 : Measurable[tdHistorySigma s rTilde (m + 1)] X := hX_meas.mono hm_le_succ le_rfl
  let g (u v : S) (ω : Ω) : ℝ := ⟪X ω - θStar, tdMatrix ϕ γ u v (X ω)⟫_ℝ
  let I (u v : S) (ω : Ω) : ℝ := if s t ω = u ∧ s (t + 1) ω = v then 1 else 0
  have hg_sm (u v : S) : StronglyMeasurable[tdHistorySigma s rTilde (m + 1)] (g u v) :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hX_m1.sub_const θStar).prodMk ((tdMatrix ϕ γ u v).continuous.measurable.comp
        hX_m1))).stronglyMeasurable
  have hg_bd (u v : S) (ω : Ω) : |g u v ω| ≤ (B + ‖θStar‖) * (2 * B) := by
    have hnorm1 : ‖X ω - θStar‖ ≤ B + ‖θStar‖ :=
      (norm_sub_le (X ω) θStar).trans (add_le_add (hX_bd ω) le_rfl)
    have hnorm2 : ‖tdMatrix ϕ γ u v (X ω)‖ ≤ 2 * B :=
      ((tdMatrix ϕ γ u v).le_opNorm (X ω)).trans
        (mul_le_mul (norm_tdMatrix_le_two hϕ hγ0 hγ1 u v) (hX_bd ω) (norm_nonneg _) zero_le_two)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (by positivity))
  have hIm (u v : S) : Measurable (I u v) :=
    .ite (((hs t) (measurableSet_singleton u)).inter ((hs (t + 1)) (measurableSet_singleton v)))
      measurable_const measurable_const
  have hI_int (u v : S) : Integrable (I u v) μ :=
    int_abs_le' (hIm u v) 1 fun ω ↦ by dsimp [I]; split_ifs <;> norm_num
  have hgI_int (u v : S) : Integrable (fun ω ↦ g u v ω * I u v ω) μ :=
    int_abs_le' (((hg_sm u v).measurable.mono hm_le le_rfl).mul (hIm u v))
      ((B + ‖θStar‖) * (2 * B)) fun ω ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by dsimp [I]; split_ifs <;> norm_num)).trans (hg_bd u v ω)
  have hg_cond (u v : S) :
      ∫ ω, g u v ω * I u v ω ∂μ =
        ∫ ω, g u v ω * ((P ^ d) (s (m + 1) ω) u * P u v) ∂μ := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hg_sm u v) (hgI_int u v) (hI_int u v)
    calc
      ∫ ω, g u v ω * I u v ω ∂μ
          = ∫ ω, μ[fun ω' ↦ g u v ω' * I u v ω' | tdHistorySigma s rTilde (m + 1)] ω ∂μ :=
            (integral_condExp hm_le).symm
      _ = ∫ ω, g u v ω * μ[I u v | tdHistorySigma s rTilde (m + 1)] ω ∂μ :=
            integral_congr_ae hpull
      _ = ∫ ω, g u v ω * ((P ^ d) (s (m + 1) ω) u * P u v) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hMarkov u v] with ω hω
            exact congrArg (g u v ω * ·) hω
  let gBar (ω : Ω) : ℝ := ⟪X ω - θStar, steadyTDMatrix P π ϕ γ (X ω)⟫_ℝ
  have hgBar_int : Integrable gBar μ := by
    refine int_abs_le' (((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hX_m1.sub_const θStar).prodMk ((steadyTDMatrix P π ϕ γ).continuous.measurable.comp
        hX_m1))).mono hm_le le_rfl) ((B + ‖θStar‖) * (2 * B)) fun ω ↦ ?_
    have h1 : ‖X ω - θStar‖ ≤ B + ‖θStar‖ :=
      (norm_sub_le (X ω) θStar).trans (add_le_add (hX_bd ω) le_rfl)
    have h2 : ‖steadyTDMatrix P π ϕ γ (X ω)‖ ≤ 2 * B :=
      ((steadyTDMatrix P π ϕ γ).le_opNorm (X ω)).trans
        (mul_le_mul (norm_steadyTDMatrix_le_two hP hπ_prob hϕ hγ0 hγ1) (hX_bd ω)
          (norm_nonneg _) zero_le_two)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hgp_int (u v : S) :
      Integrable (fun ω ↦ g u v ω * ((P ^ d) (s (m + 1) ω) u * P u v)) μ := by
    have hm1 : Measurable (fun ω ↦ (P ^ d) (s (m + 1) ω) u * P u v) :=
      ((Measurable.of_discrete (f := fun x : S ↦ (P ^ d) x u)).comp (hs (m + 1))).mul
        measurable_const
    refine int_abs_le' (((hg_sm u v).measurable.mono hm_le le_rfl).mul hm1)
      ((B + ‖θStar‖) * (2 * B)) fun ω ↦ ?_
    have hnn := mul_nonneg ((hP.pow d).nonneg (s (m + 1) ω) u) (hP.nonneg u v)
    have hPd_le : (P ^ d) (s (m + 1) ω) u ≤ 1 :=
      (single_le_sum (fun y _ ↦ (hP.pow d).nonneg (s (m + 1) ω) y) (mem_univ u)).trans_eq
        ((hP.pow d).row_sum _)
    have hP_le : P u v ≤ 1 :=
      (single_le_sum (fun y _ ↦ hP.nonneg u y) (mem_univ v)).trans_eq (hP.row_sum u)
    have hle1 : (P ^ d) (s (m + 1) ω) u * P u v ≤ 1 :=
      (mul_le_of_le_one_left (hP.nonneg u v) hPd_le).trans hP_le
    rw [abs_mul, abs_of_nonneg hnn]
    exact (mul_le_of_le_one_right (abs_nonneg _) hle1).trans (hg_bd u v ω)
  have hLHS_eq :
      (fun ω ↦ ⟪X ω - θStar,
          (tdMatrix ϕ γ (s t ω) (s (t + 1) ω) - steadyTDMatrix P π ϕ γ) (X ω)⟫_ℝ) =
        fun ω ↦ (∑ u : S, ∑ v : S, g u v ω * I u v ω) - gBar ω := by
    ext ω
    rw [sub_apply, inner_sub_right]
    congr 1
    have hsum_uv : ∑ u : S, ∑ v : S, g u v ω * I u v ω = g (s t ω) (s (t + 1) ω) ω := by
      have hinner (u : S) : ∑ v : S, g u v ω * I u v ω =
          if s t ω = u then g u (s (t + 1) ω) ω else 0 := by
        by_cases hu : s t ω = u <;> simp [I, hu]
      simp_rw [hinner]
      simp
    exact hsum_uv.symm
  have hRHS_eq :
      (fun ω ↦ ⟪X ω - θStar,
          (condExpectedTDMatrix P ϕ γ τPrime (s m ω) (s (m + 1) ω) - steadyTDMatrix P π ϕ γ)
            (X ω)⟫_ℝ) =
        fun ω ↦ (∑ u : S, ∑ v : S, g u v ω * ((P ^ d) (s (m + 1) ω) u * P u v)) - gBar ω := by
    ext ω
    rw [sub_apply, inner_sub_right]
    congr 1
    rw [← hd1, condExpectedTDMatrix_succ]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, inner_sum,
      inner_smul_right]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by dsimp only [g]; ring
  have hsum1 : Integrable (fun ω ↦ ∑ u : S, ∑ v : S, g u v ω * I u v ω) μ :=
    integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hgI_int u v
  have hsum2 : Integrable (fun ω ↦
      ∑ u : S, ∑ v : S, g u v ω * ((P ^ d) (s (m + 1) ω) u * P u v)) μ :=
    integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hgp_int u v
  rw [hLHS_eq, hRHS_eq, integral_sub hsum1 hgBar_int, integral_sub hsum2 hgBar_int]
  congr 1
  rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hgI_int u v,
    integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hgp_int u v]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ fun v _ ↦ hgI_int u v,
    integral_finsetSum _ fun v _ ↦ hgp_int u v]
  exact sum_congr rfl fun v _ ↦ hg_cond u v

private lemma pointwise_condExp_T2_le {K : ℕ} {α C σ : ℝ} {τPrime : ℕ}
    (M : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (θt θm θStar : EuclideanSpace ℝ (Fin K))
    (hα : 0 ≤ α) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K)
    (hθStar : ‖θStar‖ ≤ σ) (hM : ‖M‖ ≤ α)
    (hdrift : ‖θt - θm‖ ^ 2 ≤
      128 * α ^ 2 * (τPrime : ℝ) ^ 2 * tdErrorSq θt θStar +
        driftConst C * α ^ 2 * (τPrime : ℝ) ^ 2 * (K : ℝ) * σ ^ 2) :
    ⟪θm - θStar, M θm⟫_ℝ ≤
      9 * α * tdErrorSq θt θStar +
        ((1 / 2) + (3 / 64) * driftConst C) * α * (K : ℝ) * σ ^ 2 := by
  have h1 : ⟪θm - θStar, M θm⟫_ℝ ≤ α * (‖θm - θStar‖ * ‖θm‖) := by
    have hcs := real_inner_le_norm (θm - θStar) (M θm)
    have hMm := (M.le_opNorm θm).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    exact (hcs.trans (mul_le_mul_of_nonneg_left hMm (norm_nonneg _))).trans_eq (by ring)
  have hθm_norm : ‖θm‖ ≤ ‖θm - θStar‖ + σ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl hθStar)
  have hprod : ‖θm - θStar‖ * ‖θm‖ ≤ (3 / 2) * ‖θm - θStar‖ ^ 2 + (1 / 2) * σ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hθm_norm (norm_nonneg (θm - θStar))
    nlinarith [sq_nonneg (‖θm - θStar‖ - σ)]
  have htri : ‖θm - θStar‖ ^ 2 ≤ 2 * tdErrorSq θt θStar + 2 * ‖θt - θm‖ ^ 2 := by
    have hsub : ‖θm - θStar‖ ≤ ‖θt - θStar‖ + ‖θt - θm‖ := by
      rw [norm_sub_rev θt θm]
      simpa [sub_add_sub_cancel] using (norm_add_le (θm - θt) (θt - θStar)).trans_eq
        (add_comm _ _)
    rw [tdErrorSq_def]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsub 2, sq_nonneg (‖θt - θStar‖ - ‖θt - θm‖)]
  have hατ_sq : α ^ 2 * (τPrime : ℝ) ^ 2 ≤ 1 / 64 := by
    have : (α * (τPrime : ℝ)) ^ 2 ≤ (1 / 8) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hα (Nat.cast_nonneg _)) hατ 2
    nlinarith
  have hdrift_1 : ‖θt - θm‖ ^ 2 ≤
      2 * tdErrorSq θt θStar + (driftConst C / 64) * (K : ℝ) * σ ^ 2 := by
    have h128 : 128 * (α ^ 2 * (τPrime : ℝ) ^ 2) * tdErrorSq θt θStar ≤
        128 * (1 / 64) * tdErrorSq θt θStar := by
      gcongr; rw [tdErrorSq_def]; exact sq_nonneg _
    have hdr : driftConst C * (α ^ 2 * (τPrime : ℝ) ^ 2) * (K : ℝ) * σ ^ 2 ≤
        driftConst C * (1 / 64) * (K : ℝ) * σ ^ 2 := by
      have := driftConst_nonneg C
      gcongr
    linarith [hdrift]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hσK : σ ^ 2 ≤ (K : ℝ) * σ ^ 2 := le_mul_of_one_le_left (sq_nonneg σ) hK1
  have hcomb : ‖θm - θStar‖ * ‖θm‖ ≤
      9 * tdErrorSq θt θStar + ((1 / 2) + (3 / 64) * driftConst C) * (K : ℝ) * σ ^ 2 := by
    linarith [hprod, htri, hdrift_1, hσK]
  exact (h1.trans (mul_le_mul_of_nonneg_left hcomb hα)).trans_eq (by ring)

private lemma integral_T2_le {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime t : ℕ} {σ₁ ε : ℝ}
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ}
    (hs : ∀ k, Measurable (s k)) (hr : ∀ k, Measurable (rTilde k)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hα : 0 ≤ α) (hτPrime : 1 ≤ τPrime) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hθStar : ‖θStar‖ ≤ σ) (hb : ∀ ω (r : ℕ), TBar ≤ r →
      ‖robustRewardVec ϕ C τMix T σ₁ ε (fun n ↦ s n ω) (fun n ↦ rTilde n ω) r‖ ≤
        (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (ht : TBar + τPrime ≤ t)
    (hopMix : ∀ s₀ s₁ : S,
      ‖condExpectedTDMatrix P ϕ γ τPrime s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ α)
    (hMarkov : ∀ u v : S,
      μ[fun ω ↦ if s t ω = u ∧ s (t + 1) ω = v then (1 : ℝ) else 0 |
          tdHistorySigma s rTilde (t - τPrime + 1)] =ᵐ[μ]
        fun ω ↦ (P ^ (τPrime - 1)) (s (t - τPrime + 1) ω) u * P u v) :
    let θ := fun k ω ↦
      robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun n ↦ s n ω) (fun n ↦ rTilde n ω) k
    let m := t - τPrime
    ∫ ω, ⟪θ m ω - θStar,
        (tdMatrix ϕ γ (s t ω) (s (t + 1) ω) - steadyTDMatrix P π ϕ γ) (θ m ω)⟫_ℝ ∂μ ≤
      9 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        ((1 / 2) + (3 / 64) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
  intro θ m
  have hθ_m_filt : Measurable[tdHistorySigma s rTilde m] (θ m) :=
    measurable_robustTDIter_tdHistorySigma ϕ γ α C τMix T TBar σ₁ ε θ₀ s rTilde m
  obtain ⟨B, hB0, hB⟩ := exists_norm_robustTDIter_le ϕ γ α C τMix T TBar σ₁ ε θ₀ m
  have hBm : ∀ ω : Ω, ‖θ m ω‖ ≤ B := fun ω ↦ hB (fun n ↦ s n ω) (fun n ↦ rTilde n ω)
  have hint_eq := condExp_T2_integral_eq hP hπ_prob hϕ γ τPrime t θStar hs hr hγ0 hγ1 hτPrime
    (θ m) hθ_m_filt hB0 hBm hMarkov
  dsimp only at hint_eq
  have hθ_m := measurable_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ hs hr m
  let g (p : S × S) :=
    condExpectedTDMatrix P ϕ γ τPrime p.1 p.2 - steadyTDMatrix P π ϕ γ
  have happ_m : Measurable (fun ω ↦ g (s m ω, s (m + 1) ω) (θ m ω)) := by
    rw [show (fun ω ↦ g (s m ω, s (m + 1) ω) (θ m ω)) = fun ω ↦ ∑ p : S × S,
        if (s m ω, s (m + 1) ω) = p then g p (θ m ω) else 0 from funext fun _ ↦ by simp]
    exact Finset.measurable_sum .univ fun p _ ↦ .ite (((hs m).prodMk (hs (m + 1)))
      (measurableSet_singleton p)) ((g p).continuous.measurable.comp hθ_m) measurable_const
  have hRHS_int : Integrable (fun ω ↦ ⟪θ m ω - θStar, g (s m ω, s (m + 1) ω) (θ m ω)⟫_ℝ) μ := by
    refine int_abs_le' ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hθ_m.sub_const θStar).prodMk happ_m))
      ((B + ‖θStar‖) * ((∑ p : S × S, ‖g p‖) * B)) fun ω ↦ ?_
    have h1 : ‖θ m ω - θStar‖ ≤ B + ‖θStar‖ :=
      (norm_sub_le (θ m ω) θStar).trans (add_le_add (hBm ω) le_rfl)
    have h2 : ‖g (s m ω, s (m + 1) ω) (θ m ω)‖ ≤ (∑ p : S × S, ‖g p‖) * B :=
      ((g _).le_opNorm (θ m ω)).trans (mul_le_mul (single_le_sum (f := fun p ↦ ‖g p‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ (s m ω, s (m + 1) ω))) (hBm ω) (norm_nonneg _)
        (sum_nonneg fun _ _ ↦ norm_nonneg _))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hdt_int : Integrable (fun ω ↦ tdErrorSq (θ t ω) θStar) μ :=
    integrable_tdErrorSq_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ θStar hs hr t
  have hbd_int : Integrable (fun ω ↦
      9 * α * tdErrorSq (θ t ω) θStar +
        ((1 / 2) + (3 / 64) * driftConst C) * α * (K : ℝ) * σ ^ 2) μ :=
    (hdt_int.const_mul _).add (integrable_const _)
  have hint_le := (integral_mono hRHS_int hbd_int fun ω ↦
    pointwise_condExp_T2_le (g (s m ω, s (m + 1) ω)) (θ t ω) (θ m ω) θStar hα hατ hK hθStar
      (hopMix (s m ω) (s (m + 1) ω))
      (norm_robustTDIter_sub_lag_sq_le hϕ θ₀ θStar hγ0 hγ1 hα hατ hK hC hσ hθStar (hb ω)
        ht)).trans_eq
    (by
      rw [integral_add (hdt_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hτ1 : (1 : ℝ) ≤ (τPrime : ℝ) := by exact_mod_cast hτPrime
  have hdt_nn : 0 ≤ ∫ ω, tdErrorSq (θ t ω) θStar ∂μ :=
    integral_nonneg fun ω ↦ by rw [tdErrorSq_def]; exact sq_nonneg _
  have hle_scale :
      9 * α * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
          ((1 / 2) + (3 / 64) * driftConst C) * α * (K : ℝ) * σ ^ 2 ≤
        9 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
          ((1 / 2) + (3 / 64) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
    have hdr0 := driftConst_nonneg C
    refine add_le_add ?_ ?_
    · have : 9 * α ≤ 9 * α * (τPrime : ℝ) := le_mul_of_one_le_right (by positivity) hτ1
      nlinarith
    · have : ((1 / 2) + (3 / 64) * driftConst C) * α * (K : ℝ) * σ ^ 2 ≤
          ((1 / 2) + (3 / 64) * driftConst C) * α * (K : ℝ) * σ ^ 2 * (τPrime : ℝ) :=
        le_mul_of_one_le_right (by positivity) hτ1
      linarith
  exact hint_eq.trans_le (hint_le.trans hle_scale)

/-- Markovian bias expectation bound: for `t ≥ TBar + τPrime`,
$\mathbb{E}[M_t] \le \mathrm{markovBiasConst}(C) \alpha^2 \tau' \mathbb{E}[d_t] +
\mathrm{markovBiasConst}(C) \alpha^2 \tau' K \sigma^2$. -/
theorem integral_markovBiasTerm_le {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ α C σ : ℝ} {τMix T TBar τPrime t : ℕ} {σ₁ ε : ℝ}
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ}
    (hs : ∀ k, Measurable (s k)) (hr : ∀ k, Measurable (rTilde k)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hα : 0 < α) (hτPrime : 1 ≤ τPrime) (hατ : α * (τPrime : ℝ) ≤ 1 / 8) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hθStar : ‖θStar‖ ≤ σ) (hb : ∀ ω (r : ℕ), TBar ≤ r →
      ‖robustRewardVec ϕ C τMix T σ₁ ε (fun n ↦ s n ω) (fun n ↦ rTilde n ω) r‖ ≤
        (2 * C * Real.sqrt (K : ℝ) + 1) * σ)
    (ht : TBar + τPrime ≤ t)
    (hopMix : ∀ s₀ s₁ : S,
      ‖condExpectedTDMatrix P ϕ γ τPrime s₀ s₁ - steadyTDMatrix P π ϕ γ‖ ≤ α)
    (hMarkov : ∀ u v : S,
      μ[fun ω ↦ if s t ω = u ∧ s (t + 1) ω = v then (1 : ℝ) else 0 |
          tdHistorySigma s rTilde (t - τPrime + 1)] =ᵐ[μ]
        fun ω ↦ (P ^ (τPrime - 1)) (s (t - τPrime + 1) ω) u * P u v) :
    let θ := fun k ω ↦
      robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ (fun n ↦ s n ω) (fun n ↦ rTilde n ω) k
    ∫ ω, markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω) (θ t ω) ∂μ ≤
      markovBiasConst C * α ^ 2 * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        markovBiasConst C * α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
  intro θ
  let m := t - τPrime
  have hθ_m := measurable_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ hs hr m
  obtain ⟨Bm, _, hB⟩ := exists_norm_robustTDIter_le ϕ γ α C τMix T TBar σ₁ ε θ₀ m
  have hBm : ∀ ω : Ω, ‖θ m ω‖ ≤ Bm := fun ω ↦ hB (fun n ↦ s n ω) (fun n ↦ rTilde n ω)
  let T₁₃₄ (ω : Ω) : ℝ :=
    ⟪θ t ω - θ m ω, (tdMatrix ϕ γ (s t ω) (s (t + 1) ω) - steadyTDMatrix P π ϕ γ) (θ t ω)⟫_ℝ +
      ⟪θ m ω - θStar, tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ t ω - θ m ω)⟫_ℝ +
      ⟪θ m ω - θStar, steadyTDMatrix P π ϕ γ (θ m ω - θ t ω)⟫_ℝ
  let T₂ (ω : Ω) : ℝ :=
    ⟪θ m ω - θStar, (tdMatrix ϕ γ (s t ω) (s (t + 1) ω) - steadyTDMatrix P π ϕ γ) (θ m ω)⟫_ℝ
  have hT2_int : Integrable T₂ μ := by
    have hm2 : Measurable (fun ω ↦ tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ m ω)) := by
      rw [show (fun ω ↦ tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ m ω)) = fun ω ↦ ∑ p : S × S,
          if (s t ω, s (t + 1) ω) = p then tdMatrix ϕ γ p.1 p.2 (θ m ω) else 0 from funext fun _ ↦
        by simp]
      exact Finset.measurable_sum .univ fun p _ ↦ .ite (((hs t).prodMk (hs (t + 1)))
        (measurableSet_singleton p)) ((tdMatrix ϕ γ p.1 p.2).continuous.measurable.comp hθ_m)
        measurable_const
    refine int_abs_le' ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hθ_m.sub_const θStar).prodMk (hm2.sub ((steadyTDMatrix P π ϕ γ).continuous.measurable.comp
        hθ_m)))) ((Bm + ‖θStar‖) * (4 * Bm)) fun ω ↦ ?_
    have h1 : ‖θ m ω - θStar‖ ≤ Bm + ‖θStar‖ :=
      (norm_sub_le (θ m ω) θStar).trans (add_le_add (hBm ω) le_rfl)
    have hA : ‖tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ m ω)‖ ≤ 2 * Bm :=
      ((tdMatrix ϕ γ (s t ω) (s (t + 1) ω)).le_opNorm (θ m ω)).trans
        (mul_le_mul (norm_tdMatrix_le_two hϕ hγ0 hγ1 (s t ω) (s (t + 1) ω)) (hBm ω)
          (norm_nonneg _) zero_le_two)
    have hAb : ‖steadyTDMatrix P π ϕ γ (θ m ω)‖ ≤ 2 * Bm :=
      ((steadyTDMatrix P π ϕ γ).le_opNorm (θ m ω)).trans
        (mul_le_mul (norm_steadyTDMatrix_le_two hP hπ_prob hϕ hγ0 hγ1) (hBm ω)
          (norm_nonneg _) zero_le_two)
    have h2 : ‖(tdMatrix ϕ γ (s t ω) (s (t + 1) ω) - steadyTDMatrix P π ϕ γ) (θ m ω)‖ ≤
        4 * Bm := by
      rw [sub_apply]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hM_int : Integrable (fun ω ↦
      markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω) (θ t ω)) μ :=
    integrable_markovBiasTerm_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ θStar P π hs hr t
  have hsplit (ω : Ω) :
      markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω) (θ t ω) =
        2 * α * (T₁₃₄ ω + T₂ ω) := by
    rw [markovBiasTerm_def]
    congr 1
    set A := tdMatrix ϕ γ (s t ω) (s (t + 1) ω)
    set Ab := steadyTDMatrix P π ϕ γ
    have h1 : θ t ω - θStar = (θ t ω - θ m ω) + (θ m ω - θStar) := by abel
    have h2 : (A - Ab) (θ t ω) =
        (A - Ab) (θ m ω) + A (θ t ω - θ m ω) + Ab (θ m ω - θ t ω) := by
      simp only [sub_apply, map_sub]; abel
    calc
      ⟪θ t ω - θStar, (A - Ab) (θ t ω)⟫_ℝ
          = ⟪θ t ω - θ m ω, (A - Ab) (θ t ω)⟫_ℝ +
              ⟪θ m ω - θStar, (A - Ab) (θ t ω)⟫_ℝ := by
              nth_rw 1 [h1]; exact inner_add_left _ _ _
      _ = ⟪θ t ω - θ m ω, (A - Ab) (θ t ω)⟫_ℝ +
            (⟪θ m ω - θStar, (A - Ab) (θ m ω)⟫_ℝ +
              ⟪θ m ω - θStar, A (θ t ω - θ m ω)⟫_ℝ +
              ⟪θ m ω - θStar, Ab (θ m ω - θ t ω)⟫_ℝ) := by
              nth_rw 2 [h2]; rw [inner_add_right, inner_add_right]
      _ = T₁₃₄ ω + T₂ ω := by dsimp only [T₁₃₄, T₂, A, Ab]; ring
  have hT134_int : Integrable T₁₃₄ μ := by
    have heq : T₁₃₄ = fun ω ↦ (2 * α)⁻¹ *
        markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω) (θ t ω) - T₂ ω := by
      ext ω; rw [hsplit]; field_simp [hα.ne']; ring
    rw [heq]
    exact (hM_int.const_mul _).sub hT2_int
  have hdt_int : Integrable (fun ω ↦ tdErrorSq (θ t ω) θStar) μ :=
    integrable_tdErrorSq_robustTDIter ϕ γ α C τMix T TBar σ₁ ε θ₀ θStar hs hr t
  have hbd : Integrable (fun ω ↦
      596 * α * (τPrime : ℝ) * tdErrorSq (θ t ω) θStar +
        (16 + (9 / 2) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) μ :=
    (hdt_int.const_mul (596 * α * (τPrime : ℝ))).add (integrable_const _)
  have h134_bd : ∫ ω, T₁₃₄ ω ∂μ ≤
      596 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        (16 + (9 / 2) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
    refine (integral_mono hT134_int hbd fun ω ↦ pathwise_T1_T3_T4_le hP hπ_prob hϕ θ₀ θStar
      hγ0 hγ1 hα hτPrime hατ hK hC hσ hθStar (hb ω) ht).trans_eq ?_
    rw [integral_add (hdt_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hT2_bd : ∫ ω, T₂ ω ∂μ ≤
      9 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        ((1 / 2) + (3 / 64) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 :=
    integral_T2_le hP hπ_prob hϕ θ₀ θStar hs hr hγ0 hγ1 hα.le hτPrime hατ hK hC hσ
      hθStar hb ht hopMix hMarkov
  have hsum_eq :
      ∫ ω, markovBiasTerm ϕ γ α θStar P π (s t ω) (s (t + 1) ω) (θ t ω) ∂μ =
        2 * α * (∫ ω, T₁₃₄ ω ∂μ + ∫ ω, T₂ ω ∂μ) := by
    simp_rw [hsplit]
    rw [integral_const_mul, integral_add hT134_int hT2_int]
  rw [hsum_eq]
  have hdr0 := driftConst_nonneg C
  have hadd_bd : ∫ ω, T₁₃₄ ω ∂μ + ∫ ω, T₂ ω ∂μ ≤
      605 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        (17 + 5 * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
    have hcoeff_bd :
        (16 + (9 / 2) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 +
          ((1 / 2) + (3 / 64) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 ≤
        (17 + 5 * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
      have hlin : (16 + (9 / 2) * driftConst C) + ((1 / 2) + (3 / 64) * driftConst C) ≤
          17 + 5 * driftConst C := by linarith
      have hmul := mul_le_mul_of_nonneg_right hlin
        (show 0 ≤ α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 by positivity)
      linarith [hmul, show
        (16 + (9 / 2) * driftConst C + (1 / 2 + (3 / 64) * driftConst C)) *
          (α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) =
        (16 + (9 / 2) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 +
          (1 / 2 + (3 / 64) * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 by ring,
        show (17 + 5 * driftConst C) * (α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) =
          (17 + 5 * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 by ring]
    linarith [h134_bd, hT2_bd, hcoeff_bd, show
      596 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        9 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) =
      605 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) by ring]
  have h2α : 2 * α * (∫ ω, T₁₃₄ ω ∂μ + ∫ ω, T₂ ω ∂μ) ≤
      2 * α * (605 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        (17 + 5 * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) :=
    mul_le_mul_of_nonneg_left hadd_bd (by positivity)
  rw [markovBiasConst_def]
  have hdt_int_nn : 0 ≤ ∫ ω, tdErrorSq (θ t ω) θStar ∂μ :=
    integral_nonneg fun ω ↦ by rw [tdErrorSq_def]; exact sq_nonneg _
  have hrhs_eq :
      2 * (605 + 5 * driftConst C) * α ^ 2 * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        2 * (605 + 5 * driftConst C) * α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 -
      2 * α * (605 * α * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
        (17 + 5 * driftConst C) * α * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) =
      10 * driftConst C * (α ^ 2 * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ)) +
        1176 * (α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) := by
    ring
  have hdiff_nn : 0 ≤
      10 * driftConst C * (α ^ 2 * (τPrime : ℝ) * (∫ ω, tdErrorSq (θ t ω) θStar ∂μ)) +
        1176 * (α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2) := by
    positivity
  linarith [h2α, hrhs_eq, hdiff_nn]

/-- Specialization of `integral_markovBiasTerm_le` to `onlineHuberTDLaw` with
`τPrime = operatorMixingTime P π ϕ γ α`. -/
theorem integral_markovBiasTerm_le_onlineHuberTDLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob :
      IsProbDist π) (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {D Q : S → Measure ℝ} (hD_prob : ∀ x, IsProbabilityMeasure (D x))
    (hQ_prob : ∀ x, IsProbabilityMeasure (Q x)) (rBar ρ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {T : ℕ}
    (hK : 1 ≤ K) (hT : 2 ≤ T) {c₁ : ℝ} (hc₁ : burnInConst ≤ c₁) {t : ℕ} {γ α : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα : 0 < α)
    (hατ : α * (operatorMixingTime P π ϕ γ α : ℝ) ≤ 1 / 8)
    (ht_ge : robustTDBurnIn c₁ (markovMixingTime P π) K T +
      operatorMixingTime P π ϕ γ α ≤ t) (θ₀ : EuclideanSpace ℝ (Fin K)) :
    let τM := markovMixingTime P π
    let τPrime := operatorMixingTime P π ϕ γ α
    let TBar := robustTDBurnIn c₁ τM K T
    let R := fun x ↦ ∫ r, r ∂(D x)
    let θStar := tdFixedPoint P π ϕ R γ
    let σ := instanceScale θStar θ₀ rBar ρ
    let μ := onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1
    let θ := fun k ω ↦ robustTDIter ϕ γ α rumemUniversalConst τM T TBar
      (noiseScale rBar ρ) ε θ₀ (trajState ω) (trajObsReward ω) k
    ∫ ω, markovBiasTerm ϕ γ α θStar P π (trajState ω t) (trajState ω (t + 1)) (θ t ω) ∂μ ≤
      markovBiasConst rumemUniversalConst * α ^ 2 * (τPrime : ℝ) *
        (∫ ω, tdErrorSq (θ t ω) θStar ∂μ) +
      markovBiasConst rumemUniversalConst * α ^ 2 * (τPrime : ℝ) * (K : ℝ) * σ ^ 2 := by
  intro τM τPrime TBar R θStar σ μ θ
  have hop := operatorMixingTime_spec_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat hϕ hγ0 hγ1.le
    hα
  have hτM1 := (markovMixingTime_spec_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat).1
  have hC : 0 ≤ rumemUniversalConst := by rw [rumemUniversalConst_def]; norm_num
  have hσ₁ := noiseScale_nonneg rBar ρ
  have hmS : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajState ω k) := by
    intro k; simp_rw [trajState_apply]; exact (measurable_pi_apply k).comp measurable_fst
  have hmW : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajCoin ω k) := by
    intro k; simp_rw [trajCoin_apply]
    exact (measurable_pi_apply k).comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hmA : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajAdvReward ω k) := by
    intro k; simp_rw [trajAdvReward_apply]
    exact (measurable_pi_apply k).comp ((measurable_snd.comp measurable_snd).comp measurable_snd)
  have hmC : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajCleanReward ω k) := by
    intro k; simp_rw [trajCleanReward_apply]
    exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hmO : ∀ k, Measurable (fun ω : OnlineHuberTDPath S ↦ trajObsReward ω k) := by
    intro k
    simp_rw [trajObsReward_apply]
    exact Measurable.ite ((hmW k) (measurableSet_singleton true)) (hmA k) (hmC k)
  have hb (ω : OnlineHuberTDPath S) (r : ℕ) (hr : TBar ≤ r) :
      ‖robustRewardVec ϕ rumemUniversalConst τM T (noiseScale rBar ρ) ε (trajState ω)
          (trajObsReward ω) r‖ ≤ (2 * rumemUniversalConst * Real.sqrt (K : ℝ) + 1) * σ := by
    have h12_le : Real.log (12 * (K : ℝ) * T ^ 3) ≤ 7 * Real.log ((K : ℝ) * T) := by
      have h12 : Real.log 12 < 5 / 2 := by
        rw [show (12 : ℝ) = 3 * 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_three_lt_d9, Real.log_two_lt_d9]
      have hK0 := Real.log_nonneg (Nat.one_le_cast.mpr hK)
      have hT0 : (9 / 13 : ℝ) < Real.log T := (by linarith [Real.log_two_gt_d9] : (9 / 13 : ℝ) <
        Real.log 2).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hT))
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)]
      push_cast; linarith
    have ht_lb : 140000 * (τM : ℝ) * Real.log ((K : ℝ) * T) ^ 2 ≤ r :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (burnInConst_def ▸ hc₁)
        (Nat.cast_nonneg _)) (sq_nonneg _)).trans ((robustTDBurnIn_def c₁ τM K T ▸
        Nat.le_ceil _).trans (Nat.cast_le.mpr hr))
    have hL12_0 : 0 ≤ Real.log (12 * (K : ℝ) * T ^ 3) := Real.log_nonneg
      ((by norm_num : (1 : ℝ) ≤ 12 * 1 * 2 ^ 3).trans (by gcongr <;> exact_mod_cast ‹_›))
    have hquad : (τM : ℝ) * (2 * Real.log (12 * (K : ℝ) * T ^ 3)) ^ 2 ≤ r := by
      have hsq : (2 * Real.log (12 * (K : ℝ) * T ^ 3)) ^ 2 ≤ 196 * Real.log ((K : ℝ) * T) ^ 2 := by
        nlinarith [h12_le, hL12_0]
      nlinarith [ht_lb, hsq, Nat.cast_nonneg (α := ℝ) τM]
    exact norm_robustRewardVec_le_instanceScale
      (add_nonneg (robustTDThreshold_nonneg hC hσ₁ hK (by omega)) hσ₁)
      (robustTDThreshold_le_two_mul hC hσ₁ hK hT hτM1 hε1 hquad) hC
      (noiseScale_le_instanceScale θStar θ₀ rBar ρ)
  have hM : ∀ u v : S,
      μ[fun ω ↦ if trajState ω t = u ∧ trajState ω (t + 1) = v then (1 : ℝ) else 0 |
          tdHistorySigma (fun n ω ↦ trajState ω n) (fun n ω ↦ trajObsReward ω n)
            (t - τPrime + 1)] =ᵐ[μ]
        fun ω ↦ (P ^ (τPrime - 1)) (trajState ω (t - τPrime + 1)) u * P u v := by
    intro u v
    have hidx1 : (t - τPrime + 1) + (τPrime - 1) = t := by omega
    have hce := condExp_pair_succ_onlineHuberTDLaw hP hπ_prob hD_prob hQ_prob hε0 hε1
      (t - τPrime + 1) (τPrime - 1) u v
    simpa only [hidx1] using hce
  exact integral_markovBiasTerm_le hP hπ_prob hϕ θ₀ θStar hmS hmO hγ0 hγ1.le hα hop.1 hατ hK
    hC (instanceScale_nonneg ..) (norm_θStar_le_instanceScale ..) hb ht_ge
    (fun s₀ s₁ ↦ hop.2 τPrime le_rfl s₀ s₁) hM

end MarkovBiasBounds

end Papers.arxiv_2502_04662
