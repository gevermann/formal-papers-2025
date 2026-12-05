module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.AsyncMartingale

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Known-Moments Convergence Analysis for `Robust Async-Q` (`arXiv:2509.08933v2`)

Uniform deterministic iterate bounds,
cumulative Azuma–Hoeffding noise bound, cumulative
adversarial reward-bias bound, finite-time
convergence rates, and a joint concrete non-vacuity witness under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.norm_asyncQIter_le_of_norm_init_le`,
  `Papers.arxiv_2509_08933.norm_asyncQIter_adaptiveThreshold_le`,
  `Papers.arxiv_2509_08933.norm_asyncQIter_adaptiveThreshold_le_of_guard`:
  deterministic uniform bounds on `asyncQIter`, `bellmanQOp`, `etaNoise`, and `zetaNoise`
  (`Lemma 6`).
- `Papers.arxiv_2509_08933.prob_deltaNoise_knownMoments_le`:
  high-probability bound on the cumulative stochastic noise perturbation $\Delta_{t,1}$ with
  failure probability at most $\delta / 2$ (`Lemma 7`).
- `Papers.arxiv_2509_08933.prob_deltaAdv_knownMoments_le`,
  `Papers.arxiv_2509_08933.guardedBurnInTime_add_one_le`:
  high-probability bound on the cumulative adversarial corruption perturbation $\Delta_{t,2}$ and
  explicit guarded burn-in bound (`Lemma 9`).
- `Papers.arxiv_2509_08933.prob_robustAsyncQ_of_alpha`,
  `Papers.arxiv_2509_08933.prob_robustAsyncQ_explicit`,
  `Papers.arxiv_2509_08933.prob_robustAsyncQ`,
  `Papers.arxiv_2509_08933.nonVacuity_prob_robustAsyncQ`:
  general-$(N, \alpha, \delta', \bar{T})$, explicit-constant, universal-constant `𝒪(...)`, and
  concrete product-space non-vacuity theorems for `Robust Async-Q` (`Theorem 2`).

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 3.1 (`\label{thm:main theorem 1}`, lines 291–296)
- Appendix C (`\label{lemma:Lemma_2_bounds for AH_Blackbox Case}`, and proof of
  `\label{thm:main theorem 1}`, lines 721–1059).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_08933

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (_ : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

private lemma stateActionVisitProb_mem_Icc {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (p : S × A) :
    stateActionVisitProb P μ hIrr p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨stateActionVisitProb_def P μ hIrr p ▸
    mul_nonneg ((isProbDist_behaviorStationary P μ hIrr).nonneg p.1) ENNReal.toReal_nonneg,
   stateActionVisitProb_le_one P μ hIrr p⟩

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    linarith [(le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos (1 / 2 : ℝ))).mp hneg]
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_ratio_le_of_guard {Tbar k : ℕ} {lamMin ε δ₁ : ℝ}
    (hε0 : 0 ≤ ε) (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (hkt : Tbar < k) : 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1 / 1280 := by
  have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have _hterm2 : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4 := by
    linarith [show 0 ≤ 18 * ε by positivity]
  have hk_ge : (Tbar : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hkt
  have h1 : 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤
      4 * Real.log (8 / δ₁) / (3 * lamMin * ((Tbar : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have h2 : 4 * Real.log (8 / δ₁) / (3 * lamMin * ((Tbar : ℝ) + 1)) =
      (1 / 320 : ℝ) * (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1))) := by
    field_simp [hlam.ne', (by positivity : (Tbar : ℝ) + 1 ≠ 0)]
  linarith

/-! ### 1. Deterministic Iterate Bounds (`Lemma 6`) -/

section IterateBounds

/-- General-initial-iterate uniform bound on `asyncQIter`: if `‖Q₀‖ ≤ B / (1 - γ)` and
`|rTilde k| ≤ B` for all `k < t`, then `‖asyncQIter α γ tr sNext rTilde Q₀ t‖ ≤ B / (1 - γ)`. -/
lemma norm_asyncQIter_le_of_norm_init_le
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {α γ B : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hB : 0 ≤ B)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rTilde : ℕ → ℝ) {Q₀ : S × A → ℝ}
    (hQ₀ : ‖Q₀‖ ≤ B / (1 - γ)) (t : ℕ) (hr : ∀ k < t, |rTilde k| ≤ B) :
    ‖asyncQIter α γ tr sNext rTilde Q₀ t‖ ≤ B / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  induction t with
  | zero => simpa only [asyncQIter_zero] using hQ₀
  | succ t ih =>
    have iht := ih (fun k hk ↦ hr k (Nat.lt_succ_of_lt hk))
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hB h1γ.le)).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs, asyncQIter_succ, asyncQUpdate_apply]
    split_ifs with hp
    · have hQ : |asyncQIter α γ tr sNext rTilde Q₀ t p| ≤ B / (1 - γ) :=
        Real.norm_eq_abs _ ▸ (norm_le_pi_norm _ p).trans iht
      have hmax : |stateMaxQ (asyncQIter α γ tr sNext rTilde Q₀ t) (sNext t)| ≤ B / (1 - γ) :=
        (abs_stateMaxQ_le _ _).trans iht
      have hrt := hr t (Nat.lt_succ_self t)
      calc |(1 - α) * asyncQIter α γ tr sNext rTilde Q₀ t p +
              α * (rTilde t + γ * stateMaxQ (asyncQIter α γ tr sNext rTilde Q₀ t) (sNext t))|
          ≤ (1 - α) * |asyncQIter α γ tr sNext rTilde Q₀ t p| + α * (|rTilde t| +
              γ * |stateMaxQ (asyncQIter α γ tr sNext rTilde Q₀ t) (sNext t)|) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁), abs_mul, abs_of_nonneg hα₀]; gcongr
            exact (abs_add_le (rTilde t) _).trans_eq (by rw [abs_mul, abs_of_nonneg hγ₀])
        _ ≤ (1 - α) * (B / (1 - γ)) + α * (B + γ * (B / (1 - γ))) := by gcongr
        _ = B / (1 - γ) := by field_simp [h1γ.ne']; ring
    · rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ p).trans iht

private lemma norm_bellman_eta_zeta_of_iter_bound
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {R : S → A → ℝ} {γ σTilde c : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσ : 0 ≤ σTilde) (hc : 1 ≤ c)
    (hR : ∀ s a, |R s a| ≤ σTilde) {lam : S × A → ℝ} (hlam : ∀ p, lam p ∈ Set.Icc (0 : ℝ) 1)
    {Q : S × A → ℝ} (hQ : ‖Q‖ ≤ c * trimmedMeanHuberConst * σTilde / (1 - γ)) :
    ‖bellmanQOp P R γ Q‖ ≤ c * trimmedMeanHuberConst * σTilde / (1 - γ) ∧
    (∀ sa sNext, |etaNoise P γ sa sNext Q| ≤ 2 * c * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ sa sNext,
      ‖zetaNoise P R γ lam sa sNext Q‖ ≤ 4 * c * trimmedMeanHuberConst * σTilde / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let B : ℝ := c * trimmedMeanHuberConst * σTilde / (1 - γ)
  have hB0 : 0 ≤ B := by have := one_le_trimmedMeanHuberConst; dsimp [B]; positivity
  have hTQ : ‖bellmanQOp P R γ Q‖ ≤ B := by
    have h1 := norm_bellmanQOp_le P R hγ₀ hR Q hσ
    have h1c : 1 ≤ c * trimmedMeanHuberConst := by nlinarith [one_le_trimmedMeanHuberConst]
    have hσ_le : σTilde ≤ c * trimmedMeanHuberConst * σTilde := by nlinarith
    have h3 : (1 - γ) * B = c * trimmedMeanHuberConst * σTilde := by
      dsimp [B]; field_simp [h1γ.ne']
    linarith [mul_le_mul_of_nonneg_left hQ hγ₀, show γ * B = B - (1 - γ) * B by ring]
  refine ⟨hTQ, fun sa sNext ↦ ((abs_etaNoise_le hγ₀ sa sNext hQ).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 * γ ≤ 2) hB0)).trans_eq (by ring),
    fun sa sNext ↦ ((norm_zetaNoise_le hγ₀ hlam hB0 hQ hTQ sa sNext).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2 * γ + 2 ≤ 4) hB0)).trans_eq
      (by dsimp [B]; ring)⟩

/-- Deterministic uniform iterate, Bellman, `etaNoise`, and `zetaNoise` bounds for
`Robust Async-Q` (`Lemma 6`,
`icml2026_final-v2.tex:721-775`). -/
theorem norm_asyncQIter_adaptiveThreshold_le
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {R : S → A → ℝ} {α γ σBar σTilde lamMin ε δ₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσBar : 0 ≤ σBar)
    (hσ_le : σBar ≤ σTilde) (hR : ∀ s a, |R s a| ≤ σTilde)
    {lam : S × A → ℝ} (hlam : ∀ p, lam p ∈ Set.Icc (0 : ℝ) 1) (hε1 : ε < 1 / 2) {T Tbar : ℕ}
    (hlog : ∀ k < T, Tbar < k → 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rBar : ℕ → ℝ) {Q₀ : S × A → ℝ}
    (hQ₀ : ‖Q₀‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ)) :
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := asyncQIter α γ tr sNext (fun k ↦ thresholdedReward G rBar k) Q₀
    (∀ t ≤ T, ‖Q t‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ t ≤ T, ‖bellmanQOp P R γ (Q t)‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ t < T, |etaNoise P γ (tr t) (sNext t) (Q t)| ≤
      6 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ t < T, ‖zetaNoise P R γ lam (tr t) (sNext t) (Q t)‖ ≤
      12 * trimmedMeanHuberConst * σTilde / (1 - γ)) := by
  intro G Q
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le
  have hB0 : 0 ≤ 3 * trimmedMeanHuberConst * σTilde := by
    have := one_le_trimmedMeanHuberConst; positivity
  have hQ_bd : ∀ t ≤ T, ‖Q t‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ) := fun t ht ↦
    norm_asyncQIter_le_of_norm_init_le hα₀ hα₁ hγ₀ hγ₁ hB0 tr sNext
      (fun k ↦ thresholdedReward G rBar k) hQ₀ t fun k hk ↦
        (abs_thresholdedReward_le (adaptiveThreshold_nonneg Tbar hσBar hσ k)).trans (by
          by_cases hkt : k ≤ Tbar
          · rw [adaptiveThreshold_of_le _ _ _ _ _ hkt]; exact hB0
          · exact adaptiveThreshold_le_of_guard hσBar hσ_le hε1
              (hlog k (hk.trans_le ht) (not_le.mp hkt)))
  have hstep := fun t (ht : t ≤ T) ↦ norm_bellman_eta_zeta_of_iter_bound (P := P) (R := R)
    hγ₀ hγ₁ hσ (by norm_num : (1 : ℝ) ≤ 3) hR hlam (hQ_bd t ht)
  refine ⟨hQ_bd, fun t ht ↦ (hstep t ht).1,
    fun t ht ↦ ((hstep t ht.le).2.1 (tr t) (sNext t)).trans_eq (by ring),
    fun t ht ↦ ((hstep t ht.le).2.2 (tr t) (sNext t)).trans_eq (by ring)⟩

/-- Under the concentration guard
`18 * ε + 320 * log(8 / δ₁) / ((3 / 4) * lamMin * (Tbar + 1)) ≤ 1 / 4`, the adaptive threshold
satisfies `adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ k ≤ (3 / 2) * 𝒞 * σTilde` for all
`k`. -/
lemma adaptiveThreshold_le_three_halves_of_guard
    {Tbar : ℕ} {σBar σTilde lamMin ε δ₁ : ℝ} (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde)
    (hε0 : 0 ≤ ε) (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (k : ℕ) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ k ≤
      (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le
  by_cases hk : k ≤ Tbar
  · rw [adaptiveThreshold_of_le _ _ _ _ _ hk]; have := one_le_trimmedMeanHuberConst; positivity
  · have hkt : Tbar < k := not_le.mp hk
    have hterm2_nn : 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) := by
      have := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith : δ₁ ≤ 8)); positivity
    have hsqrt_eps : Real.sqrt ε ≤ 1 / 8 :=
      (Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 8 : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hsqrt_log : Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) ≤ 1 / 32 :=
      (Real.sqrt_le_sqrt ((log_ratio_le_of_guard hε0 hlam hδ₁0 hδ₁1 hguard hkt).trans
        (by norm_num))).trans_eq (Real.sqrt_sq (by norm_num))
    have _hsq_nn : 0 ≤ Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε := by
      positivity
    rw [adaptiveThreshold_of_gt _ _ _ _ _ hkt]
    calc trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) + σTilde
        ≤ trimmedMeanHuberConst * σTilde * (1 / 32 + 1 / 8) + σTilde := by
          have := one_le_trimmedMeanHuberConst; gcongr
      _ ≤ (5 / 32 : ℝ) * trimmedMeanHuberConst * σTilde +
            (43 / 32 : ℝ) * trimmedMeanHuberConst * σTilde := by
          nlinarith [one_le_trimmedMeanHuberConst]
      _ = (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by ring

/-- Guarded uniform bounds (`(3/2) 𝒞 σ̃ / (1 - γ)` iterates and `6 𝒞 σ̃ / (1 - γ)` martingale
steps) used by `prob_deltaNoise_knownMoments_le` to obtain the exact factor `12`. -/
theorem norm_asyncQIter_adaptiveThreshold_le_of_guard
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {R : S → A → ℝ} {α γ σBar σTilde lamMin ε δ₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσBar : 0 ≤ σBar)
    (hσ_le : σBar ≤ σTilde) (hR : ∀ s a, |R s a| ≤ σTilde)
    {lam : S × A → ℝ} (hlam : ∀ p, lam p ∈ Set.Icc (0 : ℝ) 1)
    (hε0 : 0 ≤ ε) (hlamMin : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1) {Tbar : ℕ}
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rBar : ℕ → ℝ) {Q₀ : S × A → ℝ}
    (hQ₀ : ‖Q₀‖ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde / (1 - γ)) :
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := asyncQIter α γ tr sNext (fun k ↦ thresholdedReward G rBar k) Q₀
    (∀ t, ‖Q t‖ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ t, ‖bellmanQOp P R γ (Q t)‖ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ t, |etaNoise P γ (tr t) (sNext t) (Q t)| ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ t, ‖zetaNoise P R γ lam (tr t) (sNext t) (Q t)‖ ≤
      6 * trimmedMeanHuberConst * σTilde / (1 - γ)) := by
  intro G Q
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le
  have hB0 : 0 ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
    have := one_le_trimmedMeanHuberConst; positivity
  have hQ_bd : ∀ t, ‖Q t‖ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde / (1 - γ) := fun t ↦
    norm_asyncQIter_le_of_norm_init_le hα₀ hα₁ hγ₀ hγ₁ hB0 tr sNext
      (fun k ↦ thresholdedReward G rBar k) hQ₀ t fun k _ ↦
        (abs_thresholdedReward_le (adaptiveThreshold_nonneg Tbar hσBar hσ k)).trans
          (adaptiveThreshold_le_three_halves_of_guard hσBar hσ_le hε0 hlamMin hδ₁0 hδ₁1 hguard k)
  have hstep := fun t ↦ norm_bellman_eta_zeta_of_iter_bound (P := P) (R := R) hγ₀ hγ₁ hσ
    (by norm_num : (1 : ℝ) ≤ 3 / 2) hR hlam (hQ_bd t)
  refine ⟨hQ_bd, fun t ↦ (hstep t).1,
    fun t ↦ ((hstep t).2.1 (tr t) (sNext t)).trans_eq (by ring),
    fun t ↦ ((hstep t).2.2 (tr t) (sNext t)).trans_eq (by ring)⟩

end IterateBounds

/-! ### 2. Non-Adversarial Martingale Noise Bound (`Lemma 7`) -/

section NoiseBound

private lemma prob_deltaNoise_knownMoments_of_step_bound
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    (R : S → A → ℝ) {N Tbar : ℕ} (hN : 0 < N) {α γ σBar σTilde ε δ δ₁ B Γbar : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hΓ : 0 ≤ Γbar) {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀) (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k)) (hy : ∀ k < N, Measurable[ℱ (k + 1)] (y k))
    (hIndep_step : ∀ k < N,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < N, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    (hQ_bd : ∀ k < N, ∀ ω, ‖asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward
        (adaptiveThreshold Tbar σBar σTilde (minVisitProb P μ hIrr) ε δ₁)
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) k‖ ≤ B)
    (hzeta_bd : ∀ k < N, ∀ ω,
      ‖zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr k ω) (sNext k ω)
        (asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
          (fun m ↦ thresholdedReward
            (adaptiveThreshold Tbar σBar σTilde (minVisitProb P μ hIrr) ε δ₁)
            (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
          (Q₀ ω) k)‖ ≤ Γbar) :
    let lam := stateActionVisitProb P μ hIrr; let lamMin := minVisitProb P μ hIrr
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    let thr := (2 * Γbar) *
      Real.sqrt (α / (2 * lamMin) * Real.log (4 * Fintype.card (S × A) * N / δ))
    Pmeas.real {ω | ¬ (∀ t < N, ‖deltaAccum α lam
      (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤ thr)} ≤ δ / 2 := by
  intro lam lamMin G Q thr
  have hcard_pos : (0 : ℝ) < Fintype.card (S × A) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog_pos : 0 < Real.log (4 * Fintype.card (S × A) * N / δ) := Real.log_pos
    ((one_lt_div hδ0).mpr (by nlinarith [(by exact_mod_cast Fintype.card_pos :
      (1 : ℝ) ≤ Fintype.card (S × A)), (by exact_mod_cast hN : (1 : ℝ) ≤ N)]))
  have hthr0 : 0 ≤ thr := by dsimp [thr]; positivity
  let fζ (k : ℕ) (ω : Ω) : S × A → ℝ := zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω)
  rcases hΓ.eq_or_lt with rfl | hΓ_pos
  · rw [show {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k ↦ fζ k ω) t‖ ≤ thr)} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]; intro t ht
      refine (pi_norm_le_iff_of_nonneg hthr0).mpr fun sa ↦ ?_
      have hacc : deltaAccum α lam (fun k ↦ fζ k ω) t sa = 0 := by
        rw [deltaAccum_def, Finset.sum_eq_zero fun k hk ↦ mul_eq_zero_of_right _ (abs_eq_zero.mp
          (le_antisymm ((Real.norm_eq_abs _ ▸ (norm_le_pi_norm (fζ k ω) sa)).trans
            (hzeta_bd k ((Finset.mem_range.mp hk).trans_le ht) ω)) (abs_nonneg _))), mul_zero]
      simpa [Real.norm_eq_abs, hacc] using hthr0, measureReal_empty]; positivity
  · have hsingle : ∀ sa : S × A, ∀ t ∈ Finset.range N, Pmeas.real {ω | thr <
        |deltaAccum α lam (fun k ↦ fζ k ω) t sa|} ≤ δ / (2 * Fintype.card (S × A) * N) := by
      intro sa t ht; have htN : t < N := Finset.mem_range.mp ht
      have hlam_ge := minVisitProb_le P μ hIrr sa; have hlam_le :=
        stateActionVisitProb_le_one P μ hIrr sa
      have hlam_pos : 0 < lam sa := hlamMin.trans_le hlam_ge
      have h1lam : 0 ≤ 1 - α * lam sa :=
        sub_nonneg.mpr (mul_le_one_of_nonneg hα₁ hlam_pos.le hlam_le)
      let w : ℕ → ℝ := fun k ↦ α * (1 - α * lam sa) ^ (t - k)
      have hmgX := zetaNoise_asyncQIter_martingale hIrr R α hγ₀ hγ₁ G ε δ₁ N w sa
        hQ₀_meas htr hsNext hy hIndep_step hlaw_step hQ_bd
      dsimp only at hmgX
      let X : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, if k < N then w k * fζ k ω sa else 0
      let Y : ℕ → Ω → ℝ := fun i ω ↦ X (i + 1) ω - X i ω; let c : ℕ → ℝ := fun i ↦ w i * Γbar
      have hY_eq : ∀ i < t + 1, ∀ ω, Y i ω = w i * fζ i ω sa := fun i hi ω ↦ by
        simp [Y, X, fζ, Finset.sum_range_succ, hi.trans_le htN]
      have hY_adp : ∀ i < t + 1, StronglyMeasurable[ℱ (i + 1)] (Y i) := fun i _ ↦
        (hmgX.stronglyAdapted (i + 1)).sub ((hmgX.stronglyAdapted i).mono (ℱ.mono (Nat.le_succ i)))
      have hc_nn : ∀ i < t + 1, 0 ≤ c i := fun i _ ↦
        mul_nonneg (mul_nonneg hα₀.le (pow_nonneg h1lam _)) hΓ_pos.le
      have hY_bd : ∀ i < t + 1, ∀ᵐ ω ∂Pmeas, |Y i ω| ≤ c i := fun i hi ↦
        ae_of_all Pmeas fun ω ↦ by
          rw [hY_eq i hi ω, abs_mul, abs_of_nonneg (mul_nonneg hα₀.le (pow_nonneg h1lam _))]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ (norm_le_pi_norm (fζ i ω) sa).trans
            (hzeta_bd i (hi.trans_le htN) ω)) (mul_nonneg hα₀.le (pow_nonneg h1lam _))
      have hY_ce : ∀ i < t + 1, Pmeas[Y i | ℱ i] =ᵐ[Pmeas] 0 := fun i _ ↦ by
        have hXi := condExp_of_stronglyMeasurable (ℱ.le i) (hmgX.stronglyAdapted i)
          (hmgX.integrable i)
        change Pmeas[X (i + 1) - X i | ℱ i] =ᵐ[Pmeas] 0
        filter_upwards [condExp_sub (hmgX.integrable (i + 1)) (hmgX.integrable i) (ℱ i),
          hmgX.condExp_ae_eq (Nat.le_succ i)] with ω h1 h2
        simp only [Pi.sub_apply, hXi, Pi.zero_apply] at h1 h2 ⊢; linarith
      have haz := azumaHoeffding_mds_of_succ (Y := Y) (c :=
        c) (t + 1) hY_adp hc_nn hY_bd hY_ce hthr0
      have hsum_Y : ∀ ω, ∑ i ∈ Finset.range (t + 1), Y i ω =
          deltaAccum α lam (fun k ↦ fζ k ω) t sa := fun ω ↦ by
        rw [Finset.sum_congr rfl fun i hi ↦ hY_eq i (Finset.mem_range.mp hi) ω,
          deltaAccum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
      have hc_sum_le : ∑ i ∈ Finset.range (t + 1), c i ^ 2 ≤ α * Γbar ^ 2 / lamMin := by
        have hgeom := sum_geom_sq_le hα₀ hlamMin hlam_ge
          (mul_le_one_of_nonneg hα₁ hlam_pos.le hlam_le) t
        dsimp only [lamMin] at hgeom ⊢
        rw [show ∑ i ∈ Finset.range (t + 1), c i ^ 2 = α ^ 2 * Γbar ^ 2 *
            ∑ i ∈ Finset.range (t + 1), ((1 - α * lam sa) ^ (t - i)) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c, w]; ring]
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by field_simp [hα₀.ne'])
      have hc_sum_pos : 0 < ∑ i ∈ Finset.range (t + 1), c i ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t),
          by dsimp [c, w]; simp only [Nat.sub_self, pow_zero, mul_one]; positivity⟩
      have hexp_le : 2 * Real.exp (-thr ^ 2 / (2 * ∑ i ∈ Finset.range (t + 1), c i ^ 2)) ≤
          δ / (2 * Fintype.card (S × A) * N) := by
        have hthr_sq : thr ^ 2 =
            (2 * α * Γbar ^ 2 / lamMin) * Real.log (4 * Fintype.card (S × A) * N / δ) := by
          dsimp [thr]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hlamMin.ne']
        have hdiv_ge : Real.log (4 * Fintype.card (S × A) * N / δ) ≤
            thr ^ 2 / (2 * ∑ i ∈ Finset.range (t + 1), c i ^ 2) := by
          rw [← show thr ^ 2 / (2 * α * Γbar ^ 2 / lamMin) = Real.log (4 * Fintype.card (S × A) *
            N / δ) from by rw [hthr_sq, mul_div_cancel_left₀ _ (by positivity)]]
          exact div_le_div_of_nonneg_left (sq_nonneg thr) (by positivity)
            ((mul_le_mul_of_nonneg_left hc_sum_le (by norm_num)).trans_eq (by ring))
        have hexp1 : Real.exp (-thr ^ 2 / (2 * ∑ i ∈ Finset.range (t + 1), c i ^ 2)) ≤
            δ / (4 * Fintype.card (S × A) * N) := by
          calc Real.exp (-thr ^ 2 / (2 * ∑ i ∈ Finset.range (t + 1), c i ^ 2))
              ≤ Real.exp (-Real.log (4 * Fintype.card (S × A) * N / δ)) :=
                Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv_ge)
            _ = δ / (4 * Fintype.card (S × A) * N) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        exact (mul_le_mul_of_nonneg_left hexp1 (by norm_num)).trans_eq (by ring)
      have hsub_t : {ω | thr < |deltaAccum α lam (fun k ↦ fζ k ω) t sa|} ⊆
          {ω | thr ≤ |∑ i ∈ Finset.range (t + 1), Y i ω|} := fun ω hω ↦ by
        simpa only [Set.mem_ofPred_eq, hsum_Y ω] using hω.le
      exact ((measureReal_mono hsub_t (measure_ne_top Pmeas _)).trans haz).trans hexp_le
    have hsub_all : {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k ↦ fζ k ω) t‖ ≤ thr)} ⊆
        ⋃ p ∈ (Finset.univ : Finset (S × A)) ×ˢ Finset.range N,
          {ω | thr < |deltaAccum α lam (fun k ↦ fζ k ω) p.2 p.1|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion,
        Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hω ⊢
      rcases hω with ⟨t, ht, hnorm⟩
      have hnot_all : ¬ ∀ sa : S × A, |deltaAccum α lam (fun k ↦ fζ k ω) t sa| ≤ thr := fun h ↦
        hnorm.not_ge ((pi_norm_le_iff_of_nonneg hthr0).mpr fun sa ↦ by
          simpa [Real.norm_eq_abs] using h sa)
      push Not at hnot_all; rcases hnot_all with ⟨sa, hsa⟩; exact ⟨(sa, t), ht, hsa⟩
    calc Pmeas.real {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k ↦ fζ k ω) t‖ ≤ thr)}
        ≤ ∑ p ∈ (Finset.univ : Finset (S × A)) ×ˢ Finset.range N, Pmeas.real {ω | thr <
            |deltaAccum α lam (fun k ↦ fζ k ω) p.2 p.1|} := (measureReal_mono hsub_all
          (measure_ne_top Pmeas _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (S × A)) ×ˢ Finset.range N,
            (δ / (2 * Fintype.card (S × A) * N)) :=
          Finset.sum_le_sum fun p hp ↦ hsingle p.1 p.2 (Finset.mem_product.mp hp).2
      _ = δ / 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ,
          Finset.card_range, Nat.cast_mul]; field_simp [hcard_pos.ne', hN_pos.ne']

/-- High-probability bound on the cumulative stochastic noise perturbation $\Delta_{t,1}$
(`Lemma 7`, `icml2026_final-v2.tex:778-819`), achieving the
exact coefficient `12 * 𝒞 * σTilde / (1 - γ)` via the guarded step bound
`6 * 𝒞 * σTilde / (1 - γ)`. -/
theorem prob_deltaNoise_knownMoments_le
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {σBar σTilde : ℝ} (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde)
    (hR_bd : ∀ s a, |R s a| ≤ σTilde)
    {N Tbar : ℕ} (hN : 0 < N) {α γ ε δ δ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard :
      18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde / (1 - γ))
    (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k)) (hy : ∀ k < N, Measurable[ℱ (k + 1)] (y k))
    (hIndep_step : ∀ k < N,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < N, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal) :
    let lam := stateActionVisitProb P μ hIrr; let lamMin := minVisitProb P μ hIrr
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤
        (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
          Real.sqrt (α / (2 * lamMin) * Real.log (4 * Fintype.card (S × A) * N / δ)))} ≤
      δ / 2 := by
  intro lam lamMin G Q
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le; have _h1γ := sub_pos.mpr hγ₁
  have hdet := fun ω ↦ norm_asyncQIter_adaptiveThreshold_le_of_guard (P := P) (R := R) hα₀.le hα₁
    hγ₀ hγ₁ hσBar hσ_le hR_bd (stateActionVisitProb_mem_Icc hIrr) hε0 hlamMin hδ₁0 hδ₁1 hguard
    (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
    (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) (hQ₀_bd ω)
  simpa [show 2 * (6 * trimmedMeanHuberConst * σTilde / (1 - γ)) =
    12 * trimmedMeanHuberConst * σTilde / (1 - γ) by ring] using
    prob_deltaNoise_knownMoments_of_step_bound hIrr hlamMin R hN hα₀ hα₁ hγ₀ hγ₁ hδ0 hδ1
      (by have := one_le_trimmedMeanHuberConst; positivity :
        0 ≤ 6 * trimmedMeanHuberConst * σTilde / (1 - γ)) hQ₀_meas htr hsNext hy
      hIndep_step hlaw_step (fun k _ ω ↦ (hdet ω).1 k) (fun k _ ω ↦ (hdet ω).2.2.2 k)

/-- General-initialization version of `prob_deltaNoise_knownMoments_le` allowing any initial table
satisfying `‖Q₀ ω‖ ≤ 3 * 𝒞 * σTilde / (1 - γ)`. -/
theorem prob_deltaNoise_knownMoments_le_of_norm_init_le
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {σBar σTilde : ℝ} (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde)
    (hR_bd : ∀ s a, |R s a| ≤ σTilde)
    {N Tbar : ℕ} (hN : 0 < N) {α γ ε δ δ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard :
      18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ))
    (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k)) (hy : ∀ k < N, Measurable[ℱ (k + 1)] (y k))
    (hIndep_step : ∀ k < N,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < N, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal) :
    let lam := stateActionVisitProb P μ hIrr; let lamMin := minVisitProb P μ hIrr
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤
        (24 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
          Real.sqrt (α / (2 * lamMin) * Real.log (4 * Fintype.card (S × A) * N / δ)))} ≤
      δ / 2 := by
  intro lam lamMin G Q
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le; have _h1γ := sub_pos.mpr hγ₁
  have hε1 : ε < 1 / 2 := by
    have := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith : δ₁ ≤ 8))
    linarith [show 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) by positivity]
  have hdet := fun ω ↦ norm_asyncQIter_adaptiveThreshold_le (P := P) (R := R) (T := N) hα₀.le
    hα₁ hγ₀ hγ₁ hσBar hσ_le hR_bd (stateActionVisitProb_mem_Icc hIrr) hε1
    (fun k _ hkt ↦ (log_ratio_le_of_guard hε0 hlamMin hδ₁0 hδ₁1 hguard hkt).trans (by norm_num))
    (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
    (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) (hQ₀_bd ω)
  simpa [show 2 * (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) =
    24 * trimmedMeanHuberConst * σTilde / (1 - γ) by ring] using
    prob_deltaNoise_knownMoments_of_step_bound hIrr hlamMin R hN hα₀ hα₁ hγ₀ hγ₁ hδ0 hδ1
      (by have := one_le_trimmedMeanHuberConst; positivity :
        0 ≤ 12 * trimmedMeanHuberConst * σTilde / (1 - γ)) hQ₀_meas htr hsNext hy
      hIndep_step hlaw_step (fun k hk ω ↦ (hdet ω).1 k hk.le) (fun k hk ω ↦ (hdet ω).2.2.2 k hk)

end NoiseBound

/-! ### 3. Cumulative Adversarial Corruption Bound (`Lemma 9`) -/

section AdvBound

/-- High-probability bound on the cumulative adversarial perturbation $\Delta_{t,2}$
(`Lemma 9`, `icml2026_final-v2.tex:847-981`), valid on
any `N`-step horizon. -/
theorem prob_deltaAdv_knownMoments_le
    {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr) {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar)
    (hR_bd : ∀ s a, |R s a| ≤ Rbar) {N Tbar : ℕ} (hN : 0 < N) {α ε δ δ₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ₁0 : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ / (4 * N))
    (hTbar_burn : burnInTime (Fintype.card (S × A)) N (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard :
      18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < N, Measurable (tr k))
    (hlaw_tr : ∀ k < N, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin N ↦ tr k.1) Pmeas)
    {y advR : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
    (hy : ∀ k < N, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω)
    (hIndep_clean : ∀ sa : S × A, iIndepFun (fun k : Fin N ↦ cleanR k.1 sa) Pmeas)
    (hident : ∀ k < N, ∀ sa : S × A, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < N, ∀ sa : S × A, MemLp (cleanR k sa) 2 Pmeas)
    (hmean : ∀ k < N, ∀ sa : S × A, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < N, ∀ sa : S × A, ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < N, Measurable (corr k))
    (hIndep_corr : iIndepFun (fun k : Fin N ↦ corr k.1) Pmeas)
    (hcorr_prob : ∀ k < N, Pmeas.real {ω | corr k ω = true} = ε)
    (hIndep_traj_rw : ∀ sa : S × A, IndepFun (fun ω (k : Fin N) ↦ tr k.1 ω)
      (fun ω (k : Fin N) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) :
    let σTilde := max Rbar σBar; let lam := stateActionVisitProb P μ hIrr
    let lamMin := minVisitProb P μ hIrr; let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let rBar : Ω → ℕ → ℝ := fun ω k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
    let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward G (rBar ω) k
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω) (rTilde ω k) q) t‖ ≤
        α * σTilde * (Tbar + 1) + 2 * α * trimmedMeanHuberConst * σTilde *
          Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
        (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε)} ≤ δ / 2 := by
  intro σTilde lam lamMin G rBar rTilde
  have _ : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ₁1 : δ₁ < 1 := hδ₁_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hσ_nn : 0 ≤ σTilde := le_max_of_le_right hσBar
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have hrew := prob_robustRewardBnd_adaptiveThreshold hIrr hlamMin hσBar hR_bd hN hε0 hδ0 hδ1
    hδ₁0 hδ₁_le hTbar_burn hguard htr hlaw_tr hIndep_tr hy hIndep_clean hident hL2 hmean hvar
    hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  let B : ℝ := α * σTilde * (Tbar + 1) + 2 * α * trimmedMeanHuberConst * σTilde *
    Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
    (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hsub : {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω) (rTilde ω k) q) t‖ ≤ B)} ⊆
      {ω | ¬ (∀ k, Tbar < k → k < N → rTilde ω k = rBar ω k ∧
        |rTilde ω k - R (tr k ω).1 (tr k ω).2| ≤ trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε))} := by
    intro ω hω hgood; apply hω; intro t ht
    refine (pi_norm_le_iff_of_nonneg hB0).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs, deltaAccum_def, abs_mul, abs_of_nonneg hα₀.le]
    have hlam_ge := minVisitProb_le P μ hIrr p; have hlam_pos : 0 < lam p :=
      hlamMin.trans_le hlam_ge
    have h1lam_nn : 0 ≤ 1 - α * lam p := sub_nonneg.mpr
      (mul_le_one_of_nonneg hα₁ hlam_pos.le (stateActionVisitProb_le_one P μ hIrr p))
    have hpow1 (k : ℕ) : (1 - α * lam p) ^ (t - k) ≤ 1 :=
      pow_le_one₀ h1lam_nn (sub_le_self 1 (mul_pos hα₀ hlam_pos).le)
    have hpowm (k : ℕ) : (1 - α * lam p) ^ (t - k) ≤ (1 - α * lamMin) ^ (t - k) :=
      pow_le_pow_left₀ h1lam_nn (by linarith [mul_le_mul_of_nonneg_left hlam_ge hα₀.le]) _
    let d (k : ℕ) : ℝ := |rTilde ω k - R (tr k ω).1 (tr k ω).2|
    have hterm_le : ∀ k ∈ Finset.range (t + 1), |(1 - α * lam p) ^ (t - k) *
        zetaAdv R (tr k ω) (rTilde ω k) p| ≤ (1 - α * lam p) ^ (t - k) * d k := fun k _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h1lam_nn _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1lam_nn _)
      have h1 := norm_le_pi_norm (zetaAdv R (tr k ω) (rTilde ω k)) p
      rwa [Real.norm_eq_abs, norm_zetaAdv_le] at h1
    have hsplit : Finset.range (t + 1) =
        Finset.Ico 0 (min (t + 1) (Tbar + 1)) ∪ Finset.Ico (Tbar + 1) (t + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 0 (min (t + 1) (Tbar + 1))) (Finset.Ico (Tbar + 1) (t + 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    have hcase1 : α * ∑ k ∈ Finset.Ico 0 (min (t + 1) (Tbar + 1)),
        (1 - α * lam p) ^ (t - k) * d k ≤ α * σTilde * (Tbar + 1) := by
      have hterm1 : ∀ k ∈ Finset.Ico 0 (min (t + 1) (Tbar + 1)),
          (1 - α * lam p) ^ (t - k) * d k ≤ σTilde := fun k hk ↦ by
        have hk_le : k ≤ Tbar := by have := (Finset.mem_Ico.mp hk).2; omega
        have hr0 : rTilde ω k = 0 := abs_eq_zero.mp (le_antisymm (by
          have h1 := abs_thresholdedReward_le (G := G) (rBar := rBar ω) (t := k)
            (adaptiveThreshold_nonneg Tbar hσBar hσ_nn k)
          rwa [show G k = 0 from adaptiveThreshold_of_le σBar σTilde lamMin ε δ₁ hk_le] at h1)
          (abs_nonneg _))
        have hR_le : d k ≤ σTilde := by
          dsimp [d]; rw [hr0, zero_sub, abs_neg]; exact (hR_bd _ _).trans (le_max_left Rbar σBar)
        exact (mul_le_mul (hpow1 k) hR_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hcard_le : ((Finset.Ico 0 (min (t + 1) (Tbar + 1))).card : ℝ) ≤ Tbar + 1 := by
        exact_mod_cast (by rw [Nat.card_Ico]; omega)
      exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm1).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])) hα₀.le).trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard_le hσ_nn) hα₀.le).trans_eq (by ring))
    have hcase2 : α * ∑ k ∈ Finset.Ico (Tbar + 1) (t + 1), (1 - α * lam p) ^ (t - k) * d k ≤
        2 * α * trimmedMeanHuberConst * σTilde *
          Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
        (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε := by
      let c_log : ℝ := Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin))
      have hterm2 : ∀ k ∈ Finset.Ico (Tbar + 1) (t + 1), (1 - α * lam p) ^ (t - k) * d k ≤
          trimmedMeanHuberConst * σBar * c_log * (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) +
          trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 - α * lamMin) ^ (t - k) :=
        fun k hk ↦ by
          rw [Finset.mem_Ico] at hk; have hk_ne : k ≠ 0 := by omega
          have hbd := (hgood k hk.1 (Nat.lt_of_lt_of_le hk.2 ht)).2
          rw [show Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) = c_log * (1 / Real.sqrt k)
            from by rw [show 4 * Real.log (8 / δ₁) / (3 * lamMin * k) = (4 * Real.log (8 / δ₁) /
              (3 * lamMin)) * (1 / (k : ℝ)) by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_div zero_le_one, Real.sqrt_one]] at hbd
          simp only [hk_ne, ↓reduceIte]
          calc (1 - α * lam p) ^ (t - k) * d k
              ≤ (1 - α * lam p) ^ (t - k) * (trimmedMeanHuberConst * σBar *
                  (c_log * (1 / Real.sqrt k) + Real.sqrt ε)) :=
                mul_le_mul_of_nonneg_left hbd (pow_nonneg h1lam_nn _)
            _ = (1 - α * lam p) ^ (t - k) * (trimmedMeanHuberConst * σBar * c_log *
                  (1 / Real.sqrt k)) +
                trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 - α * lam p) ^ (t - k) := by ring
            _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right (hpow1 k)
                  (by positivity)).trans_eq (one_mul _))
                (mul_le_mul_of_nonneg_left (hpowm k) (by positivity))
      have hico_sqrt : ∑ k ∈ Finset.Ico (Tbar + 1) (t + 1),
          (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) ≤ 2 * Real.sqrt N :=
        (sum_Ico_inv_sqrt_le (Tbar + 1) t).trans (by gcongr)
      have h1min_nn : 0 ≤ 1 - α * lamMin :=
        sub_nonneg.mpr (mul_le_one_of_nonneg hα₁ hlamMin.le (minVisitProb_le_one P μ hIrr))
      have hico_geom : ∑ k ∈ Finset.Ico (Tbar + 1) (t + 1), (1 - α * lamMin) ^ (t - k) ≤
          1 / (α * lamMin) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
          (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ pow_nonneg h1min_nn _).trans
          (sum_geom_le hα₀ hlamMin (mul_le_one_of_nonneg hα₁ hlamMin.le
            (minVisitProb_le_one P μ hIrr)) t)
      have hsum2_le : ∑ i ∈ Finset.Ico (Tbar + 1) (t + 1), (1 - α * lam p) ^ (t - i) * d i ≤
          trimmedMeanHuberConst * σBar * c_log * (2 * Real.sqrt N) +
            trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 / (α * lamMin)) := by
        refine (Finset.sum_le_sum hterm2).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; gcongr
      have hsq_eq : c_log * Real.sqrt N = Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) :=
        by dsimp [c_log]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hσ_le : σBar ≤ σTilde := le_max_right Rbar σBar
      calc α * ∑ k ∈ Finset.Ico (Tbar + 1) (t + 1), (1 - α * lam p) ^ (t - k) * d k
          ≤ α * (trimmedMeanHuberConst * σBar * c_log * (2 * Real.sqrt N) +
              trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 / (α * lamMin))) :=
            mul_le_mul_of_nonneg_left hsum2_le hα₀.le
        _ = 2 * α * trimmedMeanHuberConst * σBar *
              Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
            (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε := by
            rw [← hsq_eq]; field_simp [hα₀.ne', hlamMin.ne']
        _ ≤ _ := by gcongr
    calc α * |∑ k ∈ Finset.range (t + 1),
          (1 - α * lam p) ^ (t - k) * zetaAdv R (tr k ω) (rTilde ω k) p|
        ≤ α * ∑ k ∈ Finset.Ico 0 (min (t + 1) (Tbar + 1)), (1 - α * lam p) ^ (t - k) * d k +
            α * ∑ k ∈ Finset.Ico (Tbar + 1) (t + 1), (1 - α * lam p) ^ (t - k) * d k :=
          (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum hterm_le)) hα₀.le).trans_eq
            (by rw [hsplit, Finset.sum_union hdisj, mul_add])
      _ ≤ B := by dsimp [B]; linarith [hcase1, hcase2]
  exact (measureReal_mono hsub (measure_ne_top Pmeas _)).trans hrew

/-- Explicit upper bound on `guardedBurnInTime cardSA T lamMin ε δ₁ + 1` in terms of
`(1 / lamMin) * Real.log (32 * cardSA * T^2 / δ)` for `ε ≤ 1 / 144` and `δ / (4 * T) ≤ δ₁`. -/
lemma guardedBurnInTime_add_one_le
    {cardSA T : ℕ} (hcard : 1 ≤ cardSA) (hT : 1 ≤ T)
    {lamMin ε δ δ₁ : ℝ} (hlam₀ : 0 < lamMin) (hlam₁ : lamMin ≤ 1)
    (hε1 : ε ≤ 1 / 144) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ₁_ge : δ / (4 * T) ≤ δ₁) :
    (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) + 1 ≤
      3416 * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ) := by
  have hcard_ge : (1 : ℝ) ≤ cardSA := by exact_mod_cast hcard
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le (by positivity) hδ₁_ge
  have hlog32_ge : 1 ≤ Real.log (32 * (cardSA : ℝ) * (T : ℝ) ^ 2 / δ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans (by
      linarith [(le_div_iff₀ hδ0).mpr (by nlinarith : 32 * δ ≤ 32 * (cardSA : ℝ) * (T : ℝ) ^ 2)]))
  have harg1_le : 8 * (cardSA : ℝ) * T / δ₁ ≤ 32 * cardSA * T ^ 2 / δ :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hδ₁_ge).trans_eq
      (by field_simp [hδ0.ne', (by positivity : (T : ℝ) ≠ 0)]; ring)
  have hlog1_le := Real.log_le_log (by positivity) harg1_le
  have hlog2_le := Real.log_le_log (by positivity)
    ((div_le_div_of_nonneg_right (by nlinarith : (8 : ℝ) ≤ 8 * cardSA * T) hδ₁_pos.le).trans
      harg1_le)
  have hceil_le (x B : ℝ) (hB : 0 ≤ B) (hx : x ≤ B) : (Nat.ceil x : ℝ) ≤ B + 1 := by
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Nat.ceil_eq_zero.mpr hx0]; simp; linarith
    · exact (Nat.ceil_lt_add_one hx0.le).le.trans (by linarith)
  have hburn_le : (burnInTime cardSA T lamMin δ₁ : ℝ) ≤
      (10240 / 3 : ℝ) * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ) + 1 := by
    rw [burnInTime_def]; refine hceil_le _ _ (by positivity) ((mul_le_mul_of_nonneg_left hlog1_le
      (by positivity)).trans ?_)
    rw [show (104 / (3 * lamMin)) * Real.log (32 * cardSA * T ^ 2 / δ) =
      (104 / 3 : ℝ) * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ) by ring]; gcongr; norm_num
  have h14 : 0 < 1 / 4 - 18 * ε := by linarith
  have hden_ge : (3 / 32 : ℝ) * lamMin ≤ (3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε) := by
    nlinarith [show (1 / 8 : ℝ) ≤ 1 / 4 - 18 * ε by linarith]
  have hguard_ceil_le :
      (Nat.ceil (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) : ℝ) ≤
        (10240 / 3 : ℝ) * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ) + 1 := by
    refine hceil_le _ _ (by positivity) ?_
    rcases le_or_gt (Real.log (8 / δ₁)) 0 with hl | _hl
    · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl)
        (by positivity)).trans (by positivity)
    · exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog2_le (by norm_num))
        (by positivity) hden_ge).trans_eq (by field_simp [hlam₀.ne']; ring)
  have hmax_le : (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) ≤
      (10240 / 3 : ℝ) * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ) + 1 := by
    rw [guardedBurnInTime_def]; push_cast [Nat.cast_max]; exact max_le hburn_le hguard_ceil_le
  have : 1 ≤ 1 / lamMin := (one_le_div hlam₀).mpr hlam₁
  linarith [show (2 : ℝ) ≤ 2 * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ) by nlinarith]

end AdvBound

/-! ### 4. Finite-Time Convergence Rates (`Theorem 2`) -/

section MainTheorem

/-- General $(N, \alpha, \delta', \bar{T})$ finite-time bound for `Robust Async-Q`
(`Theorem 2`, `\label{thm:main theorem 1}` /
`\label{eqn:new_final_noiseless_bound_for general_alpha_adversary}`,
`icml2026_final-v2.tex:982-1059`): holds on any horizon `N` (reusable under Markov subsampling
`N = T / τ`). -/
theorem prob_robustAsyncQ_of_alpha
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    {N Tbar : ℕ} (hN : 0 < N) {α γ ε δ' δ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ') (hδ1 : δ' < 1) (hδ₁0 : 0 < δ₁)
    (hδ₁_le : δ₁ ≤ δ' / (4 * N))
    (hTbar_burn : burnInTime (Fintype.card (S × A)) N (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard :
      18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y advR : ℕ → Ω → ℝ}
    {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ))
    (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k))
    (hy_meas : ∀ k < N, Measurable[ℱ (k + 1)] (y k))
    (hIndep_step : ∀ k < N,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < N, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    (hy_eq : ∀ k < N, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω)
    (hIndep_clean : ∀ sa : S × A, iIndepFun (fun k : Fin N ↦ cleanR k.1 sa) Pmeas)
    (hident : ∀ k < N, ∀ sa : S × A, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < N, ∀ sa : S × A, MemLp (cleanR k sa) 2 Pmeas)
    (hmean : ∀ k < N, ∀ sa : S × A, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < N, ∀ sa : S × A, ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < N, Measurable (corr k))
    (hIndep_corr : iIndepFun (fun k : Fin N ↦ corr k.1) Pmeas)
    (hcorr_prob : ∀ k < N, Pmeas.real {ω | corr k ω = true} = ε)
    (hIndep_traj_rw : ∀ sa : S × A, IndepFun (fun ω (k : Fin N) ↦ tr k.1 ω)
      (fun ω (k : Fin N) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) :
    let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    let Δ₁ := (24 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
      Real.sqrt (α / (2 * lamMin) * Real.log (4 * Fintype.card (S × A) * N / δ'))
    let Δ₂ := α * σTilde * (Tbar + 1) + 2 * α * trimmedMeanHuberConst * σTilde *
      Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
      (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε
    Pmeas.real {ω | ¬ (‖Q N ω - Qstar‖ ≤
      (1 - α * lamMin * (1 - γ)) ^ N * ‖Q₀ ω - Qstar‖ + (Δ₁ + Δ₂) / (1 - γ))} ≤ δ' := by
  intro σTilde lamMin G Q Qstar Δ₁ Δ₂
  have _ : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ₁1 : δ₁ < 1 := hδ₁_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have _hσ_nn : 0 ≤ σTilde := le_max_of_le_right hσBar; have _h1γ := sub_pos.mpr hγ₁
  have hR_le : ∀ s a, |R s a| ≤ σTilde := fun s a ↦ (hR_bd s a).trans (le_max_left Rbar σBar)
  have htr_mΩ : ∀ k < N, Measurable (tr k) := fun k hk ↦ (htr k hk).mono (ℱ.le (k + 1)) le_rfl
  have hsNext_mΩ : ∀ k < N, Measurable (sNext k) :=
    fun k hk ↦ (hsNext k hk).mono (ℱ.le (k + 1)) le_rfl
  have hlaw_tr : ∀ k < N, ∀ sa : S × A, Pmeas.real {ω | tr k ω = sa} =
      stateActionVisitProb P μ hIrr sa := fun k hk sa ↦
    hlaw_tr_of_step_law hIrr (htr_mΩ k hk) (hsNext_mΩ k hk) (hlaw_step k hk) sa
  have hnoise := prob_deltaNoise_knownMoments_le_of_norm_init_le hIrr hlamMin hσBar
    (le_max_right Rbar σBar) hR_le hN hα₀ hα₁ hγ₀ hγ₁ hε0 hδ0 hδ1 hδ₁0 hδ₁1 hguard
    hQ₀_meas hQ₀_bd htr hsNext hy_meas hIndep_step hlaw_step
  have hadv := prob_deltaAdv_knownMoments_le hIrr hlamMin hσBar hR_bd hN hα₀ hα₁ hε0 hδ0 hδ1
    hδ₁0 hδ₁_le hTbar_burn hguard htr_mΩ hlaw_tr (iIndepFun_tr_of_indep_step htr hIndep_step)
    hy_eq hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  let lam := stateActionVisitProb P μ hIrr
  let E₁ : Set Ω := {ω | ¬ (∀ t < N,
    ‖deltaAccum α lam (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤ Δ₁)}
  let E₂ : Set Ω := {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω)
    (thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j)
      k) q) t‖ ≤ Δ₂)}
  have hsub : {ω | ¬ (‖Q N ω - Qstar‖ ≤
      (1 - α * lamMin * (1 - γ)) ^ N * ‖Q₀ ω - Qstar‖ + (Δ₁ + Δ₂) / (1 - γ))} ⊆ E₁ ∪ E₂ := by
    intro ω hω; by_contra hnot; rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩; simp only [E₁, E₂, Set.mem_ofPred_eq, not_not] at h1 h2
    have _hlog_nn : 0 ≤ Real.log (4 * Fintype.card (S × A) * N / δ') := Real.log_nonneg
      ((one_le_div hδ0).mpr (by nlinarith [(by exact_mod_cast Fintype.card_pos :
        (1 : ℝ) ≤ Fintype.card (S × A))]))
    have _hlog8_nn : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
    exact hω (norm_asyncQIter_sub_optQValue_le_of_delta_le (P := P) (R := R) hγ₀ hγ₁ hα₀.le
      hlamMin (fun p ↦ minVisitProb_le P μ hIrr p) (fun p ↦ mul_le_one_of_nonneg hα₁
        (stateActionVisitProb_mem_Icc hIrr p).1 (stateActionVisitProb_mem_Icc hIrr p).2)
      (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) N (by have := one_le_trimmedMeanHuberConst; dsimp [Δ₁, Δ₂]; positivity)
      (fun k hk ↦ add_le_add (h1 k hk) (h2 k hk)))
  exact ((measureReal_mono hsub (measure_ne_top Pmeas _)).trans
    (measureReal_union_le E₁ E₂)).trans ((add_le_add hnoise hadv).trans_eq (by ring))

private lemma guardedBurnInTime_gt_of_lt {cardSA T : ℕ} {lamMin ε δ₁ : ℝ} (hlam₀ : 0 < lamMin)
    (hlam₁ : lamMin ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 144) (hδ₁_pos : 0 < δ₁)
    (hδ₁_lt : δ₁ ≤ 1 / 4) (hTbar_lt : guardedBurnInTime cardSA T lamMin ε δ₁ < T) :
    5121 ≤ T ∧ 1 ≤ Real.log T := by
  have hexp3_le : Real.exp 3 ≤ 32 := by
    have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp
      (by rw [← Real.exp_neg]; norm_num; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))])
    rw [show (3 : ℝ) = ((12 : ℕ) : ℝ) * (1 / 4) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 12).trans (by norm_num)
  have hlog32 : 3 ≤ Real.log (8 / δ₁) := by
    simpa using Real.log_le_log (Real.exp_pos 3) (hexp3_le.trans ((le_div_iff₀ hδ₁_pos).mpr (by
      linarith)))
  have h14 : 0 < 1 / 4 - 18 * ε := by linarith
  have hratio_ge : 5120 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)) :=
    (show (5120 : ℝ) = 320 * 3 / (3 / 16) by norm_num).trans_le
      (div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith))
  have hTbar_ge : 5120 ≤ guardedBurnInTime cardSA T lamMin ε δ₁ := by
    rw [guardedBurnInTime_def]; refine le_trans ?_ (le_max_right _ _); by_contra! hlt
    have hlt' : (Nat.ceil (320 * Real.log (8 / δ₁) /
        ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) : ℝ) < 5120 := by exact_mod_cast hlt
    linarith [Nat.le_ceil (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)))]
  refine ⟨by omega, ?_⟩
  simpa using Real.log_le_log (Real.exp_pos 1)
    (exp_one_le_four.trans (by exact_mod_cast (by omega : 4 ≤ T)))

private lemma explicit_scale_le {cardSA T : ℕ} {lamMin γ σTilde δ α K : ℝ}
    (hlamMin : 0 < lamMin) (hγ₁ : γ < 1) (h1γ_le : 1 - γ ≤ 1) (hT_pos : (0 : ℝ) < T)
    (hσ : 0 ≤ σTilde) (hK : 0 ≤ K) (hα_eq : α = Real.log T / (lamMin * (1 - γ) * T))
    (hlogT_ge1 : 1 ≤ Real.log T) :
    α * σTilde * (K * (Real.sqrt T / Real.sqrt lamMin) *
        Real.sqrt (Real.log (cardSA * T / δ))) / (1 - γ) ≤
      K * ((σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (cardSA * T / δ))) := by
  have h1γ := sub_pos.mpr hγ₁
  have hlam_rpow : lamMin ^ (3 / 2 : ℝ) = lamMin * Real.sqrt lamMin := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlamMin, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h1γ_le_rpow : (1 - γ) ^ (5 / 2 : ℝ) ≤ (1 - γ) ^ 2 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using Real.sqrt_le_sqrt h1γ_le)
  have hsqrt_T_pos := Real.sqrt_pos.mpr hT_pos; have hsqlam_pos := Real.sqrt_pos.mpr hlamMin
  rw [show α * σTilde * (K * (Real.sqrt T / Real.sqrt lamMin) *
        Real.sqrt (Real.log (cardSA * T / δ))) / (1 - γ) =
      K * ((σTilde / (1 - γ) ^ 2) * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (cardSA * T / δ))) by
    rw [hlam_rpow, hα_eq]
    field_simp [hlamMin.ne', h1γ.ne', hT_pos.ne', hsqrt_T_pos.ne', hsqlam_pos.ne']
    rw [Real.sq_sqrt hT_pos.le]; ring]
  have : 0 ≤ Real.log T := zero_le_one.trans hlogT_ge1; gcongr

private lemma explicit_adv_term_le {cardSA T : ℕ} (hcard : 1 ≤ cardSA) (hT_ge1 : (1 : ℝ) ≤ T)
    {lamMin γ σTilde δ δ₁ α : ℝ} (hlamMin : 0 < lamMin) (hγ₁ : γ < 1) (h1γ_le : 1 - γ ≤ 1)
    (hσ : 0 ≤ σTilde) (hδ0 : 0 < δ) (hδ₁_eq : δ₁ = δ / (4 * T))
    (hα_eq : α = Real.log T / (lamMin * (1 - γ) * T)) (hlogT_ge1 : 1 ≤ Real.log T)
    (hlog32_le : Real.log (32 * cardSA * T ^ 2 / δ) ≤ 3 * Real.log (cardSA * T / δ)) :
    (2 * α * trimmedMeanHuberConst * σTilde *
        Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin))) / (1 - γ) ≤
      8 * trimmedMeanHuberConst * ((σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (cardSA * T / δ))) := by
  have h1γ := sub_pos.mpr hγ₁; have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have hα_nn : 0 ≤ α := by rw [hα_eq]; have := zero_le_one.trans hlogT_ge1; positivity
  have hlog8_le : Real.log (8 / δ₁) ≤ 3 * Real.log (cardSA * T / δ) := by
    have : (T : ℝ) ≤ T ^ 2 := le_self_pow₀ hT_ge1 (by norm_num)
    have : (1 : ℝ) ≤ cardSA := by exact_mod_cast hcard
    rw [hδ₁_eq, div_div_eq_mul_div]
    exact (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (by nlinarith) hδ0.le)).trans hlog32_le
  have hsq_adv : Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin)) ≤
      2 * (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt (Real.log (cardSA * T / δ)) := by
    have hdiv : 4 * (T : ℝ) * Real.log (8 / δ₁) / (3 * lamMin) ≤
        4 * ((T : ℝ) / lamMin) * Real.log (cardSA * T / δ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog8_le (by positivity))
        (by positivity)).trans_eq (by field_simp [hlamMin.ne'])
    refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_div hT_pos.le]
  have hmain_nn : 0 ≤ (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) * (Real.log T / (lamMin ^ (3 / 2 : ℝ) *
      Real.sqrt T)) * Real.sqrt (Real.log (cardSA * T / δ)) := by
    have := zero_le_one.trans hlogT_ge1; positivity
  calc (2 * α * trimmedMeanHuberConst * σTilde *
          Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin))) / (1 - γ)
      ≤ trimmedMeanHuberConst * (α * σTilde * (4 * (Real.sqrt T / Real.sqrt lamMin) *
          Real.sqrt (Real.log (cardSA * T / δ))) / (1 - γ)) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_adv (by positivity))
          h1γ.le).trans_eq (by ring)
    _ ≤ 4 * trimmedMeanHuberConst * ((σTilde / (1 - γ) ^ (5 / 2 : ℝ)) * (Real.log T /
          (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (Real.log (cardSA * T / δ))) :=
        (mul_le_mul_of_nonneg_left (explicit_scale_le (cardSA := cardSA) hlamMin hγ₁ h1γ_le hT_pos
          hσ (by norm_num : (0 : ℝ) ≤ 4) hα_eq hlogT_ge1) hC0).trans_eq (by ring)
    _ ≤ _ := by linarith [mul_nonneg hC0 hmain_nn]

private lemma prob_robustAsyncQ_explicit_algebra
    {cardSA T Tbar : ℕ} (hcard : 1 ≤ cardSA) (hT : 5121 ≤ T) (hTbar_lt : Tbar < T)
    {lamMin γ σBar σTilde ε δ δ₁ : ℝ} (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ₁_eq : δ₁ = δ / (4 * T))
    (hT_log : Real.log T / (lamMin * (1 - γ)) < T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hburn : (Tbar : ℝ) + 1 ≤ 3416 * (1 / lamMin) * Real.log (32 * cardSA * T ^ 2 / δ))
    {q0diff : ℝ} (hq0 : 0 ≤ q0diff) :
    let α := Real.log T / (lamMin * (1 - γ) * T); let C := trimmedMeanHuberConst
    0 < α ∧ α ≤ 1 ∧
    (1 - α * lamMin * (1 - γ)) ^ T * q0diff +
      ((24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) * Real.log (4 * cardSA * T / δ)) +
        (α * σTilde * (Tbar + 1) +
          2 * α * C * σTilde * Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin)) +
          (C * σBar / lamMin) * Real.sqrt ε)) / (1 - γ) ≤
      (1 / (T : ℝ)) * q0diff + (56 * C + 102) * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (cardSA * T / δ)) +
      C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) := by
  intro α C
  have hσ : 0 ≤ σTilde := hσBar.trans hσ_le
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 0 < T)
  have h1γ := sub_pos.mpr hγ₁; have h1γ_le : 1 - γ ≤ 1 := by linarith
  have hC0 : 0 ≤ C := by linarith [one_le_trimmedMeanHuberConst]
  have hcard_ge : (1 : ℝ) ≤ cardSA := by exact_mod_cast hcard
  have hα_pos : 0 < α := by dsimp [α]; have := lt_of_lt_of_le zero_lt_one hlogT_ge1; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity)).mp hT_log; nlinarith
  have hcontr_pow : (1 - α * lamMin * (1 - γ)) ^ T ≤ 1 / (T : ℝ) := by
    have hprod_eq : α * lamMin * (1 - γ) = Real.log T / T := by
      dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne']
    have hbase_nn : 0 ≤ 1 - α * lamMin * (1 - γ) := sub_nonneg.mpr
      (mul_le_one_of_nonneg (mul_le_one_of_nonneg hα_le1 hlamMin.le hlam1) h1γ.le h1γ_le)
    calc (1 - α * lamMin * (1 - γ)) ^ T
        ≤ (Real.exp (-(α * lamMin * (1 - γ)))) ^ T := pow_le_pow_left₀ hbase_nn
          (by linarith [Real.add_one_le_exp (-(α * lamMin * (1 - γ)))]) T
      _ = 1 / (T : ℝ) := by rw [← Real.exp_nat_mul, mul_neg, hprod_eq,
          mul_div_cancel₀ _ hT_real_pos.ne', Real.exp_neg, Real.exp_log hT_real_pos, one_div]
  have hlog32_le : Real.log (32 * cardSA * T ^ 2 / δ) ≤ 3 * Real.log (cardSA * T / δ) := by
    have hinv1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
    have hT_ge32 : (32 : ℝ) ≤ T := (by norm_num : (32 : ℝ) ≤ 5121).trans (by exact_mod_cast hT)
    have hpow1 : (1 : ℝ) ≤ ((cardSA : ℝ) * (1 / δ)) ^ 2 := one_le_pow₀ (by nlinarith)
    have harg_le : 32 * (cardSA : ℝ) * T ^ 2 / δ ≤ (cardSA * T / δ) ^ 3 := by
      calc 32 * (cardSA : ℝ) * (T : ℝ) ^ 2 / δ
          = (cardSA : ℝ) * 32 * ((T : ℝ) ^ 2 * (1 / δ)) := by ring
        _ ≤ (cardSA : ℝ) * (T : ℝ) * ((T : ℝ) ^ 2 * (1 / δ)) := by gcongr
        _ ≤ ((cardSA : ℝ) * (T : ℝ) * ((T : ℝ) ^ 2 * (1 / δ))) * ((cardSA : ℝ) * (1 / δ)) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hpow1
        _ = (cardSA * T / δ) ^ 3 := by ring
    exact (Real.log_le_log (by positivity) harg_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_card_pos : 0 ≤ Real.log (cardSA * T / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by nlinarith))
  have hlam_rpow : lamMin ^ (3 / 2 : ℝ) = lamMin * Real.sqrt lamMin := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlamMin, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h1γ_rpow : (1 - γ) ^ (5 / 2 : ℝ) = (1 - γ) ^ 2 * Real.sqrt (1 - γ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_two,
      Real.sqrt_eq_rpow]
  let mainRate : ℝ := (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
    (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt (Real.log (cardSA * T / δ))
  have hsqrt_logT : Real.sqrt (Real.log T) ≤ Real.log T :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hlam_le_rpow : lamMin ^ (3 / 2 : ℝ) ≤ lamMin := by
    rw [hlam_rpow]; exact mul_le_of_le_one_right hlamMin.le (by simpa using Real.sqrt_le_sqrt hlam1)
  have hsqrt_T_pos := Real.sqrt_pos.mpr hT_real_pos; have hsq1γ_pos := Real.sqrt_pos.mpr h1γ
  have hterm_noise : (24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) *
      Real.log (4 * cardSA * T / δ)) / (1 - γ) ≤ 48 * C * mainRate := by
    have hα_prod : α / (2 * lamMin) * Real.log (4 * cardSA * T / δ) ≤
        (3 / 2 : ℝ) * ((Real.log T / (lamMin ^ 2 * (1 - γ) * T)) * Real.log (cardSA * T / δ)) :=
      (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by have : (T : ℝ) ≤ T ^ 2 := le_self_pow₀ hT_ge1 (by norm_num); nlinarith) hδ0.le)).trans
        hlog32_le) (by positivity)).trans_eq
        (by dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne'])
    have hsq_eq : Real.sqrt (α / (2 * lamMin) * Real.log (4 * cardSA * T / δ)) ≤
        2 * (Real.sqrt (Real.log T) / (lamMin * Real.sqrt (1 - γ) * Real.sqrt T)) *
          Real.sqrt (Real.log (cardSA * T / δ)) := by
      refine (Real.sqrt_le_sqrt hα_prod).trans ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_mul (by positivity),
        Real.sqrt_div (Real.log_nonneg hT_ge1), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (sq_nonneg lamMin), Real.sqrt_sq hlamMin.le]
      have hsq_32 : Real.sqrt (3 / 2 : ℝ) ≤ 2 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      exact (mul_le_mul_of_nonneg_right hsq_32 (by positivity)).trans_eq (by ring)
    calc (24 * C * σTilde / (1 - γ)) * Real.sqrt (α / (2 * lamMin) *
          Real.log (4 * cardSA * T / δ)) / (1 - γ)
        ≤ (24 * C * σTilde / (1 - γ)) * (2 * (Real.sqrt (Real.log T) /
            (lamMin * Real.sqrt (1 - γ) * Real.sqrt T)) *
            Real.sqrt (Real.log (cardSA * T / δ))) / (1 - γ) := by gcongr
      _ = 48 * C * ((σTilde / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) * (Real.sqrt (Real.log T) /
            (lamMin * Real.sqrt T)) * Real.sqrt (Real.log (cardSA * T / δ))) := by
          field_simp [h1γ.ne', hlamMin.ne', hsqrt_T_pos.ne', hsq1γ_pos.ne']; ring
      _ ≤ 48 * C * mainRate := by dsimp [mainRate]; rw [h1γ_rpow]; gcongr
  have hterm_burn : (α * σTilde * (Tbar + 1)) / (1 - γ) ≤ 102 * mainRate := by
    have hburn_2 : (Tbar : ℝ) + 1 ≤ 10248 * (1 / lamMin) * Real.log (cardSA * T / δ) :=
      hburn.trans ((mul_le_mul_of_nonneg_left hlog32_le (by positivity)).trans_eq (by ring))
    have hsq : ((Tbar : ℝ) + 1) ^ 2 ≤ (102 ^ 2) * (T / lamMin * Real.log (cardSA * T / δ)) := by
      have hmul : ((Tbar : ℝ) + 1) ^ 2 ≤ 10248 * ((T : ℝ) / lamMin *
          Real.log (cardSA * T / δ)) := by
        rw [sq]
        exact (mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hTbar_lt :
          (Tbar : ℝ) + 1 ≤ T) hburn_2 (by positivity) (by positivity)).trans_eq (by ring)
      exact hmul.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg (div_nonneg hT_real_pos.le hlamMin.le) hlog_card_pos))
    have hburn_sqrt : (Tbar : ℝ) + 1 ≤
        102 * (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt (Real.log (cardSA * T / δ)) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)] at h1
      exact h1.trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hburn_sqrt (by positivity))
      h1γ.le).trans (explicit_scale_le hlamMin hγ₁ h1γ_le hT_real_pos hσ (by norm_num) rfl
        hlogT_ge1)
  have hterm_adv := explicit_adv_term_le hcard hT_ge1 hlamMin hγ₁ h1γ_le hσ hδ0 hδ₁_eq rfl
    hlogT_ge1 hlog32_le
  refine ⟨hα_pos, hα_le1, ?_⟩
  have hε_eq : (C * σBar / lamMin) * Real.sqrt ε / (1 - γ) =
      C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) := by
    rw [div_mul_eq_mul_div, div_div, mul_div_assoc, mul_assoc, ← mul_div_assoc]
  calc _ ≤ (1 / (T : ℝ)) * q0diff + (48 * C * mainRate + 102 * mainRate + 8 * C * mainRate +
          C * (σBar * Real.sqrt ε / (lamMin * (1 - γ)))) := by
        simp only [add_div]; rw [hε_eq]
        linarith [mul_le_mul_of_nonneg_right hcontr_pow hq0, hterm_noise, hterm_burn, hterm_adv]
    _ = _ := by simp only [mainRate]; ring

/-- Explicit-constant finite-time convergence theorem for `Robust Async-Q`
(`Theorem 2`, `icml2026_final-v2.tex:291-296`, `982-1059`) with step
size $\alpha = \frac{\log T}{\lambda_{\min}(1 - \gamma) T}$ and $\delta_1 = \frac{\delta}{4T}$. -/
theorem prob_robustAsyncQ_explicit
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    {T : ℕ} {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 144)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hTbar_lt :
      guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε (δ / (4 * T)) < T)
    (hT_log : Real.log T / (minVisitProb P μ hIrr * (1 - γ)) < T)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y advR : ℕ → Ω → ℝ}
    {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ))
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k))
    (hy_meas : ∀ k < T, Measurable[ℱ (k + 1)] (y k)) (hIndep_step : ∀ k < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < T, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    (hy_eq : ∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω)
    (hIndep_clean : ∀ sa : S × A, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas)
    (hident : ∀ k < T, ∀ sa : S × A, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas)
    (hL2 : ∀ k < T, ∀ sa : S × A, MemLp (cleanR k sa) 2 Pmeas)
    (hmean : ∀ k < T, ∀ sa : S × A, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2)
    (hvar : ∀ k < T, ∀ sa : S × A, ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2)
    (hcorr_meas : ∀ k < T, Measurable (corr k)) (hIndep_corr : iIndepFun (fun k : Fin T ↦ corr k.1)
      Pmeas) (hcorr_prob : ∀ k < T, Pmeas.real {ω | corr k ω = true} = ε)
    (hIndep_traj_rw : ∀ sa : S × A, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
      (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) :
    let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
    let δ₁ := δ / (4 * T); let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
    let α := Real.log T / (lamMin * (1 - γ) * T)
    let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
      (56 * trimmedMeanHuberConst + 102) * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) +
      trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  intro σTilde lamMin δ₁ Tbar α G Q Qstar
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hTbar_lt; have hlam1 := minVisitProb_le_one P μ hIrr
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_le4 : δ₁ ≤ 1 / 4 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT_pos
    rw [show δ₁ = δ / (4 * T) from rfl, div_le_iff₀ (by positivity)]; nlinarith
  have ⟨hT_5121, hlogT_ge1⟩ :=
    guardedBurnInTime_gt_of_lt hlamMin hlam1 hε0 hε1 hδ₁_pos hδ₁_le4 hTbar_lt
  have hburn := guardedBurnInTime_add_one_le (cardSA := Fintype.card (S × A)) (T := T)
    Fintype.card_pos hT_pos hlamMin hlam1 hε1 hδ0 hδ1 le_rfl
  have halg := fun q (hq : 0 ≤ q) ↦ prob_robustAsyncQ_explicit_algebra
    (σBar := σBar) (σTilde := σTilde) (ε := ε) Fintype.card_pos hT_5121 hTbar_lt hlamMin hlam1
    hγ₀ hγ₁ hσBar (le_max_right Rbar σBar) hδ0 hδ1 (rfl : δ₁ = δ / (4 * T)) hT_log hlogT_ge1
    hburn (q0diff := q) hq
  have hguard := guardedBurnInTime_guard (cardSA := Fintype.card (S × A)) (T := T)
    hlamMin (by linarith : 18 * ε < 1 / 4) hδ₁_pos (hδ₁_le4.trans_lt (by norm_num))
  have hgeneral := prob_robustAsyncQ_of_alpha hIrr hlamMin hσBar hR_bd hT_pos (halg 0 le_rfl).1
    (halg 0 le_rfl).2.1 hγ₀ hγ₁ hε0 hδ0 hδ1 hδ₁_pos le_rfl
    (burnInTime_le_guardedBurnInTime _ _ _ _ _) hguard hQ₀_meas hQ₀_bd htr hsNext hy_meas
    hIndep_step hlaw_step hy_eq hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr
    hcorr_prob hIndep_traj_rw
  have hsub : {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
      (56 * trimmedMeanHuberConst + 102) * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) +
      trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ⊆
      {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 - α * lamMin * (1 - γ)) ^ T * ‖Q₀ ω - Qstar‖ +
        ((24 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
            Real.sqrt (α / (2 * lamMin) * Real.log (4 * Fintype.card (S × A) * T / δ)) +
          (α * σTilde * (Tbar + 1) + 2 * α * trimmedMeanHuberConst * σTilde *
            Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin)) +
            (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε)) / (1 - γ))} :=
    fun ω hω hle ↦ hω (hle.trans (halg ‖Q₀ ω - Qstar‖ (norm_nonneg _)).2.2)
  exact (measureReal_mono hsub (measure_ne_top Pmeas _)).trans hgeneral

/-- Universal-constant asymptotic finite-time convergence theorem for `Robust Async-Q`
(`Theorem 2`,
`icml2026_final-v2.tex:291-296`): there exist universal constants $C_1, C_2 > 0$ such that under
Assumption 1, $\varepsilon \in [0, 1/144]$,
$T > \max\{\bar{T}_{\mathrm{guard}}, \log(T)/(\lambda_{\min}(1 - \gamma))\}$, and
$\|Q_0\|_\infty \le 3\mathcal{C}\tilde{\sigma}/(1-\gamma)$, with probability at least $1 - \delta$,
$$\|Q_T - Q^*\|_\infty \le \frac{\|Q_0 - Q^*\|_\infty}{T} +
C_1 \frac{\tilde{\sigma}}{(1-\gamma)^{5/2}} \frac{\log T}{\lambda_{\min}^{3/2}\sqrt{T}}
\sqrt{\log\frac{|S||A|T}{\delta}} +
C_2 \frac{\bar{\sigma}\sqrt{\varepsilon}}{\lambda_{\min}(1-\gamma)}.$$ -/
theorem prob_robustAsyncQ :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
        [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω}
        [IsProbabilityMeasure Pmeas] {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
        (hIrr : (behaviorStateMatrix P μ).IsIrreducible) {R : S → A → ℝ} {Rbar σBar : ℝ} {T : ℕ}
        {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S}
        {y advR : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
        {Q₀ : Ω → S × A → ℝ},
        0 < minVisitProb P μ hIrr → 0 ≤ σBar → (∀ s a, |R s a| ≤ Rbar) → 0 ≤ ε → ε ≤ 1 / 144 →
        0 < δ → δ < 1 →
        guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε (δ / (4 * T)) < T →
        Real.log T / (minVisitProb P μ hIrr * (1 - γ)) < T → Measurable[ℱ 0] Q₀ →
        (∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ)) →
        (∀ k < T, Measurable[ℱ (k + 1)] (tr k)) → (∀ k < T, Measurable[ℱ (k + 1)] (sNext k)) →
        (∀ k < T, Measurable[ℱ (k + 1)] (y k)) → (∀ k < T,
          Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas) →
        (∀ k < T, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
          stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal) →
        (∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω) →
        (∀ sa : S × A, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas) →
        (∀ k < T, ∀ sa : S × A, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas) →
        (∀ k < T, ∀ sa : S × A, MemLp (cleanR k sa) 2 Pmeas) →
        (∀ k < T, ∀ sa : S × A, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2) →
        (∀ k < T, ∀ sa : S × A, ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ σBar ^ 2) →
        (∀ k < T, Measurable (corr k)) → iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas →
        (∀ k < T, Pmeas.real {ω | corr k ω = true} = ε) →
        (∀ sa : S × A, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
          (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) →
        let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
        let δ₁ := δ / (4 * T); let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
        let α := Real.log T / (lamMin * (1 - γ) * T)
        let G := adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁
        let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
          thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j)
            m) (Q₀ ω) k
        let Qstar := optQValue P R hγ₀ hγ₁
        Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
          C₁ * (σTilde / (1 - γ) ^ (5 / 2 : ℝ)) *
            (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
            Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) +
          C₂ * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  refine ⟨56 * trimmedMeanHuberConst + 102, trimmedMeanHuberConst,
    by linarith [one_le_trimmedMeanHuberConst], by linarith [one_le_trimmedMeanHuberConst], ?_⟩
  intro Ω S A mΩ _ _ _ _ _ _ _ _ _ _ Pmeas _ ℱ P μ hIrr R Rbar σBar T γ ε δ hγ₀ hγ₁ tr sNext
    y advR cleanR corr Q₀ hlamMin hσBar hR_bd hε0 hε1 hδ0 hδ1 hTbar_lt hT_log hQ₀_meas hQ₀_bd
    htr hsNext hy_meas hIndep_step hlaw_step hy_eq hIndep_clean hident hL2 hmean hvar hcorr_meas
    hIndep_corr hcorr_prob hIndep_traj_rw
  exact prob_robustAsyncQ_explicit hIrr hlamMin hσBar hR_bd hγ₀ hγ₁ hε0 hε1 hδ0 hδ1 hTbar_lt
    hT_log hQ₀_meas hQ₀_bd htr hsNext hy_meas hIndep_step hlaw_step hy_eq hIndep_clean hident hL2
    hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw

end MainTheorem

/-! ### 5. Joint Product-Space Non-Vacuity Witness (`Theorem 2`) -/

section NonVacuity

private lemma indepFun_eval_fst_prod_prefix_snd
    {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] {T : ℕ} {μ₁ : Measure S₁}
    {μ₂ : Measure S₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (k : Fin T) :
    let P₁ : Measure (Fin T → S₁) := Measure.pi (fun _ : Fin T ↦ μ₁)
    let P₂ : Measure (Fin T → S₂) := Measure.pi (fun _ : Fin T ↦ μ₂)
    IndepFun (fun ω : (Fin T → S₁) × (Fin T → S₂) ↦ ω.1 k)
      (fun ω : (Fin T → S₁) × (Fin T → S₂) ↦
        (fun i : {i : Fin T // i.1 < k.1} ↦ ω.1 i.1, ω.2)) (P₁.prod P₂) := by
  intro P₁ P₂
  have hpi : iIndepFun (fun (i : Fin T) (ω₁ : Fin T → S₁) ↦ ω₁ i) P₁ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hdisj : Disjoint ({k} : Set (Fin T)) {i : Fin T | i.1 < k.1} := by simp
  have hind₁ := (hpi.indepFun_set {k} {i : Fin T | i.1 < k.1} hdisj
      (fun i ↦ measurable_pi_apply i)).comp
    (measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : ({k} : Set (Fin T)))) measurable_id
  let U : (Fin T → S₁) × (Fin T → S₂) → S₁ := fun ω ↦ ω.1 k
  let V : (Fin T → S₁) × (Fin T → S₂) → ({i : Fin T // i.1 < k.1} → S₁) × (Fin T → S₂) :=
    fun ω ↦ (fun i ↦ ω.1 i.1, ω.2)
  have hU : Measurable U := (measurable_pi_apply k).comp measurable_fst
  have hV : Measurable V := ((measurable_pi_iff.2 fun (i : {i : Fin T // i.1 < k.1}) ↦
    measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  rw [show (P₁.prod P₂) (U ⁻¹' A ∩ V ⁻¹' B) =
      P₁ ((fun ω₁ ↦ ω₁ k) ⁻¹' A) * (P₁.prod P₂) (V ⁻¹' B) by
    rw [Measure.prod_apply_symm ((hU hA).inter (hV hB)), Measure.prod_apply_symm (hV hB)]
    have hint : (fun ω₂ : Fin T → S₂ ↦ P₁ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (U ⁻¹' A ∩ V ⁻¹' B))) =
        fun ω₂ ↦ P₁ ((fun ω₁ ↦ ω₁ k) ⁻¹' A) * P₁ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (V ⁻¹' B)) := by
      ext ω₂; exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind₁) A
        ((fun r : {i : Fin T // i.1 < k.1} → S₁ ↦ (r, ω₂)) ⁻¹' B) hA
        (measurable_prodMk_right hB)
    rw [hint]; exact lintegral_const_mul _ (measurable_measure_prodMk_right (hV hB)),
    show U ⁻¹' A = ((fun ω₁ ↦ ω₁ k) ⁻¹' A) ×ˢ Set.univ from by ext ⟨ω₁, ω₂⟩; simp [U],
    Measure.prod_prod, measure_univ, mul_one]

/-- Concrete joint non-vacuity witness instantiating `prob_robustAsyncQ` on the two-state MDP
`exists_nondegenerate_mdp_behavior_chain` and a genuine `Measure.pi` probability space with
Rademacher clean reward noise, Bernoulli `ε = 1 / 200` Huber corruption, and horizon `T = 10^6`. -/
theorem nonVacuity_prob_robustAsyncQ :
    ∃ (C₁ C₂ : ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (Pmeas : Measure Ω)
      (_ : IsProbabilityMeasure Pmeas) (ℱ : Filtration ℕ mΩ)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
      (tr : ℕ → Ω → Fin 2 × Fin 2) (sNext : ℕ → Ω → Fin 2) (y advR : ℕ → Ω → ℝ)
      (cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ) (corr : ℕ → Ω → Bool)
      (Q₀ : Ω → Fin 2 × Fin 2 → ℝ), 0 < C₁ ∧ 0 < C₂ ∧ (behaviorStateMatrix P μ).IsAperiodic ∧
      let T : ℕ := 1000000; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200; let δ : ℝ := 1 / 2
      let δ₁ : ℝ := δ / (4 * T); let lamMin := minVisitProb P μ hIrr
      let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin ε δ₁
      let α := Real.log T / (lamMin * (1 - γ) * T)
      let G := adaptiveThreshold Tbar (1 : ℝ) (max (1 : ℝ) 1) lamMin ε δ₁
      let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
        thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j)
          m) (Q₀ ω) k
      let Qstar := optQValue P R (by norm_num : (0 : ℝ) ≤ γ) (by norm_num : γ < 1)
      0 < lamMin ∧ (∀ s a, |R s a| ≤ (1 : ℝ)) ∧
      Tbar < T ∧ Real.log T / (lamMin * (1 - γ)) < T ∧ 0 < α ∧ α < 1 ∧
      Measurable[ℱ 0] Q₀ ∧
      (∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ)) ∧
      (∀ k < T, Measurable[ℱ (k + 1)] (tr k)) ∧ (∀ k < T, Measurable[ℱ (k + 1)] (sNext k)) ∧
      (∀ k < T, Measurable[ℱ (k + 1)] (y k)) ∧
      (∀ k < T, Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance)
        (ℱ k) Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, ∀ s' : Fin 2, Pmeas.real {ω | tr k ω = sa ∧
        sNext k ω = s'} = stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal) ∧
      (∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω) ∧
      (∀ sa : Fin 2 × Fin 2, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, MemLp (cleanR k sa) 2 Pmeas) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2) ∧
      (∀ k < T, ∀ sa : Fin 2 × Fin 2,
        ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2) ∧
      (∀ k < T, Measurable (corr k)) ∧ iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas ∧
      (∀ k < T, Pmeas.real {ω | corr k ω = true} = ε) ∧
      (∀ sa : Fin 2 × Fin 2, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
        (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) ∧
      Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
        C₁ * (1 / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt (Real.log (Fintype.card (Fin 2 × Fin 2) * T / δ)) +
        C₂ * (1 * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hMain⟩ := prob_robustAsyncQ
  obtain ⟨P, μ, R, hIrr, _, hAp, _, hR, hmin⟩ := exists_nondegenerate_mdp_behavior_chain
  let T : ℕ := 1000000; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200; let δ : ℝ := 1 / 2
  let δ₁ : ℝ := δ / (4 * T); let lamMin := minVisitProb P μ hIrr
  let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin ε δ₁
  let α := Real.log T / (lamMin * (1 - γ) * T)
  have hT_pos : 0 < T := by norm_num [T]
  have hlam_pos : 0 < lamMin := by dsimp [lamMin]; rw [hmin]; norm_num
  have hlog_pow (x : ℝ) (n : ℕ) (hx : 0 < x) (hle : x ≤ 2 ^ n) : Real.log x ≤ n :=
    (Real.log_exp n).symm ▸ Real.log_le_log hx (hle.trans ((pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) n).trans_eq
        (by rw [← Real.exp_nat_mul, mul_one])))
  have hceil_lt (x B : ℝ) (hx0 : 0 ≤ x) (hxB : x ≤ B) (hBT : B + 1 < T) : Nat.ceil x < T := by
    exact_mod_cast (Nat.ceil_lt_add_one hx0).trans (by linarith : x + 1 < (T : ℝ))
  have hTbar_lt : Tbar < T := by
    dsimp [Tbar, lamMin]; rw [guardedBurnInTime_def, burnInTime_def, hmin]
    have hc4 : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    have h1 : Real.log (8 / δ₁) ≤ 26 := by
      simpa using hlog_pow (8 / δ₁) 26 (by norm_num [δ₁, δ, T]) (by norm_num [δ₁, δ, T])
    have h2 : Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) ≤ 48 := by
      rw [hc4]; exact hlog_pow _ 48 (by norm_num [δ₁, δ, T]) (by norm_num [δ₁, δ, T])
    refine max_lt (hceil_lt _ ((104 / (3 * (1 / 4 : ℝ))) * 48)
        (mul_nonneg (by norm_num) (Real.log_nonneg (by rw [hc4]; norm_num [δ₁, δ, T])))
        (by gcongr) (by norm_num [T]))
      (hceil_lt _ (320 * 26 / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε))) (by positivity)
        (by gcongr) (by norm_num [ε, T]))
  have hT_log : Real.log T / (lamMin * (1 - γ)) < T := by
    have h1 : Real.log T ≤ 20 := by simpa using hlog_pow _ 20 (by norm_num [T]) (by norm_num [T])
    dsimp [T] at h1; dsimp [lamMin]; rw [hmin, div_lt_iff₀ (by norm_num [γ])]; norm_num [γ, T]
    linarith
  have hα₀ : 0 < α := by
    have := Real.log_pos (by norm_num [T] : (1 : ℝ) < T); dsimp [α, lamMin]; rw [hmin]; positivity
  have hα₁ : α < 1 := by
    dsimp [α]; rw [div_lt_one (by dsimp [lamMin]; rw [hmin]; norm_num [γ, T])]
    linarith [(div_lt_iff₀ (by dsimp [lamMin]; rw [hmin]; norm_num [γ])).mp hT_log]
  let S₁ := (Fin 2 × Fin 2) × Fin 2; let S₂ := Bool × Bool
  let stepPMF : PMF S₁ := PMF.ofFintype
    (fun z : S₁ ↦ ENNReal.ofReal (stateActionVisitProb P μ hIrr z.1) * P z.1.1 z.1.2 z.2) (by
      rw [Fintype.sum_prod_type]; simp_rw [fun sa : Fin 2 × Fin 2 ↦ (by rw [← Finset.mul_sum,
          ← tsum_fintype (L := SummationFilter.unconditional (Fin 2)) (P sa.1 sa.2),
          PMF.tsum_coe, mul_one] : ∑ s' : Fin 2, ENNReal.ofReal (stateActionVisitProb P μ hIrr sa)
          * P sa.1 sa.2 s' = ENNReal.ofReal (stateActionVisitProb P μ hIrr sa))]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ (stateActionVisitProb_mem_Icc hIrr sa).1),
        sum_stateActionVisitProb, ENNReal.ofReal_one])
  let μ₁ : Measure S₁ := stepPMF.toMeasure
  let fairCoin : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  let bernCoin : Measure Bool :=
    ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1 - ε) • Measure.dirac false
  have : IsProbabilityMeasure fairCoin := ⟨by
    simp only [fairCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have : IsProbabilityMeasure bernCoin := ⟨by
    simp only [bernCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num [ε]) (by norm_num [ε])]; norm_num [ε]⟩
  let μ₂ : Measure S₂ := fairCoin.prod bernCoin; let Ω := (Fin T → S₁) × (Fin T → S₂)
  let P₁ : Measure (Fin T → S₁) := Measure.pi (fun _ : Fin T ↦ μ₁)
  let P₂ : Measure (Fin T → S₂) := Measure.pi (fun _ : Fin T ↦ μ₂); let Pmeas := P₁.prod P₂
  have : IsProbabilityMeasure μ₁ := PMF.toMeasure.isProbabilityMeasure stepPMF
  let obs (m : ℕ) (ω : Ω) : ({i : Fin T // i.1 < m} → S₁) × (Fin T → S₂) := (fun i ↦ ω.1 i.1, ω.2)
  have hobs_meas (m) : Measurable (obs m) := ((measurable_pi_iff.2 fun (i : {i : Fin T // i.1 < m})
    ↦ measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun m ↦ MeasurableSpace.comap (obs m) inferInstance
      mono' := fun m n hmn ↦ by
        let proj : ({i : Fin T // i.1 < n} → S₁) × (Fin T → S₂) →
            ({i : Fin T // i.1 < m} → S₁) × (Fin T → S₂) :=
          fun p ↦ (fun i ↦ p.1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩, p.2)
        have hproj : Measurable proj := ((measurable_pi_iff.2 fun (i : {i : Fin T // i.1 < m}) ↦
          measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
        dsimp only; rw [show obs m = proj ∘ obs n from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hproj.comap_le
      le' := fun m ↦ (hobs_meas m).comap_le }
  have hobs_F (m) : Measurable[ℱ m] (obs m) := Measurable.of_comap_le (m₁ := ℱ m) le_rfl
  let f_rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let tr : ℕ → Ω → Fin 2 × Fin 2 := fun k ω ↦ if hk : k < T then (ω.1 ⟨k, hk⟩).1 else (0, 0)
  let sNext : ℕ → Ω → Fin 2 := fun k ω ↦ if hk : k < T then (ω.1 ⟨k, hk⟩).2 else 0
  let corr : ℕ → Ω → Bool := fun k ω ↦ if hk : k < T then (ω.2 ⟨k, hk⟩).2 else false
  let cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ := fun k sa ω ↦
    R sa.1 sa.2 + if hk : k < T then f_rad (ω.2 ⟨k, hk⟩).1 else 0
  let advR : ℕ → Ω → ℝ := fun k _ ↦ 1000 * (k : ℝ) + 1
  let Q₀ : Ω → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ 0
  let y : ℕ → Ω → ℝ := fun k ω ↦ if corr k ω then advR k ω else cleanR k (tr k ω) ω
  have hQ₀_meas : Measurable[ℱ 0] Q₀ := measurable_const
  have hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ) := fun _ ↦ by
    have := one_le_trimmedMeanHuberConst; simpa [Q₀] using (by norm_num [γ]; positivity :
      (0 : ℝ) ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ))
  have hω1_m (k) (hk : k < T) : Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω.1 ⟨k, hk⟩) :=
    (measurable_pi_apply (⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ : {i : Fin T // i.1 < k + 1})).comp
      (measurable_fst.comp (hobs_F (k + 1)))
  have htr_meas : ∀ k < T, Measurable[ℱ (k + 1)] (tr k) := fun k hk ↦
    (show tr k = fun ω : Ω ↦ (ω.1 ⟨k, hk⟩).1 from funext fun ω ↦ by simp [tr, hk]) ▸
      measurable_fst.comp (hω1_m k hk)
  have hsNext_meas : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k) := fun k hk ↦
    (show sNext k = fun ω : Ω ↦ (ω.1 ⟨k, hk⟩).2 from funext fun ω ↦ by simp [sNext, hk]) ▸
      measurable_snd.comp (hω1_m k hk)
  have hω2_meas (m) (j : Fin T) : Measurable[ℱ m] (fun ω : Ω ↦ ω.2 j) :=
    ((measurable_pi_apply j).comp (measurable_snd (α := {i : Fin T // i.1 < m} → S₁))).comp
      (hobs_F m)
  have hcorr_F : ∀ k < T, Measurable[ℱ (k + 1)] (corr k) := fun k hk ↦
    (show corr k = fun ω : Ω ↦ (ω.2 ⟨k, hk⟩).2 from funext fun ω ↦ by simp [corr, hk]) ▸
      measurable_snd.comp (hω2_meas (k + 1) ⟨k, hk⟩)
  have hy_meas : ∀ k < T, Measurable[ℱ (k + 1)] (y k) := fun k hk ↦
    Measurable.ite ((hcorr_F k hk) (measurableSet_singleton true)) measurable_const (by
      rw [show (fun ω ↦ cleanR k (tr k ω) ω) = fun ω ↦ R (tr k ω).1 (tr k ω).2 +
          f_rad (ω.2 ⟨k, hk⟩).1 from funext fun ω ↦ by simp [cleanR, hk]]
      exact ((measurable_of_finite (fun sa : Fin 2 × Fin 2 ↦ R sa.1 sa.2)).comp
        (htr_meas k hk)).add ((measurable_of_finite f_rad).comp
          (measurable_fst.comp (hω2_meas (k + 1) ⟨k, hk⟩))))
  have hIndep_step : ∀ k < T, Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω))
      inferInstance) (ℱ k) Pmeas := fun k hk ↦
    (show (fun ω : Ω ↦ (tr k ω, sNext k ω)) = fun ω : Ω ↦ ω.1 ⟨k, hk⟩ from
      funext fun ω ↦ by simp [tr, sNext, hk]) ▸ indepFun_eval_fst_prod_prefix_snd ⟨k, hk⟩
  have hmp1 (k : Fin T) : MeasurePreserving (fun ω : Ω ↦ ω.1 k) Pmeas μ₁ :=
    (measurePreserving_eval (fun _ : Fin T ↦ μ₁) k).comp measurePreserving_fst
  have hmp2 (k : Fin T) : MeasurePreserving (fun ω : Ω ↦ ω.2 k) Pmeas μ₂ :=
    (measurePreserving_eval (fun _ : Fin T ↦ μ₂) k).comp measurePreserving_snd
  have hlaw_step : ∀ k < T, ∀ sa : Fin 2 × Fin 2, ∀ s' : Fin 2, Pmeas.real {ω | tr k ω = sa ∧
      sNext k ω = s'} = stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal :=
    fun k hk sa s' ↦ by
      rw [show {ω : Ω | tr k ω = sa ∧ sNext k ω = s'} = (fun ω : Ω ↦ ω.1 ⟨k, hk⟩) ⁻¹' {(sa, s')}
        from by ext ω; simp only [tr, sNext, hk, ↓reduceDIte, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_singleton_iff]; exact ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ by simp [h]⟩,
        measureReal_def,
        (hmp1 ⟨k, hk⟩).measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
      simp [μ₁, stepPMF, ENNReal.toReal_ofReal (stateActionVisitProb_mem_Icc hIrr sa).1]
  have hpi2 : iIndepFun (fun (k : Fin T) (ω : Ω) ↦ ω.2 k) Pmeas := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hmp2 k).measurable.aemeasurable).mpr ?_
    change Measure.map Prod.snd (P₁.prod P₂) =
      Measure.pi fun k : Fin T ↦ Measure.map (fun ω ↦ ω.2 k) (P₁.prod P₂)
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact congr_arg Measure.pi (funext fun k ↦ (hmp2 k).map_eq.symm)
  have hy_eq : ∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω :=
    fun _ _ _ ↦ rfl
  have hIndep_clean : ∀ sa : Fin 2 × Fin 2, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas :=
    fun sa ↦ by
      convert hpi2.comp (fun _ (z : S₂) ↦ R sa.1 sa.2 + f_rad z.1)
        (fun _ ↦ measurable_of_finite _) using 2 with k ω; simp [cleanR, k.isLt]; rfl
  have hident : ∀ k < T, ∀ sa : Fin 2 × Fin 2,
      IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas := fun k hk sa ↦ by
    convert IdentDistrib.comp ⟨(hmp2 ⟨k, hk⟩).measurable.aemeasurable,
      (hmp2 ⟨0, hT_pos⟩).measurable.aemeasurable,
      (hmp2 ⟨k, hk⟩).map_eq.trans (hmp2 ⟨0, hT_pos⟩).map_eq.symm⟩
      (measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1)) using 1 <;>
      ext ω <;> simp [cleanR, hk, hT_pos]
  have hL2 : ∀ k < T, ∀ sa : Fin 2 × Fin 2, MemLp (cleanR k sa) 2 Pmeas := fun k hk sa ↦
    MemLp.of_bound (((measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1)).comp
      (hmp2 ⟨k, hk⟩).measurable).aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by
        simp [cleanR, hk])) 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; have hfr : |f_rad (ω.2 ⟨k, hk⟩).1| ≤ 1 := by
        cases (ω.2 ⟨k, hk⟩).1 <;> norm_num [f_rad]
      simpa [cleanR, hk] using ((abs_add_le _ _).trans (add_le_add (hR sa.1 sa.2) hfr)).trans
        (by norm_num))
  have hmean : ∀ k < T, ∀ sa : Fin 2 × Fin 2, ∫ ω, cleanR k sa ω ∂Pmeas = R sa.1 sa.2 :=
    fun k hk sa ↦ by
      have hmp_f := measurePreserving_fst.comp (hmp2 ⟨k, hk⟩)
      have hint0 : ∫ ω, f_rad (ω.2 ⟨k, hk⟩).1 ∂Pmeas = 0 := by
        change ∫ ω, f_rad ((Prod.fst ∘ fun ω : Ω ↦ ω.2 ⟨k, hk⟩) ω) ∂Pmeas = 0
        rw [← integral_map hmp_f.measurable.aemeasurable
          (measurable_of_finite f_rad).aestronglyMeasurable, hmp_f.map_eq,
          integral_fintype Integrable.of_finite]
        simp [fairCoin, measureReal_def, add_apply, smul_apply, f_rad]
      have h_int : Integrable (fun ω ↦ f_rad (ω.2 ⟨k, hk⟩).1) Pmeas := Integrable.of_bound
        ((measurable_of_finite f_rad).comp hmp_f.measurable).aestronglyMeasurable 1 (ae_of_all _
          fun ω ↦ by rw [Real.norm_eq_abs]; dsimp only [f_rad]; split_ifs <;> norm_num)
      rw [show cleanR k sa = fun ω ↦ R sa.1 sa.2 + f_rad (ω.2 ⟨k, hk⟩).1 from funext fun ω ↦ by
        simp [cleanR, hk], integral_add (integrable_const _) h_int, integral_const,
        smul_eq_mul, probReal_univ, one_mul, hint0, add_zero]
  have hvar : ∀ k < T, ∀ sa : Fin 2 × Fin 2,
      ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2 := fun k hk sa ↦ by
    rw [show (fun ω ↦ (cleanR k sa ω - R sa.1 sa.2) ^ 2) = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by
      simp [cleanR, f_rad, hk], integral_const, smul_eq_mul, probReal_univ, one_mul]; norm_num
  have hcorr_meas : ∀ k < T, Measurable (corr k) := fun k hk ↦ (hcorr_F k hk).mono (ℱ.le _) le_rfl
  have hIndep_corr : iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas := by
    convert hpi2.comp (fun _ (z : S₂) ↦ z.2) (fun _ ↦ measurable_snd) using 2 with k ω
    simp [corr, k.isLt]; rfl
  have hcorr_prob : ∀ k < T, Pmeas.real {ω | corr k ω = true} = ε := fun k hk ↦ by
    rw [show {ω : Ω | corr k ω = true} = (Prod.snd ∘ fun ω : Ω ↦ ω.2 ⟨k, hk⟩) ⁻¹' {true} from by
      ext ω; simp [corr, hk], measureReal_def, (measurePreserving_snd.comp
        (hmp2 ⟨k, hk⟩)).measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
    simp [bernCoin, add_apply, smul_apply, ENNReal.toReal_ofReal (by norm_num [ε] : 0 ≤ ε)]
  have hIndep_traj_rw : ∀ sa : Fin 2 × Fin 2, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
      (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas := fun sa ↦ by
    convert (indepFun_prod (μ := P₁) (ν := P₂) measurable_id measurable_id).comp
      (measurable_pi_iff.2 fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (measurable_pi_iff.2 fun k ↦ ((measurable_of_finite (fun z : S₂ ↦
        R sa.1 sa.2 + f_rad z.1)).comp (measurable_pi_apply k)).prodMk
          (measurable_snd.comp (measurable_pi_apply k))) using 1 <;>
      ext ω k <;> simp [tr, cleanR, corr, k.isLt]
  have hbound := hMain (mΩ := inferInstance) (Pmeas := Pmeas) (ℱ := ℱ) hIrr (R := R) (Rbar := 1)
    (σBar := 1) (T := T) (γ := γ) (ε := ε) (δ := δ) (by norm_num [γ]) (by norm_num [γ]) (tr := tr)
    (sNext := sNext) (y := y) (advR := advR) (cleanR := cleanR) (corr := corr) (Q₀ := Q₀) hlam_pos
    (by norm_num) hR (by norm_num [ε]) (by norm_num [ε]) (by norm_num [δ]) (by norm_num [δ])
    hTbar_lt hT_log hQ₀_meas hQ₀_bd htr_meas hsNext_meas hy_meas hIndep_step hlaw_step hy_eq
    hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  refine ⟨C₁, C₂, Ω, inferInstance, Pmeas, inferInstance, ℱ, P, μ, R, hIrr, tr, sNext, y, advR,
    cleanR, corr, Q₀, hC₁, hC₂, hAp, hlam_pos, hR, hTbar_lt, hT_log, hα₀, hα₁, hQ₀_meas, hQ₀_bd,
    htr_meas, hsNext_meas, hy_meas, hIndep_step, hlaw_step, hy_eq, hIndep_clean, hident, hL2,
    hmean, hvar, hcorr_meas, hIndep_corr, hcorr_prob, hIndep_traj_rw,
    by simpa only [max_self] using hbound⟩
end NonVacuity
end Papers.arxiv_2509_08933
end
end
