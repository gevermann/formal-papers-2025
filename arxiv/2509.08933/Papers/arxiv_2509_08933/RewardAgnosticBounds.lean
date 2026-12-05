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

public import Papers.arxiv_2509_08933.KnownMoments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Reward-Agnostic Iterate, Adversarial, and Noise Bounds (`arXiv:2509.08933v2`)

Crossover-time definitions, coarse deterministic iterate bounds, finer high-probability iterate
bounds, cumulative adversarial corruption bound, and probabilistic Azuma–Hoeffding noise bound
for `Robust Async-RAQ` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.agnosticCrossoverTime`,
  `Papers.arxiv_2509_08933.agnosticBurnInTime`:
  reward-agnostic crossover time $\lfloor \tilde{\sigma}^{1/p} \rfloor$ and combined burn-in
  $\tilde{T} = \max\{\bar{T}, \lfloor \tilde{\sigma}^{1/p} \rfloor\}$.
- `Papers.arxiv_2509_08933.norm_asyncQIter_agnosticThreshold_le`:
  coarse deterministic $O(N^p / (1 - \gamma))$ iterate and noise bounds (`Lemma 11`).
- `Papers.arxiv_2509_08933.prob_agnostic_iterate_bounds`:
  finer high-probability $O(\tilde{\sigma} / (1 - \gamma))$ iterate and noise bounds (`Lemma 12`).
- `Papers.arxiv_2509_08933.prob_deltaAdv_raq_le`:
  high-probability bound on the cumulative adversarial corruption term $\Delta_{t,2}$ (`Lemma 10`).
- `Papers.arxiv_2509_08933.prob_deltaNoise_raq_le`:
  high-probability bound on the cumulative stochastic noise term $\Delta_{t,1}$ via Shamir–Spencer
  probabilistic Azuma–Hoeffding (`Lemma 13`).
- `Papers.arxiv_2509_08933.norm_asyncQIter_agnosticMarkovThreshold_mul_le`,
  `Papers.arxiv_2509_08933.prob_robustAsyncRAQ_M_iid_of_alpha`:
  Markov-subsampled $n$-step deterministic iterate bounds and high-probability convergence bound
  for `Robust Async-RAQ-M` using `agnosticMarkovThreshold` (`Appendix F`).

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 4 (`\label{sec:raq}`, modifying `Algorithm 1` `\label{algo:algo3}` via
  `\label{eqn:Gt_mod}`, lines 332–352)
- Appendix E (`\label{app:RAQproof}`, lines 1152–1470)
- Appendix F (`\label{app:Markov}`, lines 1502–1579).

## Formalization notes

See `Papers/arxiv_2509_08933/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2509_08933/Errata.lean` for the horizon condition $\tilde{\sigma} \le N^p$
required by `\label{lemma:det_bound_iterates_raq}`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_08933

private lemma mul_le_one_of_nonneg_raq {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (_ : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

/-- Visitation probability `stateActionVisitProb P μ hIrr p` lies in `[0, 1]`. -/
lemma stateActionVisitProb_mem_Icc_raq {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [DecidableEq S] {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (p : S × A) :
    stateActionVisitProb P μ hIrr p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨stateActionVisitProb_def P μ hIrr p ▸ mul_nonneg
    ((isProbDist_behaviorStationary P μ hIrr).nonneg p.1) ENNReal.toReal_nonneg,
   stateActionVisitProb_le_one P μ hIrr p⟩

private lemma exp_one_le_four_raq : Real.exp 1 ≤ 4 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.exp_pos _)).mp (by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Upper bound `4 * log (8 / δ₁) / (3 * λ_min * k) ≤ 1 / 1280` past guarded burn-in `Tbar`. -/
lemma log_ratio_le_of_guard_raq {Tbar k : ℕ} {lamMin ε δ₁ : ℝ} (_ : 0 ≤ ε)
    (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (hkt : Tbar < k) : 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1 / 1280 := by
  have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hk_ge : (Tbar : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hkt
  have hT1 : (Tbar : ℝ) + 1 ≠ 0 := by positivity
  have h1 : 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤
      (1 / 320 : ℝ) * (320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1))) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hk_ge (by positivity))).trans_eq
      (by field_simp [hlam.ne', hT1])
  linarith [show 0 ≤ 18 * ε by positivity]

private lemma norm_bellman_eta_zeta_of_iter_bound
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {R : S → A → ℝ} {γ σTilde c : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hσ : 0 ≤ σTilde) (hc : 1 ≤ c) (hR : ∀ s a, |R s a| ≤ σTilde) {lam : S × A → ℝ}
    (hlam : ∀ p, lam p ∈ Set.Icc (0 : ℝ) 1) {Q : S × A → ℝ}
    (hQ : ‖Q‖ ≤ c * trimmedMeanHuberConst * σTilde / (1 - γ)) :
    ‖bellmanQOp P R γ Q‖ ≤ c * trimmedMeanHuberConst * σTilde / (1 - γ) ∧
    (∀ sa sNext, |etaNoise P γ sa sNext Q| ≤ 2 * c * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
    (∀ sa sNext,
      ‖zetaNoise P R γ lam sa sNext Q‖ ≤ 4 * c * trimmedMeanHuberConst * σTilde / (1 - γ)) := by
  have h1γ := sub_pos.mpr hγ₁
  have h1c := one_le_mul_of_one_le_of_one_le hc one_le_trimmedMeanHuberConst
  let B : ℝ := c * trimmedMeanHuberConst * σTilde / (1 - γ)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hTQ : ‖bellmanQOp P R γ Q‖ ≤ B := by
    have h1 := norm_bellmanQOp_le P R hγ₀ hR Q hσ
    have hσ_le : σTilde ≤ c * trimmedMeanHuberConst * σTilde := le_mul_of_one_le_left hσ h1c
    have h3 : (1 - γ) * B = c * trimmedMeanHuberConst * σTilde := by
      dsimp [B]; field_simp [h1γ.ne']
    linarith [mul_le_mul_of_nonneg_left hQ hγ₀, show γ * B = B - (1 - γ) * B by ring]
  refine ⟨hTQ, fun sa sNext ↦ ((abs_etaNoise_le hγ₀ sa sNext hQ).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 * γ ≤ 2) hB0)).trans_eq (by ring),
    fun sa sNext ↦ ((norm_zetaNoise_le hγ₀ hlam hB0 hQ hTQ sa sNext).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2 * γ + 2 ≤ 4) hB0)).trans_eq
      (by dsimp [B]; ring)⟩

/-! ### 1. Crossover Time and Coarse Deterministic Bounds (`Lemma 11`) -/

section CrossoverAndDetBounds

/-- Crossover time $\lfloor \tilde{\sigma}^{1/p} \rfloor$ after which $k^p \ge \tilde{\sigma}$. -/
def agnosticCrossoverTime (p : ℕ) (σTilde : ℝ) : ℕ := Nat.floor (σTilde ^ (1 / (p : ℝ)))

lemma agnosticCrossoverTime_def (p : ℕ) (σTilde : ℝ) :
    agnosticCrossoverTime p σTilde = Nat.floor (σTilde ^ (1 / (p : ℝ))) := (rfl)

/-- Combined burn-in time $\tilde{T} = \max\{\bar{T}, \lfloor \tilde{\sigma}^{1/p} \rfloor\}$. -/
def agnosticBurnInTime (Tbar p : ℕ) (σTilde : ℝ) : ℕ :=
  max Tbar (agnosticCrossoverTime p σTilde)

lemma agnosticBurnInTime_def (Tbar p : ℕ) (σTilde : ℝ) :
    agnosticBurnInTime Tbar p σTilde = max Tbar (agnosticCrossoverTime p σTilde) := (rfl)

lemma le_agnosticBurnInTime_left (Tbar p : ℕ) (σTilde : ℝ) :
    Tbar ≤ agnosticBurnInTime Tbar p σTilde := le_max_left _ _

lemma le_agnosticBurnInTime_right (Tbar p : ℕ) (σTilde : ℝ) :
    agnosticCrossoverTime p σTilde ≤ agnosticBurnInTime Tbar p σTilde := le_max_right _ _

lemma agnosticCrossoverTime_le_rpow (p : ℕ) {σTilde : ℝ} (hσ : 0 ≤ σTilde) :
    (agnosticCrossoverTime p σTilde : ℝ) ≤ σTilde ^ (1 / (p : ℝ)) :=
  agnosticCrossoverTime_def p σTilde ▸ Nat.floor_le (Real.rpow_nonneg hσ _)

private lemma rpow_one_div_pow {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (p : ℝ))) ^ p = x := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hp0, Real.rpow_one]

lemma pow_le_of_le_agnosticCrossoverTime {p k : ℕ} (hp : 1 ≤ p) {σTilde : ℝ} (hσ : 0 ≤ σTilde)
    (hk : k ≤ agnosticCrossoverTime p σTilde) : (k : ℝ) ^ p ≤ σTilde :=
  (pow_le_pow_left₀ (Nat.cast_nonneg k) ((Nat.cast_le.mpr hk).trans
    (agnosticCrossoverTime_le_rpow p hσ)) p).trans_eq (rpow_one_div_pow hp hσ)

lemma le_pow_of_agnosticCrossoverTime_lt {p k : ℕ} (hp : 1 ≤ p) {σTilde : ℝ} (hσ : 0 ≤ σTilde)
    (hk : agnosticCrossoverTime p σTilde < k) : σTilde ≤ (k : ℝ) ^ p :=
  (rpow_one_div_pow hp hσ).symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hσ _)
    (Nat.lt_of_floor_lt (agnosticCrossoverTime_def p σTilde ▸ hk)).le p)

lemma agnosticCrossoverTime_le_of_le_pow {p N : ℕ} (hp : 1 ≤ p) {σTilde : ℝ} (hσ : 0 ≤ σTilde)
    (hσN : σTilde ≤ (N : ℝ) ^ p) : agnosticCrossoverTime p σTilde ≤ N := by
  have hle : σTilde ^ (1 / (p : ℝ)) ≤ N := (Real.rpow_le_rpow hσ hσN (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one])
  rw [agnosticCrossoverTime_def]; exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast N)

lemma adaptiveThreshold_le_agnosticThreshold_of_burnIn_lt {Tbar p k : ℕ}
    {σBar σTilde lamMin ε δ₁ : ℝ} (hp : 1 ≤ p) (hσBar : 0 ≤ σBar) (hσ_le : σBar ≤ σTilde)
    (hk : agnosticBurnInTime Tbar p σTilde < k) :
    adaptiveThreshold Tbar σBar σTilde lamMin ε δ₁ k ≤ agnosticThreshold Tbar p lamMin ε δ₁ k :=
  let hkp := le_pow_of_agnosticCrossoverTime_lt hp (hσBar.trans hσ_le)
    ((le_agnosticBurnInTime_right Tbar p σTilde).trans_lt hk)
  adaptiveThreshold_le_agnosticThreshold (hσ_le.trans hkp) hkp

lemma agnosticThreshold_le_three_halves_of_guard {Tbar p k : ℕ} {σTilde lamMin ε δ₁ : ℝ}
    (hp : 1 ≤ p) (hσ : 0 ≤ σTilde) (hε0 : 0 ≤ ε) (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁)
    (hδ₁1 : δ₁ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (hk : k ≤ agnosticCrossoverTime p σTilde) :
    agnosticThreshold Tbar p lamMin ε δ₁ k ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
  have hC := one_le_trimmedMeanHuberConst
  by_cases hkt : k ≤ Tbar
  · rw [agnosticThreshold_of_le p lamMin ε δ₁ hkt]; positivity
  · have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
    have hsqrt_eps : Real.sqrt ε ≤ 1 / 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      linarith [show 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) by
        positivity]⟩
    have hsqrt_log : Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) ≤ 1 / 32 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, (log_ratio_le_of_guard_raq hε0 hlam hδ₁0 hδ₁1 hguard
        (not_le.mp hkt)).trans (by norm_num)⟩
    have hkp := pow_le_of_le_agnosticCrossoverTime hp hσ hk
    rw [agnosticThreshold_of_gt p lamMin ε δ₁ (not_le.mp hkt)]
    calc trimmedMeanHuberConst * (k : ℝ) ^ p *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) + (k : ℝ) ^ p
        ≤ trimmedMeanHuberConst * (k : ℝ) ^ p * (1 / 32 + 1 / 8) + (k : ℝ) ^ p := by gcongr
      _ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
          nlinarith [pow_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) p]

/-- Coarse deterministic uniform bounds on `asyncQIter`, `bellmanQOp`, `etaNoise`, and `zetaNoise`
for `Robust Async-RAQ` (`Lemma 11`,
`icml2026_final-v2.tex:1242-1279`) under the horizon condition `σTilde ≤ (N : ℝ) ^ p`
(`Papers/arxiv_2509_08933/Errata.lean`). -/
theorem norm_asyncQIter_agnosticThreshold_le
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {R : S → A → ℝ} {α γ σTilde lamMin ε δ₁ : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσ : 0 ≤ σTilde) {N Tbar p : ℕ}
    (hσN : σTilde ≤ (N : ℝ) ^ p) (hR : ∀ s a, |R s a| ≤ σTilde) {lam : S × A → ℝ}
    (hlam : ∀ q, lam q ∈ Set.Icc (0 : ℝ) 1) (hε1 : ε < 1 / 2)
    (hlog : ∀ k < N, Tbar < k → 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rBar : ℕ → ℝ) {Q₀ : S × A → ℝ}
    (hQ₀ : ‖Q₀‖ ≤ 3 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) :
    let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
    let Q := asyncQIter α γ tr sNext (fun k ↦ thresholdedReward Gtilde rBar k) Q₀
    (∀ t ≤ N, ‖Q t‖ ≤ 3 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) ∧
    (∀ t ≤ N, ‖bellmanQOp P R γ (Q t)‖ ≤ 3 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) ∧
    (∀ t < N, |etaNoise P γ (tr t) (sNext t) (Q t)| ≤
      6 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) ∧
    (∀ t < N, ‖zetaNoise P R γ lam (tr t) (sNext t) (Q t)‖ ≤
      12 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) := by
  intro Gtilde Q
  have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have hNp0 : 0 ≤ (N : ℝ) ^ p := hσ.trans hσN
  have hB0 : 0 ≤ 3 * trimmedMeanHuberConst * (N : ℝ) ^ p := by positivity
  have hQ_bd : ∀ t ≤ N, ‖Q t‖ ≤ 3 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ) := fun t ht ↦
    norm_asyncQIter_le_of_norm_init_le hα₀ hα₁ hγ₀ hγ₁ hB0 tr sNext
      (fun k ↦ thresholdedReward Gtilde rBar k) hQ₀ t fun k hk ↦
        (abs_thresholdedReward_le (agnosticThreshold_nonneg Tbar p lamMin ε δ₁ k)).trans (by
          by_cases hkt : k ≤ Tbar
          · rw [agnosticThreshold_of_le p lamMin ε δ₁ hkt]; exact hB0
          · have hkp : (k : ℝ) ^ p ≤ (N : ℝ) ^ p :=
              pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr (hk.trans_le ht).le) p
            exact (agnosticThreshold_le_of_guard (Tbar := Tbar) (p := p) hε1
              (hlog k (hk.trans_le ht) (not_le.mp hkt))).trans (by gcongr))
  have hstep := fun t (ht : t ≤ N) ↦ norm_bellman_eta_zeta_of_iter_bound (P := P) (R := R)
    hγ₀ hγ₁ hNp0 (by norm_num : (1 : ℝ) ≤ 3) (fun s a ↦ (hR s a).trans hσN) hlam (hQ_bd t ht)
  refine ⟨hQ_bd, fun t ht ↦ (hstep t ht).1,
    fun t ht ↦ ((hstep t ht.le).2.1 (tr t) (sNext t)).trans_eq (by ring),
    fun t ht ↦ ((hstep t ht.le).2.2 (tr t) (sNext t)).trans_eq (by ring)⟩

end CrossoverAndDetBounds

/-! ### 2. Finer Probabilistic Iterate Bounds & Adversarial Corruption (`Lemmas 12 & 10`) -/

section ProbIterAndAdvBounds

private lemma abs_rBar_le_adaptiveThreshold_of_good {Rbar σBar lamMin ε δ₁ rVal RVal : ℝ}
    {Tbar k : ℕ} (hR_le : |RVal| ≤ max Rbar σBar) (hk : Tbar < k)
    (hgood : |rVal - RVal| ≤ trimmedMeanHuberConst * σBar *
      (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε)) :
    |rVal| ≤ adaptiveThreshold Tbar σBar (max Rbar σBar) lamMin ε δ₁ k ∧
    |rVal - RVal| ≤ trimmedMeanHuberConst * σBar *
      (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) := by
  have htri : |rVal| ≤ |rVal - RVal| + |RVal| :=
    (congrArg abs (by ring : rVal = (rVal - RVal) + RVal) ▸ abs_add_le (rVal - RVal) RVal)
  exact ⟨htri.trans ((add_le_add hgood hR_le).trans_eq
    (adaptiveThreshold_of_gt σBar (max Rbar σBar) lamMin ε δ₁ hk).symm), hgood⟩

private lemma abs_thresholdedReward_le_three_halves_of_le_burnIn
    {Tbar p k : ℕ} {σTilde lamMin ε δ₁ : ℝ} (hp : 1 ≤ p) (hσ : 0 ≤ σTilde) (hε0 : 0 ≤ ε)
    (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (hk : k ≤ agnosticBurnInTime Tbar p σTilde) (rBar : ℕ → ℝ) :
    |thresholdedReward (agnosticThreshold Tbar p lamMin ε δ₁) rBar k| ≤
      (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  refine (abs_thresholdedReward_le (agnosticThreshold_nonneg Tbar p lamMin ε δ₁ k)).trans ?_
  by_cases hkt : k ≤ Tbar
  · rw [agnosticThreshold_of_le p lamMin ε δ₁ hkt]; positivity
  · exact agnosticThreshold_le_three_halves_of_guard hp hσ hε0 hlam hδ₁0 hδ₁1 hguard
      (by rw [agnosticBurnInTime_def] at hk; omega)

/-- Finer high-probability uniform bounds on `asyncQIter`, `bellmanQOp`, `etaNoise`, and
`zetaNoise` for `Robust Async-RAQ` (`Lemma 12`,
`icml2026_final-v2.tex:1283-1291`). -/
theorem prob_agnostic_iterate_bounds
    {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr) {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar)
    (hR_bd : ∀ s a, |R s a| ≤ Rbar) {N Tbar p : ℕ} (hN : 0 < N) (hp : 1 ≤ p) {α γ ε δ₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hδ₁0 : 0 < δ₁)
    (hδ₁1 : δ₁ < 1)
    (hTbar_burn : burnInTime (Fintype.card (S × A)) N (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} (htr : ∀ k < N, Measurable (tr k))
    (hlaw_tr : ∀ k < N, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin N ↦ tr k.1) Pmeas) {y advR : ℕ → Ω → ℝ}
    {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ))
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
    let lamMin := minVisitProb P μ hIrr; let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
    let rBar : Ω → ℕ → ℝ := fun ω k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
    let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward Gtilde (rBar ω) k
    let Q := fun t ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (rTilde ω) (Q₀ ω) t
    Pmeas.real {ω | ¬ ((∀ t ≤ N, ‖Q t ω‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
      (∀ t ≤ N, ‖bellmanQOp P R γ (Q t ω)‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
      (∀ t < N, |etaNoise P γ (tr t ω) (sNext t ω) (Q t ω)| ≤
        6 * trimmedMeanHuberConst * σTilde / (1 - γ)) ∧
      (∀ t < N, ‖zetaNoise P R γ lam (tr t ω) (sNext t ω) (Q t ω)‖ ≤
        12 * trimmedMeanHuberConst * σTilde / (1 - γ)))} ≤ 2 * δ₁ * N := by
  intro σTilde lam lamMin Gtilde rBar rTilde Q
  have hσ_nn : 0 ≤ σTilde := le_max_of_le_right hσBar
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have hB0 : 0 ≤ 3 * trimmedMeanHuberConst * σTilde := by positivity
  have hR_le : ∀ s a, |R s a| ≤ σTilde := fun s a ↦ (hR_bd s a).trans (le_max_left Rbar σBar)
  refine (measureReal_mono ?_ (measure_ne_top Pmeas _)).trans
    (prob_trimRewardEstimate_good hIrr hlamMin hN hε0 hδ₁0 hδ₁1 hσBar hTbar_burn hguard htr
      hlaw_tr hIndep_tr hy hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob
      hIndep_traj_rw)
  intro ω hω hgood; apply hω
  have hr_bd : ∀ k < N, |rTilde ω k| ≤ 3 * trimmedMeanHuberConst * σTilde := fun k hkN ↦ by
    by_cases hk_le : k ≤ agnosticBurnInTime Tbar p σTilde
    · exact (abs_thresholdedReward_le_three_halves_of_le_burnIn hp hσ_nn hε0 hlamMin hδ₁0 hδ₁1
        hguard hk_le (rBar ω)).trans (by nlinarith)
    · have hk_gt := not_le.mp hk_le
      have hk_bar : Tbar < k := (le_agnosticBurnInTime_left Tbar p σTilde).trans_lt hk_gt
      have hbar := (abs_rBar_le_adaptiveThreshold_of_good (hR_le _ _)
        hk_bar (hgood k hk_bar hkN)).1
      dsimp only [rTilde]
      rw [thresholdedReward_eq_of_abs_le
        (hbar.trans (adaptiveThreshold_le_agnosticThreshold_of_burnIn_lt hp hσBar
          (le_max_right Rbar σBar) hk_gt))]
      exact hbar.trans ((adaptiveThreshold_le_three_halves_of_guard hσBar (le_max_right Rbar σBar)
        hε0 hlamMin hδ₁0 hδ₁1 hguard k).trans (by nlinarith))
  have hQ_bd : ∀ t ≤ N, ‖Q t ω‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ) := fun t ht ↦
    norm_asyncQIter_le_of_norm_init_le hα₀ hα₁ hγ₀ hγ₁ hB0 (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (rTilde ω) (hQ₀_bd ω) t fun k hk ↦ hr_bd k (hk.trans_le ht)
  have hstep := fun t (ht : t ≤ N) ↦ norm_bellman_eta_zeta_of_iter_bound (P := P) (R := R) hγ₀
    hγ₁ hσ_nn (by norm_num : (1 : ℝ) ≤ 3) hR_le (stateActionVisitProb_mem_Icc_raq hIrr)
    (hQ_bd t ht)
  exact ⟨hQ_bd, fun t ht ↦ (hstep t ht).1,
    fun t ht ↦ ((hstep t ht.le).2.1 (tr t ω) (sNext t ω)).trans_eq (by ring),
    fun t ht ↦ ((hstep t ht.le).2.2 (tr t ω) (sNext t ω)).trans_eq (by ring)⟩

/-- High-probability bound on the cumulative adversarial corruption term $\Delta_{t,2}$ in
`Robust Async-RAQ` (`Lemma 10`, `icml2026_final-v2.tex:1158-1237`). -/
theorem prob_deltaAdv_raq_le
    {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr) {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar)
    (hR_bd : ∀ s a, |R s a| ≤ Rbar) {N Tbar p : ℕ} (hN : 0 < N) (hp : 1 ≤ p)
    (hσN : max Rbar σBar ≤ (N : ℝ) ^ p) {α ε δ' δ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hε0 : 0 ≤ ε) (hδ0 : 0 < δ') (hδ1 : δ' < 1) (hδ₁0 : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ' / (4 * N))
    (hTbar_burn : burnInTime (Fintype.card (S × A)) N (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} (htr : ∀ k < N, Measurable (tr k)) (hlaw_tr : ∀ k < N, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa)
    (hIndep_tr : iIndepFun (fun k : Fin N ↦ tr k.1) Pmeas) {y advR : ℕ → Ω → ℝ}
    {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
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
    let lamMin := minVisitProb P μ hIrr; let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
    let rBar : Ω → ℕ → ℝ := fun ω k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
    let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward Gtilde (rBar ω) k
    let Δ₂ := 3 * trimmedMeanHuberConst * α * σTilde * (Tbar + 1) +
      3 * trimmedMeanHuberConst * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N +
      2 * α * trimmedMeanHuberConst * σTilde *
        Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
      (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω) (rTilde ω k) q) t‖ ≤ Δ₂)} ≤ δ' / 2 := by
  intro σTilde lam lamMin Gtilde rBar rTilde Δ₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hδ₁1 : δ₁ < 1 := hδ₁_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hσ_nn : 0 ≤ σTilde := le_max_of_le_right hσBar
  have hC1 := one_le_trimmedMeanHuberConst; have _hC0 : 0 ≤ trimmedMeanHuberConst := by linarith
  have hR_le : ∀ s a, |R s a| ≤ σTilde := fun s a ↦ (hR_bd s a).trans (le_max_left Rbar σBar)
  have hΔ₂0 : 0 ≤ Δ₂ := by dsimp [Δ₂]; positivity
  let Tsigma := agnosticCrossoverTime p σTilde; let Ttilde := agnosticBurnInTime Tbar p σTilde
  have hTsigma_sq : (Tsigma : ℝ) ≤ σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N := by
    have hsr := Real.sqrt_le_sqrt ((sq (Tsigma : ℝ)).symm ▸ mul_le_mul
      (agnosticCrossoverTime_le_rpow p hσ_nn) (Nat.cast_le.mpr (agnosticCrossoverTime_le_of_le_pow
        hp hσ_nn hσN)) (Nat.cast_nonneg _) (by positivity) : (Tsigma : ℝ) ^ 2 ≤ _ * N)
    rwa [Real.sqrt_sq (Nat.cast_nonneg Tsigma), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hσ_nn, show (1 / (p : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * p : ℝ) by ring] at hsr
  refine ((measureReal_mono ?_ (measure_ne_top Pmeas _)).trans (prob_trimRewardEstimate_good hIrr
    hlamMin hN hε0 hδ₁0 hδ₁1 hσBar hTbar_burn hguard htr hlaw_tr hIndep_tr hy hIndep_clean hident
    hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁_le zero_le_two)
      hN_pos.le).trans_eq (by field_simp [hN_pos.ne']; ring))
  intro ω hω hgood; apply hω; intro t ht
  refine (pi_norm_le_iff_of_nonneg hΔ₂0).mpr fun p_sa ↦ ?_
  rw [Real.norm_eq_abs, deltaAccum_def, abs_mul, abs_of_nonneg hα₀.le]
  have hlam_ge := minVisitProb_le P μ hIrr p_sa
  have hlam_pos : 0 < lam p_sa := hlamMin.trans_le hlam_ge
  have h1lam_nn : 0 ≤ 1 - α * lam p_sa :=
    sub_nonneg.mpr
      (mul_le_one_of_nonneg_raq hα₁ hlam_pos.le (stateActionVisitProb_le_one P μ hIrr p_sa))
  have hpow1 (k : ℕ) : (1 - α * lam p_sa) ^ (t - k) ≤ 1 :=
    pow_le_one₀ h1lam_nn (sub_le_self 1 (mul_pos hα₀ hlam_pos).le)
  have hpowm (k : ℕ) : (1 - α * lam p_sa) ^ (t - k) ≤ (1 - α * lamMin) ^ (t - k) :=
    pow_le_pow_left₀ h1lam_nn (by linarith [mul_le_mul_of_nonneg_left hlam_ge hα₀.le]) _
  let d (k : ℕ) : ℝ := |rTilde ω k - R (tr k ω).1 (tr k ω).2|
  have hsplit : Finset.range (t + 1) =
      Finset.Ico 0 (min (t + 1) (Ttilde + 1)) ∪ Finset.Ico (Ttilde + 1) (t + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 (min (t + 1) (Ttilde + 1)))
      (Finset.Ico (Ttilde + 1) (t + 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  have hcase1 : α * ∑ k ∈ Finset.Ico 0 (min (t + 1) (Ttilde + 1)),
      (1 - α * lam p_sa) ^ (t - k) * d k ≤
      3 * trimmedMeanHuberConst * α * σTilde * (Tbar + 1) +
      3 * trimmedMeanHuberConst * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N := by
    have hterm1 : ∀ k ∈ Finset.Ico 0 (min (t + 1) (Ttilde + 1)),
        (1 - α * lam p_sa) ^ (t - k) * d k ≤ 3 * trimmedMeanHuberConst * σTilde := fun k hk ↦ by
      have hr := abs_thresholdedReward_le_three_halves_of_le_burnIn hp hσ_nn hε0 hlamMin hδ₁0 hδ₁1
        hguard (k := k) (by have := (Finset.mem_Ico.mp hk).2; omega) (rBar ω)
      exact (mul_le_mul (hpow1 k) ((abs_sub _ _).trans (by nlinarith [hR_le (tr k ω).1 (tr k ω).2]))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hcard_le : ((Finset.Ico 0 (min (t + 1) (Ttilde + 1))).card : ℝ) ≤ Tbar + 1 + Tsigma := by
      exact_mod_cast (by rw [Nat.card_Ico]; dsimp [Ttilde]; rw [agnosticBurnInTime_def]; omega :
        (Finset.Ico 0 (min (t + 1) (Ttilde + 1))).card ≤ Tbar + 1 + Tsigma)
    have hTsq := mul_le_mul_of_nonneg_left hTsigma_sq
      (by positivity : 0 ≤ 3 * trimmedMeanHuberConst * α * σTilde)
    calc α * ∑ k ∈ Finset.Ico 0 (min (t + 1) (Ttilde + 1)), (1 - α * lam p_sa) ^ (t - k) * d k
        ≤ α * (((Tbar : ℝ) + 1 + Tsigma) * (3 * trimmedMeanHuberConst * σTilde)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm1).trans (by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr)) hα₀.le
      _ ≤ _ := by linarith
  have hcase2 : α * ∑ k ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lam p_sa) ^ (t - k) * d k ≤
      2 * α * trimmedMeanHuberConst * σTilde *
        Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
      (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε := by
    let c_log : ℝ := Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin))
    have hterm2 : ∀ k ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lam p_sa) ^ (t - k) * d k ≤
        trimmedMeanHuberConst * σTilde * c_log * (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) +
        trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 - α * lamMin) ^ (t - k) := by
      intro k hk; rw [Finset.mem_Ico] at hk; have hk_ne : k ≠ 0 := by omega
      have hk_bar : Tbar < k := (le_agnosticBurnInTime_left Tbar p σTilde).trans_lt hk.1
      have hpair := abs_rBar_le_adaptiveThreshold_of_good (hR_le _ _)
        hk_bar (hgood k hk_bar (Nat.lt_of_lt_of_le hk.2 ht))
      have hr_eq : rTilde ω k = rBar ω k := thresholdedReward_eq_of_abs_le
        (hpair.1.trans (adaptiveThreshold_le_agnosticThreshold_of_burnIn_lt hp hσBar
          (le_max_right Rbar σBar) hk.1))
      have hbd := hpair.2; dsimp only [rBar] at hr_eq; rw [← hr_eq] at hbd
      rw [show 4 * Real.log (8 / δ₁) / (3 * lamMin * k) =
            (4 * Real.log (8 / δ₁) / (3 * lamMin)) * (1 / (k : ℝ)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one] at hbd
      simp only [hk_ne, ↓reduceIte]
      have h0 : (1 - α * lam p_sa) ^ (t - k) * d k ≤ (1 - α * lam p_sa) ^ (t - k) *
          (trimmedMeanHuberConst * σBar * c_log * (1 / Real.sqrt k)) +
          trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 - α * lam p_sa) ^ (t - k) :=
        (mul_le_mul_of_nonneg_left hbd (pow_nonneg h1lam_nn _)).trans_eq (by dsimp [c_log]; ring)
      have hσ_le : σBar ≤ σTilde := le_max_right Rbar σBar
      have h1 : (1 - α * lam p_sa) ^ (t - k) *
            (trimmedMeanHuberConst * σBar * c_log * (1 / Real.sqrt k)) ≤
          trimmedMeanHuberConst * σTilde * c_log * (1 / Real.sqrt k) :=
        ((mul_le_mul_of_nonneg_right (hpow1 k) (by positivity)).trans_eq (one_mul _)).trans
          (by gcongr)
      have h2 := mul_le_mul_of_nonneg_left (hpowm k)
        (by positivity : 0 ≤ trimmedMeanHuberConst * σBar * Real.sqrt ε)
      linarith
    have h1min_le := mul_le_one_of_nonneg_raq hα₁ hlamMin.le (minVisitProb_le_one P μ hIrr)
    have hico_sqrt : ∑ k ∈ Finset.Ico (Ttilde + 1) (t + 1),
        (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) ≤ 2 * Real.sqrt N :=
      (sum_Ico_inv_sqrt_le (Ttilde + 1) t).trans (by gcongr)
    have hico_geom :
        ∑ k ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lamMin) ^ (t - k) ≤ 1 / (α * lamMin) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ pow_nonneg (sub_nonneg.mpr h1min_le) _).trans
        (sum_geom_le hα₀ hlamMin h1min_le t)
    have hsum2_le : ∑ i ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lam p_sa) ^ (t - i) * d i ≤
        trimmedMeanHuberConst * σTilde * c_log * (2 * Real.sqrt N) +
          trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 / (α * lamMin)) := by
      refine (Finset.sum_le_sum hterm2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; gcongr
    have hsq_eq : c_log * Real.sqrt N = Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) := by
      dsimp [c_log]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hsum2_le hα₀.le).trans_eq
      (by rw [← hsq_eq]; field_simp [hα₀.ne', hlamMin.ne'])
  have hsum_abs : |∑ k ∈ Finset.range (t + 1),
      (1 - α * lam p_sa) ^ (t - k) * zetaAdv R (tr k ω) (rTilde ω k) p_sa| ≤
      ∑ k ∈ Finset.range (t + 1), (1 - α * lam p_sa) ^ (t - k) * d k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h1lam_nn _)]
      have h1 := norm_le_pi_norm (zetaAdv R (tr k ω) (rTilde ω k)) p_sa
      rw [Real.norm_eq_abs, norm_zetaAdv_le] at h1
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg h1lam_nn _))
  have hbound := (mul_le_mul_of_nonneg_left hsum_abs hα₀.le).trans_eq
    (by rw [hsplit, Finset.sum_union hdisj, mul_add])
  dsimp [Δ₂]; linarith

end ProbIterAndAdvBounds

/-! ### 3. Probabilistic Azuma Noise Bound (`Lemma 13`) -/

section NoiseBound

/-- Reduction of the RAQ trimmed-mean failure probability `δ₁` to `δ' / (4 * N)` and `< 1`. -/
lemma delta1_le_div_four_N_raq {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {N p : ℕ} (hN : 0 < N) {δ' δ₁ : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1)
    (hδ₁_le : δ₁ ≤ δ' ^ 2 /
      (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 * (N : ℝ) ^ (2 * p + 3))) :
    δ₁ ≤ δ' / (4 * N) ∧ δ₁ < 1 := by
  have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hA1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hNp : (N : ℝ) ≤ (N : ℝ) ^ (2 * p + 3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hN1 (by omega : 1 ≤ 2 * p + 3)
  have hSA := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hS1) (one_le_pow₀ (n := 2) hA1)
  have hdiv : δ' ^ 2 / (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
      (N : ℝ) ^ (2 * p + 3)) ≤ δ' / (4 * N) := div_le_div₀ hδ0.le (by nlinarith) (by positivity)
    ((by linarith : 4 * (N : ℝ) ≤ 128 * 1 * (N : ℝ) ^ (2 * p + 3)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA (by norm_num))
        (by positivity)).trans_eq (by ring)))
  exact ⟨hδ₁_le.trans hdiv, hδ₁_le.trans_lt (hdiv.trans_lt ((div_lt_one (by positivity)).mpr
    (by nlinarith)))⟩

/-- High-probability bound on the cumulative stochastic noise perturbation $\Delta_{t,1}$ in
`Robust Async-RAQ` (`Lemma 13`,
`icml2026_final-v2.tex:1398-1463`) via Shamir–Spencer probabilistic Azuma–Hoeffding
(`probabilisticAzuma_concentration`). -/
theorem prob_deltaNoise_raq_le
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    {N Tbar p : ℕ} (hN : 0 < N) (hp : 1 ≤ p) (hσ_ge1 : 1 ≤ max Rbar σBar)
    (hσN : max Rbar σBar ≤ (N : ℝ) ^ p) {α γ ε δ' δ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ') (hδ1 : δ' < 1) (hδ₁0 : 0 < δ₁)
    (hδ₁_le : δ₁ ≤ δ' ^ 2 /
      (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 * (N : ℝ) ^ (2 * p + 3)))
    (hTbar_burn : burnInTime (Fintype.card (S × A)) N (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y advR : ℕ → Ω → ℝ}
    {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ))
    (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k))
    (hy_meas : ∀ k < N, Measurable[ℱ (k + 1)] (y k)) (hIndep_step : ∀ k < N,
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
    let σTilde := max Rbar σBar; let lam := stateActionVisitProb P μ hIrr
    let lamMin := minVisitProb P μ hIrr; let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
    let rBar : Ω → ℕ → ℝ := fun ω k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
    let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward Gtilde (rBar ω) k
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (rTilde ω) (Q₀ ω) k
    let Δ₁ := (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
      Real.sqrt (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) +
      (3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ)
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤ Δ₁)} ≤
      δ' / 2 := by
  intro σTilde lam lamMin Gtilde rBar rTilde Q Δ₁
  have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hA1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hSA1 : (1 : ℝ) ≤ Fintype.card (S × A) := Nat.one_le_cast.mpr Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hS_pos : (0 : ℝ) < Fintype.card S := zero_lt_one.trans_le hS1
  have hA_pos : (0 : ℝ) < Fintype.card A := zero_lt_one.trans_le hA1
  have hSA_pos : (0 : ℝ) < Fintype.card (S × A) := zero_lt_one.trans_le hSA1
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have h1γ := sub_pos.mpr hγ₁; have hC1 := one_le_trimmedMeanHuberConst
  have _hC0 : 0 ≤ trimmedMeanHuberConst := by linarith
  have hσ_nn : 0 ≤ σTilde := zero_le_one.trans hσ_ge1
  have hR_le : ∀ s a, |R s a| ≤ σTilde := fun s a ↦ (hR_bd s a).trans (le_max_left Rbar σBar)
  have hδ₁1 : δ₁ < 1 := (delta1_le_div_four_N_raq hN hδ0 hδ1 hδ₁_le).2
  have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hε1 : ε < 1 / 2 := by
    linarith [show 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) by positivity]
  have hlog_bd : ∀ k < N, Tbar < k → 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1 :=
    fun k _ hkt ↦ (log_ratio_le_of_guard_raq hε0 hlamMin hδ₁0 hδ₁1 hguard hkt).trans (by norm_num)
  have hdet_iter : ∀ ω, (∀ t ≤ N, ‖Q t ω‖ ≤ 3 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) ∧
      (∀ t < N, ‖zetaNoise P R γ lam (tr t ω) (sNext t ω) (Q t ω)‖ ≤
        12 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)) := fun ω ↦
    let h := norm_asyncQIter_agnosticThreshold_le (P := P) (R := R) hα₀.le hα₁ hγ₀ hγ₁ hσ_nn
      hσN hR_le (stateActionVisitProb_mem_Icc_raq hIrr) hε1 hlog_bd (fun m ↦ tr m ω)
      (fun m ↦ sNext m ω) (rBar ω) ((hQ₀_bd ω).trans (by gcongr))
    ⟨h.1, h.2.2.2⟩
  have htr_mΩ : ∀ k < N, Measurable (tr k) := fun k hk ↦ (htr k hk).mono (ℱ.le (k + 1)) le_rfl
  have hlaw_tr : ∀ k < N, ∀ sa : S × A,
      Pmeas.real {ω | tr k ω = sa} = stateActionVisitProb P μ hIrr sa := fun k hk sa ↦
    hlaw_tr_of_step_law hIrr (htr_mΩ k hk) ((hsNext k hk).mono (ℱ.le (k + 1)) le_rfl)
      (hlaw_step k hk) sa
  have hprob_iter := prob_agnostic_iterate_bounds hIrr hlamMin hσBar hR_bd hN hp hα₀.le hα₁
    hγ₀ hγ₁ hε0 hδ₁0 hδ₁1 hTbar_burn hguard htr_mΩ hlaw_tr
    (iIndepFun_tr_of_indep_step htr hIndep_step) (sNext := sNext) hQ₀_bd hy_eq hIndep_clean
    hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  have hlog_card : 0 < Real.log (8 * Fintype.card (S × A) * N / δ') :=
    Real.log_pos ((one_lt_div hδ0).mpr (by nlinarith))
  have hΔ₁0 : 0 ≤ Δ₁ := by dsimp [Δ₁]; positivity
  let r : ℝ := 2 * δ₁ * N; have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hsqrt_r : Real.sqrt r ≤
      δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (N : ℝ) ^ (p + 1)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ₁_le zero_le_two) hN_pos.le).trans_eq ?_⟩
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring,
      pow_succ (N : ℝ) (2 * p + 2)]; field_simp [hS_pos.ne', hA_pos.ne', hN_pos.ne']; ring
  have hSAN1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) * Fintype.card A * N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS1 hA1) hN1
  have hNp_sqrt_r : (N : ℝ) ^ p * Real.sqrt r ≤ σTilde := by
    have heq : (N : ℝ) ^ p *
        (δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (N : ℝ) ^ (p + 1))) =
        δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (N : ℝ)) := by
      rw [pow_succ]
      field_simp [hS_pos.ne', hA_pos.ne', hN_pos.ne', pow_ne_zero p hN_pos.ne']
    have h8san : (1 : ℝ) ≤ 8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (N : ℝ) := by
      nlinarith [hSAN1]
    exact ((mul_le_mul_of_nonneg_left hsqrt_r (by positivity)).trans_eq heq).trans
      (((div_le_one (by positivity)).mpr (hδ1.le.trans h8san)).trans hσ_ge1)
  let δ_pair : ℝ := δ' / (4 * Fintype.card (S × A) * N)
  have hδp0 : 0 < δ_pair := by dsimp [δ_pair]; positivity
  have hδp1 : δ_pair < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  let fζ (k : ℕ) (ω : Ω) : S × A → ℝ := zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω)
  have hsingle : ∀ sa : S × A, ∀ t ∈ Finset.range N,
      Pmeas.real {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) t sa|} ≤
        δ' / (2 * Fintype.card (S × A) * N) := by
    intro sa t ht; have htN : t < N := Finset.mem_range.mp ht
    have hlam_ge := minVisitProb_le P μ hIrr sa
    have hlam_le := stateActionVisitProb_le_one P μ hIrr sa
    have hlam_pos : 0 < lam sa := hlamMin.trans_le hlam_ge
    have h1lam : 0 ≤ 1 - α * lam sa :=
      sub_nonneg.mpr (mul_le_one_of_nonneg_raq hα₁ hlam_pos.le hlam_le)
    let w : ℕ → ℝ := fun k ↦ α * (1 - α * lam sa) ^ (t - k)
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg hα₀.le (pow_nonneg h1lam _)
    have hw_le : ∀ k, w k ≤ α := fun k ↦
      mul_le_of_le_one_right hα₀.le (pow_le_one₀ h1lam (sub_le_self 1 (mul_pos hα₀ hlam_pos).le))
    have hmgX := zetaNoise_asyncQIter_martingale hIrr R α hγ₀ hγ₁ Gtilde ε δ₁ N w sa
      hQ₀_meas htr hsNext hy_meas hIndep_step hlaw_step (fun k hk ω ↦ (hdet_iter ω).1 k hk.le)
    dsimp only at hmgX
    let X : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, if k < N then w k * fζ k ω sa else 0
    let b : ℕ → ℝ := fun i ↦ w i * (12 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ))
    let c : ℕ → ℝ := fun i ↦ w i * (12 * trimmedMeanHuberConst * σTilde / (1 - γ))
    have hbc : ∀ i < t + 1, b i * Real.sqrt r ≤ c i := fun i _ ↦
      (by dsimp [b]; ring : b i * Real.sqrt r =
        (w i * (12 * trimmedMeanHuberConst / (1 - γ))) * ((N : ℝ) ^ p * Real.sqrt r)).trans_le
        ((mul_le_mul_of_nonneg_left hNp_sqrt_r (mul_nonneg (hw0 i) (by positivity))).trans_eq
          (by dsimp [c]; ring))
    have hX_diff : ∀ i < t + 1, ∀ ω, X (i + 1) ω - X i ω = w i * fζ i ω sa := fun i hi ω ↦ by
      dsimp only [X]
      rw [Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (hi.trans_le htN) h),
        add_sub_cancel_left]
    have hdet_X : ∀ i < t + 1, ∀ᵐ ω ∂Pmeas, |X (i + 1) ω - X i ω| ≤ b i := fun i hi ↦
      ae_of_all Pmeas fun ω ↦ by
        rw [hX_diff i hi ω, abs_mul, abs_of_nonneg (hw0 i)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (fζ i ω) sa).trans ((hdet_iter ω).2 i (hi.trans_le htN))) (hw0 i)
    have hprob_X : ∀ i < t + 1, Pmeas.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r := fun i hi ↦ by
      refine (measureReal_mono ?_ (measure_ne_top Pmeas _)).trans hprob_iter
      intro ω hω hgood; simp only [Set.mem_ofPred_eq] at hω; apply hω.not_ge
      rw [hX_diff i hi ω, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (fζ i ω) sa).trans (hgood.2.2.2 i (hi.trans_le htN))) (hw0 i)
    have haz := probabilisticAzuma_concentration hmgX (t + 1) b c r δ_pair hr0
      (fun i _ ↦ mul_nonneg (hw0 i) (by positivity)) hbc hdet_X hprob_X hδp0 hδp1
    have hpair_eq : 2 / δ_pair = 8 * Fintype.card (S × A) * N / δ' := by
      dsimp [δ_pair]; field_simp [hSA_pos.ne', hN_pos.ne', hδ0.ne']; ring
    have hc_sum_le : ∑ i ∈ Finset.range (t + 1), c i ^ 2 ≤
        α * (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 / lamMin := by
      have hgeom := sum_geom_sq_le hα₀ hlamMin hlam_ge
        (mul_le_one_of_nonneg_raq hα₁ hlam_pos.le hlam_le) t
      dsimp only [lamMin] at hgeom ⊢
      rw [show ∑ i ∈ Finset.range (t + 1), c i ^ 2 = α ^ 2 * (12 * trimmedMeanHuberConst * σTilde /
          (1 - γ)) ^ 2 * ∑ i ∈ Finset.range (t + 1), ((1 - α * lam sa) ^ (t - i)) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c, w]; ring]
      exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by field_simp [hα₀.ne'])
    have hterm_c : Real.sqrt (8 * (∑ i ∈ Finset.range (t + 1), c i ^ 2) * Real.log (2 / δ_pair)) ≤
        (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
          Real.sqrt (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) := by
      rw [hpair_eq]
      have h8_le_36 : (8 : ℝ) * (α * (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 /
          lamMin) ≤ (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 * (α / lamMin) := by
        have h12 : (8 : ℝ) * 12 ^ 2 ≤ 36 ^ 2 := by norm_num
        calc (8 : ℝ) * (α * (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 / lamMin)
            = (8 * 12 ^ 2) * ((trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 * (α / lamMin)) :=
              by ring
          _ ≤ 36 ^ 2 * ((trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 * (α / lamMin)) := by
              gcongr
          _ = (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 * (α / lamMin) := by ring
      have hmul : 8 * (∑ i ∈ Finset.range (t + 1), c i ^ 2) *
            Real.log (8 * Fintype.card (S × A) * N / δ') ≤
          (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 *
            (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sum_le (by norm_num))
          hlog_card.le).trans
            ((mul_le_mul_of_nonneg_right h8_le_36 hlog_card.le).trans_eq (by ring))
      exact (Real.sqrt_le_sqrt hmul).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hterm_b : (∑ i ∈ Finset.range (t + 1), b i) * Real.sqrt r ≤
        (3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ) := by
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast htN
      have hsum_b : ∑ i ∈ Finset.range (t + 1), b i ≤
          12 * trimmedMeanHuberConst * α * (N : ℝ) ^ (p + 1) / (1 - γ) :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_le i)
          (by positivity)).trans ((by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; gcongr :
            _ ≤ (N : ℝ) * (α * (12 * trimmedMeanHuberConst * (N : ℝ) ^ p / (1 - γ)))).trans_eq
          (by rw [pow_succ]; ring))
      have h3 : δ' / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr
          (by linarith only [one_le_mul_of_one_le_of_one_le hS1 hA1, hδ1])
      exact (mul_le_mul hsum_b hsqrt_r (Real.sqrt_nonneg _) (by positivity)).trans ((by
        field_simp [h1γ.ne', hS_pos.ne', hA_pos.ne', pow_ne_zero (p + 1) hN_pos.ne']; ring :
        _ = ((3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ)) *
          (δ' / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)))).trans_le
        (mul_le_of_le_one_right (by positivity) h3))
    have hX_sum : ∀ ω, X (t + 1) ω - X 0 ω = deltaAccum α lam (fun k ↦ fζ k ω) t sa := fun ω ↦ by
      rw [show X 0 ω = 0 from Finset.sum_range_zero _, sub_zero, deltaAccum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((Finset.mem_range.mp hk).trans_le htN) h)]
        dsimp only [w]; ring
    have hsub_t : {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) t sa|} ⊆
        {ω | Real.sqrt (8 * (∑ i ∈ Finset.range (t + 1), c i ^ 2) * Real.log (2 / δ_pair)) +
          (∑ i ∈ Finset.range (t + 1), b i) * Real.sqrt r < |X (t + 1) ω - X 0 ω|} :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hX_sum ω]; dsimp [Δ₁] at hω; linarith
    have hprob_le : δ_pair + 2 * ((t + 1 : ℕ) : ℝ) * Real.sqrt r ≤
        δ' / (2 * Fintype.card (S × A) * N) := by
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast htN
      have hNp_ge : (N : ℝ) ≤ (N : ℝ) ^ p := by
        simpa only [pow_one] using pow_le_pow_right₀ hN1 hp
      have h2t : 2 * ((t + 1 : ℕ) : ℝ) * Real.sqrt r ≤ δ_pair :=
        ((mul_le_mul_of_nonneg_left hsqrt_r (by positivity)).trans' (by gcongr)).trans
          ((by rw [pow_succ]; field_simp [hS_pos.ne', hA_pos.ne', hN_pos.ne']; ring :
            2 * (N : ℝ) * (δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (N : ℝ) ^ (p + 1))) = δ' / (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              (N : ℝ) ^ p)).trans_le ((by gcongr : _ ≤ δ' / (4 * (Fintype.card S : ℝ) *
            (Fintype.card A : ℝ) * (N : ℝ))).trans_eq (by
            dsimp [δ_pair]; rw [Fintype.card_prod, Nat.cast_mul]; ring)))
      have h2dp : 2 * δ_pair = δ' / (2 * Fintype.card (S × A) * N) := by
        dsimp [δ_pair]; field_simp [hSA_pos.ne', hN_pos.ne']; ring
      linarith
    exact ((measureReal_mono hsub_t (measure_ne_top Pmeas _)).trans haz).trans hprob_le
  have hsub_all : {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k ↦ fζ k ω) t‖ ≤ Δ₁)} ⊆
      ⋃ p_sa ∈ (Finset.univ : Finset (S × A)) ×ˢ Finset.range N,
        {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) p_sa.2 p_sa.1|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and] at hω ⊢
    rcases hω with ⟨t, ht, hnorm⟩; by_contra! hnot; apply hnorm
    exact (pi_norm_le_iff_of_nonneg hΔ₁0).mpr fun sa ↦ by
      simpa [Real.norm_eq_abs] using hnot (sa, t) ht
  calc Pmeas.real {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k ↦ fζ k ω) t‖ ≤ Δ₁)}
      ≤ ∑ p_sa ∈ (Finset.univ : Finset (S × A)) ×ˢ Finset.range N,
          Pmeas.real {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) p_sa.2 p_sa.1|} :=
        (measureReal_mono hsub_all (measure_ne_top Pmeas _)).trans
          (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (S × A)) ×ˢ Finset.range N,
          (δ' / (2 * Fintype.card (S × A) * N)) :=
        Finset.sum_le_sum fun p_sa hp_sa ↦ hsingle p_sa.1 p_sa.2 (Finset.mem_product.mp hp_sa).2
    _ = δ' / 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ,
        Finset.card_range, Nat.cast_mul]; field_simp [hSA_pos.ne', hN_pos.ne']

end NoiseBound

/-! ### 4. Markov-Subsampled Reward-Agnostic Bounds (`Robust Async-RAQ-M`) -/

section MarkovAgnosticBounds

private lemma pow_mul_le_of_le_floor_div {p τ k : ℕ} {σTilde : ℝ}
    (hp : 1 ≤ p) (hσ : 0 ≤ σTilde) (hτ : 1 ≤ τ)
    (hk : k ≤ Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ)) :
    ((k * τ : ℕ) : ℝ) ^ p ≤ σTilde := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hk_le : (k : ℝ) ≤ σTilde ^ (1 / (p : ℝ)) / τ :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  have hmul : ((k * τ : ℕ) : ℝ) ≤ σTilde ^ (1 / (p : ℝ)) := by
    push_cast; exact (le_div_iff₀ hτ0).mp hk_le
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hmul p).trans_eq (rpow_one_div_pow hp hσ)

private lemma le_pow_mul_of_floor_div_lt {p τ k : ℕ} {σTilde : ℝ}
    (hp : 1 ≤ p) (hσ : 0 ≤ σTilde) (hτ : 1 ≤ τ)
    (hk : Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ) < k) :
    σTilde ≤ ((k * τ : ℕ) : ℝ) ^ p := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hmul : σTilde ^ (1 / (p : ℝ)) ≤ ((k * τ : ℕ) : ℝ) := by
    push_cast; exact ((div_lt_iff₀ hτ0).mp (Nat.lt_of_floor_lt hk)).le
  exact (rpow_one_div_pow hp hσ).symm.trans_le (pow_le_pow_left₀ (by positivity) hmul p)

private lemma floor_div_le_rpow_mul_sqrt {N T p τ : ℕ} {σTilde : ℝ}
    (hp : 1 ≤ p) (hσ : 0 ≤ σTilde) (hτ : 1 ≤ τ) (hT_eq : T = N * τ)
    (hσT : σTilde ≤ (T : ℝ) ^ p) :
    (Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ) : ℝ) ≤ σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτ1 : (1 : ℝ) ≤ τ := Nat.one_le_cast.mpr hτ
  let Tcross : ℕ := Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ)
  have hfl : (Tcross : ℝ) ≤ σTilde ^ (1 / (p : ℝ)) / τ := Nat.floor_le (by positivity)
  have hle1 : (Tcross : ℝ) ≤ σTilde ^ (1 / (p : ℝ)) := hfl.trans (div_le_self (by positivity) hτ1)
  have hrpow_T : σTilde ^ (1 / (p : ℝ)) ≤ (T : ℝ) :=
    (Real.rpow_le_rpow hσ hσT (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one])
  have hle_N : (Tcross : ℝ) ≤ N := hfl.trans ((div_le_iff₀ hτ0).mpr (by
    simpa [hT_eq, Nat.cast_mul] using hrpow_T))
  have hsq : (Tcross : ℝ) ^ 2 ≤ σTilde ^ (1 / (p : ℝ)) * N :=
    (sq (Tcross : ℝ)).symm ▸ mul_le_mul hle1 hle_N (Nat.cast_nonneg _) (by positivity)
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hσ, show (1 / (p : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * p : ℝ) by ring] at hsr

/-- Coarse deterministic uniform bounds on `asyncQIter`, `bellmanQOp`, `etaNoise`, and `zetaNoise`
for Markov-subsampled `Robust Async-RAQ-M` using
`fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ)` under `σTilde ≤ T ^ p`. -/
theorem norm_asyncQIter_agnosticMarkovThreshold_mul_le
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {R : S → A → ℝ} {α γ σTilde lamMin ε δ₁ : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσ : 0 ≤ σTilde) {N T Tbar p τ : ℕ}
    (hτ : 1 ≤ τ) (hT_eq : T = N * τ) (hσT : σTilde ≤ (T : ℝ) ^ p)
    (hR : ∀ s a, |R s a| ≤ σTilde) {lam : S × A → ℝ}
    (hlam : ∀ q, lam q ∈ Set.Icc (0 : ℝ) 1) (hε1 : ε < 1 / 2)
    (hlog : ∀ k < N, Tbar < k → 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1)
    (tr : ℕ → S × A) (sNext : ℕ → S) (rBar : ℕ → ℝ) {Q₀ : S × A → ℝ}
    (hQ₀ : ‖Q₀‖ ≤ 3 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) :
    let G := fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ)
    let Q := asyncQIter α γ tr sNext (fun k ↦ thresholdedReward G rBar k) Q₀
    (∀ t ≤ N, ‖Q t‖ ≤ 3 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) ∧
    (∀ t ≤ N, ‖bellmanQOp P R γ (Q t)‖ ≤ 3 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) ∧
    (∀ t < N, |etaNoise P γ (tr t) (sNext t) (Q t)| ≤
      6 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) ∧
    (∀ t < N, ‖zetaNoise P R γ lam (tr t) (sNext t) (Q t)‖ ≤
      12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) := by
  intro G Q
  have hC : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have hTp0 : 0 ≤ (T : ℝ) ^ p := hσ.trans hσT
  have hB0 : 0 ≤ 3 * trimmedMeanHuberConst * (T : ℝ) ^ p := by positivity
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_bd : ∀ t ≤ N, ‖Q t‖ ≤ 3 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ) := fun t ht ↦
    norm_asyncQIter_le_of_norm_init_le hα₀ hα₁ hγ₀ hγ₁ hB0 tr sNext
      (fun k ↦ thresholdedReward G rBar k) hQ₀ t fun k hk ↦
        (abs_thresholdedReward_le (G := G)
          (agnosticMarkovThreshold_nonneg τ Tbar p lamMin ε δ₁ (k * τ))).trans (by
          by_cases hkt : k ≤ Tbar
          · have hle : k * τ ≤ τ * Tbar := by
              rw [Nat.mul_comm τ Tbar]; exact Nat.mul_le_mul_right τ hkt
            dsimp only [G]; rw [agnosticMarkovThreshold_of_le p lamMin ε δ₁ hle]; exact hB0
          · have hgt : Tbar < k := not_le.mp hkt
            have hkT : ((k * τ : ℕ) : ℝ) ^ p ≤ (T : ℝ) ^ p := pow_le_pow_left₀
              (Nat.cast_nonneg _) (by exact_mod_cast (hT_eq ▸
                Nat.mul_le_mul_right τ (hk.trans_le ht).le : k * τ ≤ T)) p
            have hfrac : 4 * (τ : ℝ) * Real.log (8 / δ₁) / (3 * lamMin * ((k * τ : ℕ) : ℝ)) =
                4 * Real.log (8 / δ₁) / (3 * lamMin * k) := by
              push_cast
              rw [show 4 * (τ : ℝ) * Real.log (8 / δ₁) = 4 * Real.log (8 / δ₁) * τ by ring,
                show 3 * lamMin * ((k : ℝ) * τ) = (3 * lamMin * k) * τ by ring,
                mul_div_mul_right _ _ hτ_ne]
            dsimp only [G]
            exact (agnosticMarkovThreshold_le_of_guard (Tbar := Tbar) (p := p) hε1
              (hfrac ▸ hlog k (hk.trans_le ht) hgt)).trans (by gcongr))
  have hstep := fun t (ht : t ≤ N) ↦ norm_bellman_eta_zeta_of_iter_bound (P := P) (R := R)
    hγ₀ hγ₁ hTp0 (by norm_num : (1 : ℝ) ≤ 3) (fun s a ↦ (hR s a).trans hσT) hlam (hQ_bd t ht)
  refine ⟨hQ_bd, fun t ht ↦ (hstep t ht).1,
    fun t ht ↦ ((hstep t ht.le).2.1 (tr t) (sNext t)).trans_eq (by ring),
    fun t ht ↦ ((hstep t ht.le).2.2 (tr t) (sNext t)).trans_eq (by ring)⟩

private lemma abs_thresholdedReward_agnosticMarkov_le_three_halves
    {Tbar p τ k : ℕ} {σTilde lamMin ε δ₁ : ℝ} (hp : 1 ≤ p) (hσ : 0 ≤ σTilde) (hτ : 1 ≤ τ)
    (hε0 : 0 ≤ ε) (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) ≤ 1 / 4)
    (hk : k ≤ max Tbar (Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ))) (rBar : ℕ → ℝ) :
    |thresholdedReward (fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ)) rBar k| ≤
      (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
  have hC := one_le_trimmedMeanHuberConst
  refine (abs_thresholdedReward_le
    (G := fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ))
    (agnosticMarkovThreshold_nonneg τ Tbar p lamMin ε δ₁ (k * τ))).trans ?_
  by_cases hkt : k ≤ Tbar
  · have hle : k * τ ≤ τ * Tbar := by rw [Nat.mul_comm τ Tbar]; exact Nat.mul_le_mul_right τ hkt
    rw [agnosticMarkovThreshold_of_le p lamMin ε δ₁ hle]; positivity
  · have hk_gt : Tbar < k := not_le.mp hkt
    have hk_cross : k ≤ Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ) := by omega
    have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
    have hsqrt_eps : Real.sqrt ε ≤ 1 / 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      linarith [show 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) by
        positivity]⟩
    have hsqrt_log : Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) ≤ 1 / 32 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,
        (log_ratio_le_of_guard_raq hε0 hlam hδ₁0 hδ₁1 hguard hk_gt).trans (by norm_num)⟩
    have hkp := pow_mul_le_of_le_floor_div hp hσ hτ hk_cross
    rw [agnosticMarkovThreshold_mul_of_gt p lamMin ε δ₁ hτ hk_gt]
    calc trimmedMeanHuberConst * (((k * τ : ℕ) : ℝ) ^ p) *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin * k)) + Real.sqrt ε) +
          ((k * τ : ℕ) : ℝ) ^ p
        ≤ trimmedMeanHuberConst * (((k * τ : ℕ) : ℝ) ^ p) * (1 / 32 + 1 / 8) +
            ((k * τ : ℕ) : ℝ) ^ p := by gcongr
      _ ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * σTilde := by
          nlinarith [pow_nonneg (Nat.cast_nonneg (k * τ) : 0 ≤ ((k * τ : ℕ) : ℝ)) p]

private lemma delta1_le_div_four_N_of_T_raq {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] {N T p τ : ℕ} (hN : 0 < N) (hτ : 1 ≤ τ) (hT_eq : T = N * τ) {δ' δ₁ : ℝ}
    (hδ0 : 0 < δ') (hδ1 : δ' < 1)
    (hδ₁_le : δ₁ ≤ δ' ^ 2 /
      (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))) :
    δ₁ ≤ δ' / (4 * N) ∧ δ₁ < 1 := by
  have _hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have _hA_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : (N : ℝ) ^ (2 * p + 3) ≤ (T : ℝ) ^ (2 * p + 3) :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) (by exact_mod_cast (hT_eq ▸ Nat.le_mul_of_pos_right N hτ))
      _
  exact delta1_le_div_four_N_raq hN hδ0 hδ1 (hδ₁_le.trans (div_le_div_of_nonneg_left
    (sq_nonneg δ') (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity))))

private theorem prob_deltaAdv_raq_mkv_le_of_trim
    {Ω S A : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (hlamMin : 0 < minVisitProb P μ hIrr) {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar)
    (hR_bd : ∀ s a, |R s a| ≤ Rbar) {N T Tbar p τ : ℕ} (hN : 0 < N) (hτ : 1 ≤ τ)
    (hT_eq : T = N * τ) (hp : 1 ≤ p) (hσT : max Rbar σBar ≤ (T : ℝ) ^ p) {α ε δ' δ₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε0 : 0 ≤ ε) (hδ1 : δ' < 1) (hδ₁0 : 0 < δ₁)
    (hδ₁_le : δ₁ ≤ δ' / (4 * N))
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {y : ℕ → Ω → ℝ}
    (htrim : Pmeas.real {ω | ¬ (∀ k, Tbar < k → k < N →
      |trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k - R (tr k ω).1 (tr k ω).2| ≤
        trimmedMeanHuberConst * σBar *
          (Real.sqrt (4 * Real.log (8 / δ₁) / (3 * minVisitProb P μ hIrr * k)) +
            Real.sqrt ε))} ≤ 2 * δ₁ * N) :
    let σTilde := max Rbar σBar; let lam := stateActionVisitProb P μ hIrr
    let lamMin := minVisitProb P μ hIrr
    let G := fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ)
    let rBar : Ω → ℕ → ℝ := fun ω k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k
    let rTilde : Ω → ℕ → ℝ := fun ω k ↦ thresholdedReward G (rBar ω) k
    let Δ₂ := 3 * trimmedMeanHuberConst * α * σTilde * (Tbar + 1) + 3 * trimmedMeanHuberConst *
      α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N + 2 * α * trimmedMeanHuberConst *
      σTilde * Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
      (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω) (rTilde ω k) q) t‖ ≤ Δ₂)} ≤ δ' / 2 := by
  intro σTilde lam lamMin G rBar rTilde Δ₂
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hδ₁1 : δ₁ < 1 := hδ₁_le.trans_lt ((div_lt_one (by positivity)).mpr (by nlinarith))
  have _hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hσ_nn : 0 ≤ σTilde := le_max_of_le_right hσBar
  have hC1 := one_le_trimmedMeanHuberConst
  have hR_le : ∀ s a, |R s a| ≤ σTilde := fun s a ↦ (hR_bd s a).trans (le_max_left Rbar σBar)
  have hΔ₂0 : 0 ≤ Δ₂ := by dsimp [Δ₂]; positivity
  let Tcross : ℕ := Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ); let Ttilde : ℕ := max Tbar Tcross
  have hTcross_sq : (Tcross : ℝ) ≤ σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N :=
    floor_div_le_rpow_mul_sqrt hp hσ_nn hτ hT_eq hσT
  refine ((measureReal_mono ?_ (measure_ne_top Pmeas _)).trans htrim).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁_le zero_le_two)
      hN_pos.le).trans_eq (by field_simp [hN_pos.ne']; ring))
  intro ω hω hgood; apply hω; intro t ht
  refine (pi_norm_le_iff_of_nonneg hΔ₂0).mpr fun p_sa ↦ ?_
  rw [Real.norm_eq_abs, deltaAccum_def, abs_mul, abs_of_nonneg hα₀.le]
  have hlam_ge := minVisitProb_le P μ hIrr p_sa
  have hlam_pos : 0 < lam p_sa := hlamMin.trans_le hlam_ge
  have h1lam_nn : 0 ≤ 1 - α * lam p_sa := sub_nonneg.mpr
    (mul_le_one_of_nonneg_raq hα₁ hlam_pos.le (stateActionVisitProb_le_one P μ hIrr p_sa))
  have hpow1 (k : ℕ) : (1 - α * lam p_sa) ^ (t - k) ≤ 1 :=
    pow_le_one₀ h1lam_nn (sub_le_self 1 (mul_pos hα₀ hlam_pos).le)
  have hpowm (k : ℕ) : (1 - α * lam p_sa) ^ (t - k) ≤ (1 - α * lamMin) ^ (t - k) :=
    pow_le_pow_left₀ h1lam_nn (by linarith [mul_le_mul_of_nonneg_left hlam_ge hα₀.le]) _
  let d (k : ℕ) : ℝ := |rTilde ω k - R (tr k ω).1 (tr k ω).2|
  have hsplit : Finset.range (t + 1) =
      Finset.Ico 0 (min (t + 1) (Ttilde + 1)) ∪ Finset.Ico (Ttilde + 1) (t + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 (min (t + 1) (Ttilde + 1)))
      (Finset.Ico (Ttilde + 1) (t + 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  have hcase1 : α * ∑ k ∈ Finset.Ico 0 (min (t + 1) (Ttilde + 1)),
      (1 - α * lam p_sa) ^ (t - k) * d k ≤
      3 * trimmedMeanHuberConst * α * σTilde * (Tbar + 1) +
      3 * trimmedMeanHuberConst * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N := by
    have hterm1 : ∀ k ∈ Finset.Ico 0 (min (t + 1) (Ttilde + 1)),
        (1 - α * lam p_sa) ^ (t - k) * d k ≤ 3 * trimmedMeanHuberConst * σTilde := fun k hk ↦ by
      have hk_le : k ≤ Ttilde := by have := (Finset.mem_Ico.mp hk).2; omega
      have hr := abs_thresholdedReward_agnosticMarkov_le_three_halves hp hσ_nn hτ hε0 hlamMin hδ₁0
        hδ₁1 hguard hk_le (rBar ω)
      exact (mul_le_mul (hpow1 k) ((abs_sub _ _).trans (by nlinarith [hR_le (tr k ω).1 (tr k ω).2]))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hcard_le : ((Finset.Ico 0 (min (t + 1) (Ttilde + 1))).card : ℝ) ≤ Tbar + 1 + Tcross := by
      exact_mod_cast (by rw [Nat.card_Ico]; dsimp [Ttilde]; omega :
        (Finset.Ico 0 (min (t + 1) (Ttilde + 1))).card ≤ Tbar + 1 + Tcross)
    have hTsq := mul_le_mul_of_nonneg_left hTcross_sq
      (by positivity : 0 ≤ 3 * trimmedMeanHuberConst * α * σTilde)
    have hsum1 : ∑ k ∈ Finset.Ico 0 (min (t + 1) (Ttilde + 1)),
        (1 - α * lam p_sa) ^ (t - k) * d k ≤
        ((Tbar : ℝ) + 1 + Tcross) * (3 * trimmedMeanHuberConst * σTilde) :=
      (Finset.sum_le_sum hterm1).trans (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr)
    linarith [mul_le_mul_of_nonneg_left hsum1 hα₀.le]
  have hcase2 : α * ∑ k ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lam p_sa) ^ (t - k) * d k ≤
      2 * α * trimmedMeanHuberConst * σTilde *
        Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
      (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε := by
    let c_log : ℝ := Real.sqrt (4 * Real.log (8 / δ₁) / (3 * lamMin))
    have hterm2 : ∀ k ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lam p_sa) ^ (t - k) * d k ≤
        trimmedMeanHuberConst * σTilde * c_log * (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) +
        trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 - α * lamMin) ^ (t - k) := by
      intro k hk; rw [Finset.mem_Ico] at hk; have hk_ne : k ≠ 0 := by omega
      have hk_bar : Tbar < k := (le_max_left Tbar Tcross).trans_lt hk.1
      have hpair := abs_rBar_le_adaptiveThreshold_of_good (hR_le _ _)
        hk_bar (hgood k hk_bar (Nat.lt_of_lt_of_le hk.2 ht))
      have hkp := le_pow_mul_of_floor_div_lt hp hσ_nn hτ ((le_max_right Tbar Tcross).trans_lt hk.1)
      have hr_eq : rTilde ω k = rBar ω k := thresholdedReward_eq_of_abs_le (hpair.1.trans
        (adaptiveThreshold_le_agnosticMarkovThreshold_mul hτ ((le_max_right Rbar σBar).trans hkp)
          hkp))
      have hbd := hpair.2; dsimp only [rBar] at hr_eq; rw [← hr_eq] at hbd
      rw [show 4 * Real.log (8 / δ₁) / (3 * lamMin * k) =
            (4 * Real.log (8 / δ₁) / (3 * lamMin)) * (1 / (k : ℝ)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one] at hbd
      simp only [hk_ne, ↓reduceIte]
      have hσ_le : σBar ≤ σTilde := le_max_right Rbar σBar
      have h0 : (1 - α * lam p_sa) ^ (t - k) * d k ≤ (1 - α * lam p_sa) ^ (t - k) *
          (trimmedMeanHuberConst * σBar * c_log * (1 / Real.sqrt k)) +
          trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 - α * lam p_sa) ^ (t - k) :=
        (mul_le_mul_of_nonneg_left hbd (pow_nonneg h1lam_nn _)).trans_eq (by dsimp [c_log]; ring)
      have h1 : (1 - α * lam p_sa) ^ (t - k) * (trimmedMeanHuberConst * σBar * c_log *
            (1 / Real.sqrt k)) ≤ trimmedMeanHuberConst * σTilde * c_log * (1 / Real.sqrt k) :=
        ((mul_le_mul_of_nonneg_right (hpow1 k) (by positivity)).trans_eq (one_mul _)).trans
          (by gcongr)
      linarith [mul_le_mul_of_nonneg_left (hpowm k)
        (by positivity : 0 ≤ trimmedMeanHuberConst * σBar * Real.sqrt ε)]
    have h1min_le := mul_le_one_of_nonneg_raq hα₁ hlamMin.le (minVisitProb_le_one P μ hIrr)
    have hico_sqrt : ∑ k ∈ Finset.Ico (Ttilde + 1) (t + 1),
        (if k = 0 then (0 : ℝ) else 1 / Real.sqrt k) ≤ 2 * Real.sqrt N :=
      (sum_Ico_inv_sqrt_le (Ttilde + 1) t).trans (by gcongr)
    have hico_geom :
        ∑ k ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lamMin) ^ (t - k) ≤ 1 / (α * lamMin) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ pow_nonneg (sub_nonneg.mpr h1min_le) _).trans
        (sum_geom_le hα₀ hlamMin h1min_le t)
    have hsum2_le : ∑ i ∈ Finset.Ico (Ttilde + 1) (t + 1), (1 - α * lam p_sa) ^ (t - i) * d i ≤
        trimmedMeanHuberConst * σTilde * c_log * (2 * Real.sqrt N) +
          trimmedMeanHuberConst * σBar * Real.sqrt ε * (1 / (α * lamMin)) :=
      (Finset.sum_le_sum hterm2).trans (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; gcongr)
    have hsq_eq : c_log * Real.sqrt N = Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) := by
      dsimp [c_log]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hsum2_le hα₀.le).trans_eq
      (by rw [← hsq_eq]; field_simp [hα₀.ne', hlamMin.ne'])
  have hsum_abs : |∑ k ∈ Finset.range (t + 1),
      (1 - α * lam p_sa) ^ (t - k) * zetaAdv R (tr k ω) (rTilde ω k) p_sa| ≤
      ∑ k ∈ Finset.range (t + 1), (1 - α * lam p_sa) ^ (t - k) * d k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h1lam_nn _)]
      have h1 := norm_le_pi_norm (zetaAdv R (tr k ω) (rTilde ω k)) p_sa
      rw [Real.norm_eq_abs, norm_zetaAdv_le] at h1
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg h1lam_nn _))
  have hbound := (mul_le_mul_of_nonneg_left hsum_abs hα₀.le).trans_eq
    (by rw [hsplit, Finset.sum_union hdisj, mul_add])
  dsimp [Δ₂]; linarith

private theorem prob_deltaNoise_raq_mkv_le_of_iter
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    (R : S → A → ℝ) (σTilde : ℝ) (hσ_ge1 : 1 ≤ σTilde) {N T p : ℕ} (hN : 0 < N)
    (hN_le_T : N ≤ T) (hp : 1 ≤ p) {α γ ε δ' δ₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ0 : 0 < δ') (hδ1 : δ' < 1) (hδ₁_le : δ₁ ≤ δ' ^ 2 /
      (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3)))
    (G : ℕ → ℝ) {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀) (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k))
    (hy_meas : ∀ k < N, Measurable[ℱ (k + 1)] (y k)) (hIndep_step : ∀ k < N,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < N, ∀ sa : S × A, ∀ s' : S, Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
      stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    (hdet_iter : ∀ ω, (∀ t ≤ N, ‖asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
        (fun m ↦ thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω)
          (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) t‖ ≤
        3 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) ∧
      (∀ t < N, ‖zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr t ω) (sNext t ω)
        (asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward G
          (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
          (Q₀ ω) t)‖ ≤ 12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)))
    (hprob_iter : Pmeas.real {ω | ¬ (∀ t < N,
      ‖zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr t ω) (sNext t ω)
        (asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward G
          (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
          (Q₀ ω) t)‖ ≤ 12 * trimmedMeanHuberConst * σTilde / (1 - γ))} ≤
      2 * δ₁ * N) :
    let lam := stateActionVisitProb P μ hIrr; let lamMin := minVisitProb P μ hIrr
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) k
    let Δ₁ := (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
      Real.sqrt (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) +
      (3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ)
    Pmeas.real {ω | ¬ (∀ t < N,
      ‖deltaAccum α lam (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤ Δ₁)} ≤
      δ' / 2 := by
  intro lam lamMin Q Δ₁
  have hS1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hA1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hSA1 : (1 : ℝ) ≤ Fintype.card (S × A) := Nat.one_le_cast.mpr Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr (hN.trans_le hN_le_T)
  have hS_pos := zero_lt_one.trans_le hS1; have hA_pos := zero_lt_one.trans_le hA1
  have hSA_pos := zero_lt_one.trans_le hSA1; have hT_pos := zero_lt_one.trans_le hT1
  have hN_pos := zero_lt_one.trans_le hN1; have h1γ := sub_pos.mpr hγ₁
  have hσ_nn : 0 ≤ σTilde := zero_le_one.trans hσ_ge1
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have h12C_nn : 0 ≤ 12 * trimmedMeanHuberConst / (1 - γ) := by positivity
  have hB_nn : 0 ≤ 12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ) := by positivity
  have hC36σ_nn : 0 ≤ 36 * trimmedMeanHuberConst * σTilde / (1 - γ) := by positivity
  have h32_nn : 0 ≤ (3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ) := by positivity
  have h12T_nn : 0 ≤ 12 * trimmedMeanHuberConst * α * (T : ℝ) ^ (p + 1) / (1 - γ) := by positivity
  have hlog_card : 0 < Real.log (8 * Fintype.card (S × A) * N / δ') :=
    Real.log_pos ((one_lt_div hδ0).mpr (by nlinarith))
  have hΔ₁0 : 0 ≤ Δ₁ := by dsimp [Δ₁]; positivity
  let r : ℝ := 2 * δ₁ * N; have hr0 : 0 ≤ r := (measureReal_nonneg).trans hprob_iter
  have _hδ₁0' : 0 ≤ δ₁ := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left (show 0 ≤ 2 * δ₁ * N from hr0) hN_pos) zero_lt_two
  have hsqrt_r : Real.sqrt r ≤
      δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) ^ (p + 1)) := by
    have hNT : (N : ℝ) ≤ T := Nat.cast_le.mpr hN_le_T
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ((by gcongr : (2 : ℝ) * δ₁ * N ≤ 2 * δ₁ * T).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁_le zero_le_two)
        hT_pos.le)).trans_eq ?_⟩
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, show (p + 1) * 2 = 2 * p + 2 by ring,
      pow_succ (T : ℝ) (2 * p + 2)]; field_simp [hS_pos.ne', hA_pos.ne', hT_pos.ne']; ring
  have hTp_sqrt_r : (T : ℝ) ^ p * Real.sqrt r ≤ σTilde := by
    have heq : (T : ℝ) ^ p *
        (δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) ^ (p + 1))) =
        δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ)) := by
      rw [pow_succ]; field_simp [hS_pos.ne', hA_pos.ne', hT_pos.ne', pow_ne_zero p hT_pos.ne']
    have hSAT1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) * Fintype.card A * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS1 hA1) hT1
    exact ((mul_le_mul_of_nonneg_left hsqrt_r (by positivity)).trans_eq heq).trans
      (((div_le_one (by positivity)).mpr (by nlinarith)).trans hσ_ge1)
  let δ_pair : ℝ := δ' / (4 * Fintype.card (S × A) * N)
  have hδp0 : 0 < δ_pair := by dsimp [δ_pair]; positivity
  have hδp1 : δ_pair < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have h8_le_36 : (8 : ℝ) * (α * (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 / lamMin) ≤
      (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 * (α / lamMin) :=
    (by ring : _ = (8 * 12 ^ 2) * ((trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 *
      (α / lamMin))).trans_le ((mul_le_mul_of_nonneg_right
        (by norm_num : (8 : ℝ) * 12 ^ 2 ≤ 36 ^ 2) (by positivity)).trans_eq (by ring))
  have h3 : δ' / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) ≤ 1 := (div_le_one
    (mul_pos hS_pos hA_pos)).mpr (by linarith only [one_le_mul_of_one_le_of_one_le hS1 hA1, hδ1])
  have hN_le_Tp : (N : ℝ) ≤ (T : ℝ) ^ p := (Nat.cast_le.mpr hN_le_T).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hT1 hp)
  have hpair_eq : 2 / δ_pair = 8 * Fintype.card (S × A) * N / δ' := by
    dsimp [δ_pair]; field_simp [hSA_pos.ne', hN_pos.ne', hδ0.ne']; ring
  have h2dp : 2 * δ_pair = δ' / (2 * Fintype.card (S × A) * N) := by
    dsimp [δ_pair]; field_simp [hSA_pos.ne', hN_pos.ne']; ring
  let fζ (k : ℕ) (ω : Ω) : S × A → ℝ := zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω)
  have hsingle : ∀ sa : S × A, ∀ t ∈ Finset.range N,
      Pmeas.real {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) t sa|} ≤
        δ' / (2 * Fintype.card (S × A) * N) := by
    intro sa t ht; have htN : t < N := Finset.mem_range.mp ht
    have hlam_ge := minVisitProb_le P μ hIrr sa
    have hlam_le := stateActionVisitProb_le_one P μ hIrr sa
    have hlam_pos : 0 < lam sa := hlamMin.trans_le hlam_ge
    have h1lam : 0 ≤ 1 - α * lam sa :=
      sub_nonneg.mpr (mul_le_one_of_nonneg_raq hα₁ hlam_pos.le hlam_le)
    let w : ℕ → ℝ := fun k ↦ α * (1 - α * lam sa) ^ (t - k)
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg hα₀.le (pow_nonneg h1lam _)
    have hw_le : ∀ k, w k ≤ α := fun k ↦
      mul_le_of_le_one_right hα₀.le (pow_le_one₀ h1lam (sub_le_self 1 (mul_pos hα₀ hlam_pos).le))
    have hmgX := zetaNoise_asyncQIter_martingale hIrr R α hγ₀ hγ₁ G ε δ₁ N w sa
      hQ₀_meas htr hsNext hy_meas hIndep_step hlaw_step (fun k hk ω ↦ (hdet_iter ω).1 k hk.le)
    dsimp only at hmgX
    let X : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, if k < N then w k * fζ k ω sa else 0
    let b : ℕ → ℝ := fun i ↦ w i * (12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ))
    let c : ℕ → ℝ := fun i ↦ w i * (12 * trimmedMeanHuberConst * σTilde / (1 - γ))
    have hbc : ∀ i < t + 1, b i * Real.sqrt r ≤ c i := fun i _ ↦
      (by dsimp [b]; ring : b i * Real.sqrt r =
        (w i * (12 * trimmedMeanHuberConst / (1 - γ))) * ((T : ℝ) ^ p * Real.sqrt r)).trans_le
        ((mul_le_mul_of_nonneg_left hTp_sqrt_r (mul_nonneg (hw0 i) h12C_nn)).trans_eq
          (by dsimp [c]; ring))
    have hX_diff : ∀ i < t + 1, ∀ ω, X (i + 1) ω - X i ω = w i * fζ i ω sa := fun i hi ω ↦ by
      dsimp only [X]
      rw [Finset.sum_range_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (hi.trans_le htN) h),
        add_sub_cancel_left]
    have hdet_X : ∀ i < t + 1, ∀ᵐ ω ∂Pmeas, |X (i + 1) ω - X i ω| ≤ b i := fun i hi ↦
      ae_of_all Pmeas fun ω ↦ by
        rw [hX_diff i hi ω, abs_mul, abs_of_nonneg (hw0 i)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm (fζ i ω) sa).trans ((hdet_iter ω).2 i (hi.trans_le htN))) (hw0 i)
    have hprob_X : ∀ i < t + 1, Pmeas.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r := fun i hi ↦ by
      refine (measureReal_mono ?_ (measure_ne_top Pmeas _)).trans hprob_iter
      intro ω hω hgood; simp only [Set.mem_ofPred_eq] at hω; apply hω.not_ge
      rw [hX_diff i hi ω, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (fζ i ω) sa).trans (hgood i (hi.trans_le htN))) (hw0 i)
    have haz := probabilisticAzuma_concentration hmgX (t + 1) b c r δ_pair hr0
      (fun i _ ↦ mul_nonneg (hw0 i) hB_nn) hbc hdet_X hprob_X hδp0 hδp1
    have hc_sum_le : ∑ i ∈ Finset.range (t + 1), c i ^ 2 ≤
        α * (12 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 / lamMin := by
      have hgeom := sum_geom_sq_le hα₀ hlamMin hlam_ge
        (mul_le_one_of_nonneg_raq hα₁ hlam_pos.le hlam_le) t
      dsimp only [lamMin] at hgeom ⊢
      rw [show ∑ i ∈ Finset.range (t + 1), c i ^ 2 = α ^ 2 * (12 * trimmedMeanHuberConst *
          σTilde / (1 - γ)) ^ 2 * ∑ i ∈ Finset.range (t + 1), ((1 - α * lam sa) ^ (t - i)) ^ 2
        from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c, w]; ring]
      exact (mul_le_mul_of_nonneg_left hgeom (mul_nonneg (sq_nonneg α) (sq_nonneg _))).trans_eq
        (by field_simp [hα₀.ne'])
    have hterm_c : Real.sqrt (8 * (∑ i ∈ Finset.range (t + 1), c i ^ 2) * Real.log (2 / δ_pair)) ≤
        (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
          Real.sqrt (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) := by
      rw [hpair_eq]
      have hmul : 8 * (∑ i ∈ Finset.range (t + 1), c i ^ 2) *
            Real.log (8 * Fintype.card (S × A) * N / δ') ≤
          (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) ^ 2 *
            (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sum_le (by norm_num))
          hlog_card.le).trans ((mul_le_mul_of_nonneg_right h8_le_36 hlog_card.le).trans_eq
            (by ring))
      exact (Real.sqrt_le_sqrt hmul).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC36σ_nn])
    have ht1_le_T : ((t + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_of_lt htN).trans hN_le_T
    have hterm_b : (∑ i ∈ Finset.range (t + 1), b i) * Real.sqrt r ≤
        (3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ) := by
      have hsum_b : ∑ i ∈ Finset.range (t + 1), b i ≤
          12 * trimmedMeanHuberConst * α * (T : ℝ) ^ (p + 1) / (1 - γ) := by
        dsimp only [b]
        refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_le i) hB_nn).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right ht1_le_T (mul_nonneg hα₀.le hB_nn)).trans_eq
          (by rw [pow_succ]; ring)
      exact (mul_le_mul hsum_b hsqrt_r (Real.sqrt_nonneg _) h12T_nn).trans ((by
        field_simp [h1γ.ne', hS_pos.ne', hA_pos.ne', pow_ne_zero (p + 1) hT_pos.ne']; ring :
        _ = ((3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ)) *
          (δ' / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)))).trans_le
        (mul_le_of_le_one_right h32_nn h3))
    have hX_sum : ∀ ω, X (t + 1) ω - X 0 ω = deltaAccum α lam (fun k ↦ fζ k ω) t sa := fun ω ↦ by
      rw [show X 0 ω = 0 from Finset.sum_range_zero _, sub_zero, deltaAccum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((Finset.mem_range.mp hk).trans_le htN) h)]
        dsimp only [w]; ring
    have hsub_t : {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) t sa|} ⊆
        {ω | Real.sqrt (8 * (∑ i ∈ Finset.range (t + 1), c i ^ 2) * Real.log (2 / δ_pair)) +
          (∑ i ∈ Finset.range (t + 1), b i) * Real.sqrt r < |X (t + 1) ω - X 0 ω|} :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hX_sum ω]; dsimp [Δ₁] at hω; linarith
    have h2t : 2 * ((t + 1 : ℕ) : ℝ) * Real.sqrt r ≤ δ_pair :=
      ((mul_le_mul_of_nonneg_left hsqrt_r (by positivity)).trans' (by gcongr)).trans
        ((by rw [pow_succ]; field_simp [hS_pos.ne', hA_pos.ne', hT_pos.ne']; ring :
          2 * (T : ℝ) * (δ' / (8 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (T : ℝ) ^ (p + 1))) = δ' / (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (T : ℝ) ^ p)).trans_le ((by gcongr : _ ≤ δ' / (4 * (Fintype.card S : ℝ) *
          (Fintype.card A : ℝ) * (N : ℝ))).trans_eq (by
          dsimp [δ_pair]; rw [Fintype.card_prod, Nat.cast_mul]; ring)))
    exact ((measureReal_mono hsub_t (measure_ne_top Pmeas _)).trans haz).trans (by linarith)
  refine ((measureReal_mono (s₁ := _) (s₂ := ⋃ p_sa ∈ (Finset.univ : Finset (S × A)) ×ˢ
      Finset.range N, {ω | Δ₁ < |deltaAccum α lam (fun k ↦ fζ k ω) p_sa.2 p_sa.1|}) ?_
      (measure_ne_top Pmeas _)).trans (measureReal_biUnion_finset_le _ _)).trans ?_
  · intro ω hω; simp only [Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and] at hω ⊢
    rcases hω with ⟨t, ht, hnorm⟩; by_contra! hnot; apply hnorm
    exact (pi_norm_le_iff_of_nonneg hΔ₁0).mpr fun sa ↦ by
      simpa [Real.norm_eq_abs] using hnot (sa, t) ht
  · refine (Finset.sum_le_sum fun p_sa hp_sa ↦
        hsingle p_sa.1 p_sa.2 (Finset.mem_product.mp hp_sa).2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ,
      Finset.card_range, Nat.cast_mul]; field_simp [hSA_pos.ne', hN_pos.ne']

/-- Markov-subsampled $N$-step i.i.d. reduction theorem for `Robust Async-RAQ-M`
(`\label{eqn:mainbnd_iid}`, `Appendix F`, `icml2026_final-v2.tex:1502-1579`) using the Markovian
threshold `fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ)` under `σ̃ ≤ T^p`. -/
theorem prob_robustAsyncRAQ_M_iid_of_alpha
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    {N T Tbar p τ : ℕ} (hN : 0 < N) (hτ : 1 ≤ τ) (hT_eq : T = N * τ) (hp : 1 ≤ p)
    (hσ_ge1 : 1 ≤ max Rbar σBar) (hσT : max Rbar σBar ≤ (T : ℝ) ^ p) {α γ ε δ' δ₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hδ0 : 0 < δ')
    (hδ1 : δ' < 1) (hδ₁0 : 0 < δ₁)
    (hδ₁_le : δ₁ ≤ δ' ^ 2 /
      (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3)))
    (hTbar_burn : burnInTime (Fintype.card (S × A)) N (minVisitProb P μ hIrr) δ₁ ≤ Tbar)
    (hguard : 18 * ε + 320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (Tbar + 1)) ≤ 1 / 4)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y advR : ℕ → Ω → ℝ}
    {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool} {Q₀ : Ω → S × A → ℝ}
    (hQ₀_meas : Measurable[ℱ 0] Q₀)
    (hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max Rbar σBar / (1 - γ))
    (htr : ∀ k < N, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < N, Measurable[ℱ (k + 1)] (sNext k))
    (hy_meas : ∀ k < N, Measurable[ℱ (k + 1)] (y k)) (hIndep_step : ∀ k < N,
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
    let G := fun m ↦ agnosticMarkovThreshold τ Tbar p lamMin ε δ₁ (m * τ)
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    let Δ₁ := (36 * trimmedMeanHuberConst * σTilde / (1 - γ)) *
      Real.sqrt (α / lamMin * Real.log (8 * Fintype.card (S × A) * N / δ')) +
      (3 / 2 : ℝ) * trimmedMeanHuberConst * α / (1 - γ)
    let Δ₂ := 3 * trimmedMeanHuberConst * α * σTilde * (Tbar + 1) +
      3 * trimmedMeanHuberConst * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt N +
      2 * α * trimmedMeanHuberConst * σTilde *
        Real.sqrt (4 * N * Real.log (8 / δ₁) / (3 * lamMin)) +
      (trimmedMeanHuberConst * σBar / lamMin) * Real.sqrt ε
    Pmeas.real {ω | ¬ (‖Q N ω - Qstar‖ ≤
      (1 - α * lamMin * (1 - γ)) ^ N * ‖Q₀ ω - Qstar‖ + (Δ₁ + Δ₂) / (1 - γ))} ≤ δ' := by
  intro σTilde lamMin G Q Qstar Δ₁ Δ₂
  have ⟨hδ₁_4N, hδ₁1⟩ := delta1_le_div_four_N_of_T_raq hN hτ hT_eq hδ0 hδ1 hδ₁_le
  have hσ_nn : 0 ≤ σTilde := zero_le_one.trans hσ_ge1
  have hC0 : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hR_le : ∀ s a, |R s a| ≤ σTilde := fun s a ↦ (hR_bd s a).trans (le_max_left Rbar σBar)
  have hlog8 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hε1 : ε < 1 / 2 := by
    linarith [show 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) by positivity]
  have hlog_bd : ∀ k < N, Tbar < k → 4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1 :=
    fun k _ hkt ↦ (log_ratio_le_of_guard_raq hε0 hlamMin hδ₁0 hδ₁1 hguard hkt).trans (by norm_num)
  have htr_mΩ : ∀ k < N, Measurable (tr k) := fun k hk ↦ (htr k hk).mono (ℱ.le (k + 1)) le_rfl
  have hlaw_tr : ∀ k < N, ∀ sa : S × A, Pmeas.real {ω | tr k ω = sa} =
      stateActionVisitProb P μ hIrr sa := fun k hk sa ↦ hlaw_tr_of_step_law hIrr (htr_mΩ k hk)
    ((hsNext k hk).mono (ℱ.le (k + 1)) le_rfl) (hlaw_step k hk) sa
  have htrim := prob_trimRewardEstimate_good hIrr hlamMin hN hε0 hδ₁0 hδ₁1 hσBar hTbar_burn hguard
    htr_mΩ hlaw_tr (iIndepFun_tr_of_indep_step htr hIndep_step) hy_eq hIndep_clean hident hL2 hmean
    hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  let lam := stateActionVisitProb P μ hIrr
  have hdet_iter : ∀ ω, (∀ t ≤ N, ‖Q t ω‖ ≤ 3 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) ∧
      (∀ t < N, ‖zetaNoise P R γ lam (tr t ω) (sNext t ω) (Q t ω)‖ ≤
        12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)) := fun ω ↦
    let h := norm_asyncQIter_agnosticMarkovThreshold_mul_le (P := P) (R := R) hα₀.le hα₁ hγ₀ hγ₁
      hσ_nn hτ hT_eq hσT hR_le (stateActionVisitProb_mem_Icc_raq hIrr) hε1 hlog_bd
      (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j)
      ((hQ₀_bd ω).trans (by gcongr))
    ⟨h.1, h.2.2.2⟩
  have hprob_iter : Pmeas.real {ω | ¬ (∀ t < N,
      ‖zetaNoise P R γ lam (tr t ω) (sNext t ω) (Q t ω)‖ ≤
        12 * trimmedMeanHuberConst * σTilde / (1 - γ))} ≤ 2 * δ₁ * N := by
    refine (measureReal_mono ?_ (measure_ne_top Pmeas _)).trans htrim
    intro ω hω hgood; apply hω
    let rBar : ℕ → ℝ := fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j
    have hr_bd : ∀ k < N, |thresholdedReward G rBar k| ≤ 3 * trimmedMeanHuberConst * σTilde :=
      fun k hkN ↦ by
        by_cases hk_le : k ≤ max Tbar (Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ))
        · exact (abs_thresholdedReward_agnosticMarkov_le_three_halves hp hσ_nn hτ hε0 hlamMin hδ₁0
            hδ₁1 hguard hk_le rBar).trans (by nlinarith)
        · have hk_gt := not_le.mp hk_le
          have hk_bar : Tbar < k := (le_max_left _ _).trans_lt hk_gt
          have hk_cross : Nat.floor (σTilde ^ (1 / (p : ℝ)) / τ) < k :=
            (le_max_right _ _).trans_lt hk_gt
          have hbar := (abs_rBar_le_adaptiveThreshold_of_good (hR_le _ _)
            hk_bar (hgood k hk_bar hkN)).1
          have hkp := le_pow_mul_of_floor_div_lt hp hσ_nn hτ hk_cross
          rw [thresholdedReward_eq_of_abs_le (hbar.trans
            (adaptiveThreshold_le_agnosticMarkovThreshold_mul hτ
              ((le_max_right Rbar σBar).trans hkp) hkp))]
          exact hbar.trans ((adaptiveThreshold_le_three_halves_of_guard hσBar
            (le_max_right Rbar σBar) hε0 hlamMin hδ₁0 hδ₁1 hguard k).trans (by nlinarith))
    intro t ht
    have hQ_bd : ‖Q t ω‖ ≤ 3 * trimmedMeanHuberConst * σTilde / (1 - γ) :=
      norm_asyncQIter_le_of_norm_init_le hα₀.le hα₁ hγ₀ hγ₁ (by positivity)
        (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward G rBar m)
        (hQ₀_bd ω) t fun k hk ↦ hr_bd k (hk.trans ht)
    exact ((norm_bellman_eta_zeta_of_iter_bound (P := P) (R := R) hγ₀ hγ₁ hσ_nn
      (by norm_num : (1 : ℝ) ≤ 3) hR_le (stateActionVisitProb_mem_Icc_raq hIrr) hQ_bd).2.2
        (tr t ω) (sNext t ω)).trans_eq (by ring)
  have hnoise := prob_deltaNoise_raq_mkv_le_of_iter hIrr hlamMin R σTilde hσ_ge1 hN
    (hT_eq ▸ Nat.le_mul_of_pos_right N hτ) hp hα₀ hα₁ hγ₀ hγ₁ hδ0 hδ1 hδ₁_le G hQ₀_meas htr
    hsNext hy_meas hIndep_step hlaw_step hdet_iter hprob_iter
  have hadv := prob_deltaAdv_raq_mkv_le_of_trim hIrr hlamMin hσBar hR_bd hN hτ hT_eq hp hσT hα₀ hα₁
    hε0 hδ1 hδ₁0 hδ₁_4N hguard htrim
  let E₁ : Set Ω := {ω | ¬ (∀ t < N, ‖deltaAccum α lam
    (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤ Δ₁)}
  let E₂ : Set Ω := {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω)
    (thresholdedReward G (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω)
      ε δ₁ j) k) q) t‖ ≤ Δ₂)}
  refine ((measureReal_mono (s₁ := _) (s₂ := E₁ ∪ E₂) ?_ (measure_ne_top Pmeas _)).trans
    (measureReal_union_le E₁ E₂)).trans ((add_le_add hnoise hadv).trans_eq (by ring))
  intro ω hω; by_contra hnot; rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩; simp only [E₁, E₂, Set.mem_ofPred_eq, not_not] at h1 h2
  have _hlog_card_nn : 0 ≤ Real.log (8 * Fintype.card (S × A) * N / δ') := Real.log_nonneg
    ((one_lt_div hδ0).mpr (by nlinarith [(Nat.one_le_cast.mpr Fintype.card_pos :
      (1 : ℝ) ≤ Fintype.card (S × A)), (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)])).le
  exact hω (norm_asyncQIter_sub_optQValue_le_of_delta_le (P := P) (R := R) hγ₀ hγ₁ hα₀.le
    hlamMin (fun q ↦ minVisitProb_le P μ hIrr q) (fun q ↦ mul_le_one_of_nonneg_raq hα₁
      (stateActionVisitProb_mem_Icc_raq hIrr q).1 (stateActionVisitProb_mem_Icc_raq hIrr q).2)
    (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward G
      (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
    (Q₀ ω) N (by dsimp [Δ₁, Δ₂]; positivity) (fun k hk ↦ add_le_add (h1 k hk) (h2 k hk)))

end MarkovAgnosticBounds

end Papers.arxiv_2509_08933

end
end
