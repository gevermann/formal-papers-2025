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

public import Papers.arxiv_2509_08933.RewardAgnosticBounds

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Reward-Agnostic Convergence Analysis for `Robust Async-RAQ` (`arXiv:2509.08933v2`)

Finite-time convergence rates for `Robust Async-RAQ`
and a joint concrete product-space non-vacuity witness under standard Lean axioms, building on the
iterate, adversarial, and Shamir–Spencer Azuma noise bounds in `RewardAgnosticBounds`.

## Main declarations

- `Papers.arxiv_2509_08933.prob_robustAsyncRAQ_of_alpha`,
  `Papers.arxiv_2509_08933.prob_robustAsyncRAQ_explicit`,
  `Papers.arxiv_2509_08933.prob_robustAsyncRAQ`,
  `Papers.arxiv_2509_08933.nonVacuity_prob_robustAsyncRAQ`:
  general-$(N, p, \alpha, \delta', \delta_1, \bar{T})$, explicit-constant, universal-constant, and
  concrete product-space non-vacuity theorems for `Robust Async-RAQ` (`Theorem 4`).

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 4 (`\label{sec:raq}`, modifying
  `Algorithm 1` `\label{algo:algo3}` with Modifications 1 & 2, lines 327–377)
- Appendix E (`\label{app:RAQproof}`, lines 1152–1470; proof of `thm:raq`, lines 1464–1469).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_08933

private lemma mul_le_one_of_nonneg_raq {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (_ : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

private lemma exp_one_le_four_raq : Real.exp 1 ≤ 4 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := ((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.exp_pos _)).mp (by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-! ### 1. Finite-Time Convergence Rates (`Theorem 4`) -/

section MainTheorem

/-- General $(N, p, \alpha, \delta', \delta_1, \bar{T})$ finite-time bound for `Robust Async-RAQ`
(`Theorem 4`, `icml2026_final-v2.tex:354-360`,
`1464-1469`), valid on any horizon `N` (reusable under Markov subsampling). -/
theorem prob_robustAsyncRAQ_of_alpha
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
    let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
    let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward Gtilde
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) k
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
  intro σTilde lamMin Gtilde Q Qstar Δ₁ Δ₂
  have ⟨hδ₁_4N, hδ₁1⟩ := delta1_le_div_four_N_raq hN hδ0 hδ1 hδ₁_le
  have htr_mΩ : ∀ k < N, Measurable (tr k) := fun k hk ↦ (htr k hk).mono (ℱ.le (k + 1)) le_rfl
  have hlaw_tr : ∀ k < N, ∀ sa : S × A, Pmeas.real {ω | tr k ω = sa} =
      stateActionVisitProb P μ hIrr sa := fun k hk sa ↦ hlaw_tr_of_step_law hIrr (htr_mΩ k hk)
    ((hsNext k hk).mono (ℱ.le (k + 1)) le_rfl) (hlaw_step k hk) sa
  let lam := stateActionVisitProb P μ hIrr
  let E₁ : Set Ω := {ω | ¬ (∀ t < N, ‖deltaAccum α lam
    (fun k q ↦ zetaNoise P R γ lam (tr k ω) (sNext k ω) (Q k ω) q) t‖ ≤ Δ₁)}
  let E₂ : Set Ω := {ω | ¬ (∀ t < N, ‖deltaAccum α lam (fun k q ↦ zetaAdv R (tr k ω)
    (thresholdedReward Gtilde (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω)
      ε δ₁ j) k) q) t‖ ≤ Δ₂)}
  refine ((measureReal_mono (s₁ := _) (s₂ := E₁ ∪ E₂) ?_ (measure_ne_top Pmeas _)).trans
    (measureReal_union_le E₁ E₂)).trans ((add_le_add (prob_deltaNoise_raq_le hIrr hlamMin hσBar
    hR_bd hN hp hσ_ge1 hσN hα₀ hα₁ hγ₀ hγ₁ hε0 hδ0 hδ1 hδ₁0 hδ₁_le hTbar_burn hguard hQ₀_meas
    hQ₀_bd htr hsNext hy_meas hIndep_step hlaw_step hy_eq hIndep_clean hident hL2 hmean hvar
    hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw) (prob_deltaAdv_raq_le hIrr hlamMin hσBar hR_bd
    hN hp hσN hα₀ hα₁ hε0 hδ0 hδ1 hδ₁0 hδ₁_4N hTbar_burn hguard htr_mΩ hlaw_tr
    (iIndepFun_tr_of_indep_step htr hIndep_step) hy_eq hIndep_clean hident hL2 hmean hvar
    hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw)).trans_eq (by ring))
  intro ω hω; by_contra hnot; rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨h1, h2⟩; simp only [E₁, E₂, Set.mem_ofPred_eq, not_not] at h1 h2
  have hΔ0 : 0 ≤ Δ₁ + Δ₂ := by
    have : 0 ≤ σTilde := zero_le_one.trans hσ_ge1
    have : 0 ≤ trimmedMeanHuberConst := by linarith [one_le_trimmedMeanHuberConst]
    have _hlog_nn : 0 ≤ Real.log (8 * Fintype.card (S × A) * N / δ') := Real.log_nonneg
      ((one_le_div hδ0).mpr (by nlinarith [(Nat.one_le_cast.mpr Fintype.card_pos :
        (1 : ℝ) ≤ Fintype.card (S × A)), (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)]))
    have _hlog8_nn : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
    dsimp [Δ₁, Δ₂]; positivity
  exact hω (norm_asyncQIter_sub_optQValue_le_of_delta_le (P := P) (R := R) hγ₀ hγ₁ hα₀.le
    hlamMin (fun q ↦ minVisitProb_le P μ hIrr q) (fun q ↦ mul_le_one_of_nonneg_raq hα₁
      (stateActionVisitProb_mem_Icc_raq hIrr q).1 (stateActionVisitProb_mem_Icc_raq hIrr q).2)
    (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward Gtilde
      (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
    (Q₀ ω) N hΔ0 (fun k hk ↦ add_le_add (h1 k hk) (h2 k hk)))

private lemma guardedBurnInTime_gt_of_lt {cardSA T : ℕ} {lamMin ε δ₁ : ℝ} (hlam₀ : 0 < lamMin)
    (hlam₁ : lamMin ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 144) (hδ₁_pos : 0 < δ₁)
    (hδ₁_lt : δ₁ ≤ 1 / 4) (hTbar_lt : guardedBurnInTime cardSA T lamMin ε δ₁ < T) :
    5121 ≤ T ∧ 1 ≤ Real.log T := by
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
    ((le_inv_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 3 / 4)).mpr (by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))])).trans_eq (by norm_num)
  have hexp3_le : Real.exp 3 ≤ 32 := (by
    rw [show (3 : ℝ) = ((12 : ℕ) : ℝ) * (1 / 4) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp14 12).trans (by norm_num))
  have hlog32 : 3 ≤ Real.log (8 / δ₁) := by
    simpa using Real.log_le_log (Real.exp_pos 3)
      (hexp3_le.trans ((le_div_iff₀ hδ₁_pos).mpr (by linarith)))
  have h14 : 0 < 1 / 4 - 18 * ε := by linarith
  have hratio_ge : 5120 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε)) :=
    (show (5120 : ℝ) = 320 * 3 / (3 / 16) by norm_num).trans_le
      (div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith))
  have hTbar_ge : 5120 ≤ guardedBurnInTime cardSA T lamMin ε δ₁ := by
    rw [guardedBurnInTime_def]; exact le_trans (by exact_mod_cast hratio_ge.trans (Nat.le_ceil _))
      (le_max_right _ _)
  exact ⟨by omega, by
    simpa using Real.log_le_log (Real.exp_pos 1)
      (exp_one_le_four_raq.trans (by exact_mod_cast (by omega : 4 ≤ T)))⟩

private lemma agnostic_guardedBurnInTime_add_one_le
    {cardS cardA T p : ℕ} (hS : 1 ≤ cardS) (hA : 1 ≤ cardA) (hT : 5121 ≤ T) (hp : 1 ≤ p)
    {lamMin ε δ δ₁ : ℝ} (hlam₀ : 0 < lamMin) (hlam₁ : lamMin ≤ 1) (hε1 : ε ≤ 1 / 144)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ₁_eq : δ₁ = δ ^ 2 / (512 * (cardS : ℝ) ^ 2 * (cardA : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))) :
    let cardSA := cardS * cardA
    1 ≤ Real.log (cardSA * T / δ) ∧ Real.log (8 / δ₁) ≤ 2 * (p + 3) * Real.log (cardSA * T / δ) ∧
    (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) + 1 ≤
      3416 * (2 * (p + 3)) * (1 / lamMin) * Real.log (cardSA * T / δ) := by
  intro cardSA
  let L := Real.log (cardSA * T / δ); let B := (10240 / 3 : ℝ) * (2 * (p + 3)) * (1 / lamMin) * L
  have hcardSA_ge : (1 : ℝ) ≤ cardSA := by dsimp [cardSA]; exact_mod_cast Nat.mul_pos hS hA
  have hT_ge : (5121 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlog_ge1 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) (exp_one_le_four_raq.trans
      (by rw [le_div_iff₀ hδ0]; nlinarith [show (4 : ℝ) ≤ cardSA * T by nlinarith]))
  have _hL0 : 0 ≤ L := zero_le_one.trans hlog_ge1
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; positivity
  have harg_le : 8 * (cardSA : ℝ) * T / δ₁ ≤ ((cardSA : ℝ) * T / δ) ^ (2 * (p + 3)) := by
    have heq : 8 * (cardSA : ℝ) * T / δ₁ =
        4096 * (cardSA : ℝ) ^ 3 * (T : ℝ) ^ (2 * p + 4) / δ ^ 2 := by
      dsimp [cardSA]; rw [hδ₁_eq]; push_cast
      rw [pow_succ (T : ℝ) (2 * p + 3)]; field_simp [hδ0.ne', hT_pos.ne']; ring
    rw [heq, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT_exp : (T : ℝ) * (T : ℝ) ^ (2 * p + 4) ≤ (T : ℝ) ^ (2 * (p + 3)) :=
      (pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
    have hSA_exp := pow_le_pow_right₀ hcardSA_ge (by omega : 3 ≤ 2 * (p + 3))
    have hδ_exp := pow_le_pow_of_le_one hδ0.le hδ1.le (by omega : 2 ≤ 2 * (p + 3))
    calc 4096 * (cardSA : ℝ) ^ 3 * (T : ℝ) ^ (2 * p + 4) * δ ^ (2 * (p + 3))
        ≤ (T : ℝ) * (cardSA : ℝ) ^ 3 * (T : ℝ) ^ (2 * p + 4) * δ ^ 2 := by gcongr; linarith
      _ = (cardSA : ℝ) ^ 3 * ((T : ℝ) * (T : ℝ) ^ (2 * p + 4)) * δ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hlog1_le : Real.log (8 * (cardSA : ℝ) * T / δ₁) ≤ 2 * (p + 3) * L :=
    (Real.log_le_log (by positivity) harg_le).trans_eq
      (by dsimp [L]; rw [Real.log_pow]; push_cast; ring)
  have hlog2_le : Real.log (8 / δ₁) ≤ 2 * (p + 3) * L := (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by nlinarith : (8 : ℝ) ≤ 8 * (cardSA : ℝ) * T) hδ₁_pos.le)).trans
    hlog1_le
  have hceil_le (x : ℝ) (hx : x ≤ B) : (Nat.ceil x : ℝ) ≤ B + 1 := by
    rcases le_or_gt x 0 with h | h
    · simpa [Nat.ceil_eq_zero.mpr h] using show (0 : ℝ) ≤ B + 1 by dsimp [B]; positivity
    · linarith [Nat.ceil_lt_add_one h.le]
  have hburn_le : (burnInTime cardSA T lamMin δ₁ : ℝ) ≤ B + 1 := by
    rw [burnInTime_def]; refine hceil_le _ ((mul_le_mul_of_nonneg_left hlog1_le
      (by positivity)).trans (by dsimp [B]; rw [show 104 / (3 * lamMin) * (2 * (p + 3) * L) =
        (104 / 3 : ℝ) * (2 * (p + 3)) * (1 / lamMin) * L by ring]; gcongr; norm_num))
  have h14 : 0 < 1 / 4 - 18 * ε := by linarith
  have hguard_ceil_le : (Nat.ceil (320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))) : ℝ) ≤ B + 1 := by
    refine hceil_le _ ?_
    rcases le_or_gt (Real.log (8 / δ₁)) 0 with hl | _hl
    · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl)
        (by positivity)).trans (by dsimp [B]; positivity)
    · exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog2_le (by norm_num))
        (by positivity) (by nlinarith [show (1 / 8 : ℝ) ≤ 1 / 4 - 18 * ε by linarith] :
          (3 / 32 : ℝ) * lamMin ≤ (3 / 4 : ℝ) * lamMin * (1 / 4 - 18 * ε))).trans_eq
        (by dsimp [B]; field_simp [hlam₀.ne']; ring)
  have hmax_le : (guardedBurnInTime cardSA T lamMin ε δ₁ : ℝ) ≤ B + 1 := by
    rw [guardedBurnInTime_def]; push_cast [Nat.cast_max]; exact max_le hburn_le hguard_ceil_le
  have htwo_le : (2 : ℝ) ≤ 2 * (2 * (p + 3)) * (1 / lamMin) * L := by
    have hp3 : (1 : ℝ) ≤ 2 * (p + 3) := by
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith
    linarith [one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hp3 ((one_le_div hlam₀).mpr hlam₁)) hlog_ge1]
  exact ⟨hlog_ge1, hlog2_le, by dsimp [B] at hmax_le ⊢; linarith⟩

private lemma prob_robustAsyncRAQ_explicit_algebra
    {cardSA T Tbar p : ℕ} (hcard : 1 ≤ cardSA) (hT : 5121 ≤ T) (hTbar_lt : Tbar < T)
    {lamMin γ σBar σTilde ε δ δ₁ : ℝ} (hlamMin : 0 < lamMin) (hlam1 : lamMin ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hσ1 : 1 ≤ σTilde) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_log : Real.log T / (lamMin * (1 - γ)) < T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hlogL_ge1 : 1 ≤ Real.log (cardSA * T / δ))
    (hlog8 : Real.log (8 / δ₁) ≤ 2 * (p + 3) * Real.log (cardSA * T / δ))
    (hburn : (Tbar : ℝ) + 1 ≤
      3416 * (2 * (p + 3)) * (1 / lamMin) * Real.log (cardSA * T / δ))
    {q0diff : ℝ} (hq0 : 0 ≤ q0diff) :
    let α := Real.log T / (lamMin * (1 - γ) * T); let C := trimmedMeanHuberConst
    0 < α ∧ α ≤ 1 ∧
    (1 - α * lamMin * (1 - γ)) ^ T * q0diff +
      (((36 * C * σTilde / (1 - γ)) * Real.sqrt (α / lamMin * Real.log (8 * cardSA * T / δ)) +
          (3 / 2 : ℝ) * C * α / (1 - γ)) +
        (3 * C * α * σTilde * (Tbar + 1) +
          3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt T +
          2 * α * C * σTilde * Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin)) +
          (C * σBar / lamMin) * Real.sqrt ε)) / (1 - γ) ≤
      (1 / (T : ℝ)) * q0diff + (330 * C * Real.sqrt (p + 3)) *
        (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (cardSA * T / δ)) +
      C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) := by
  intro α C
  have hT_5121 : (5121 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  have hT_real_pos : (0 : ℝ) < T := by linarith
  have h1γ := sub_pos.mpr hγ₁; have h1γ_le : 1 - γ ≤ 1 := by linarith
  have hC0 : 0 ≤ C := by linarith [one_le_trimmedMeanHuberConst]
  have hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ1
  have hcard_ge : (1 : ℝ) ≤ cardSA := Nat.one_le_cast.mpr hcard
  have hα_pos : 0 < α := by dsimp [α]; have := lt_of_lt_of_le zero_lt_one hlogT_ge1; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp hT_log; nlinarith
  have hcontr_pow : (1 - α * lamMin * (1 - γ)) ^ T ≤ 1 / (T : ℝ) := by
    have hnn : 0 ≤ 1 - α * lamMin * (1 - γ) := sub_nonneg.mpr
      (mul_le_one_of_nonneg_raq (mul_le_one_of_nonneg_raq hα_le1 hlamMin.le hlam1) h1γ.le h1γ_le)
    have hle : 1 - α * lamMin * (1 - γ) ≤ Real.exp (-(α * lamMin * (1 - γ))) := by
      linarith [Real.add_one_le_exp (-(α * lamMin * (1 - γ)))]
    refine (pow_le_pow_left₀ hnn hle T).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_neg, show α * lamMin * (1 - γ) = Real.log T / T from by
      dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne'],
      mul_div_cancel₀ _ hT_real_pos.ne', Real.exp_neg, Real.exp_log hT_real_pos, one_div]
  let L : ℝ := Real.log (cardSA * T / δ); have hL0 : 0 ≤ L := zero_le_one.trans hlogL_ge1
  have hsqrtL1 : 1 ≤ Real.sqrt L := (Real.sqrt_le_sqrt hlogL_ge1).trans' (by simp)
  have hp3_ge1 : 1 ≤ Real.sqrt (p + 3) :=
    (Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ p + 3)).trans' (by simp)
  have hσ_le : σTilde ≤ σTilde ^ (1 + 1 / (2 * p : ℝ)) := (Real.rpow_one σTilde).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hσ1 (by linarith [show 0 ≤ 1 / (2 * p : ℝ) by positivity]))
  have hσ_mul : σTilde * σTilde ^ (1 / (2 * p : ℝ)) = σTilde ^ (1 + 1 / (2 * p : ℝ)) := by
    nth_rw 1 [← Real.rpow_one σTilde]; rw [← Real.rpow_add hσ_pos]
  let mainRate : ℝ := (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
    (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * Real.sqrt L
  have hle_p3 (k : ℝ) (hk : 0 ≤ k) : k * mainRate ≤ k * Real.sqrt (p + 3) * mainRate :=
    (le_mul_of_one_le_right (mul_nonneg hk (by dsimp [mainRate]; positivity)) hp3_ge1).trans_eq
      (by ring)
  have hlam_rpow : lamMin ^ (3 / 2 : ℝ) = lamMin * Real.sqrt lamMin := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlamMin, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h1γ_rpow : (1 - γ) ^ (5 / 2 : ℝ) = (1 - γ) ^ 2 * Real.sqrt (1 - γ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hlam_le_rpow : lamMin ^ (3 / 2 : ℝ) ≤ lamMin :=
    hlam_rpow ▸ mul_le_of_le_one_right hlamMin.le (by simpa using Real.sqrt_le_sqrt hlam1)
  have h1γ_le_rpow : (1 - γ) ^ (5 / 2 : ℝ) ≤ (1 - γ) ^ 2 :=
    h1γ_rpow ▸ mul_le_of_le_one_right (sq_nonneg _) (by simpa using Real.sqrt_le_sqrt h1γ_le)
  have hsqrt_T_pos := Real.sqrt_pos.mpr hT_real_pos
  have hsqlam_pos := Real.sqrt_pos.mpr hlamMin; have hsq1γ_pos := Real.sqrt_pos.mpr h1γ
  have hT_div : Real.sqrt T / T = 1 / Real.sqrt T := by
    rw [div_eq_div_iff hT_real_pos.ne' hsqrt_T_pos.ne', one_mul, Real.mul_self_sqrt hT_real_pos.le]
  have hsqrt_logT : Real.sqrt (Real.log T) ≤ Real.log T :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hscale (K : ℝ) (hK : 0 ≤ K) : α * σTilde * (K * (Real.sqrt T / Real.sqrt lamMin) *
      Real.sqrt L) / (1 - γ) ≤ K * mainRate := by
    have heq : α * σTilde * (K * (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ) =
        K * ((σTilde / (1 - γ) ^ 2) * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt L) := by
      calc α * σTilde * (K * (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ)
          = K * ((σTilde / (1 - γ) ^ 2) * (Real.log T / (lamMin * Real.sqrt lamMin) *
              (Real.sqrt T / T)) * Real.sqrt L) := by
            dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne', hsqlam_pos.ne']
        _ = _ := by rw [hT_div, hlam_rpow]; ring
    rw [heq]; dsimp [mainRate]; gcongr
  have hterm_noise1 : ((36 * C * σTilde / (1 - γ)) *
      Real.sqrt (α / lamMin * Real.log (8 * cardSA * T / δ))) / (1 - γ) ≤
      72 * C * Real.sqrt (p + 3) * mainRate := by
    have harg8 : 8 * (cardSA : ℝ) * T / δ ≤ (cardSA * T / δ) ^ 2 := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hδ0 (by positivity)]
      have h8 : (8 : ℝ) ≤ cardSA * T := (by norm_num : (8 : ℝ) ≤ 1 * 5121).trans
        (mul_le_mul hcard_ge hT_5121 (by norm_num) (by positivity))
      have hδ_sq : δ ^ 2 ≤ δ := (sq δ).symm ▸ mul_le_of_le_one_right hδ0.le hδ1.le
      have hST0 : (0 : ℝ) ≤ cardSA * T := by positivity
      exact (by ring : 8 * (cardSA : ℝ) * T * δ ^ 2 = (8 * ((cardSA : ℝ) * T)) * δ ^ 2).symm ▸
        (mul_le_mul (mul_le_mul_of_nonneg_right h8 hST0) hδ_sq
          (sq_nonneg δ) (by positivity)).trans_eq (by ring)
    have hlog8_2L : Real.log (8 * cardSA * T / δ) ≤ 2 * L :=
      (Real.log_le_log (by positivity) harg8).trans_eq
        (by dsimp [L]; rw [Real.log_pow]; push_cast; ring)
    have hsq_eq : Real.sqrt (α / lamMin * Real.log (8 * cardSA * T / δ)) ≤ 2 *
        (Real.sqrt (Real.log T) / (lamMin * Real.sqrt (1 - γ) * Real.sqrt T)) * Real.sqrt L := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_left hlog8_2L
        (by positivity)).trans ?_⟩
      calc α / lamMin * (2 * L)
          = 2 * (Real.log T * L / (lamMin ^ 2 * (1 - γ) * T)) := by
            dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne']
        _ ≤ 4 * (Real.log T * L / (lamMin ^ 2 * (1 - γ) * T)) := by
            have := mul_nonneg (Real.log_nonneg hT_ge1) hL0; gcongr; norm_num
        _ = (2 * (Real.sqrt (Real.log T) / (lamMin * Real.sqrt (1 - γ) * Real.sqrt T)) *
              Real.sqrt L) ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.log_nonneg hT_ge1),
              Real.sq_sqrt h1γ.le, Real.sq_sqrt hT_real_pos.le, Real.sq_sqrt hL0]; ring
    have h1 : ((36 * C * σTilde / (1 - γ)) *
          Real.sqrt (α / lamMin * Real.log (8 * cardSA * T / δ))) / (1 - γ) ≤ 72 * C * mainRate :=
      calc ((36 * C * σTilde / (1 - γ)) * Real.sqrt (α / lamMin * Real.log (8 * cardSA * T / δ))) /
            (1 - γ)
          ≤ ((36 * C * σTilde / (1 - γ)) * (2 * (Real.sqrt (Real.log T) /
              (lamMin * Real.sqrt (1 - γ) * Real.sqrt T)) * Real.sqrt L)) / (1 - γ) := by gcongr
        _ = 72 * C * ((σTilde / ((1 - γ) ^ 2 * Real.sqrt (1 - γ))) *
              (Real.sqrt (Real.log T) / (lamMin * Real.sqrt T)) * Real.sqrt L) := by
            field_simp [h1γ.ne', hlamMin.ne', hsqrt_T_pos.ne', hsq1γ_pos.ne']; ring
        _ ≤ 72 * C * mainRate := by dsimp [mainRate]; rw [h1γ_rpow]; gcongr
    exact h1.trans (hle_p3 (72 * C) (by positivity))
  have hterm_noise2 :
      ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ) ≤ 2 * C * Real.sqrt (p + 3) * mainRate := by
    have hT1γ : 1 ≤ (1 - γ) * T := by
      have := (div_lt_iff₀ (mul_pos hlamMin h1γ)).mp hT_log
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam1 h1γ.le) hT_real_pos.le]
    have hsq1 : 1 ≤ Real.sqrt T * Real.sqrt (1 - γ) := by
      have h1 := Real.sqrt_le_sqrt hT1γ; rw [Real.sqrt_one, Real.sqrt_mul h1γ.le] at h1; linarith
    have h1γ_cube : (1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt T ≤ (1 - γ) ^ 3 * T := by
      rw [h1γ_rpow]
      calc (1 - γ) ^ 2 * Real.sqrt (1 - γ) * Real.sqrt T
          ≤ (1 - γ) ^ 2 * Real.sqrt (1 - γ) * Real.sqrt T * (Real.sqrt T * Real.sqrt (1 - γ)) :=
            le_mul_of_one_le_right (by positivity) hsq1
        _ = (1 - γ) ^ 2 * Real.sqrt (1 - γ) ^ 2 * Real.sqrt T ^ 2 := by ring
        _ = (1 - γ) ^ 3 * T := by rw [Real.sq_sqrt h1γ.le, Real.sq_sqrt hT_real_pos.le]; ring
    have hfrac : Real.log T / (lamMin * (1 - γ) ^ 3 * T) ≤
        Real.log T / (lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt T) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        ((by ring : lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt T =
          lamMin ^ (3 / 2 : ℝ) * ((1 - γ) ^ (5 / 2 : ℝ) * Real.sqrt T)).trans_le
          ((mul_le_mul hlam_le_rpow h1γ_cube (by positivity) hlamMin.le).trans_eq (by ring)))
    have hσ_ge : (1 : ℝ) ≤ σTilde ^ (1 + 1 / (2 * p : ℝ)) := hσ1.trans hσ_le
    have h2 : ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ) ≤ 2 * C * mainRate :=
      calc ((3 / 2 : ℝ) * C * α / (1 - γ)) / (1 - γ)
          = (3 / 2 : ℝ) * C * (Real.log T / (lamMin * (1 - γ) ^ 3 * T)) := by
            dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne']
        _ ≤ 2 * C * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) *
              Real.sqrt T)) := mul_le_mul (by linarith) hfrac (by positivity) (by positivity)
        _ ≤ 2 * C * mainRate := by
            rw [show 2 * C * (Real.log T / (lamMin ^ (3 / 2 : ℝ) * (1 - γ) ^ (5 / 2 : ℝ) *
                Real.sqrt T)) = 2 * C * ((1 / (1 - γ) ^ (5 / 2 : ℝ)) *
                (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) * 1) by ring]
            dsimp [mainRate]; gcongr
    exact h2.trans (hle_p3 (2 * C) (by positivity))
  have hterm_burn : (3 * C * α * σTilde * (Tbar + 1)) / (1 - γ) ≤
      249 * C * Real.sqrt (p + 3) * mainRate := by
    have hburn_le_T : (Tbar : ℝ) + 1 ≤ T := by exact_mod_cast Nat.succ_le_of_lt hTbar_lt
    have hsq : ((Tbar : ℝ) + 1) ^ 2 ≤ (83 : ℝ) ^ 2 * (p + 3) * (T / lamMin * L) := by
      have hpL : (0 : ℝ) ≤ (p + 3) * (T / lamMin * L) := by positivity
      calc ((Tbar : ℝ) + 1) ^ 2 = ((Tbar : ℝ) + 1) * ((Tbar : ℝ) + 1) := sq _
        _ ≤ T * (3416 * (2 * (p + 3)) * (1 / lamMin) * L) :=
            mul_le_mul hburn_le_T hburn (by positivity) (by positivity)
        _ = 6832 * ((p + 3) * (T / lamMin * L)) := by ring
        _ ≤ (83 : ℝ) ^ 2 * ((p + 3) * (T / lamMin * L)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpL
        _ = (83 : ℝ) ^ 2 * (p + 3) * (T / lamMin * L) := by ring
    have hburn_sqrt : (Tbar : ℝ) + 1 ≤
        83 * Real.sqrt (p + 3) * (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt L :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsq.trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hT_real_pos.le, Real.sq_sqrt hlamMin.le, Real.sq_sqrt hL0]; ring))
    exact ((by ring : (3 * C * α * σTilde * (Tbar + 1)) / (1 - γ) =
      (3 * C) * (α * σTilde * (Tbar + 1) / (1 - γ))) ▸ (mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hburn_sqrt (by positivity))
          h1γ.le).trans (hscale (83 * Real.sqrt (p + 3)) (by positivity)))
        (by positivity))).trans_eq (by ring)
  have hterm_cross : (3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt T) / (1 - γ) ≤
      3 * C * Real.sqrt (p + 3) * mainRate := by
    have heq : (3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt T) / (1 - γ) =
        3 * C * ((σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ 2) *
          (Real.log T / (lamMin * Real.sqrt T)) * 1) :=
      (by dsimp [α]; field_simp [hlamMin.ne', h1γ.ne', hT_real_pos.ne'] :
        (3 * C * α * σTilde * σTilde ^ (1 / (2 * p : ℝ)) * Real.sqrt T) / (1 - γ) =
          3 * C * (((σTilde * σTilde ^ (1 / (2 * p : ℝ))) / (1 - γ) ^ 2) *
            (Real.log T / lamMin * (Real.sqrt T / T)) * 1)).trans (by rw [hσ_mul, hT_div]; ring)
    have h1 : (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ 2) *
        (Real.log T / (lamMin * Real.sqrt T)) * 1 ≤ mainRate := by dsimp [mainRate]; gcongr
    exact (heq ▸ mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (hle_p3 (3 * C) (by positivity))
  have hterm_adv :
      (2 * α * C * σTilde * Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin))) / (1 - γ) ≤
      4 * C * Real.sqrt (p + 3) * mainRate := by
    have hdiv : 4 * (T : ℝ) * Real.log (8 / δ₁) / (3 * lamMin) ≤ 4 * (p + 3) * (T / lamMin) * L :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog8 (by positivity))
        (by positivity)).trans ((by ring : 4 * (T : ℝ) * (2 * (p + 3) * L) / (3 * lamMin) =
          (8 / 3 : ℝ) * (p + 3) * (T / lamMin) * L).trans_le (by gcongr; norm_num))
    have hsq_adv : Real.sqrt (4 * T * Real.log (8 / δ₁) / (3 * lamMin)) ≤
        (2 * Real.sqrt (p + 3)) * (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt L :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hdiv.trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hT_real_pos.le, Real.sq_sqrt hlamMin.le, Real.sq_sqrt hL0]; ring)⟩
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_adv (by positivity))
      h1γ.le).trans_eq (by ring) : _ ≤ (2 * C) * (α * σTilde * ((2 * Real.sqrt (p + 3)) *
        (Real.sqrt T / Real.sqrt lamMin) * Real.sqrt L) / (1 - γ))).trans
      ((mul_le_mul_of_nonneg_left (hscale (2 * Real.sqrt (p + 3)) (by positivity))
        (by positivity)).trans_eq (by ring))
  refine ⟨hα_pos, hα_le1, ?_⟩; simp only [add_div]
  rw [show (C * σBar / lamMin) * Real.sqrt ε / (1 - γ) =
    C * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) from by field_simp [hlamMin.ne', h1γ.ne']]
  exact (add_le_add (mul_le_mul_of_nonneg_right hcontr_pow hq0) (add_le_add
    (add_le_add hterm_noise1 hterm_noise2) (add_le_add (add_le_add (add_le_add hterm_burn
      hterm_cross) hterm_adv) le_rfl))).trans_eq (by dsimp [mainRate]; ring)

/-- Explicit-constant finite-time convergence theorem for `Robust Async-RAQ` (`Theorem 4`,
`icml2026_final-v2.tex:354-360`, `1464-1469`)
with step size $\alpha = \frac{\log T}{\lambda_{\min}(1-\gamma)T}$ and
$\delta_1 = \frac{\delta^2}{512 |S|^2 |A|^2 T^{2p + 3}}$. -/
theorem prob_robustAsyncRAQ_explicit
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
    (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (hlamMin : 0 < minVisitProb P μ hIrr)
    {R : S → A → ℝ} {Rbar σBar : ℝ} (hσBar : 0 ≤ σBar) (hR_bd : ∀ s a, |R s a| ≤ Rbar)
    (hσ_ge1 : 1 ≤ max Rbar σBar) {T p : ℕ} (hp : 1 ≤ p) {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 144) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hTbar_lt : guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε
      (δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
        (T : ℝ) ^ (2 * p + 3))) < T)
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
    (hcorr_meas : ∀ k < T, Measurable (corr k))
    (hIndep_corr : iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas)
    (hcorr_prob : ∀ k < T, Pmeas.real {ω | corr k ω = true} = ε)
    (hIndep_traj_rw : ∀ sa : S × A, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
      (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) :
    let σTilde := max Rbar σBar; let lamMin := minVisitProb P μ hIrr
    let δ₁ := δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
      (T : ℝ) ^ (2 * p + 3))
    let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
    let α := Real.log T / (lamMin * (1 - γ) * T)
    let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
      thresholdedReward Gtilde
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) k
    let Qstar := optQValue P R hγ₀ hγ₁
    Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
      (330 * trimmedMeanHuberConst * Real.sqrt (p + 3)) *
        (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
        Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) +
      trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  intro σTilde lamMin δ₁ Tbar α Gtilde Q Qstar
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hTbar_lt
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hlam1 := minVisitProb_le_one P μ hIrr; have h1γ := sub_pos.mpr hγ₁
  have hC1 := one_le_trimmedMeanHuberConst; have _hC0 : 0 ≤ trimmedMeanHuberConst := by linarith
  have hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ_ge1
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₁_le4 : δ₁ ≤ 1 / 4 := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := 2) (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card S))
      (one_le_pow₀ (n := 2) (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card A)))
      (one_le_pow₀ (n := 2 * p + 3) (Nat.one_le_cast.mpr hT_pos))
    dsimp [δ₁]; exact div_le_div₀ zero_le_one (by nlinarith) (by norm_num) (by linarith)
  have ⟨hT_5121, hlogT_ge1⟩ :=
    guardedBurnInTime_gt_of_lt hlamMin hlam1 hε0 hε1 hδ₁_pos hδ₁_le4 hTbar_lt
  have ⟨hlogL_ge1, hlog8_le, hburn⟩ := agnostic_guardedBurnInTime_add_one_le
    (Fintype.card_pos (α := S)) (Fintype.card_pos (α := A)) hT_5121 hp hlamMin hlam1 hε1 hδ0 hδ1
    rfl
  rw [← Fintype.card_prod] at hlogL_ge1 hlog8_le hburn
  have hguard := guardedBurnInTime_guard (cardSA := Fintype.card (S × A)) (T := T)
    hlamMin (by linarith : 18 * ε < 1 / 4) hδ₁_pos (hδ₁_le4.trans_lt (by norm_num))
  have halg := fun q (hq : 0 ≤ q) ↦ prob_robustAsyncRAQ_explicit_algebra
    (Fintype.card_pos (α := S × A)) hT_5121 hTbar_lt hlamMin hlam1 hγ₀ hγ₁ hσ_ge1 hδ0 hδ1
    (σBar := σBar) (ε := ε) hT_log hlogT_ge1 hlogL_ge1 hlog8_le hburn hq
  have halg0 := halg 0 le_rfl
  by_cases hσT : σTilde ≤ (T : ℝ) ^ p
  · have hδ₁_128 : δ₁ ≤ δ ^ 2 / (128 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
        (T : ℝ) ^ (2 * p + 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by gcongr; norm_num)
    refine (measureReal_mono ?_ (measure_ne_top Pmeas _)).trans
      (prob_robustAsyncRAQ_of_alpha hIrr hlamMin hσBar hR_bd hT_pos hp hσ_ge1 hσT halg0.1
        halg0.2.1 hγ₀ hγ₁ hε0 hδ0 hδ1 hδ₁_pos hδ₁_128 (burnInTime_le_guardedBurnInTime _ _ _ _ _)
        hguard hQ₀_meas hQ₀_bd htr hsNext hy_meas hIndep_step hlaw_step hy_eq
        hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw)
    intro ω hω hle; exact hω (hle.trans (halg ‖Q₀ ω - Qstar‖ (norm_nonneg _)).2.2)
  · have hTp_lt : (T : ℝ) ^ p < σTilde := not_le.mp hσT
    have hQstar : ‖Qstar‖ ≤ trimmedMeanHuberConst * σTilde / (1 - γ) :=
      (norm_optQValue_le P R hγ₀ hγ₁ fun s a ↦ (hR_bd s a).trans (le_max_left _ _)).trans
        (by gcongr; exact le_mul_of_one_le_left hσ_pos.le hC1)
    have hB0 : 0 ≤ 3 * trimmedMeanHuberConst * σTilde := by positivity
    have hdet_r : ∀ ω (k : ℕ), k < T → |thresholdedReward Gtilde
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) k| ≤
        3 * trimmedMeanHuberConst * σTilde := fun ω k hk ↦ by
      refine (abs_thresholdedReward_le (agnosticThreshold_nonneg Tbar p lamMin ε δ₁ k)).trans ?_
      by_cases hkbar : k ≤ Tbar
      · rw [agnosticThreshold_of_le p lamMin ε δ₁ hkbar]; exact hB0
      · have hk_le := (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk.le) p).trans
          hTp_lt.le
        exact (agnosticThreshold_le_of_guard (by linarith : ε < 1 / 2)
          ((log_ratio_le_of_guard_raq hε0 hlamMin hδ₁_pos (hδ₁_le4.trans_lt (by norm_num)) hguard
            (not_le.mp hkbar)).trans (by norm_num : (1 / 1280 : ℝ) ≤ 1))).trans (by gcongr)
    have hsqrt_T_pos := Real.sqrt_pos.mpr hT_real_pos
    have hsqrtT_le : Real.sqrt T ≤ σTilde ^ (1 / (2 * p : ℝ)) :=
      (show Real.sqrt T = ((T : ℝ) ^ p) ^ (1 / (2 * p : ℝ)) by
        rw [← Real.rpow_natCast (T : ℝ) p, ← Real.rpow_mul hT_real_pos.le, Real.sqrt_eq_rpow]
        congr 1; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (p : ℝ) ≠ 0)]) ▸
        Real.rpow_le_rpow (by positivity) hTp_lt.le (by positivity)
    have hσ_rate : σTilde ≤ σTilde ^ (1 + 1 / (2 * p : ℝ)) / Real.sqrt T := by
      rw [le_div_iff₀ hsqrt_T_pos, Real.rpow_add hσ_pos, Real.rpow_one]; gcongr
    have h1γ_le : (1 - γ) ^ (5 / 2 : ℝ) ≤ 1 - γ := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add h1γ, Real.rpow_one]
      exact mul_le_of_le_one_right h1γ.le (Real.rpow_le_one h1γ.le (by linarith) (by norm_num))
    have hp3 : 1 ≤ Real.sqrt ((p : ℝ) + 3) :=
      (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p] : (1 : ℝ) ≤ p + 3)).trans'
        (by simp)
    have hL1 : 1 ≤ Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) :=
      (Real.sqrt_le_sqrt hlogL_ge1).trans' (by simp)
    have hlam_r := Real.rpow_le_one hlamMin.le hlam1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h1 : σTilde / (1 - γ) ≤ (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
        (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) :=
      (div_le_div₀ (by positivity) hσ_rate (by positivity) h1γ_le).trans_eq (by ring) |>.trans
        (mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hsqrt_T_pos (by positivity)).mpr
          ((one_mul _).trans_le ((mul_le_of_le_one_left hsqrt_T_pos.le hlam_r).trans
            (le_mul_of_one_le_left hsqrt_T_pos.le hlogT_ge1)))) (by positivity))
    have hrhs_ge : 4 * trimmedMeanHuberConst * σTilde / (1 - γ) ≤
        (330 * trimmedMeanHuberConst * Real.sqrt (p + 3)) *
          (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) :=
      ((mul_le_mul ((by linarith : 4 * trimmedMeanHuberConst ≤ 330 * trimmedMeanHuberConst).trans
          (le_mul_of_one_le_right (by positivity) hp3))
        (h1.trans (le_mul_of_one_le_right (by positivity) hL1))
        (by positivity) (by positivity)).trans_eq (by ring)).trans_eq' (by ring)
    refine ((measureReal_mono (s₁ := _) (s₂ := ∅) ?_ (measure_ne_top Pmeas _)).trans_eq
      measureReal_empty).trans hδ0.le
    intro ω hω; apply hω
    have hQT := norm_asyncQIter_le_of_norm_init_le halg0.1.le halg0.2.1 hγ₀ hγ₁ hB0
      (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ thresholdedReward Gtilde
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (hQ₀_bd ω) T (hdet_r ω)
    have hdiff : ‖Q T ω - Qstar‖ ≤ 4 * trimmedMeanHuberConst * σTilde / (1 - γ) :=
      (norm_sub_le (Q T ω) Qstar).trans ((add_le_add hQT hQstar).trans_eq (by ring))
    linarith [show 0 ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ by positivity,
      show 0 ≤ trimmedMeanHuberConst * (σBar * Real.sqrt ε / (lamMin * (1 - γ))) by positivity]

/-- Universal-constant asymptotic finite-time convergence theorem for `Robust Async-RAQ`
(`Theorem 4`,
`icml2026_final-v2.tex:354-360`, `1464-1469`). -/
theorem prob_robustAsyncRAQ :
    ∀ (p : ℕ), 1 ≤ p → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
        [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty S]
        [Nonempty A] [DecidableEq S] [DecidableEq A] {Pmeas : Measure Ω}
        [IsProbabilityMeasure Pmeas] {ℱ : Filtration ℕ mΩ} {P : S → A → PMF S} {μ : S → PMF A}
        (hIrr : (behaviorStateMatrix P μ).IsIrreducible) {R : S → A → ℝ} {Rbar σBar : ℝ} {T : ℕ}
        {γ ε δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S}
        {y advR : ℕ → Ω → ℝ} {cleanR : ℕ → S × A → Ω → ℝ} {corr : ℕ → Ω → Bool}
        {Q₀ : Ω → S × A → ℝ},
        0 < minVisitProb P μ hIrr → 0 ≤ σBar → (∀ s a, |R s a| ≤ Rbar) → 1 ≤ max Rbar σBar →
        0 ≤ ε → ε ≤ 1 / 144 → 0 < δ → δ < 1 →
        guardedBurnInTime (Fintype.card (S × A)) T (minVisitProb P μ hIrr) ε
          (δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
            (T : ℝ) ^ (2 * p + 3))) < T →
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
        let δ₁ := δ ^ 2 / (512 * (Fintype.card S : ℝ) ^ 2 * (Fintype.card A : ℝ) ^ 2 *
          (T : ℝ) ^ (2 * p + 3))
        let Tbar := guardedBurnInTime (Fintype.card (S × A)) T lamMin ε δ₁
        let α := Real.log T / (lamMin * (1 - γ) * T)
        let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
        let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
          (fun m ↦ thresholdedReward Gtilde
            (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) k
        let Qstar := optQValue P R hγ₀ hγ₁
        Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
          C₁ * (σTilde ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
            (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
            Real.sqrt (Real.log (Fintype.card (S × A) * T / δ)) +
          C₂ * (σBar * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  intro p hp
  have hC : 1 ≤ trimmedMeanHuberConst := one_le_trimmedMeanHuberConst
  refine ⟨330 * trimmedMeanHuberConst * Real.sqrt (p + 3), trimmedMeanHuberConst,
    by positivity, by linarith, fun {Ω S A mΩ} _ _ _ _ _ _ _ _ _ _ {Pmeas} _ {ℱ P μ} hIrr
      {R Rbar σBar T γ ε δ} hγ₀ hγ₁ {tr sNext y advR cleanR corr Q₀} hlamMin hσBar hR_bd hσ_ge1
      hε0 hε1 hδ0 hδ1 hTbar_lt hT_log hQ₀_meas hQ₀_bd htr hsNext hy_meas hIndep_step hlaw_step
      hy_eq hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw ↦
    prob_robustAsyncRAQ_explicit hIrr hlamMin hσBar hR_bd hσ_ge1 hp hγ₀ hγ₁ hε0 hε1 hδ0 hδ1
      hTbar_lt hT_log hQ₀_meas hQ₀_bd htr hsNext hy_meas hIndep_step hlaw_step hy_eq hIndep_clean
      hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw⟩

end MainTheorem

/-! ### 2. Joint Product-Space Non-Vacuity Witness (`Theorem 4`) -/

section NonVacuity

private lemma indepFun_eval_fst_prod_prefix_snd
    {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] {T : ℕ} {μ₁ : Measure S₁}
    {μ₂ : Measure S₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (k : Fin T) :
    let P₁ : Measure (Fin T → S₁) := Measure.pi (fun _ : Fin T ↦ μ₁)
    let P₂ : Measure (Fin T → S₂) := Measure.pi (fun _ : Fin T ↦ μ₂)
    IndepFun (fun ω : (Fin T → S₁) × (Fin T → S₂) ↦ ω.1 k)
      (fun ω : (Fin T → S₁) × (Fin T → S₂) ↦ (fun i : {i : Fin T // i.1 < k.1} ↦ ω.1 i.1, ω.2))
      (P₁.prod P₂) := by
  intro P₁ P₂
  have hind₁ := ((iIndepFun_pi (μ := fun _ : Fin T ↦ μ₁)
      (fun _ ↦ measurable_id.aemeasurable)).indepFun_set {k} {i : Fin T | i.1 < k.1}
      (Set.disjoint_singleton_left.mpr (by simp)) (fun i ↦ measurable_pi_apply i)).comp
    (show Measurable (fun z : ∀ _ : ({k} : Set (Fin T)), S₁ ↦ z ⟨k, Set.mem_singleton k⟩)
      from measurable_pi_apply _) measurable_id
  let U : (Fin T → S₁) × (Fin T → S₂) → S₁ := fun ω ↦ ω.1 k
  let V : (Fin T → S₁) × (Fin T → S₂) → ({i : Fin T // i.1 < k.1} → S₁) × (Fin T → S₂) :=
    fun ω ↦ (fun i ↦ ω.1 i.1, ω.2)
  have hU : Measurable U := (measurable_pi_apply k).comp measurable_fst
  have hV : Measurable V := ((measurable_pi_iff.2 fun (i : {i : Fin T // i.1 < k.1}) ↦
    measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  rw [show (P₁.prod P₂) (U ⁻¹' A ∩ V ⁻¹' B) =
      P₁ ((fun ω₁ ↦ ω₁ k) ⁻¹' A) * (P₁.prod P₂) (V ⁻¹' B) by
    rw [Measure.prod_apply_symm ((hU hA).inter (hV hB)), Measure.prod_apply_symm (hV hB),
      show (fun ω₂ ↦ P₁ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (U ⁻¹' A ∩ V ⁻¹' B))) =
          fun ω₂ ↦ P₁ ((fun ω₁ ↦ ω₁ k) ⁻¹' A) * P₁ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' (V ⁻¹' B)) from
        funext fun ω₂ ↦ (indepFun_iff_measure_inter_preimage_eq_mul.mp hind₁) A
          ((fun r : {i : Fin T // i.1 < k.1} → S₁ ↦ (r, ω₂)) ⁻¹' B) hA
          (measurable_prodMk_right hB)]
    exact lintegral_const_mul _ (measurable_measure_prodMk_right (hV hB)),
    show U ⁻¹' A = ((fun ω₁ ↦ ω₁ k) ⁻¹' A) ×ˢ Set.univ from by ext ⟨ω₁, ω₂⟩; simp [U],
    Measure.prod_prod, measure_univ, mul_one]

private lemma iIndepFun_prod_snd
    {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] {T : ℕ} {μ₁ : Measure S₁}
    {μ₂ : Measure S₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let P₁ : Measure (Fin T → S₁) := Measure.pi (fun _ : Fin T ↦ μ₁)
    let P₂ : Measure (Fin T → S₂) := Measure.pi (fun _ : Fin T ↦ μ₂)
    iIndepFun (fun (k : Fin T) (ω : (Fin T → S₁) × (Fin T → S₂)) ↦ ω.2 k) (P₁.prod P₂) := by
  intro P₁ P₂
  refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
    ((measurable_pi_apply k).comp measurable_snd).aemeasurable).mpr ?_
  change Measure.map Prod.snd (P₁.prod P₂) = Measure.pi fun k : Fin T ↦
    Measure.map (fun ω : (Fin T → S₁) × (Fin T → S₂) ↦ ω.2 k) (P₁.prod P₂)
  rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact congr_arg Measure.pi (funext fun k ↦
    ((measurePreserving_eval (fun _ : Fin T ↦ μ₂) k).comp measurePreserving_snd).map_eq.symm)

/-- Concrete joint non-vacuity witness instantiating `prob_robustAsyncRAQ` on the two-state MDP
`exists_nondegenerate_mdp_behavior_chain` and a genuine `Measure.pi` probability space with
Rademacher clean reward noise, Bernoulli `ε = 1 / 200` Huber corruption, `p = 2`, and horizon
`T = 10^7`. -/
theorem nonVacuity_prob_robustAsyncRAQ :
    ∃ (C₁ C₂ : ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (Pmeas : Measure Ω)
      (_ : IsProbabilityMeasure Pmeas) (ℱ : Filtration ℕ mΩ)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
      (tr : ℕ → Ω → Fin 2 × Fin 2) (sNext : ℕ → Ω → Fin 2) (y advR : ℕ → Ω → ℝ)
      (cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ) (corr : ℕ → Ω → Bool)
      (Q₀ : Ω → Fin 2 × Fin 2 → ℝ), 0 < C₁ ∧ 0 < C₂ ∧ (behaviorStateMatrix P μ).IsAperiodic ∧
      let p : ℕ := 2; let T : ℕ := 10000000; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200
      let δ : ℝ := 1 / 2; let lamMin := minVisitProb P μ hIrr
      let δ₁ : ℝ := δ ^ 2 / (512 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))
      let Tbar := guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin ε δ₁
      let α := Real.log T / (lamMin * (1 - γ) * T)
      let Gtilde := agnosticThreshold Tbar p lamMin ε δ₁
      let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦
        thresholdedReward Gtilde
          (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m) (Q₀ ω) k
      let Qstar := optQValue P R (by norm_num : (0 : ℝ) ≤ γ) (by norm_num : γ < 1)
      0 < lamMin ∧ (∀ s a, |R s a| ≤ (1 : ℝ)) ∧ (1 : ℝ) ≤ max (1 : ℝ) 1 ∧
      Tbar < T ∧ Real.log T / (lamMin * (1 - γ)) < T ∧ 0 < α ∧ α < 1 ∧
      Measurable[ℱ 0] Q₀ ∧
      (∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ)) ∧
      (∀ k < T, Measurable[ℱ (k + 1)] (tr k)) ∧
      (∀ k < T, Measurable[ℱ (k + 1)] (sNext k)) ∧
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
      (∀ k < T, Measurable (corr k)) ∧
      iIndepFun (fun k : Fin T ↦ corr k.1) Pmeas ∧
      (∀ k < T, Pmeas.real {ω | corr k ω = true} = ε) ∧
      (∀ sa : Fin 2 × Fin 2, IndepFun (fun ω (k : Fin T) ↦ tr k.1 ω)
        (fun ω (k : Fin T) ↦ (cleanR k.1 sa ω, corr k.1 ω)) Pmeas) ∧
      Pmeas.real {ω | ¬ (‖Q T ω - Qstar‖ ≤ (1 / (T : ℝ)) * ‖Q₀ ω - Qstar‖ +
        C₁ * ((1 : ℝ) ^ (1 + 1 / (2 * p : ℝ)) / (1 - γ) ^ (5 / 2 : ℝ)) *
          (Real.log T / (lamMin ^ (3 / 2 : ℝ) * Real.sqrt T)) *
          Real.sqrt (Real.log (Fintype.card (Fin 2 × Fin 2) * T / δ)) +
        C₂ * (1 * Real.sqrt ε / (lamMin * (1 - γ))))} ≤ δ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hMain⟩ := prob_robustAsyncRAQ 2 (by norm_num)
  obtain ⟨P, μ, R, hIrr, _, hAp, _, hR, hmin⟩ := exists_nondegenerate_mdp_behavior_chain
  let p : ℕ := 2; let T : ℕ := 10000000; let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 200
  let δ : ℝ := 1 / 2; let lamMin := minVisitProb P μ hIrr
  let δ₁ : ℝ := δ ^ 2 / (512 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
    (Fintype.card (Fin 2) : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))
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
    rw [show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 by norm_num]
    have h1 : Real.log (8 / δ₁) ≤ 186 := by
      simpa using hlog_pow (8 / δ₁) 186 (by norm_num [δ₁, δ, T, p]) (by norm_num [δ₁, δ, T, p])
    have h2 : Real.log (8 * 4 * T / δ₁) ≤ 215 := by
      simpa using
        hlog_pow (8 * 4 * T / δ₁) 215 (by norm_num [δ₁, δ, T, p]) (by norm_num [δ₁, δ, T, p])
    exact max_lt
      (hceil_lt _ ((104 / (3 * (1 / 4 : ℝ))) * 215) (mul_nonneg (by norm_num)
        (Real.log_nonneg (by norm_num [δ₁, δ, T, p]))) (by gcongr) (by norm_num [T]))
      (hceil_lt _ (320 * 186 / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * ε))) (div_nonneg
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num [δ₁, δ, T, p]))) (by norm_num [ε]))
        (by gcongr) (by norm_num [ε, T]))
  have hT_log : Real.log T / (lamMin * (1 - γ)) < T := by
    have h1 : Real.log T ≤ 24 := by simpa using hlog_pow T 24 (by norm_num [T]) (by norm_num [T])
    dsimp [lamMin]; rw [hmin]
    exact (div_le_div_of_nonneg_right h1 (by norm_num [γ])).trans_lt (by norm_num [γ, T])
  have hα₀ : 0 < α := by
    have := Real.log_pos (by norm_num [T] : (1 : ℝ) < T); dsimp [α, lamMin]; rw [hmin]; positivity
  have hα₁ : α < 1 := by
    dsimp [α]; rw [div_lt_one (by dsimp [lamMin]; rw [hmin]; norm_num [γ, T])]
    linarith [(div_lt_iff₀ (by dsimp [lamMin]; rw [hmin]; norm_num [γ])).mp hT_log]
  let S₁ := (Fin 2 × Fin 2) × Fin 2; let S₂ := Bool × Bool
  let stepPMF : PMF S₁ := PMF.ofFintype
    (fun z : S₁ ↦ ENNReal.ofReal (stateActionVisitProb P μ hIrr z.1) * P z.1.1 z.1.2 z.2) (by
      rw [Fintype.sum_prod_type]; simp_rw [fun sa : Fin 2 × Fin 2 ↦ show ∑ s' : Fin 2,
          ENNReal.ofReal (stateActionVisitProb P μ hIrr sa) * P sa.1 sa.2 s' =
          ENNReal.ofReal (stateActionVisitProb P μ hIrr sa) by
        rw [← Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional (Fin 2))
          (P sa.1 sa.2), PMF.tsum_coe, mul_one]]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun sa _ ↦ (stateActionVisitProb_mem_Icc_raq hIrr sa).1),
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
  have hprob_Pmeas : IsProbabilityMeasure Pmeas := inferInstance
  let obs (m : ℕ) (ω : Ω) : ({i : Fin T // i.1 < m} → S₁) × (Fin T → S₂) := (fun i ↦ ω.1 i.1, ω.2)
  have hobs_meas (m) : Measurable (obs m) := ((measurable_pi_iff.2 fun
    (i : {i : Fin T // i.1 < m}) ↦ measurable_pi_apply i.1).comp measurable_fst).prodMk
    measurable_snd
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun m ↦ MeasurableSpace.comap (obs m) inferInstance
      mono' := fun m n hmn ↦ by
        let φ : ({i : Fin T // i.1 < n} → S₁) × (Fin T → S₂) →
            ({i : Fin T // i.1 < m} → S₁) × (Fin T → S₂) :=
          fun q ↦ (fun i ↦ q.1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩, q.2)
        have hφ : Measurable φ := ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).comp
          measurable_fst).prodMk measurable_snd
        change MeasurableSpace.comap (φ ∘ obs n) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ.comap_le
      le' := fun m ↦ (hobs_meas m).comap_le }
  have hobs_F (m) : Measurable[ℱ m] (obs m) := Measurable.of_comap_le (m₁ := ℱ m) le_rfl
  let f_rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let advR : ℕ → Ω → ℝ := fun k _ ↦ 1000 * (k : ℝ) + 1
  let Q₀ : Ω → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ 0
  let tr : ℕ → Ω → Fin 2 × Fin 2 := fun k ω ↦ if hk : k < T then (ω.1 ⟨k, hk⟩).1 else (0, 0)
  let sNext : ℕ → Ω → Fin 2 := fun k ω ↦ if hk : k < T then (ω.1 ⟨k, hk⟩).2 else 0
  let corr : ℕ → Ω → Bool := fun k ω ↦ if hk : k < T then (ω.2 ⟨k, hk⟩).2 else false
  let cleanR : ℕ → Fin 2 × Fin 2 → Ω → ℝ := fun k sa ω ↦
    R sa.1 sa.2 + if hk : k < T then f_rad (ω.2 ⟨k, hk⟩).1 else 0
  let y : ℕ → Ω → ℝ := fun k ω ↦ if corr k ω then advR k ω else cleanR k (tr k ω) ω
  have hω1_m (k) (hk : k < T) : Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω.1 ⟨k, hk⟩) :=
    (measurable_pi_apply (⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ : {i : Fin T // i.1 < k + 1})).comp
      (measurable_fst.comp (hobs_F (k + 1)))
  have htr_m : ∀ k < T, Measurable[ℱ (k + 1)] (tr k) := fun k hk ↦
    (show tr k = fun ω : Ω ↦ (ω.1 ⟨k, hk⟩).1 from funext fun ω ↦ by simp [tr, hk]) ▸
      measurable_fst.comp (hω1_m k hk)
  have hs_m : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k) := fun k hk ↦
    (show sNext k = fun ω : Ω ↦ (ω.1 ⟨k, hk⟩).2 from funext fun ω ↦ by simp [sNext, hk]) ▸
      measurable_snd.comp (hω1_m k hk)
  have hω2_m (m) (j : Fin T) : Measurable[ℱ m] (fun ω : Ω ↦ ω.2 j) :=
    ((measurable_pi_apply j).comp (measurable_snd (α := {i : Fin T // i.1 < m} → S₁))).comp
      (hobs_F m)
  have hcorr_m : ∀ k < T, Measurable[ℱ (k + 1)] (corr k) := fun k hk ↦
    (show corr k = fun ω : Ω ↦ (ω.2 ⟨k, hk⟩).2 from funext fun ω ↦ by simp [corr, hk]) ▸
      measurable_snd.comp (hω2_m (k + 1) ⟨k, hk⟩)
  have hy_m : ∀ k < T, Measurable[ℱ (k + 1)] (y k) := fun k hk ↦
    Measurable.ite ((hcorr_m k hk) (measurableSet_singleton true)) measurable_const (by
      rw [show (fun ω ↦ cleanR k (tr k ω) ω) = fun ω ↦
          R (tr k ω).1 (tr k ω).2 + f_rad (ω.2 ⟨k, hk⟩).1 from funext fun ω ↦ by simp [cleanR, hk]]
      exact ((measurable_of_finite (fun sa : Fin 2 × Fin 2 ↦ R sa.1 sa.2)).comp
        (htr_m k hk)).add ((measurable_of_finite f_rad).comp
          (measurable_fst.comp (hω2_m (k + 1) ⟨k, hk⟩))))
  have hmp1 (k : Fin T) : MeasurePreserving (fun ω : Ω ↦ ω.1 k) Pmeas μ₁ :=
    (measurePreserving_eval (fun _ : Fin T ↦ μ₁) k).comp measurePreserving_fst
  have hmp2 (k : Fin T) : MeasurePreserving (fun ω : Ω ↦ ω.2 k) Pmeas μ₂ :=
    (measurePreserving_eval (fun _ : Fin T ↦ μ₂) k).comp measurePreserving_snd
  have hpi2 : iIndepFun (fun (k : Fin T) (ω : Ω) ↦ ω.2 k) Pmeas := iIndepFun_prod_snd
  have hQ₀_meas : Measurable[ℱ 0] Q₀ := measurable_const
  have hQ₀_bd : ∀ ω, ‖Q₀ ω‖ ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ) := fun _ ↦ by
    have := one_le_trimmedMeanHuberConst
    simpa [Q₀] using (by norm_num [γ]; positivity :
      (0 : ℝ) ≤ 3 * trimmedMeanHuberConst * max (1 : ℝ) 1 / (1 - γ))
  have hIndep_step : ∀ k < T, Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω))
      inferInstance) (ℱ k) Pmeas := fun k hk ↦ by
    rw [show (fun ω : Ω ↦ (tr k ω, sNext k ω)) = fun ω : Ω ↦ ω.1 ⟨k, hk⟩ from funext fun ω ↦ by
      simp [tr, sNext, hk]]
    exact indepFun_eval_fst_prod_prefix_snd ⟨k, hk⟩
  have hlaw_step : ∀ k < T, ∀ sa : Fin 2 × Fin 2, ∀ s' : Fin 2, Pmeas.real {ω | tr k ω = sa ∧
      sNext k ω = s'} = stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal :=
    fun k hk sa s' ↦ by
      rw [show {ω : Ω | tr k ω = sa ∧ sNext k ω = s'} = (fun ω : Ω ↦ ω.1 ⟨k, hk⟩) ⁻¹' {(sa, s')}
        from by ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, tr,
          sNext, hk, ↓reduceDIte]; exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2,
          fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩, measureReal_def,
        (hmp1 ⟨k, hk⟩).measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
      simp [μ₁, stepPMF, ENNReal.toReal_ofReal (stateActionVisitProb_mem_Icc_raq hIrr sa).1]
  have hy_eq : ∀ k < T, ∀ ω, y k ω = if corr k ω then advR k ω else cleanR k (tr k ω) ω :=
    fun _ _ _ ↦ rfl
  have hIndep_clean : ∀ sa : Fin 2 × Fin 2, iIndepFun (fun k : Fin T ↦ cleanR k.1 sa) Pmeas :=
    fun sa ↦ by
      convert hpi2.comp (fun _ (z : S₂) ↦ R sa.1 sa.2 + f_rad z.1)
        (fun _ ↦ measurable_of_finite _) using 2 with k ω; simp [cleanR, k.isLt]; rfl
  have hident : ∀ k < T, ∀ sa : Fin 2 × Fin 2,
      IdentDistrib (cleanR k sa) (cleanR 0 sa) Pmeas Pmeas := fun k hk sa ↦ by
    have hid : IdentDistrib (fun ω ↦ ω.2 ⟨k, hk⟩) (fun ω ↦ ω.2 ⟨0, hT_pos⟩) Pmeas Pmeas :=
      ⟨(hmp2 ⟨k, hk⟩).measurable.aemeasurable, (hmp2 ⟨0, hT_pos⟩).measurable.aemeasurable,
        (hmp2 ⟨k, hk⟩).map_eq.trans (hmp2 ⟨0, hT_pos⟩).map_eq.symm⟩
    convert hid.comp (measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 + f_rad z.1))
      using 1 <;> ext ω <;> simp [cleanR, hk, hT_pos]
  have hL2 : ∀ k < T, ∀ sa : Fin 2 × Fin 2, MemLp (cleanR k sa) 2 Pmeas := fun k hk sa ↦
    MemLp.of_bound (((measurable_of_finite (fun z : S₂ ↦ R sa.1 sa.2 +
      f_rad z.1)).comp (hmp2 ⟨k, hk⟩).measurable).aestronglyMeasurable.congr
      (ae_of_all _ fun ω ↦ by simp [cleanR, hk])) 2 (ae_of_all _ fun ω ↦ by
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
      have hintg : Integrable (fun ω : Ω ↦ f_rad (ω.2 ⟨k, hk⟩).1) Pmeas :=
        Integrable.of_bound ((measurable_of_finite f_rad).comp
          hmp_f.measurable).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]; cases (ω.2 ⟨k, hk⟩).1 <;> norm_num [f_rad])
      simp_rw [show ∀ ω, cleanR k sa ω = R sa.1 sa.2 + f_rad (ω.2 ⟨k, hk⟩).1 from fun ω ↦ by
        simp [cleanR, hk]]
      rw [integral_add (integrable_const _) hintg, integral_const, smul_eq_mul, probReal_univ,
        one_mul, hint0, add_zero]
  have hvar : ∀ k < T, ∀ sa : Fin 2 × Fin 2,
      ∫ ω, (cleanR k sa ω - R sa.1 sa.2) ^ 2 ∂Pmeas ≤ (1 : ℝ) ^ 2 := fun k hk sa ↦ by
    rw [show (fun ω ↦ (cleanR k sa ω - R sa.1 sa.2) ^ 2) = fun _ ↦ (1 : ℝ) from funext fun ω ↦
      by simp [cleanR, f_rad, hk], integral_const, smul_eq_mul, probReal_univ, one_mul]; norm_num
  have hcorr_meas : ∀ k < T, Measurable (corr k) := fun k hk ↦
    (hcorr_m k hk).mono (ℱ.le (k + 1)) le_rfl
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
    convert indepFun_prod (μ := P₁) (ν := P₂)
      (measurable_pi_iff.2 fun k ↦ measurable_fst.comp (measurable_pi_apply k))
      (measurable_pi_iff.2 fun k ↦ ((measurable_of_finite (fun z : S₂ ↦
        R sa.1 sa.2 + f_rad z.1)).comp (measurable_pi_apply k)).prodMk
          (measurable_snd.comp (measurable_pi_apply k)))
      using 1 <;> ext ω k <;> simp [tr, cleanR, corr, k.isLt]
  have hbound := hMain (mΩ := inferInstance) (Pmeas := Pmeas) (ℱ := ℱ) hIrr (R := R) (Rbar := 1)
    (σBar := 1) (T := T) (γ := γ) (ε := ε) (δ := δ) (by norm_num [γ]) (by norm_num [γ]) (tr := tr)
    (sNext := sNext) (y := y) (advR := advR) (cleanR := cleanR) (corr := corr) (Q₀ := Q₀) hlam_pos
    (by norm_num) hR (by norm_num) (by norm_num [ε]) (by norm_num [ε]) (by norm_num [δ])
    (by norm_num [δ]) hTbar_lt hT_log hQ₀_meas hQ₀_bd htr_m hs_m hy_m hIndep_step hlaw_step hy_eq
    hIndep_clean hident hL2 hmean hvar hcorr_meas hIndep_corr hcorr_prob hIndep_traj_rw
  rw [show max (1 : ℝ) 1 = 1 from max_self 1] at hbound
  exact ⟨C₁, C₂, Ω, inferInstance, Pmeas, hprob_Pmeas, ℱ, P, μ, R, hIrr, tr, sNext, y, advR,
    cleanR, corr, Q₀, hC₁, hC₂, hAp, hlam_pos, hR, by norm_num, hTbar_lt, hT_log, hα₀, hα₁,
    hQ₀_meas, hQ₀_bd, htr_m, hs_m, hy_m, hIndep_step, hlaw_step, hy_eq, hIndep_clean, hident, hL2,
    hmean, hvar, hcorr_meas, hIndep_corr, hcorr_prob, hIndep_traj_rw, hbound⟩

end NonVacuity

end Papers.arxiv_2509_08933

end
end
