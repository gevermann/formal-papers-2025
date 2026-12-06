module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2502_05744.Convergence
public import Papers.arxiv_2502_05744.InductiveProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effectiveness of DISCD, Semantic Bayes Risk, and Table I Verification

This module formalizes Sections III.E ("Effectiveness of Proposed Framework"), III.F ("Analysis of
Semantic Uncertainty and Task Success"), and IV ("Experiment Results", Table I) of Ahmet Faruk Saz,
Siheng Xiong, and Faramarz Fekri, *"DISCD: Distributed Lossy Semantic Communication for Logical
Deduction of Hypothesis"* (`arXiv:2502.05744v1`), under standard Lean axioms.

## Main declarations

* `IsMoreDiscriminativeLikelihood`, `isMoreDiscriminativeLikelihood_of_ge_of_le`,
  `constituentGammaLikelihood_const_isMoreDiscriminative`,
  `constituentGammaLikelihood_linear_isMoreDiscriminative`: The likelihood-ratio discrimination
  criterion from the proof of Theorem 4 and its direct inhabitation on eq. (17)
  `constituentGammaLikelihood` whenever DISCD accumulates at least as many confirming observations
  as random selection.
* `posteriorErrorOdds_cont_le_rand`, `minimalConstituentPosterior_cont_ge_rand`,
  `pacBoundSum_cont_le_rand`, `minimalConstituentPosterior_power_cont_ge_rand`,
  `confirmation_max_ge_random_pointwise`, `confirmation_max_ge_uniform_average`: Theorem 4(a)–(b)
  proved under likelihood discrimination, confirming sample-size dominance, and constituent
  confirmation maximization.
* `errata_thm4_sentence_confirmation_counterexample`: Concrete counterexample on the normalized
  eq. (16) Gamma prior `constituentGammaPrior 1 3` ($K = 3, c = 1, B = 1$) with strictly contingent
  candidate messages demonstrating that maximizing sentence confirmation $P(m)$ violates both
  Theorem 4(a) and Theorem 4(b), both pointwise and in expectation under uniform random selection.
* `expectedLoss`, `zeroOneLoss`, `constituentBayesRisk`, `expectedLoss_pmf_zeroOne_eq_contInfo`,
  `expectedLoss_cont_le_rand`, `constituentBayesRisk_cont_le_rand`,
  `constituentBayesRisk_le_of_mlrp`, `constituentBayesRisk_gamma_linear_cont_le_rand_of_mono`,
  `constituentBayesRisk_uniform_cont_le_rand_of_mono`,
  `errata_sec3f_nonuniform_metric_counterexample`,
  `tendsto_constituentBayesRisk_atTop_zero`,
  `tendsto_constituentBayesRisk_gamma_linear_atTop_zero`: Semantic uncertainty and Bayes risk
  dominance (for uniform non-minimal loss under `IsMoreDiscriminativeLikelihood`, for general
  monotone losses under MLRP / eq. (17) linear Gamma likelihood / uniform sampling, and with a
  counterexample for non-uniform metrics under bare `IsMoreDiscriminativeLikelihood`) and
  convergence to $0$.
* `table1_discd1_lt_random1`, `table1_discd2_lt_random2`, `table1_discd1_avg_saving`,
  `table1_discd2_avg_saving`: Arithmetic verification of Section IV, Table I.

## Source correspondence

* Section III.E, Theorem 4 and Equations (20)–(22):
  `IsMoreDiscriminativeLikelihood`, `constituentGammaLikelihood_const_isMoreDiscriminative`,
  `constituentGammaLikelihood_linear_isMoreDiscriminative`,
  `minimalConstituentPosterior_cont_ge_rand`, `posteriorErrorOdds_cont_le_rand`,
  `confirmation_max_ge_random_pointwise`, `confirmation_max_ge_uniform_average`.
* Section III.F, Bayes Risk Analysis: `expectedLoss`, `constituentBayesRisk`,
  `expectedLoss_pmf_zeroOne_eq_contInfo`, `expectedLoss_cont_le_rand`,
  `constituentBayesRisk_cont_le_rand`, `constituentBayesRisk_le_of_mlrp`,
  `constituentBayesRisk_gamma_linear_cont_le_rand_of_mono`,
  `constituentBayesRisk_uniform_cont_le_rand_of_mono`,
  `errata_sec3f_nonuniform_metric_counterexample`,
  `tendsto_constituentBayesRisk_atTop_zero`,
  `tendsto_constituentBayesRisk_gamma_linear_atTop_zero`.
* Section IV, Table I: `table1_discd1_lt_random1`,
  `table1_discd2_lt_random2`, `table1_discd1_avg_saving`, `table1_discd2_avg_saving`.
-/

public section

namespace Papers.arxiv_2502_05744

open scoped BigOperators

/-! ### Section III.E: Effectiveness of the DISCD Framework (Theorem 4) -/

/-- A likelihood function `likCont` is more discriminative around the minimal constituent $C^c$ than
`likRand` if both assign positive likelihood to $C^c$, non-negative likelihoods to wider
constituents $C^{c+i}$, and `likCont` has smaller or equal relative likelihood ratios
$\frac{P(e \mid C^{c+i})}{P(e \mid C^c)}$ for all $1 \le i \le K - c$. -/
@[nolint defsWithUnderscore]
def IsMoreDiscriminativeLikelihood (likCont likRand : ℕ → ℝ) (K c : ℕ) : Prop :=
  0 < likCont c ∧ 0 < likRand c ∧
    ∀ i ∈ Finset.Icc 1 (K - c),
      0 ≤ likCont (c + i) ∧ 0 ≤ likRand (c + i) ∧
        likCont (c + i) / likCont c ≤ likRand (c + i) / likRand c

/-- Sufficient condition for likelihood discrimination: if $e_{j, \mathrm{cont}}$ increases the
likelihood of $C^c$ and decreases the likelihood of all wider constituents $C^{c+i}$, then
`IsMoreDiscriminativeLikelihood` holds. -/
theorem isMoreDiscriminativeLikelihood_of_ge_of_le {likCont likRand : ℕ → ℝ} {K c : ℕ}
    (hrand_c : 0 < likRand c) (hc_ge : likRand c ≤ likCont c)
    (hnonneg : ∀ i ∈ Finset.Icc 1 (K - c), 0 ≤ likCont (c + i))
    (hi_le : ∀ i ∈ Finset.Icc 1 (K - c), likCont (c + i) ≤ likRand (c + i)) :
    IsMoreDiscriminativeLikelihood likCont likRand K c := by
  have hcont_c : 0 < likCont c := lt_of_lt_of_le hrand_c hc_ge
  refine ⟨hcont_c, hrand_c, fun i hi => ?_⟩
  have hci_nonneg : 0 ≤ likCont (c + i) := hnonneg i hi
  have hci_le : likCont (c + i) ≤ likRand (c + i) := hi_le i hi
  refine ⟨hci_nonneg, le_trans hci_nonneg hci_le, ?_⟩
  exact div_le_div₀ (le_trans hci_nonneg hci_le) hci_le hrand_c hc_ge

private theorem prod_range_le_of_le_of_le_one {a b : ℕ} {f : ℕ → ℝ} (hab : a ≤ b)
    (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1) :
    ∏ k ∈ Finset.range b, f k ≤ ∏ k ∈ Finset.range a, f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.prod_range_succ]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (a + d), f k :=
      Finset.prod_nonneg fun k _ ↦ h0 k
    exact le_trans (mul_le_of_le_one_right hprod_nonneg (h1 (a + d))) (ih (Nat.le_add_right a d))

/-- Direct inhabitation of `IsMoreDiscriminativeLikelihood` on the eq. (17) Gamma likelihood with
constant prior strength $\lambda > 0$: whenever DISCD collects at least as many confirming
observations of each observed attributive constituent (`∀ z, lRand z ≤ lCont z`), its eq. (17)
Gamma likelihood is strictly more discriminative (or equal). -/
theorem constituentGammaLikelihood_const_isMoreDiscriminative {K c : ℕ} {lam : ℝ}
    (lCont lRand : Fin c → ℕ) (hc : 1 ≤ c) (hlam : 0 < lam)
    (hle : ∀ z : Fin c, lRand z ≤ lCont z) :
    IsMoreDiscriminativeLikelihood
      (constituentGammaLikelihood (fun _ ↦ lam) c lCont)
      (constituentGammaLikelihood (fun _ ↦ lam) c lRand) K c := by
  refine ⟨constituentGammaLikelihood_pos lCont hc hlam,
    constituentGammaLikelihood_pos lRand hc hlam, fun i _ ↦ ?_⟩
  have hci : 1 ≤ c + i := Nat.le_add_right_of_le hc
  refine ⟨le_of_lt (constituentGammaLikelihood_pos lCont hci hlam),
    le_of_lt (constituentGammaLikelihood_pos lRand hci hlam), ?_⟩
  rw [constituentGammaLikelihood_ratio_const_eq lCont hc hlam,
    constituentGammaLikelihood_ratio_const_eq lRand hc hlam]
  have hfactor_nonneg : ∀ k : ℕ,
      0 ≤ ((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ)) := fun k ↦ by
    positivity
  have hfactor_le_one : ∀ k : ℕ,
      ((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ)) ≤ 1 := fun k ↦ by
    have hden_pos : 0 < (k : ℝ) + lam / (c : ℝ) := by positivity
    rw [div_le_one hden_pos]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hci_le : (c : ℝ) ≤ ((c + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right c i
    have hdiv : lam / ((c + i : ℕ) : ℝ) ≤ lam / (c : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hlam) hc_pos hci_le
    linarith
  have hsub : ∀ z : Fin c,
      ∏ k ∈ Finset.range (lCont z),
        (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) ≤
      ∏ k ∈ Finset.range (lRand z),
        (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) := fun z ↦
    prod_range_le_of_le_of_le_one (hle z) hfactor_nonneg hfactor_le_one
  clear hle
  have hprod : ∀ s : Finset (Fin c),
      ∏ z ∈ s, ∏ k ∈ Finset.range (lCont z),
        (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) ≤
      ∏ z ∈ s, ∏ k ∈ Finset.range (lRand z),
        (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : 0 ≤ ∏ k ∈ Finset.range (lCont a),
          (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) :=
        Finset.prod_nonneg fun k _ ↦ hfactor_nonneg k
      have h2 : 0 ≤ ∏ z ∈ s, ∏ k ∈ Finset.range (lCont z),
          (((k : ℝ) + lam / ((c + i : ℕ) : ℝ)) / ((k : ℝ) + lam / (c : ℝ))) :=
        Finset.prod_nonneg fun z _ ↦ Finset.prod_nonneg fun k _ ↦ hfactor_nonneg k
      exact mul_le_mul (hsub a) ih h2 (le_trans h1 (hsub a))
  exact hprod Finset.univ

/-- Direct inhabitation of `IsMoreDiscriminativeLikelihood` on the eq. (17) Gamma likelihood with
Hintikka's linear prior strength $\lambda(w) = \lambda_0 w$ ($\lambda_0 > 0$): whenever DISCD
collects at least as many total observations ($\sum_z l_{\mathrm{rand}, z} \le \sum_z
l_{\mathrm{cont}, z}$), its eq. (17) Gamma likelihood is more discriminative. -/
theorem constituentGammaLikelihood_linear_isMoreDiscriminative {K c : ℕ} {lam₀ : ℝ}
    (lCont lRand : Fin c → ℕ) (hc : 1 ≤ c) (hlam₀ : 0 < lam₀)
    (hle : ∑ z : Fin c, lRand z ≤ ∑ z : Fin c, lCont z) :
    IsMoreDiscriminativeLikelihood
      (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lCont)
      (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lRand) K c := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  refine ⟨constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ)) lCont hc
      (mul_pos hlam₀ hc_pos),
    constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ)) lRand hc
      (mul_pos hlam₀ hc_pos), fun i _ ↦ ?_⟩
  have hci : 1 ≤ c + i := Nat.le_add_right_of_le hc
  have hci_pos : (0 : ℝ) < ((c + i : ℕ) : ℝ) := by positivity
  refine ⟨le_of_lt (constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ)) lCont hci
      (mul_pos hlam₀ hci_pos)),
    le_of_lt (constituentGammaLikelihood_pos (lam := fun w ↦ lam₀ * (w : ℝ)) lRand hci
      (mul_pos hlam₀ hci_pos)), ?_⟩
  rw [constituentGammaLikelihood_ratio_linear_eq lCont hc hlam₀,
    constituentGammaLikelihood_ratio_linear_eq lRand hc hlam₀]
  refine prod_range_le_of_le_of_le_one hle (fun m ↦ by positivity) (fun m ↦ ?_)
  have hden_pos : 0 < (m : ℝ) + lam₀ * ((c + i : ℕ) : ℝ) := by positivity
  rw [div_le_one hden_pos]
  have hci_le : (c : ℝ) ≤ ((c + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right c i
  nlinarith

/-- Under a more discriminative likelihood `likCont`, the DISCD posterior error odds are at most
the random-selection posterior error odds
($\epsilon'_{\mathrm{cont}} \le \epsilon'_{\mathrm{rand}}$). -/
theorem posteriorErrorOdds_cont_le_rand {prior likCont likRand : ℕ → ℝ} {K c : ℕ}
    (hprior_nonneg : ∀ w, 0 ≤ prior w)
    (hdisc : IsMoreDiscriminativeLikelihood likCont likRand K c) :
    posteriorErrorOdds prior likCont K c ≤ posteriorErrorOdds prior likRand K c := by
  rw [posteriorErrorOdds_def, posteriorErrorOdds_def]
  refine Finset.sum_le_sum (fun i hi => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_div_mul_comm, mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_left (hdisc.2.2 i hi).2.2
    (div_nonneg (hprior_nonneg (c + i)) (hprior_nonneg c))

/-- Under a more discriminative likelihood `likCont`, the posterior confirmation of the minimal
constituent $C^c$ under DISCD is at least that under random selection:
$c(C^c, e_{j, \mathrm{cont}}) \ge c(C^c, e_{j, \mathrm{rand}})$. -/
theorem minimalConstituentPosterior_cont_ge_rand {prior likCont likRand : ℕ → ℝ} {K c : ℕ}
    (hc : c ≤ K) (hprior_nonneg : ∀ w, 0 ≤ prior w) (hprior_c : 0 < prior c)
    (hdisc : IsMoreDiscriminativeLikelihood likCont likRand K c) :
    minimalConstituentPosterior prior likRand K c ≤
      minimalConstituentPosterior prior likCont K c := by
  rw [minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hc
      (ne_of_gt hprior_c) (ne_of_gt hdisc.2.1),
    minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hc
      (ne_of_gt hprior_c) (ne_of_gt hdisc.1)]
  have hE_cont_nonneg : 0 ≤ posteriorErrorOdds prior likCont K c := by
    rw [posteriorErrorOdds_def]
    refine Finset.sum_nonneg (fun i hi => ?_)
    exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (hprior_nonneg _) (hdisc.2.2 i hi).1)
        (mul_nonneg (hprior_nonneg _) (le_of_lt hdisc.1)))
  have hodds : posteriorErrorOdds prior likCont K c ≤ posteriorErrorOdds prior likRand K c :=
    posteriorErrorOdds_cont_le_rand hprior_nonneg hdisc
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- When DISCD accumulates at least as many confirming observations $l_{\mathrm{cont}} \ge
l_{\mathrm{rand}}$, its Hintikka PAC bound is tighter. -/
theorem pacBoundSum_cont_le_rand {K c : ℕ} {lCont lRand α : ℝ} (hc : 1 ≤ c)
    (hl : lRand ≤ lCont) :
    pacBoundSum K c lCont α ≤ pacBoundSum K c lRand α :=
  pacBoundSum_anti_l hc hl

/-- Under the power prior and uniform constituent sampling likelihood, accumulating more confirming
observations $l_{\mathrm{cont}} \ge l_{\mathrm{rand}}$ yields higher minimal constituent
confirmation $c(C^c, e_{j, \mathrm{cont}}) \ge c(C^c, e_{j, \mathrm{rand}})$. -/
theorem minimalConstituentPosterior_power_cont_ge_rand {K c : ℕ} {lCont lRand α : ℝ}
    (hc_pos : 1 ≤ c) (hcK : c ≤ K) (hl : lRand ≤ lCont) :
    minimalConstituentPosterior
        (constituentPowerWeight α K) (uniformSamplingLikelihood lRand) K c ≤
      minimalConstituentPosterior
        (constituentPowerWeight α K) (uniformSamplingLikelihood lCont) K c := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_c : constituentPowerWeight α K c ≠ 0 :=
    ne_of_gt (constituentPowerWeight_pos α hK hc_pos)
  have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
  have hlik_rand : uniformSamplingLikelihood lRand c ≠ 0 := by
    rw [uniformSamplingLikelihood_def]
    exact ne_of_gt (Real.rpow_pos_of_pos (inv_pos.mpr hc_real) lRand)
  have hlik_cont : uniformSamplingLikelihood lCont c ≠ 0 := by
    rw [uniformSamplingLikelihood_def]
    exact ne_of_gt (Real.rpow_pos_of_pos (inv_pos.mpr hc_real) lCont)
  rw [minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hcK hprior_c hlik_rand,
    minimalConstituentPosterior_eq_inv_one_add_posteriorErrorOdds hcK hprior_c hlik_cont,
    posteriorErrorOdds_eq_pacBoundSum lRand α hK hc_pos,
    posteriorErrorOdds_eq_pacBoundSum lCont α hK hc_pos]
  have hpac_nonneg : 0 ≤ pacBoundSum K c lCont α := by
    rw [pacBoundSum_def]
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hci_pos : (0 : ℝ) < (c : ℝ) + (i : ℝ) := by positivity
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (le_of_lt (div_pos hc_real hci_pos)) _)
  have hpac_le : pacBoundSum K c lCont α ≤ pacBoundSum K c lRand α :=
    pacBoundSum_cont_le_rand hc_pos hl
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- If $e_{\mathrm{cont}}$ maximizes posterior confirmation $c(C^c, e)$ over a finite pool of
candidate $B$-sentence messages, then for every candidate $e_{\mathrm{rand}}$ in the pool,
$c(C^c, e_{\mathrm{cont}}) \ge c(C^c, e_{\mathrm{rand}})$ and $\epsilon'(e_{\mathrm{cont}}) \le
\epsilon'(e_{\mathrm{rand}})$. -/
theorem confirmation_max_ge_random_pointwise {M : Type*} (pool : Finset M) (conf : M → ℝ)
    (eCont eRand : M) (hRand : eRand ∈ pool)
    (hmax : ∀ e ∈ pool, conf e ≤ conf eCont)
    (hpos : 0 < conf eRand) (hle1 : conf eCont ≤ 1) :
    conf eRand ≤ conf eCont ∧
      errorOddsTransform (1 - conf eCont) ≤ errorOddsTransform (1 - conf eRand) := by
  have hle : conf eRand ≤ conf eCont := hmax eRand hRand
  refine ⟨hle, ?_⟩
  rw [errorOddsTransform_def, errorOddsTransform_def]
  rw [sub_sub_cancel, sub_sub_cancel]
  have hcont_pos : 0 < conf eCont := lt_of_lt_of_le hpos hle
  exact div_le_div₀ (by linarith) (by linarith) hpos hle

/-- If $e_{\mathrm{cont}}$ maximizes posterior confirmation $c(C^c, e)$ over a nonempty finite pool
of candidate $B$-sentence messages, its confirmation is at least the uniform random average across
the pool. -/
theorem confirmation_max_ge_uniform_average {M : Type*} (pool : Finset M) (conf : M → ℝ)
    (eCont : M) (hnonempty : pool.Nonempty) (hmax : ∀ e ∈ pool, conf e ≤ conf eCont) :
    (∑ e ∈ pool, conf e) / (pool.card : ℝ) ≤ conf eCont := by
  have hcard_pos : (0 : ℝ) < (pool.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos hnonempty)
  rw [div_le_iff₀ hcard_pos]
  calc
    (∑ e ∈ pool, conf e) ≤ ∑ _e ∈ pool, conf eCont :=
      Finset.sum_le_sum (fun e he => hmax e he)
    _ = conf eCont * (pool.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Counterexample for Theorem 4 on the **exact normalized eq. (16) Gamma prior**
`constituentGammaPrior 1 3` ($K = 3, c = 1, \alpha = 1, B = 1$): comparing two **strictly
contingent** candidate messages (both compatible with $C^1$ and falsified by $C^3$), namely
`likWeak` (satisfied by $C^1$ and the $\binom{2}{1} = 2$ width-2 compatible constituents, falsified
by $C^3$) and `likDisc` (satisfied only by $C^1$). Under the exact eq. (16) prior normalized over
compatible constituents, `likWeak` has strictly higher sentence confirmation ($5/8 > 1/8$) and
strictly lower sentence cont-information ($3/8 < 7/8$), yet yields strictly lower minimal
constituent posterior ($1/5 < 1$) and strictly higher posterior error odds ($4 > 0$) than `likDisc`,
and even strictly worse than the **uniform random expectation** over the pool `{likWeak, likDisc}`
($1/5 < 3/5$ and $4 > 2$). -/
theorem errata_thm4_sentence_confirmation_counterexample :
    let K := 3
    let c := 1
    let prior : ℕ → ℝ := constituentGammaPrior 1 K
    let likWeak : ℕ → ℝ := fun w ↦ if w = 1 ∨ w = 2 then 1 else 0
    let likDisc : ℕ → ℝ := fun w ↦ if w = 1 then 1 else 0
    let totalCompat : ℝ :=
      ∑ i ∈ Finset.range (K - c + 1), (Nat.choose (K - c) i : ℝ) * prior (c + i)
    let sentenceConf (lik : ℕ → ℝ) : ℝ :=
      (∑ i ∈ Finset.range (K - c + 1),
        (Nat.choose (K - c) i : ℝ) * prior (c + i) * lik (c + i)) / totalCompat
    (∑ i ∈ Finset.range (K + 1), (Nat.choose K i : ℝ) * prior i = 1) ∧
      sentenceConf likDisc < sentenceConf likWeak ∧
      sentenceConf likWeak < 1 ∧
      contInfo (sentenceConf likWeak) < contInfo (sentenceConf likDisc) ∧
      minimalConstituentPosterior prior likWeak K c <
        minimalConstituentPosterior prior likDisc K c ∧
      minimalConstituentPosterior prior likWeak K c <
        (minimalConstituentPosterior prior likWeak K c +
          minimalConstituentPosterior prior likDisc K c) / 2 ∧
      posteriorErrorOdds prior likDisc K c <
        posteriorErrorOdds prior likWeak K c ∧
      (posteriorErrorOdds prior likWeak K c + posteriorErrorOdds prior likDisc K c) / 2 <
        posteriorErrorOdds prior likWeak K c := by
  dsimp only
  have hnorm : ∑ i ∈ Finset.range (3 + 1), (Nat.choose 3 i : ℝ) * constituentGammaPrior 1 3 i = 1 :=
    sum_choose_mul_constituentGammaPrior_eq_one (by norm_num) (by decide)
  have hw0 : constituentGammaWeight 1 3 0 = 0 := constituentGammaWeight_zero_width 1 3
  have hw1 : constituentGammaWeight 1 3 1 = 1 / 3 := by
    simpa using constituentGammaWeight_one_alpha (K := 3) (w := 1) (by decide) (by decide)
  have hw2 : constituentGammaWeight 1 3 2 = 2 / 3 := by
    simpa using constituentGammaWeight_one_alpha (K := 3) (w := 2) (by decide) (by decide)
  have hw3 : constituentGammaWeight 1 3 3 = 1 := by
    have h := constituentGammaWeight_one_alpha (K := 3) (w := 3) (by decide) (by decide)
    norm_num at h
    exact h
  have hden : constituentGammaPriorDenom 1 3 = 4 := by
    rw [constituentGammaPriorDenom_def]
    have hr : Finset.range (3 + 1) = ({0, 1, 2, 3} : Finset ℕ) := by decide
    rw [hr]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [hw0, hw1, hw2, hw3]
    norm_num [Nat.choose]
  have hp1 : constituentGammaPrior 1 3 1 = 1 / 12 := by
    rw [constituentGammaPrior_def, hw1, hden]; norm_num
  have hp2 : constituentGammaPrior 1 3 2 = 1 / 6 := by
    rw [constituentGammaPrior_def, hw2, hden]; norm_num
  have hp3 : constituentGammaPrior 1 3 3 = 1 / 4 := by
    rw [constituentGammaPrior_def, hw3, hden]
  have hr2 : Finset.range (3 - 1 + 1) = ({0, 1, 2} : Finset ℕ) := by decide
  have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  have hcompat :
      (∑ i ∈ Finset.range (3 - 1 + 1),
        (Nat.choose (3 - 1) i : ℝ) * constituentGammaPrior 1 3 (1 + i)) = 2 / 3 := by
    rw [hr2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  have hconfWeak :
      (∑ i ∈ Finset.range (3 - 1 + 1),
        (Nat.choose (3 - 1) i : ℝ) * constituentGammaPrior 1 3 (1 + i) *
          (if 1 + i = 1 ∨ 1 + i = 2 then (1 : ℝ) else 0)) / (2 / 3) = 5 / 8 := by
    rw [hr2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.one_ne_zero, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  have hconfDisc :
      (∑ i ∈ Finset.range (3 - 1 + 1),
        (Nat.choose (3 - 1) i : ℝ) * constituentGammaPrior 1 3 (1 + i) *
          (if 1 + i = 1 then (1 : ℝ) else 0)) / (2 / 3) = 1 / 8 := by
    rw [hr2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.one_ne_zero, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  have hpostWeak :
      minimalConstituentPosterior (constituentGammaPrior 1 3)
        (fun w ↦ if w = 1 ∨ w = 2 then 1 else 0) 3 1 = 1 / 5 := by
    rw [minimalConstituentPosterior_def, constituentPosterior_def, constituentPosteriorDenom_def]
    rw [hr2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.one_ne_zero, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  have hpostDisc :
      minimalConstituentPosterior (constituentGammaPrior 1 3)
        (fun w ↦ if w = 1 then 1 else 0) 3 1 = 1 := by
    rw [minimalConstituentPosterior_def, constituentPosterior_def, constituentPosteriorDenom_def]
    rw [hr2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.one_ne_zero, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  have hoddsWeak :
      posteriorErrorOdds (constituentGammaPrior 1 3)
        (fun w ↦ if w = 1 ∨ w = 2 then 1 else 0) 3 1 = 4 := by
    rw [posteriorErrorOdds_def, hIcc]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  have hoddsDisc :
      posteriorErrorOdds (constituentGammaPrior 1 3)
        (fun w ↦ if w = 1 then 1 else 0) 3 1 = 0 := by
    rw [posteriorErrorOdds_def, hIcc]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true]
    norm_num [Nat.choose, hp1, hp2, hp3]
  rw [hcompat, hconfWeak, hconfDisc, hpostWeak, hpostDisc, hoddsWeak, hoddsDisc]
  refine ⟨hnorm, by norm_num, by norm_num, by rw [contInfo_def, contInfo_def]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Section III.F: Analysis of Semantic Uncertainty and Task Success (Bayes Risk) -/

/-- The expected loss (Bayes risk)
$R_P(h^*) = \mathbb{E}_{h \sim P}[L(h, h^*)] = \sum_x P(x) L(x, x^*)$
of a posterior distribution `dist` over a finite hypothesis or constituent space $\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def expectedLoss {α : Type*} [Fintype α] (dist : α → ℝ) (loss : α → α → ℝ)
    (target : α) : ℝ :=
  ∑ x : α, dist x * loss x target

/-- The $0$-$1$ classification loss $L(x, y) = \mathbb{I}[x \ne y]$. -/
@[nolint defsWithUnderscore]
noncomputable def zeroOneLoss {α : Type*} [DecidableEq α] (x y : α) : ℝ :=
  if x = y then 0 else 1

/-- The $0$-$1$ loss vanishes on identical arguments. -/
@[simp]
theorem zeroOneLoss_self {α : Type*} [DecidableEq α] (x : α) : zeroOneLoss x x = 0 := by
  simp [zeroOneLoss]

/-- The $0$-$1$ loss equals $1$ on distinct arguments. -/
theorem zeroOneLoss_of_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    zeroOneLoss x y = 1 := by
  simp [zeroOneLoss, h]

/-- The constituent-width indexed Bayes risk
$\sum_{i=0}^{K-c} \binom{K-c}{i} P(C^{c+i} \mid e_l^c) L(c + i, c)$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentBayesRisk (prior likelihood : ℕ → ℝ) (loss : ℕ → ℕ → ℝ)
    (K c : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (K - c + 1),
    (Nat.choose (K - c) i : ℝ) *
      constituentPosterior prior likelihood K c (c + i) * loss (c + i) c

/-- For any non-negative distribution and non-negative loss function, the expected loss is
non-negative. -/
theorem expectedLoss_nonneg {α : Type*} [Fintype α] {dist : α → ℝ} {loss : α → α → ℝ}
    {target : α} (hdist : ∀ x, 0 ≤ dist x) (hloss : ∀ x, 0 ≤ loss x target) :
    0 ≤ expectedLoss dist loss target :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hdist x) (hloss x)

/-- Under the $0$-$1$ loss metric and any normalized distribution $\sum_x P(x) = 1$, the Bayes risk
equals $1 - P(x^*) = \mathrm{cont}(x^*)$. -/
theorem expectedLoss_zeroOne_eq_one_sub {α : Type*} [Fintype α] [DecidableEq α]
    {dist : α → ℝ} (target : α) (hsum : ∑ x : α, dist x = 1) :
    expectedLoss dist zeroOneLoss target = 1 - dist target := by
  unfold expectedLoss zeroOneLoss
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ target)]
  have hsum_erase :
      (∑ x ∈ Finset.univ.erase target, dist x * (if x = target then (0 : ℝ) else 1)) =
        ∑ x ∈ Finset.univ.erase target, dist x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hne : x ≠ target := (Finset.mem_erase.mp hx).1
    split_ifs with h
    · exact False.elim (hne h)
    · ring
  simp only [↓reduceIte, mul_zero, zero_add, hsum_erase]
  have htotal :
      dist target + ∑ x ∈ Finset.univ.erase target, dist x = 1 := by
    rw [Finset.add_sum_erase Finset.univ dist (Finset.mem_univ target)]
    exact hsum
  linarith

/-- Bridge to Mathlib's canonical `PMF` carrier: for any `p : PMF α` on a finite space `α`, the
$0$-$1$ Bayes risk of `p` against `target` equals `contInfo (p target).toReal`. -/
theorem expectedLoss_pmf_zeroOne_eq_contInfo {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (target : α) :
    expectedLoss (fun x ↦ (p x).toReal) zeroOneLoss target = contInfo (p target).toReal := by
  have hsum_enn : ∑ x : α, p x = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  have hne_top : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  have hsum_real : ∑ x : α, (p x).toReal = 1 := by
    rw [← ENNReal.toReal_sum hne_top, hsum_enn, ENNReal.toReal_one]
  rw [expectedLoss_zeroOne_eq_one_sub target hsum_real, contInfo_def]

/-- If `distCont` assigns no greater posterior probability than `distRand` to every incorrect
hypothesis $x \ne x^*$ and $L(x^*, x^*) = 0$, $L(x, x^*) \ge 0$, then DISCD achieves lower or equal
Bayes risk: $R_{\mathrm{cont}}(x^*) \le R_{\mathrm{rand}}(x^*)$. -/
theorem expectedLoss_cont_le_rand {α : Type*} [Fintype α]
    {distCont distRand : α → ℝ} {loss : α → α → ℝ} {target : α}
    (hloss_diag : loss target target = 0)
    (hloss_nonneg : ∀ x, 0 ≤ loss x target)
    (hdom : ∀ x, x ≠ target → distCont x ≤ distRand x) :
    expectedLoss distCont loss target ≤ expectedLoss distRand loss target := by
  classical
  unfold expectedLoss
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hx : x = target
  · subst hx; simp [hloss_diag]
  · exact mul_le_mul_of_nonneg_right (hdom x hx) (hloss_nonneg x)

/-- When $L(c, c) = 0$ and $L(c + i, c) \le M$ for all $1 \le i \le K - c$, the constituent Bayes
risk is bounded above by $M (1 - P(C^c \mid e_l^c))$. -/
theorem constituentBayesRisk_le_mul_one_sub_minimalConstituentPosterior
    {prior likelihood : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {K c : ℕ} {M : ℝ} (hc : c ≤ K)
    (hprior_nonneg : ∀ w, 0 ≤ prior w) (hlik_nonneg : ∀ w, 0 ≤ likelihood w)
    (hden : constituentPosteriorDenom prior likelihood K c ≠ 0)
    (hloss_diag : loss c c = 0)
    (hloss_le : ∀ i ∈ Finset.Icc 1 (K - c), loss (c + i) c ≤ M) :
    constituentBayesRisk prior likelihood loss K c ≤
      M * (1 - minimalConstituentPosterior prior likelihood K c) := by
  have hrange : Finset.range (K - c + 1) = insert 0 (Finset.Icc 1 (K - c)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have htotal := sum_choose_mul_constituentPosterior_eq_one hc hden
  rw [hrange, Finset.sum_insert (by simp)] at htotal
  simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul] at htotal
  have hnonmin_sum :
      (∑ i ∈ Finset.Icc 1 (K - c),
        (Nat.choose (K - c) i : ℝ) * constituentPosterior prior likelihood K c (c + i)) =
      1 - minimalConstituentPosterior prior likelihood K c := by
    rw [minimalConstituentPosterior_def]; linarith
  unfold constituentBayesRisk
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [add_zero, hloss_diag, mul_zero, zero_add, ← hnonmin_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hterm_nonneg :
      0 ≤ (Nat.choose (K - c) i : ℝ) * constituentPosterior prior likelihood K c (c + i) :=
    mul_nonneg (Nat.cast_nonneg _) (constituentPosterior_nonneg hprior_nonneg hlik_nonneg (c + i))
  have hle := mul_le_mul_of_nonneg_left (hloss_le i hi) hterm_nonneg
  linarith

/-- When $L(c, c) = 0$ and every non-minimal width $c + i$ incurs constant penalty $d_0$, the
constituent Bayes risk equals $d_0 (1 - P(C^c \mid e_l^c))$. -/
theorem constituentBayesRisk_eq_mul_one_sub_of_const_loss
    {prior likelihood : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {K c : ℕ} {d₀ : ℝ} (hc : c ≤ K)
    (hden : constituentPosteriorDenom prior likelihood K c ≠ 0)
    (hloss_diag : loss c c = 0)
    (hloss_const : ∀ i ∈ Finset.Icc 1 (K - c), loss (c + i) c = d₀) :
    constituentBayesRisk prior likelihood loss K c =
      d₀ * (1 - minimalConstituentPosterior prior likelihood K c) := by
  have hrange : Finset.range (K - c + 1) = insert 0 (Finset.Icc 1 (K - c)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have htotal := sum_choose_mul_constituentPosterior_eq_one hc hden
  rw [hrange, Finset.sum_insert (by simp)] at htotal
  simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul] at htotal
  have hnonmin_sum :
      (∑ i ∈ Finset.Icc 1 (K - c),
        (Nat.choose (K - c) i : ℝ) * constituentPosterior prior likelihood K c (c + i)) =
      1 - minimalConstituentPosterior prior likelihood K c := by
    rw [minimalConstituentPosterior_def]; linarith
  unfold constituentBayesRisk
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [add_zero, hloss_diag, mul_zero, zero_add, ← hnonmin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hloss_const i hi]
  ring

/-- Under `IsMoreDiscriminativeLikelihood`, DISCD achieves lower or equal constituent Bayes risk
than random selection for any uniform non-minimal penalty $d_0 \ge 0$. -/
theorem constituentBayesRisk_cont_le_rand
    {prior likCont likRand : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {K c : ℕ} {d₀ : ℝ}
    (hc : c ≤ K) (hprior_nonneg : ∀ w, 0 ≤ prior w) (hprior_c : 0 < prior c)
    (hdisc : IsMoreDiscriminativeLikelihood likCont likRand K c)
    (hd₀ : 0 ≤ d₀) (hloss_diag : loss c c = 0)
    (hloss_const : ∀ i ∈ Finset.Icc 1 (K - c), loss (c + i) c = d₀) :
    constituentBayesRisk prior likCont loss K c ≤
      constituentBayesRisk prior likRand loss K c := by
  have hE_cont_nonneg : 0 ≤ posteriorErrorOdds prior likCont K c := by
    rw [posteriorErrorOdds_def]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (hprior_nonneg _) (hdisc.2.2 i hi).1)
        (mul_nonneg (hprior_nonneg _) (le_of_lt hdisc.1))))
  have hE_rand_nonneg : 0 ≤ posteriorErrorOdds prior likRand K c := by
    rw [posteriorErrorOdds_def]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (hprior_nonneg _) (hdisc.2.2 i hi).2.1)
        (mul_nonneg (hprior_nonneg _) (le_of_lt hdisc.2.1))))
  have hden_cont : constituentPosteriorDenom prior likCont K c ≠ 0 := by
    rw [constituentPosteriorDenom_eq_mul_one_add_posteriorErrorOdds
      (ne_of_gt hprior_c) (ne_of_gt hdisc.1)]
    exact mul_ne_zero (ne_of_gt (mul_pos hprior_c hdisc.1)) (by linarith)
  have hden_rand : constituentPosteriorDenom prior likRand K c ≠ 0 := by
    rw [constituentPosteriorDenom_eq_mul_one_add_posteriorErrorOdds
      (ne_of_gt hprior_c) (ne_of_gt hdisc.2.1)]
    exact mul_ne_zero (ne_of_gt (mul_pos hprior_c hdisc.2.1)) (by linarith)
  rw [constituentBayesRisk_eq_mul_one_sub_of_const_loss hc hden_cont hloss_diag hloss_const,
    constituentBayesRisk_eq_mul_one_sub_of_const_loss hc hden_rand hloss_diag hloss_const]
  have hpost := minimalConstituentPosterior_cont_ge_rand hc hprior_nonneg hprior_c hdisc
  exact mul_le_mul_of_nonneg_left (by linarith) hd₀

/-- **Monotone-Loss Bayes Risk Dominance under the Monotone Likelihood Ratio Property (MLRP)**:
for **any** non-decreasing width loss $i \mapsto L(c + i, c)$ (not necessarily constant on
non-minimal widths, e.g., $L(w, c) = |w - c|$), if `likCont` has antitone likelihood ratio relative
to `likRand` across compatible widths $c \le c + i \le c + j \le K$, then DISCD achieves lower or
equal constituent Bayes risk than random selection. -/
theorem constituentBayesRisk_le_of_mlrp
    {prior likCont likRand : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {K c : ℕ}
    (hc : c ≤ K)
    (hprior_nonneg : ∀ w, 0 ≤ prior w)
    (hlikCont_nonneg : ∀ w, 0 ≤ likCont w)
    (hlikRand_nonneg : ∀ w, 0 ≤ likRand w)
    (hden_cont : constituentPosteriorDenom prior likCont K c ≠ 0)
    (hden_rand : constituentPosteriorDenom prior likRand K c ≠ 0)
    (hmlrp : ∀ i j, i ≤ j → j ≤ K - c →
      likCont (c + j) * likRand (c + i) ≤ likCont (c + i) * likRand (c + j))
    (hloss_mono : Monotone (fun i ↦ loss (c + i) c)) :
    constituentBayesRisk prior likCont loss K c ≤
      constituentBayesRisk prior likRand loss K c := by
  let s := Finset.range (K - c + 1)
  let p : ℕ → ℝ := fun i ↦
    (Nat.choose (K - c) i : ℝ) * constituentPosterior prior likCont K c (c + i)
  let q : ℕ → ℝ := fun i ↦
    (Nat.choose (K - c) i : ℝ) * constituentPosterior prior likRand K c (c + i)
  let f : ℕ → ℝ := fun i ↦ loss (c + i) c
  have hp_sum : ∑ i ∈ s, p i = 1 := sum_choose_mul_constituentPosterior_eq_one hc hden_cont
  have hq_sum : ∑ i ∈ s, q i = 1 := sum_choose_mul_constituentPosterior_eq_one hc hden_rand
  have hpq_mlrp : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → p j * q i ≤ p i * q j := by
    intro i hi j hj hij
    have hiK : i ≤ K - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjK : j ≤ K - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hci_le : c ≤ c + i ∧ c + i ≤ K := ⟨Nat.le_add_right _ _, by omega⟩
    have hcj_le : c ≤ c + j ∧ c + j ≤ K := ⟨Nat.le_add_right _ _, by omega⟩
    have hden_cont_pos : 0 < constituentPosteriorDenom prior likCont K c := by
      refine lt_of_le_of_ne ?_ hden_cont.symm
      rw [constituentPosteriorDenom_def]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hprior_nonneg _) (hlikCont_nonneg _))
    have hden_rand_pos : 0 < constituentPosteriorDenom prior likRand K c := by
      refine lt_of_le_of_ne ?_ hden_rand.symm
      rw [constituentPosteriorDenom_def]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hprior_nonneg _) (hlikRand_nonneg _))
    have hC_nn : 0 ≤ ((Nat.choose (K - c) j : ℝ) * (Nat.choose (K - c) i : ℝ)) *
        (prior (c + j) * prior (c + i)) /
        (constituentPosteriorDenom prior likCont K c *
          constituentPosteriorDenom prior likRand K c) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (hprior_nonneg _) (hprior_nonneg _)))
        (mul_pos hden_cont_pos hden_rand_pos).le
    have hmul := mul_le_mul_of_nonneg_left (hmlrp i j hij hjK) hC_nn
    have hpj : p j = (Nat.choose (K - c) j : ℝ) *
        ((prior (c + j) * likCont (c + j)) / constituentPosteriorDenom prior likCont K c) := by
      simp [p, constituentPosterior_def, hcj_le]
    have hpi : p i = (Nat.choose (K - c) i : ℝ) *
        ((prior (c + i) * likCont (c + i)) / constituentPosteriorDenom prior likCont K c) := by
      simp [p, constituentPosterior_def, hci_le]
    have hqi : q i = (Nat.choose (K - c) i : ℝ) *
        ((prior (c + i) * likRand (c + i)) / constituentPosteriorDenom prior likRand K c) := by
      simp [q, constituentPosterior_def, hci_le]
    have hqj : q j = (Nat.choose (K - c) j : ℝ) *
        ((prior (c + j) * likRand (c + j)) / constituentPosteriorDenom prior likRand K c) := by
      simp [q, constituentPosterior_def, hcj_le]
    rw [hpj, hpi, hqi, hqj]
    linarith [show ((Nat.choose (K - c) j : ℝ) * (Nat.choose (K - c) i : ℝ)) *
        (prior (c + j) * prior (c + i)) /
        (constituentPosteriorDenom prior likCont K c *
          constituentPosteriorDenom prior likRand K c) *
        (likCont (c + j) * likRand (c + i)) =
      ((Nat.choose (K - c) j : ℝ) *
        ((prior (c + j) * likCont (c + j)) / constituentPosteriorDenom prior likCont K c)) *
      ((Nat.choose (K - c) i : ℝ) *
        ((prior (c + i) * likRand (c + i)) / constituentPosteriorDenom prior likRand K c)) by ring,
      show ((Nat.choose (K - c) j : ℝ) * (Nat.choose (K - c) i : ℝ)) *
        (prior (c + j) * prior (c + i)) /
        (constituentPosteriorDenom prior likCont K c *
          constituentPosteriorDenom prior likRand K c) *
        (likCont (c + i) * likRand (c + j)) =
      ((Nat.choose (K - c) i : ℝ) *
        ((prior (c + i) * likCont (c + i)) / constituentPosteriorDenom prior likCont K c)) *
      ((Nat.choose (K - c) j : ℝ) *
        ((prior (c + j) * likRand (c + j)) / constituentPosteriorDenom prior likRand K c)) by ring]
  have hterm_le : ∀ i ∈ s, ∀ j ∈ s, (p j * q i - p i * q j) * (f j - f i) ≤ 0 := by
    intro i hi j hj
    rcases le_total i j with hij | hji
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hpq_mlrp i hi j hj hij))
        (sub_nonneg.mpr (hloss_mono hij))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by simpa [mul_comm] using hpq_mlrp j hj i hi hji))
        (sub_nonpos.mpr (hloss_mono hji))
  have hsum_nonpos : ∑ i ∈ s, ∑ j ∈ s, (p j * q i - p i * q j) * (f j - f i) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ hterm_le i hi j hj
  have hid :
      ∑ i ∈ s, ∑ j ∈ s, (p j * q i - p i * q j) * (f j - f i) =
        2 * ((∑ j ∈ s, p j * f j) - ∑ i ∈ s, q i * f i) := by
    have hsplit : ∀ i j : ℕ, (p j * q i - p i * q j) * (f j - f i) =
        q i * (p j * f j) - p j * (q i * f i) - p i * (q j * f j) + q j * (p i * f i) := by
      intro i j; ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp_sum, hq_sum]
    ring
  have hrisk_le : ∑ j ∈ s, p j * f j ≤ ∑ i ∈ s, q i * f i := by linarith
  simpa only [constituentBayesRisk, s, p, q, f] using hrisk_le

/-- Under the paper's eq. (16) Gamma prior and eq. (17) linear-strength Gamma likelihood
$\lambda(w) = \lambda_0 w$ ($\lambda_0 > 0$), whenever DISCD accumulates at least as many total
confirming observations ($\sum_z l_{\mathrm{rand}, z} \le \sum_z l_{\mathrm{cont}, z}$), DISCD
achieves lower or equal constituent Bayes risk for **every** monotone non-decreasing width loss
$i \mapsto L(c + i, c)$ (including the metric $L(w, c) = |w - c|$). -/
theorem constituentBayesRisk_gamma_linear_cont_le_rand_of_mono
    {loss : ℕ → ℕ → ℝ} {K c : ℕ} {α lam₀ : ℝ} (lCont lRand : Fin c → ℕ)
    (hα : 0 ≤ α) (hlam₀ : 0 < lam₀) (hc_pos : 1 ≤ c) (hcK : c ≤ K)
    (hle : ∑ z : Fin c, lRand z ≤ ∑ z : Fin c, lCont z)
    (hloss_mono : Monotone (fun i ↦ loss (c + i) c)) :
    constituentBayesRisk (constituentGammaPrior α K)
        (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lCont) loss K c ≤
      constituentBayesRisk (constituentGammaPrior α K)
        (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lRand) loss K c := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_nn := constituentGammaPrior_nonneg hα hK
  have hprior_c := constituentGammaPrior_pos hα hK hc_pos
  have hlik_nn : ∀ (lCounts : Fin c → ℕ) (w : ℕ),
      0 ≤ constituentGammaLikelihood (fun w' ↦ lam₀ * (w' : ℝ)) c lCounts w := by
    intro lCounts w
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · rw [constituentGammaLikelihood_def]; simp [Real.Gamma_zero]
    · exact (constituentGammaLikelihood_pos lCounts hw (mul_pos hlam₀ (by positivity))).le
  have hden_cont : constituentPosteriorDenom (constituentGammaPrior α K)
      (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lCont) K c ≠ 0 :=
    ne_of_gt (constituentPosteriorDenom_pos hprior_nn (hlik_nn lCont) hprior_c
      (constituentGammaLikelihood_pos lCont hc_pos (mul_pos hlam₀ (by positivity))))
  have hden_rand : constituentPosteriorDenom (constituentGammaPrior α K)
      (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lRand) K c ≠ 0 :=
    ne_of_gt (constituentPosteriorDenom_pos hprior_nn (hlik_nn lRand) hprior_c
      (constituentGammaLikelihood_pos lRand hc_pos (mul_pos hlam₀ (by positivity))))
  refine constituentBayesRisk_le_of_mlrp hcK hprior_nn (hlik_nn lCont) (hlik_nn lRand)
    hden_cont hden_rand (fun i j hij _ ↦ ?_) hloss_mono
  have hci : 1 ≤ c + i := Nat.le_add_right_of_le hc_pos
  have hcj : 1 ≤ c + j := Nat.le_add_right_of_le hc_pos
  have hlam_ci : 0 < lam₀ * ((c + i : ℕ) : ℝ) := mul_pos hlam₀ (by positivity)
  have hlam_cj : 0 < lam₀ * ((c + j : ℕ) : ℝ) := mul_pos hlam₀ (by positivity)
  have hnum_eq : ∀ (lCounts : Fin c → ℕ) (w : ℕ), 1 ≤ w →
      (∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + (lam₀ * (w : ℝ)) / (w : ℝ))) =
        ∏ z : Fin c, ∏ k ∈ Finset.range (lCounts z), ((k : ℝ) + lam₀) := by
    intro lCounts w hw
    refine Finset.prod_congr rfl fun z _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
    rw [mul_div_cancel_right₀ lam₀ hw0]
  have hcont_i := constituentGammaLikelihood_eq_prod_div_prod
    (lam := fun w ↦ lam₀ * (w : ℝ)) lCont hci hlam_ci
  have hcont_j := constituentGammaLikelihood_eq_prod_div_prod
    (lam := fun w ↦ lam₀ * (w : ℝ)) lCont hcj hlam_cj
  have hrand_i := constituentGammaLikelihood_eq_prod_div_prod
    (lam := fun w ↦ lam₀ * (w : ℝ)) lRand hci hlam_ci
  have hrand_j := constituentGammaLikelihood_eq_prod_div_prod
    (lam := fun w ↦ lam₀ * (w : ℝ)) lRand hcj hlam_cj
  rw [hnum_eq lCont (c + i) hci] at hcont_i
  rw [hnum_eq lCont (c + j) hcj] at hcont_j
  rw [hnum_eq lRand (c + i) hci] at hrand_i
  rw [hnum_eq lRand (c + j) hcj] at hrand_j
  let nCont : ℝ := ∏ z : Fin c, ∏ k ∈ Finset.range (lCont z), ((k : ℝ) + lam₀)
  let nRand : ℝ := ∏ z : Fin c, ∏ k ∈ Finset.range (lRand z), ((k : ℝ) + lam₀)
  let dCont : ℕ → ℝ := fun w ↦
    ∏ m ∈ Finset.range (∑ z : Fin c, lCont z), ((m : ℝ) + lam₀ * (w : ℝ))
  let dRand : ℕ → ℝ := fun w ↦
    ∏ m ∈ Finset.range (∑ z : Fin c, lRand z), ((m : ℝ) + lam₀ * (w : ℝ))
  have hnCont_nn : 0 ≤ nCont := Finset.prod_nonneg fun z _ ↦
    Finset.prod_nonneg fun k _ ↦ by positivity
  have hnRand_nn : 0 ≤ nRand := Finset.prod_nonneg fun z _ ↦
    Finset.prod_nonneg fun k _ ↦ by positivity
  have hdCont_i : 0 < dCont (c + i) := Finset.prod_pos fun m _ ↦ by positivity
  have hdCont_j : 0 < dCont (c + j) := Finset.prod_pos fun m _ ↦ by positivity
  have hdRand_i : 0 < dRand (c + i) := Finset.prod_pos fun m _ ↦ by positivity
  have hdRand_j : 0 < dRand (c + j) := Finset.prod_pos fun m _ ↦ by positivity
  have hratio_prod :
      dCont (c + i) / dCont (c + j) ≤ dRand (c + i) / dRand (c + j) := by
    simp only [dCont, dRand, ← Finset.prod_div_distrib]
    refine prod_range_le_of_le_of_le_one hle
      (fun m ↦ div_nonneg (by positivity) (by positivity)) (fun m ↦ ?_)
    rw [div_le_one (by positivity)]
    have hle_cast : ((c + i : ℕ) : ℝ) ≤ ((c + j : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left hij c
    nlinarith
  have hdiv : (dCont (c + i) * dRand (c + j)) ≤ (dCont (c + j) * dRand (c + i)) := by
    rw [div_le_div_iff₀ hdCont_j hdRand_j] at hratio_prod
    linarith
  have hcross : (nCont / dCont (c + j)) * (nRand / dRand (c + i)) ≤
      (nCont / dCont (c + i)) * (nRand / dRand (c + j)) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hnCont_nn hnRand_nn)
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀
      (mul_pos hdCont_j hdRand_i) (mul_pos hdCont_i hdRand_j)]
    linarith
  simpa only [nCont, nRand, dCont, dRand, hcont_i, hcont_j, hrand_i, hrand_j] using hcross

/-- Under `uniformSamplingLikelihood` and any non-negative prior positive at width $c$, accumulating
at least as many observations ($l_{\mathrm{rand}} \le l_{\mathrm{cont}}$) yields lower or equal
constituent Bayes risk for **every** monotone non-decreasing width loss
$i \mapsto L(c + i, c)$. -/
theorem constituentBayesRisk_uniform_cont_le_rand_of_mono
    {prior : ℕ → ℝ} {loss : ℕ → ℕ → ℝ} {K c : ℕ} {lCont lRand : ℝ}
    (hc_pos : 1 ≤ c) (hcK : c ≤ K)
    (hprior_nn : ∀ w, 0 ≤ prior w) (hprior_c : 0 < prior c)
    (hl : lRand ≤ lCont) (hloss_mono : Monotone (fun i ↦ loss (c + i) c)) :
    constituentBayesRisk prior (uniformSamplingLikelihood lCont) loss K c ≤
      constituentBayesRisk prior (uniformSamplingLikelihood lRand) loss K c := by
  have hlik_nn : ∀ l w, 0 ≤ uniformSamplingLikelihood l w := fun l w ↦ by
    rw [uniformSamplingLikelihood_def]
    exact Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w)) l
  have hden_cont : constituentPosteriorDenom prior (uniformSamplingLikelihood lCont) K c ≠ 0 :=
    ne_of_gt (constituentPosteriorDenom_pos hprior_nn (hlik_nn lCont) hprior_c
      (by rw [uniformSamplingLikelihood_def]
          exact Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) lCont))
  have hden_rand : constituentPosteriorDenom prior (uniformSamplingLikelihood lRand) K c ≠ 0 :=
    ne_of_gt (constituentPosteriorDenom_pos hprior_nn (hlik_nn lRand) hprior_c
      (by rw [uniformSamplingLikelihood_def]
          exact Real.rpow_pos_of_pos (inv_pos.mpr (by positivity)) lRand))
  refine constituentBayesRisk_le_of_mlrp hcK hprior_nn (hlik_nn lCont) (hlik_nn lRand)
    hden_cont hden_rand (fun i j hij _ ↦ ?_) hloss_mono
  rw [uniformSamplingLikelihood_def, uniformSamplingLikelihood_def,
    uniformSamplingLikelihood_def, uniformSamplingLikelihood_def]
  have hci_pos : (0 : ℝ) < ((c + i : ℕ) : ℝ) := by positivity
  have hcj_pos : (0 : ℝ) < ((c + j : ℕ) : ℝ) := by positivity
  have hratio_pos : 0 < ((c + i : ℕ) : ℝ) / ((c + j : ℕ) : ℝ) := div_pos hci_pos hcj_pos
  have hratio_le : ((c + i : ℕ) : ℝ) / ((c + j : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hcj_pos]
    exact_mod_cast Nat.add_le_add_left hij c
  have hpow : (((c + i : ℕ) : ℝ) / ((c + j : ℕ) : ℝ)) ^ lCont ≤
      (((c + i : ℕ) : ℝ) / ((c + j : ℕ) : ℝ)) ^ lRand :=
    Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hl
  have hre : ∀ l : ℝ, (((c + j : ℕ) : ℝ)⁻¹) ^ l / (((c + i : ℕ) : ℝ)⁻¹) ^ l =
      (((c + i : ℕ) : ℝ) / ((c + j : ℕ) : ℝ)) ^ l := fun l ↦ by
    rw [← Real.div_rpow (inv_nonneg.mpr hcj_pos.le) (inv_nonneg.mpr hci_pos.le)]
    congr 1; field_simp
  have hdiv_le :
      (((c + j : ℕ) : ℝ)⁻¹) ^ lCont / (((c + i : ℕ) : ℝ)⁻¹) ^ lCont ≤
        (((c + j : ℕ) : ℝ)⁻¹) ^ lRand / (((c + i : ℕ) : ℝ)⁻¹) ^ lRand := by
    rw [hre lCont, hre lRand]; exact hpow
  have hden_cont_i : (0 : ℝ) < (((c + i : ℕ) : ℝ)⁻¹) ^ lCont :=
    Real.rpow_pos_of_pos (inv_pos.mpr hci_pos) lCont
  have hden_rand_i : (0 : ℝ) < (((c + i : ℕ) : ℝ)⁻¹) ^ lRand :=
    Real.rpow_pos_of_pos (inv_pos.mpr hci_pos) lRand
  rw [div_le_div_iff₀ hden_cont_i hden_rand_i] at hdiv_le
  linarith

/-- Counterexample for Section III.F demonstrating that bare `IsMoreDiscriminativeLikelihood` does
**not** imply Bayes-risk dominance for general non-uniform distance metrics $L$: on the exact
normalized eq. (16) Gamma prior `constituentGammaPrior 1 3` ($K = 3, c = 1$) with the canonical
width metric $L(w_1, w_2) = |w_1 - w_2|$, `likCont` eliminates width $2$ while preserving width $3$,
so `IsMoreDiscriminativeLikelihood likCont likRand 3 1` holds (and thus Theorem 4(a)–(b) hold), yet
random selection attains strictly lower Bayes risk ($5/4 < 3/2$). -/
theorem errata_sec3f_nonuniform_metric_counterexample :
    let K := 3
    let c := 1
    let prior : ℕ → ℝ := constituentGammaPrior 1 K
    let likCont : ℕ → ℝ := fun w ↦ if w = 2 then 0 else 1
    let likRand : ℕ → ℝ := fun _ ↦ 1
    let loss : ℕ → ℕ → ℝ := fun w₁ w₂ ↦ |(w₁ : ℝ) - (w₂ : ℝ)|
    IsMoreDiscriminativeLikelihood likCont likRand K c ∧
      minimalConstituentPosterior prior likRand K c <
        minimalConstituentPosterior prior likCont K c ∧
      constituentBayesRisk prior likRand loss K c <
        constituentBayesRisk prior likCont loss K c := by
  dsimp only
  have hdisc : IsMoreDiscriminativeLikelihood (fun w ↦ if w = 2 then (0 : ℝ) else 1)
      (fun _ ↦ 1) 3 1 := by
    refine ⟨by norm_num, by norm_num, fun i hi ↦ ?_⟩
    have hi' : i = 1 ∨ i = 2 := by
      have := Finset.mem_Icc.mp hi; omega
    rcases hi' with rfl | rfl <;> norm_num
  have hden : constituentGammaPriorDenom (1 : ℝ) 3 ≠ 0 :=
    ne_of_gt (constituentGammaPriorDenom_pos (by norm_num) (by decide))
  have hp1 : constituentGammaWeight 1 3 1 = 1 / 3 := by
    rw [constituentGammaWeight_one_alpha (by decide) (by decide)]; norm_num
  have hp2 : constituentGammaWeight 1 3 2 = 2 / 3 := by
    rw [constituentGammaWeight_one_alpha (by decide) (by decide)]; norm_num
  have hp3 : constituentGammaWeight 1 3 3 = 1 := by
    rw [constituentGammaWeight_one_alpha (by decide) (by decide)]; norm_num
  have hdenom_rand : constituentPosteriorDenom (constituentGammaPrior 1 3) (fun _ ↦ 1) 3 1 =
      (8 / 3) / constituentGammaPriorDenom 1 3 := by
    rw [constituentPosteriorDenom_def,
      show Finset.range (3 - 1 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      constituentGammaPrior_def]
    norm_num [hp1, hp2, hp3]; ring
  have hdenom_cont : constituentPosteriorDenom (constituentGammaPrior 1 3)
      (fun w ↦ if w = 2 then 0 else 1) 3 1 = (4 / 3) / constituentGammaPriorDenom 1 3 := by
    rw [constituentPosteriorDenom_def,
      show Finset.range (3 - 1 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      constituentGammaPrior_def]
    norm_num [hp1, hp3]; ring
  have hpost_rand : minimalConstituentPosterior (constituentGammaPrior 1 3) (fun _ ↦ 1) 3 1 =
      1 / 8 := by
    rw [minimalConstituentPosterior_eq_div _ _ (by decide), hdenom_rand,
      constituentGammaPrior_def, hp1]
    field_simp
  have hpost_cont : minimalConstituentPosterior (constituentGammaPrior 1 3)
      (fun w ↦ if w = 2 then 0 else 1) 3 1 = 1 / 4 := by
    rw [minimalConstituentPosterior_eq_div _ _ (by decide), hdenom_cont, constituentGammaPrior_def]
    norm_num [hp1]; field_simp
  have hrisk_rand : constituentBayesRisk (constituentGammaPrior 1 3) (fun _ ↦ 1)
      (fun w₁ w₂ ↦ |(w₁ : ℝ) - (w₂ : ℝ)|) 3 1 = 5 / 4 := by
    unfold constituentBayesRisk
    rw [show Finset.range (3 - 1 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      constituentPosterior_def, hdenom_rand, constituentGammaPrior_def]
    norm_num [hp1, hp2, hp3]; field_simp; norm_num
  have hrisk_cont : constituentBayesRisk (constituentGammaPrior 1 3)
      (fun w ↦ if w = 2 then 0 else 1) (fun w₁ w₂ ↦ |(w₁ : ℝ) - (w₂ : ℝ)|) 3 1 = 3 / 2 := by
    unfold constituentBayesRisk
    rw [show Finset.range (3 - 1 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      constituentPosterior_def, hdenom_cont, constituentGammaPrior_def]
    norm_num [hp1, hp3]; field_simp; norm_num
  refine ⟨hdisc, ?_, ?_⟩ <;> linarith

/-- As $l \to \infty$, the constituent Bayes risk under uniform sampling converges to $0$. -/
theorem tendsto_constituentBayesRisk_atTop_zero
    {loss : ℕ → ℕ → ℝ} {K c : ℕ} {M : ℝ} (α : ℝ)
    (hc_pos : 1 ≤ c) (hcK : c ≤ K)
    (hloss_diag : loss c c = 0)
    (hloss_nonneg : ∀ i, 0 ≤ loss (c + i) c)
    (hloss_le : ∀ i ∈ Finset.Icc 1 (K - c), loss (c + i) c ≤ M) :
    Filter.Tendsto
      (fun l : ℕ =>
        constituentBayesRisk
          (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) loss K c)
      Filter.atTop (nhds 0) := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_nonneg := constituentPowerWeight_nonneg α K
  have hlik_nonneg (l : ℕ) (w : ℕ) : 0 ≤ uniformSamplingLikelihood (l : ℝ) w := by
    rw [uniformSamplingLikelihood_def]
    exact Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg w)) (l : ℝ)
  have hlow (l : ℕ) :
      0 ≤ constituentBayesRisk
        (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) loss K c :=
    Finset.sum_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (constituentPosterior_nonneg hprior_nonneg (hlik_nonneg l) (c + i)))
      (hloss_nonneg i))
  have hhigh (l : ℕ) :
      constituentBayesRisk
        (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) loss K c ≤
      M * (1 - minimalConstituentPosterior
        (constituentPowerWeight α K) (uniformSamplingLikelihood (l : ℝ)) K c) := by
    have hprior_c := constituentPowerWeight_pos α hK hc_pos
    have hc_real : (0 : ℝ) < (c : ℝ) := by positivity
    have hlik_c : 0 < uniformSamplingLikelihood (l : ℝ) c := by
      rw [uniformSamplingLikelihood_def]
      exact Real.rpow_pos_of_pos (inv_pos.mpr hc_real) (l : ℝ)
    have hden := ne_of_gt
      (constituentPosteriorDenom_pos (K := K) hprior_nonneg (hlik_nonneg l) hprior_c hlik_c)
    exact constituentBayesRisk_le_mul_one_sub_minimalConstituentPosterior hcK
      hprior_nonneg (hlik_nonneg l) hden hloss_diag hloss_le
  have hsub :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_minimalConstituentPosterior_atTop_one α hc_pos hcK)
  rw [sub_self] at hsub
  have hupper_tendsto := by simpa using hsub.const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto hlow hhigh

/-- Finite-$\lambda$ Bayes risk convergence directly for eq. (16) `constituentGammaPrior` and
eq. (17) `constituentGammaLikelihood` under Hintikka's linear strength $\lambda(w) = \lambda_0 w$:
as total observations grow, the constituent Bayes risk converges to $0$. -/
theorem tendsto_constituentBayesRisk_gamma_linear_atTop_zero
    {loss : ℕ → ℕ → ℝ} {K c : ℕ} {α lam₀ M : ℝ} (lSeq : ℕ → Fin c → ℕ)
    (hα : 0 ≤ α) (hlam₀ : 0 < lam₀) (hc_pos : 1 ≤ c) (hcK : c ≤ K)
    (hgrow : Filter.Tendsto (fun n ↦ ∑ z : Fin c, lSeq n z) Filter.atTop Filter.atTop)
    (hloss_diag : loss c c = 0)
    (hloss_nonneg : ∀ i, 0 ≤ loss (c + i) c)
    (hloss_le : ∀ i ∈ Finset.Icc 1 (K - c), loss (c + i) c ≤ M) :
    Filter.Tendsto
      (fun n : ℕ ↦
        constituentBayesRisk (constituentGammaPrior α K)
          (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) loss K c)
      Filter.atTop (nhds 0) := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_nonneg := constituentGammaPrior_nonneg hα hK
  have hlik_nonneg (n w : ℕ) :
      0 ≤ constituentGammaLikelihood (fun w' ↦ lam₀ * (w' : ℝ)) c (lSeq n) w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · rw [constituentGammaLikelihood_def]; simp [Real.Gamma_zero]
    · exact le_of_lt (constituentGammaLikelihood_pos (lam := fun w' ↦ lam₀ * (w' : ℝ))
        (lSeq n) hw (mul_pos hlam₀ (by positivity)))
  have hlow (n : ℕ) :
      0 ≤ constituentBayesRisk (constituentGammaPrior α K)
        (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) loss K c :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (constituentPosterior_nonneg hprior_nonneg (hlik_nonneg n) (c + i)))
      (hloss_nonneg i)
  have hhigh (n : ℕ) :
      constituentBayesRisk (constituentGammaPrior α K)
        (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) loss K c ≤
      M * (1 - minimalConstituentPosterior (constituentGammaPrior α K)
        (constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c (lSeq n)) K c) := by
    have hprior_c := constituentGammaPrior_pos hα hK hc_pos
    have hlik_c := constituentGammaLikelihood_pos (lam := fun w' ↦ lam₀ * (w' : ℝ))
      (lSeq n) hc_pos (mul_pos hlam₀ (by positivity))
    have hden := ne_of_gt
      (constituentPosteriorDenom_pos (K := K) hprior_nonneg (hlik_nonneg n) hprior_c hlik_c)
    exact constituentBayesRisk_le_mul_one_sub_minimalConstituentPosterior hcK
      hprior_nonneg (hlik_nonneg n) hden hloss_diag hloss_le
  have hsub :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_minimalConstituentPosterior_gamma_linear_atTop_one lSeq hα hlam₀ hc_pos hcK hgrow)
  rw [sub_self] at hsub
  have hupper_tendsto := by simpa using hsub.const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto hlow hhigh

/-! ### Section IV: Experimental Communication-Cost Verification (Table I) -/

/-- Average uplink communication cost (in bits per node) of DISCD-1 ($B = 1$) across the 7
deduction accuracy thresholds ($40\%, 45\%, 50\%, 55\%, 60\%, 65\%, 70\%$). -/
@[nolint defsWithUnderscore]
def table1Discd1Bits : Fin 7 → ℚ :=
  ![709 / 10, 1419 / 10, 3076 / 10, 4023 / 10, 4733 / 10, 5916 / 10, 7809 / 10]

/-- Average uplink communication cost (in bits per node) of Random-1 ($B = 1$) across the 7
deduction accuracy thresholds ($40\%$ through $70\%$). -/
@[nolint defsWithUnderscore]
def table1Random1Bits : Fin 7 → ℚ :=
  ![4023 / 10, 4969 / 10, 5443 / 10, 5916 / 10, 8283 / 10, 8519 / 10, 9466 / 10]

/-- Average uplink communication cost (in bits per node) of DISCD-2 ($B = 2$) across all 8
deduction accuracy thresholds ($40\%$ through $75\%$). -/
@[nolint defsWithUnderscore]
def table1Discd2Bits : Fin 8 → ℚ :=
  ![946 / 10, 1419 / 10, 2129 / 10, 2603 / 10, 2839 / 10, 5679 / 10, 6863 / 10, 8283 / 10]

/-- Average uplink communication cost (in bits per node) of Random-2 ($B = 2$) across all 8
deduction accuracy thresholds ($40\%$ through $75\%$). -/
@[nolint defsWithUnderscore]
def table1Random2Bits : Fin 8 → ℚ :=
  ![3549 / 10, 4496 / 10, 6389 / 10, 7573 / 10, 7809 / 10, 8046 / 10, 8756 / 10, 9466 / 10]

/-- At every deduction accuracy threshold from $40\%$ to $70\%$, DISCD-1 requires strictly fewer
bits of communication per node than Random-1. -/
theorem table1_discd1_lt_random1 (i : Fin 7) :
    table1Discd1Bits i < table1Random1Bits i := by
  fin_cases i <;> norm_num [table1Discd1Bits, table1Random1Bits]

/-- At every deduction accuracy threshold from $40\%$ to $75\%$, DISCD-2 requires strictly fewer
bits of communication per node than Random-2. -/
theorem table1_discd2_lt_random2 (i : Fin 8) :
    table1Discd2Bits i < table1Random2Bits i := by
  fin_cases i <;> norm_num [table1Discd2Bits, table1Random2Bits]

/-- Across the 7 shared accuracy thresholds ($40\%$ to $70\%$), DISCD-1 saves an average of
$1893.4 / 7 = 18934 / 70 \approx 270.49$ bits per node compared to Random-1. -/
theorem table1_discd1_avg_saving :
    (∑ i : Fin 7, (table1Random1Bits i - table1Discd1Bits i)) / 7 = 18934 / 70 := by
  norm_num [Fin.sum_univ_seven, table1Random1Bits, table1Discd1Bits]

/-- Across all 8 accuracy thresholds ($40\%$ to $75\%$), DISCD-2 saves an average of
$2532.3 / 8 = 25323 / 80 = 316.5375$ bits per node compared to Random-2. -/
theorem table1_discd2_avg_saving :
    (∑ i : Fin 8, (table1Random2Bits i - table1Discd2Bits i)) / 8 = 25323 / 80 := by
  norm_num [Fin.sum_univ_eight, table1Random2Bits, table1Discd2Bits]

end Papers.arxiv_2502_05744
