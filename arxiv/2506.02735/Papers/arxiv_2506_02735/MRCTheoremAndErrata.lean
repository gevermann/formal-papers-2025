module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2506_02735.CrossChannelMoments
public import Papers.arxiv_2506_02735.PlacementOptimization
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Approximate MRC SINR/Rate Theorem and Discrepancy Counterexamples

This module completes the formalization of Section II-D, Section III-A, and Appendix A of Min
Fu, Lipeng Zhu, and Rui Zhang,
*Extremely Large-Scale Movable Antenna-Enabled Multiuser Communications: Modeling and Optimization*
(`arXiv:2506.02735v1`), and provides explicit counterexample theorems for the two source
discrepancies identified in Section II-A (`MA_Placement.tex`, lines 237--238) and Appendix A
(`\label{Eq:fdefine}`, line 1130).

## Main declarations

* `Papers.arxiv_2506_02735.userActivityMeasure`,
  `Papers.arxiv_2506_02735.jointSystemMeasure`,
  `Papers.arxiv_2506_02735.expectedAchievableRate`,
  `Papers.arxiv_2506_02735.expectedWeightedSumRate`,
  `Papers.arxiv_2506_02735.expectedMRCRate`,
  `Papers.arxiv_2506_02735.expectedMRCWeightedSumRate`: joint $(\bm{\alpha}, \bm{H})$ probability
  space and expected achievable/MRC rates.
* `Papers.arxiv_2506_02735.ratioOfExpectationsMRCSINR`,
  `Papers.arxiv_2506_02735.ratioOfExpectationsMRCRate`,
  `ratioOfExpectationsWeightedSumRate`: ratio-of-expectations MRC SINR, achievable rate, and
  expected weighted sum rate.
* `Papers.arxiv_2506_02735.ratioOfExpectationsMRCSINR_eq_approxMRCSINR`,
  `Papers.arxiv_2506_02735.ratioOfExpectationsMRCRate_eq_approxMRCRate`,
  `Papers.arxiv_2506_02735.ratioOfExpectationsWeightedSumRate_eq_approxWeightedSumRate`:
  Theorem 1 equating the exact ratio-of-expectations MRC SINR,
  rate, and weighted sum rate to the closed-form expressions with `auxFCorr`.
* `Papers.arxiv_2506_02735.erratum_maStepY_escapes_maRegion`,
  `Papers.arxiv_2506_02735.erratum_linearIndex_not_injective`: counterexamples for the Section
  II-A candidate-grid sampling and linear indexing formulas.
* `Papers.arxiv_2506_02735.erratum_auxF_ne_auxFCorr`,
  `Papers.arxiv_2506_02735.erratum_auxF_fourthMoment_mismatch`,
  `Papers.arxiv_2506_02735.erratum_mrcSINR_mismatch_with_auxF`: counterexamples for the extra
  factor of $M$ in Eq..

## Source correspondence

* Section II-D & III-A & Appendix A:
  `expectedAchievableRate`, `expectedMRCRate`,
  `ratioOfExpectationsMRCSINR_eq_joint_expectation_ratio`,
  `ratioOfExpectationsMRCSINR_eq_approxMRCSINR`,
  `ratioOfExpectationsMRCRate_eq_approxMRCRate`,
  `ratioOfExpectationsWeightedSumRate_eq_approxWeightedSumRate`.
* Formalization notes (`MA_Placement.tex`, lines 237--238 and `\label{Eq:fdefine}`, line 1130):
  `erratum_maStepY_escapes_maRegion`, `erratum_linearIndex_not_injective`,
  `erratum_auxF_ne_auxFCorr`, `erratum_auxF_fourthMoment_mismatch`,
  `erratum_mrcSINR_mismatch_with_auxF`.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix unitInterval
open MeasureTheory ProbabilityTheory

section MRCTheoremAndErrata

/-- Marginal Bernoulli user-activity measure on $\mathbb{R}$ assigning probability $1 - p$ to $0$
and probability $p$ to $1$ (`Section II-B`, Eq. (6)),
  defined via `ProbabilityTheory.bernoulliMeasure`. -/
noncomputable abbrev bernoulliActivityMeasure (p : ℝ) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) (Set.projIcc 0 1 zero_le_one p)

theorem bernoulliActivityMeasure_def (p : ℝ) :
    bernoulliActivityMeasure p =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) (Set.projIcc 0 1 zero_le_one p) := rfl

/-- For every $p \in \mathbb{R}$, `bernoulliActivityMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliActivityMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliActivityMeasure p) := by
  rw [bernoulliActivityMeasure_def]; infer_instance

/-- For $p \in [0, 1]$, `bernoulliActivityMeasure p` assigns real probability $p$ to $\{1\}$
(`Section II-B`, Eq. (6)). -/
theorem bernoulliActivityMeasure_real_singleton_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliActivityMeasure p).real ({1} : Set ℝ) = p := by
  rw [bernoulliActivityMeasure_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    _ (MeasurableSet.singleton 1) (Set.mem_singleton 1) (by simp)]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩)

/-- For $p \in [0, 1]$, `bernoulliActivityMeasure p` assigns real probability $1 - p$ to $\{0\}$
(`Section II-B`, Eq. (6)). -/
theorem bernoulliActivityMeasure_real_singleton_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliActivityMeasure p).real ({0} : Set ℝ) = 1 - p := by
  rw [bernoulliActivityMeasure_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
    _ (MeasurableSet.singleton 0) (by simp) (Set.mem_singleton 0),
    Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩]

/-- The expectation of the identity function under `bernoulliActivityMeasure p` equals $p$. -/
theorem integral_id_bernoulliActivityMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x : ℝ, x ∂bernoulliActivityMeasure p = p := by
  rw [bernoulliActivityMeasure_def, ProbabilityTheory.integral_bernoulliMeasure,
    Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩]
  simp

/-- Joint product probability measure of independent Bernoulli grid-activity indicators
$\bm{\alpha} = (\alpha_1, \dots, \alpha_K) \in \{0, 1\}^K$ with $\mathbb{P}(\alpha_k = 1) = \rho_k$
(`Section II-B`, Eq. (6)). -/
noncomputable def userActivityMeasure {K : ℕ} (ρ : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  Measure.pi fun i : Fin K ↦ bernoulliActivityMeasure (ρ i)

theorem userActivityMeasure_def {K : ℕ} (ρ : Fin K → ℝ) :
    userActivityMeasure ρ = Measure.pi fun i : Fin K ↦ bernoulliActivityMeasure (ρ i) := rfl

/-- `userActivityMeasure ρ` is a probability measure. -/
theorem isProbabilityMeasure_userActivityMeasure {K : ℕ} (ρ : Fin K → ℝ) :
    IsProbabilityMeasure (userActivityMeasure ρ) := by
  rw [userActivityMeasure_def]; infer_instance

/-- The expected grid-activity indicator $\mathbb{E}[\alpha_i]$ under `userActivityMeasure ρ`
equals $\rho_i$ (`Appendix A`, line 1077). -/
theorem integral_userActivity_eval_eq {K : ℕ} {ρ : Fin K → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1) (i : Fin K) :
    ∫ α : Fin K → ℝ, α i ∂userActivityMeasure ρ = ρ i := by
  have hmp := measurePreserving_eval (fun j : Fin K ↦ bernoulliActivityMeasure (ρ j)) i
  rw [← integral_id_bernoulliActivityMeasure (hρ0 i) (hρ1 i), ← hmp.map_eq, userActivityMeasure_def]
  exact (integral_map (measurable_pi_apply (X := fun _ : Fin K ↦ ℝ) i).aemeasurable
    measurable_id.aestronglyMeasurable).symm

/-- Joint product probability measure over user-activity indicators $\bm{\alpha}$ and channel
realizations $\omega$ (`Section II-D`, Eq. (18)). -/
noncomputable def jointSystemMeasure {K N₀ : ℕ} (idx : Type*) [Fintype idx]
    (ρ : Fin K → ℝ) (βNLoS : Fin K → Fin N₀ → ℝ) :
    Measure ((Fin K → ℝ) × ChannelSampleOmega K N₀ idx) :=
  (userActivityMeasure ρ).prod (jointChannelMeasure idx βNLoS)

/-- Expected achievable uplink rate
$R_k(\bm{\Phi}) = \mathbb{E}_{\bm{\alpha}_{-k}, \bm{H}}\{\log_2(1 + \gamma_k)\}$
for a user in grid $k$ (conditioned on $\alpha_k = 1$) under receive combining vector $\bm{v}_k$
(`Section II-D`). -/
noncomputable def expectedAchievableRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (v : (Fin K → ℝ) → ChannelSampleOmega K N₀ (Fin MV × Fin MH) →
      Fin N → Fin MV × Fin MH → ℂ) (k : Fin K) : ℝ :=
  ∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
    Real.logb 2 (1 + instSINR PBar s.1
      (fun i ↦ selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u i s.2))
      (v (Function.update s.1 k 1) s.2) k)
    ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS

/-- Expected weighted sum rate $R_{\mathrm{sum}}(\bm{\Phi}) = \sum_{k=1}^K \rho_k R_k(\bm{\Phi})$
(`Section II-D`). -/
noncomputable def expectedWeightedSumRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (v : Fin K → (Fin K → ℝ) → ChannelSampleOmega K N₀ (Fin MV × Fin MH) →
      Fin N → Fin MV × Fin MH → ℂ) : ℝ :=
  ∑ k : Fin K, ρ k * expectedAchievableRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u (v k) k

/-- Expected achievable uplink rate under MRC
$R_k^{\mathrm{MR}}(\bm{\Phi}) = \mathbb{E}_{\bm{\alpha}_{-k}, \bm{H}}\{\log_2(1 +
\gamma_k^{\mathrm{MR}})\}$
(`Section III-A`). -/
noncomputable def expectedMRCRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) : ℝ :=
  ∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
    Real.logb 2 (1 + mrcSINR PBar s.1 Φ
      (fun i ↦ virtualChannelRV MV MH lam dV dH ξLoS βLoS u i s.2) k)
    ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS

/-- Expected weighted sum rate under MRC
$R_{\mathrm{sum}}^{\mathrm{MR}}(\bm{\Phi}) = \sum_{k=1}^K \rho_k R_k^{\mathrm{MR}}(\bm{\Phi})$
(`Section III-A`, line 510). -/
noncomputable def expectedMRCWeightedSumRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin K, ρ k * expectedMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k

/-- Substituting the MRC combining vector
$\bm{v}_k = (\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k$ into `expectedAchievableRate` yields
`expectedMRCRate`. -/
theorem expectedAchievableRate_mrc_eq_expectedMRCRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) :
    expectedAchievableRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u
        (fun _ ω ↦ selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)) k =
      expectedMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k := by
  unfold expectedAchievableRate expectedMRCRate
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [instSINR_mrc_eq PBar s.1 hΦ
    (fun i ↦ virtualChannelRV MV MH lam dV dH ξLoS βLoS u i s.2) k]

/-- When all interfering grids have zero transmit power ($\bar{P}_i = 0$ for all $i \ne k$),
`expectedMRCRate` reduces to `interferenceFreeExpectedRate` (`Section V-A`, line 929). -/
theorem expectedMRCRate_eq_interferenceFreeExpectedRate_of_zero_interference {K N N₀ : ℕ}
    (MV MH : ℕ) (lam dV dH : ℝ) (PBar ρ : Fin K → ℝ)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K)
    (hnoInt : ∀ i ∈ Finset.univ.erase k, PBar i = 0) :
    expectedMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k =
      interferenceFreeExpectedRate MV MH lam dV dH PBar Φ ξLoS βLoS βNLoS u k := by
  have : IsProbabilityMeasure (userActivityMeasure ρ) :=
    isProbabilityMeasure_userActivityMeasure ρ
  let μα : Measure (Fin K → ℝ) := userActivityMeasure ρ
  let μω : Measure (ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :=
    jointChannelMeasure (Fin MV × Fin MH) βNLoS
  let g : ChannelSampleOmega K N₀ (Fin MV × Fin MH) → ℝ := fun ω ↦
    Real.logb 2 (1 + PBar k * (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re)
  have hinteg : ∀ (s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH)),
      Real.logb 2 (1 + mrcSINR PBar s.1 Φ
        (fun i ↦ virtualChannelRV MV MH lam dV dH ξLoS βLoS u i s.2) k) = g s.2 := by
    rintro ⟨α, ω⟩
    congr 2
    rw [mrcSINR_def]
    have hzero : (∑ i ∈ Finset.univ.erase k, PBar i * α i *
        Complex.normSq (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          ∑ m : Fin MV × Fin MH,
            star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
              virtualChannelRV MV MH lam dV dH ξLoS βLoS u i ω n₀ m)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hnoInt i hi]
    rw [hzero, zero_add]
    have hinner := selectedChannel_inner_eq_weighted_sum hΦ
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
    have hself : ∀ n₀ : Fin N₀,
        (∑ m : Fin MV × Fin MH,
          star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
            virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) =
        ((∑ m : Fin MV × Fin MH,
          Complex.normSq (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) : ℝ) : ℂ) := by
      intro n₀
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hz_eq : (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
        ∑ m : Fin MV × Fin MH,
          star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
            virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) =
        ((selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re : ℂ) := by
      simp_rw [hself]
      have hcast : (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          ((∑ m : Fin MV × Fin MH,
            Complex.normSq (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) : ℝ) : ℂ)) =
          ((∑ n₀ : Fin N₀, selectionVec Φ n₀ *
            ∑ m : Fin MV × Fin MH,
              Complex.normSq (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) : ℝ) : ℂ) := by
        push_cast; rfl
      have hre : (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re =
          ∑ n₀ : Fin N₀, selectionVec Φ n₀ *
            ∑ m : Fin MV × Fin MH,
              Complex.normSq (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) := by
        change (∑ n : Fin N, ∑ m : Fin MV × Fin MH,
          star (selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m) *
            selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m).re = _
        rw [hinner]
        simp_rw [hself]
        rw [hcast, Complex.ofReal_re]
      rw [hre, hcast]
    rw [hz_eq, Complex.normSq_ofReal, Complex.ofReal_re]
    set X : ℝ := (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re
    by_cases hX : X = 0
    · simp [hX]
    · rw [show PBar k * (X * X) / X = PBar k * X by field_simp]
  rw [expectedMRCRate, jointSystemMeasure,
    integral_congr_ae (Filter.Eventually.of_forall hinteg)]
  have h1 : (fun s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦ g s.2) =
      fun s ↦ (1 : ℝ) * g s.2 := by ext s; ring
  rw [h1, integral_prod_mul (fun _ : Fin K → ℝ ↦ (1 : ℝ)) g, integral_const, probReal_univ,
    one_smul, one_mul, interferenceFreeExpectedRate_def]

/-- Ratio-of-expectations MRC SINR
$\tilde{\gamma}_k^{\mathrm{MR}} =
\frac{\bar{P}_k \mathbb{E}\{|\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes
\mathbf{I}_M)\bm{\bar{h}}_k|^2\}}
{\sum_{i \ne k} \bar{P}_i \rho_i \mathbb{E}\{|\bm{\bar{h}}_k^{\sf H}
(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_i|^2\} +
\mathbb{E}\{\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes
\mathbf{I}_M)\bm{\bar{h}}_k\}}$
from Appendix A. -/
noncomputable def ratioOfExpectationsMRCSINR {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) : ℝ :=
  (PBar k *
      ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω)
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS) /
    ((∑ i ∈ Finset.univ.erase k,
        PBar i * ρ i *
          ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω)
            ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS) +
      ∫ ω, (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS)

theorem ratioOfExpectationsMRCSINR_def {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) :
    ratioOfExpectationsMRCSINR MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k =
      (PBar k *
          ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω)
            ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS) /
        ((∑ i ∈ Finset.univ.erase k,
            PBar i * ρ i *
              ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω)
                ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS) +
          ∫ ω, (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re
            ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS) := rfl

/-- Over the joint user-activity and channel measure `jointSystemMeasure`, the ratio of
expected desired-signal power to expected interference-plus-noise power in `\label{Eq:SINRMR1}`
evaluates $\mathbb{E}[\alpha_i] =
  \rho_i$ (`Appendix A`, line 1077) to `ratioOfExpectationsMRCSINR`. -/
theorem ratioOfExpectationsMRCSINR_eq_joint_expectation_ratio {K N N₀ : ℕ} (MV MH : ℕ)
    (lam dV dH : ℝ) (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K)
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1) :
    (∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
        PBar k * Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k s.2)
          ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS) /
      ((∑ i ∈ Finset.univ.erase k,
          ∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
            PBar i * s.1 i *
              Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i s.2)
            ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS) +
        ∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
          (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k s.2).re
            ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS) =
      ratioOfExpectationsMRCSINR MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k := by
  have : IsProbabilityMeasure (userActivityMeasure ρ) :=
    isProbabilityMeasure_userActivityMeasure ρ
  let μα : Measure (Fin K → ℝ) := userActivityMeasure ρ
  let μω : Measure (ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :=
    jointChannelMeasure (Fin MV × Fin MH) βNLoS
  have hsnd : ∀ f : ChannelSampleOmega K N₀ (Fin MV × Fin MH) → ℝ,
      (∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
        f s.2 ∂(μα.prod μω)) = ∫ ω, f ω ∂μω := by
    intro f
    have h1 : (fun s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦ f s.2) =
        fun s ↦ (1 : ℝ) * f s.2 := by ext s; ring
    rw [h1, integral_prod_mul (fun _ : Fin K → ℝ ↦ (1 : ℝ)) f, integral_const, probReal_univ,
      one_smul, one_mul]
  have hnum :
      (∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
          PBar k * Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k s.2)
            ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS) =
        PBar k * ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω)
          ∂μω := by
    rw [jointSystemMeasure, hsnd (fun ω ↦
      PBar k * Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω)),
      integral_const_mul]
  have hnoise :
      (∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
          (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k s.2).re
            ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS) =
        ∫ ω, (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re ∂μω :=
    hsnd fun ω ↦ (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re
  have hinterf : ∀ i ∈ Finset.univ.erase k,
      (∫ s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH),
          PBar i * s.1 i *
            Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i s.2)
          ∂jointSystemMeasure (Fin MV × Fin MH) ρ βNLoS) =
        PBar i * ρ i *
          ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω) ∂μω := by
    intro i hi
    have hrewrite :
        (fun s : (Fin K → ℝ) × ChannelSampleOmega K N₀ (Fin MV × Fin MH) ↦
          PBar i * s.1 i *
            Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i s.2)) =
          fun s ↦ (PBar i * s.1 i) *
            Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i s.2) := by
      ext s; ring
    rw [jointSystemMeasure, hrewrite,
      integral_prod_mul (fun α : Fin K → ℝ ↦ PBar i * α i)
        (fun ω ↦ Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω)),
      integral_const_mul, integral_userActivity_eval_eq hρ0 hρ1 i]
  rw [ratioOfExpectationsMRCSINR_def, hnum, hnoise, Finset.sum_congr rfl hinterf]

/-- Ratio-of-expectations achievable uplink rate under MRC
$\tilde{R}_k^{\mathrm{MR}}(\bm{\Phi}) = \log_2(1 + \tilde{\gamma}_k^{\mathrm{MR}})$
(`Appendix A`). -/
noncomputable def ratioOfExpectationsMRCRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + ratioOfExpectationsMRCSINR MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k)

theorem ratioOfExpectationsMRCRate_def {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) :
    ratioOfExpectationsMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k =
      Real.logb 2
        (1 + ratioOfExpectationsMRCSINR MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k) := rfl

/-- Ratio-of-expectations expected weighted sum rate under MRC
$\sum_{k=1}^K \rho_k \tilde{R}_k^{\mathrm{MR}}(\bm{\Phi})$. -/
noncomputable def ratioOfExpectationsWeightedSumRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin K, ρ k * ratioOfExpectationsMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k

theorem ratioOfExpectationsWeightedSumRate_def {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) :
    ratioOfExpectationsWeightedSumRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u =
      ∑ k : Fin K,
        ρ k * ratioOfExpectationsMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k := rfl

/-- Closed-form identity for the ratio-of-expectations MRC SINR: substituting the first-,
second-, and fourth-order channel moments into
`\label{Eq:SINRMR1}` yields `approxMRCSINR` parameterized by `selectionVec Φ` and the
unit-normalized factor `auxFCorr`. -/
theorem ratioOfExpectationsMRCSINR_eq_approxMRCSINR {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K)
    (hξ : ∀ j n₀, ξLoS j n₀ = 0 ∨ ξLoS j n₀ = 1)
    (hβLoS : ∀ j n₀, 0 ≤ βLoS j n₀)
    (hβNLoS : ∀ j n₀, 0 < βNLoS j n₀) :
    ratioOfExpectationsMRCSINR MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k =
      approxMRCSINR (MV * MH) PBar ρ
        (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
        (fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
        (fun j i n₀ ↦ spatialCorrFactor MV MH lam dV dH (u j n₀) (u i n₀))
        (fun j i n₀ ↦
          auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (fun j i n₀ ↦
          auxQ (MV * MH) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (selectionVec Φ) k := by
  rw [ratioOfExpectationsMRCSINR_def, approxMRCSINR_def,
    integral_normSq_selectedChannelInner_self_eq MV MH lam dV dH hΦ u
      (hξ k) (hβLoS k) (hβNLoS k),
    integral_selectedChannelInner_self_eq MV MH lam dV dH hΦ u
      (hξ k) (hβLoS k) (fun n₀ ↦ le_of_lt (hβNLoS k n₀))]
  congr 1
  have hcross :
      (∑ i ∈ Finset.univ.erase k, PBar i * ρ i *
          ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω)
            ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS) =
        ∑ n₀ : Fin N₀, selectionVec Φ n₀ *
          (∑ i ∈ Finset.univ.erase k, PBar i * ρ i *
            totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) *
            totalPathGain (ξLoS i n₀) (βLoS i n₀) (βNLoS i n₀) *
            (spatialCorrFactor MV MH lam dV dH (u k n₀) (u i n₀) *
                auxG (ricianRatio (βLoS k n₀) (βNLoS k n₀))
                  (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS k n₀) (ξLoS i n₀) +
              auxQ (MV * MH) (ricianRatio (βLoS k n₀) (βNLoS k n₀))
                (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS k n₀) (ξLoS i n₀))) := by
    have hterm_i : ∀ i ∈ Finset.univ.erase k,
        PBar i * ρ i *
          ∫ ω, Complex.normSq (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k i ω)
            ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS =
          ∑ n₀ : Fin N₀, selectionVec Φ n₀ *
            (PBar i * ρ i *
              totalPathGain (ξLoS k n₀) (βLoS k n₀) (βNLoS k n₀) *
              totalPathGain (ξLoS i n₀) (βLoS i n₀) (βNLoS i n₀) *
              (spatialCorrFactor MV MH lam dV dH (u k n₀) (u i n₀) *
                  auxG (ricianRatio (βLoS k n₀) (βNLoS k n₀))
                    (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS k n₀) (ξLoS i n₀) +
                auxQ (MV * MH) (ricianRatio (βLoS k n₀) (βNLoS k n₀))
                  (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS k n₀) (ξLoS i n₀))) := by
      intro i hi
      have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
      rw [integral_normSq_selectedChannelInner_of_ne MV MH lam dV dH hΦ u hki
          hξ hβLoS hβNLoS,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₀ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm_i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hcross, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₀ _ ↦ by ring

/-- Theorem 1: closed-form expression
for the ratio-of-expectations MRC achievable uplink rate $\tilde{R}_k^{\mathrm{MR}}(\bm{\Phi})$
using `auxFCorr`. -/
theorem ratioOfExpectationsMRCRate_eq_approxMRCRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (k : Fin K)
    (hξ : ∀ j n₀, ξLoS j n₀ = 0 ∨ ξLoS j n₀ = 1)
    (hβLoS : ∀ j n₀, 0 ≤ βLoS j n₀)
    (hβNLoS : ∀ j n₀, 0 < βNLoS j n₀) :
    ratioOfExpectationsMRCRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u k =
      approxMRCRate (MV * MH) PBar ρ
        (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
        (fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
        (fun j i n₀ ↦ spatialCorrFactor MV MH lam dV dH (u j n₀) (u i n₀))
        (fun j i n₀ ↦
          auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (fun j i n₀ ↦
          auxQ (MV * MH) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (selectionVec Φ) k := by
  rw [ratioOfExpectationsMRCRate_def, approxMRCRate_def,
    ratioOfExpectationsMRCSINR_eq_approxMRCSINR MV MH lam dV dH PBar ρ hΦ u k
      hξ hβLoS hβNLoS]

/-- Closed-form expression for the ratio-of-expectations MRC expected weighted sum rate across
all $K$ user grids. -/
theorem ratioOfExpectationsWeightedSumRate_eq_approxWeightedSumRate {K N N₀ : ℕ}
    (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar ρ : Fin K → ℝ) {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (hξ : ∀ j n₀, ξLoS j n₀ = 0 ∨ ξLoS j n₀ = 1)
    (hβLoS : ∀ j n₀, 0 ≤ βLoS j n₀)
    (hβNLoS : ∀ j n₀, 0 < βNLoS j n₀) :
    ratioOfExpectationsWeightedSumRate MV MH lam dV dH PBar ρ Φ ξLoS βLoS βNLoS u =
      approxWeightedSumRate (MV * MH) PBar ρ
        (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
        (fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
        (fun j i n₀ ↦ spatialCorrFactor MV MH lam dV dH (u j n₀) (u i n₀))
        (fun j i n₀ ↦
          auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (fun j i n₀ ↦
          auxQ (MV * MH) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (selectionVec Φ) := by
  rw [ratioOfExpectationsWeightedSumRate_def, approxWeightedSumRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ratioOfExpectationsMRCRate_eq_approxMRCRate MV MH lam dV dH PBar ρ hΦ u k
    hξ hβLoS hβNLoS]

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample to Section II-A (`MA_Placement.tex`, line 238): defining the horizontal
candidate sampling interval as $\Delta_{\mathrm{MA}}^y = (y_{\mathrm{MA}}^{\max} -
y_{\mathrm{MA}}^{\min}) / K_y$ with user-grid denominator $K_y = 21$ instead of candidate count
$N_y = 101$ on the Section V region $[-50.5, 50.5] \times [-15, 15]$ places candidate index
$n_y = 22$ outside $\mathcal{C}_{\mathrm{MA}}$. -/
theorem erratum_maStepY_escapes_maRegion :
    let yMin : ℝ := -50.5
    let yMax : ℝ := 50.5
    let zMin : ℝ := -15
    let zMax : ℝ := 15
    let Ky : ℕ := 21
    let Nz : ℕ := 30
    let deltaYWrong : ℝ := (yMax - yMin) / (Ky : ℝ)
    let deltaZ : ℝ := (zMax - zMin) / (Nz : ℝ)
    let rWrong : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![0, yMin + (22 - 1 / 2) * deltaYWrong, zMin + (1 - 1 / 2) * deltaZ]
    rWrong ∉ maRegion yMin yMax zMin zMax := by
  intro yMin yMax zMin zMax Ky Nz deltaYWrong deltaZ rWrong hmem
  rw [mem_maRegion_iff] at hmem
  have hupper : rWrong 1 ≤ yMax := hmem.2.2.1
  dsimp [rWrong, deltaYWrong, yMin, yMax, Ky] at hupper
  norm_num at hupper

/-- Counterexample to Section II-A (`MA_Placement.tex`, line 237): the 1-indexed linear index
mapping $(n_y, n_z) \mapsto n_y + (n_z - 1) N_z$ with $1 \le n_y \le N_y$ and
$1 \le n_z \le N_z$ collides whenever $N_y > N_z$ (on Section V's $N_y = 101, N_z = 30$, both
$(31, 1)$ and $(1, 2)$ map to $31$). -/
theorem erratum_linearIndex_not_injective :
    let Ny : ℕ := 101
    let Nz : ℕ := 30
    let idxWrong : ℕ × ℕ → ℕ := fun p ↦ p.1 + (p.2 - 1) * Nz
    1 ≤ (31 : ℕ) ∧ (31 : ℕ) ≤ Ny ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ Nz ∧
      1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ Ny ∧ 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ Nz ∧
      ((31 : ℕ), (1 : ℕ)) ≠ (1, 2) ∧ idxWrong (31, 1) = idxWrong (1, 2) := by
  decide

/-- Counterexample to Appendix A (`\label{Eq:fdefine}`, `MA_Placement.tex`, line 1130): for any
subarray with $M \ge 2$ elements, $\xi_{\mathrm{LoS}} \in \{0, 1\}$, $\beta_{\mathrm{LoS}} \ge 0$,
and $\beta_{\mathrm{NLoS}} > 0$, the paper's `auxF` differs strictly from the true unit-normalized
factor `auxFCorr`. -/
theorem erratum_auxF_ne_auxFCorr {M : ℕ} (hM : 2 ≤ M) {ξLoS βLoS βNLoS : ℝ}
    (hξ : ξLoS = 0 ∨ ξLoS = 1) (hβLoS : 0 ≤ βLoS) (hβNLoS : 0 < βNLoS) :
    auxF M (ricianRatio βLoS βNLoS) ξLoS ≠ auxFCorr (ricianRatio βLoS βNLoS) ξLoS := by
  rw [auxF_eq_mul_auxFCorr]
  have hcorr_pos : 0 < auxFCorr (ricianRatio βLoS βNLoS) ξLoS := by
    rw [auxFCorr_def, ricianRatio_def]
    have hκ : 0 ≤ βLoS / βNLoS := div_nonneg hβLoS (le_of_lt hβNLoS)
    rcases hξ with rfl | rfl
    · norm_num
    · have hnum : 0 < 2 * (βLoS / βNLoS) * 1 + 1 := by linarith
      have hden : 0 < ((βLoS / βNLoS) * 1 + 1) ^ 2 := by positivity
      exact div_pos hnum hden
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hM)
  intro heq
  have hlt : 1 * auxFCorr (ricianRatio βLoS βNLoS) ξLoS <
      (M : ℝ) * auxFCorr (ricianRatio βLoS βNLoS) ξLoS :=
    mul_lt_mul_of_pos_right hM_gt hcorr_pos
  linarith

/-- Explicit $M = 2$ fourth-moment counterexample to Eq.: for a single
user ($K = 1$), single subarray ($N = 1$), single candidate position ($N_0 = 1$), and
$1 \times 2$ UPA ($M = 2$) under pure Rayleigh NLoS fading ($\xi_{\mathrm{LoS}} = 0,
\beta_{\mathrm{LoS}} = 0, \beta_{\mathrm{NLoS}} = 1$), the exact fourth moment
$\mathbb{E}\{|\bm{\bar{h}}_0^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi}\otimes
\mathbf{I}_2)\bm{\bar{h}}_0|^2\} = 6$, whereas substituting Eq.'s
`auxF` into Eq. gives $8 \ne 6$. -/
theorem erratum_auxF_fourthMoment_mismatch :
    let Φ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let ξLoS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let βLoS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let βNLoS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let u : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
    (∫ ω, Complex.normSq (selectedChannelInnerRV 1 2 1 0.5 0.5 Φ ξLoS βLoS u 0 0 ω)
        ∂jointChannelMeasure (Fin 1 × Fin 2) βNLoS = 6) ∧
      ((2 : ℝ) ^ 2 * (selectionVec Φ 0 * totalPathGain (ξLoS 0 0) (βLoS 0 0) (βNLoS 0 0)) ^ 2 +
        (2 : ℝ) * (selectionVec Φ 0 *
          (totalPathGain (ξLoS 0 0) (βLoS 0 0) (βNLoS 0 0) ^ 2 *
            auxF (1 * 2) (ricianRatio (βLoS 0 0) (βNLoS 0 0)) (ξLoS 0 0))) = 8) := by
  intro Φ ξLoS βLoS βNLoS u
  have hΦ : IsPlacementMatrix Φ := by
    have hΦ_eq : Φ = placementMatrix ℝ (fun _ : Fin 1 ↦ (0 : Fin 1)) := by
      ext i j
      fin_cases i; fin_cases j
      simp [Φ, placementMatrix_apply]
    rw [hΦ_eq, isPlacementMatrix_placementMatrix_iff_injective]
    exact Function.injective_of_subsingleton _
  have hsel : selectionVec Φ 0 = 1 := by
    simp [selectionVec_apply, Φ]
  refine ⟨?_, ?_⟩
  · rw [integral_normSq_selectedChannelInner_self_eq 1 2 1 0.5 0.5 hΦ u
      (fun _ ↦ Or.inl rfl) (fun _ ↦ le_refl 0) (fun _ ↦ zero_lt_one)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hsel,
      totalPathGain_def, auxFCorr_def, ricianRatio_def, ξLoS, βLoS, βNLoS]
    norm_num
  · simp only [hsel, totalPathGain_def, auxF_def, ricianRatio_def, ξLoS, βLoS, βNLoS]
    norm_num

/-- Direct SINR counterexample to Eq. with verbatim
Eq. `auxF`: for $K = 1, N = 1, N_0 = 1$, $1 \times 2$ UPA ($M = 2$),
$\bar{P}_0 = 1, \rho_0 = 1$, and pure Rayleigh NLoS fading ($\xi_{\mathrm{LoS}} = 0,
\beta_{\mathrm{LoS}} = 0, \beta_{\mathrm{NLoS}} = 1$), the exact ratio-of-expectations MRC SINR
equals $3$, whereas `approxMRCSINR` evaluated with `auxF` yields $4 \ne 3$. -/
theorem erratum_mrcSINR_mismatch_with_auxF :
    let Φ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let PBar : Fin 1 → ℝ := fun _ ↦ 1
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    let ξLoS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let βLoS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let βNLoS : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let u : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
    ratioOfExpectationsMRCSINR 1 2 1 0.5 0.5 PBar ρ Φ ξLoS βLoS βNLoS u 0 = 3 ∧
      approxMRCSINR (1 * 2) PBar ρ
        (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
        (fun j n₀ ↦ auxF (1 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
        (fun j i n₀ ↦ spatialCorrFactor 1 2 1 0.5 0.5 (u j n₀) (u i n₀))
        (fun j i n₀ ↦
          auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (fun j i n₀ ↦
          auxQ (1 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
            (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
        (selectionVec Φ) 0 = 4 := by
  intro Φ PBar ρ ξLoS βLoS βNLoS u
  have hΦ : IsPlacementMatrix Φ := by
    have hΦ_eq : Φ = placementMatrix ℝ (fun _ : Fin 1 ↦ (0 : Fin 1)) := by
      ext i j; fin_cases i; fin_cases j; simp [Φ, placementMatrix_apply]
    rw [hΦ_eq, isPlacementMatrix_placementMatrix_iff_injective]
    exact Function.injective_of_subsingleton _
  have hsel : selectionVec Φ 0 = 1 := by simp [selectionVec_apply, Φ]
  refine ⟨?_, ?_⟩
  · rw [ratioOfExpectationsMRCSINR_eq_approxMRCSINR 1 2 1 0.5 0.5 PBar ρ hΦ u 0
      (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ le_refl 0) (fun _ _ ↦ zero_lt_one)]
    simp only [approxMRCSINR_def, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, Finset.sum_singleton, hsel, totalPathGain_def, auxFCorr_def,
      ricianRatio_def, PBar]
    norm_num
  · simp only [approxMRCSINR_def, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, Finset.sum_singleton, hsel, totalPathGain_def, auxF_def,
      ricianRatio_def, PBar, ξLoS, βLoS, βNLoS]
    norm_num

/-- Non-vacuity witness for Theorem 1 on a non-degenerate
two-user ($K = 2$), two-subarray ($N = 2$), three-candidate ($N_0 = 3$), $2 \times 2$ UPA
($M = 4$) XL-MA system with mixed LoS/NLoS visibility and distinct user positions. -/
theorem nonvacuity_theorem1_two_user :
    let Φ : Matrix (Fin 2) (Fin 3) ℝ := placementMatrix ℝ (![0, 2] : Fin 2 → Fin 3)
    let PBar : Fin 2 → ℝ := ![100, 100]
    let ρ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    let ξLoS : Fin 2 → Fin 3 → ℝ := fun k n₀ ↦ if k = 0 ∧ n₀ = 0 then 1 else 0
    let βLoS : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1 / 100
    let βNLoS : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1 / 1000
    let u : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k n₀ ↦
      waveVec (@maCandidatePos (-3) 3 1 3 3 1 n₀)
        (@ueGridCenter 10 20 (-4) 4 0 2 1 3 1 ⟨k.val, by omega⟩)
    IsPlacementMatrix Φ ∧
      (∀ k : Fin 2,
        ratioOfExpectationsMRCSINR 2 2 1 0.5 0.5 PBar ρ Φ ξLoS βLoS βNLoS u k =
          approxMRCSINR (2 * 2) PBar ρ
            (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
            (fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
            (fun j i n₀ ↦ spatialCorrFactor 2 2 1 0.5 0.5 (u j n₀) (u i n₀))
            (fun j i n₀ ↦
              auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
                (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
            (fun j i n₀ ↦
              auxQ (2 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
                (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
            (selectionVec Φ) k) ∧
      (ratioOfExpectationsWeightedSumRate 2 2 1 0.5 0.5 PBar ρ Φ ξLoS βLoS βNLoS u =
        approxWeightedSumRate (2 * 2) PBar ρ
          (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
          (fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
          (fun j i n₀ ↦ spatialCorrFactor 2 2 1 0.5 0.5 (u j n₀) (u i n₀))
          (fun j i n₀ ↦
            auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
              (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
          (fun j i n₀ ↦
            auxQ (2 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
              (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
          (selectionVec Φ)) := by
  intro Φ PBar ρ ξLoS βLoS βNLoS u
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 3) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hΦ : IsPlacementMatrix Φ := (isPlacementMatrix_placementMatrix_iff_injective _).mpr hinj
  have hξ : ∀ j n₀, ξLoS j n₀ = 0 ∨ ξLoS j n₀ = 1 := by
    intro j n₀; dsimp [ξLoS]; split_ifs <;> simp
  exact ⟨hΦ,
    fun k ↦ ratioOfExpectationsMRCSINR_eq_approxMRCSINR 2 2 1 0.5 0.5 PBar ρ hΦ u k
      hξ (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num),
    ratioOfExpectationsWeightedSumRate_eq_approxWeightedSumRate 2 2 1 0.5 0.5 PBar ρ hΦ u
      hξ (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)⟩

end MRCTheoremAndErrata

end Papers.arxiv_2506_02735
