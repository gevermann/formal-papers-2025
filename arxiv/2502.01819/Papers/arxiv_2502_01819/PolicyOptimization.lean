module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyang Zhao, Haoxian Chen, Ji Zhang, David
   D. Yao, Wenpin Tang, "Score as Action: Fine-Tuning Diffusion Generative Models by
   Continuous-time Reinforcement Learning", arXiv:2502.01819 (v1),
   https://arxiv.org/abs/2502.01819. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2502_01819.PolicyGradient
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Papers.arxiv_2502_01819.ScoreAsAction

/-!
# Continuous-Time Policy Optimization for Score-Based Diffusion Models

This module formalizes Section 4.2 (`Continuous-time TRPO/PPO`), Appendix B.3 (proof of the
continuous-time TRPO/PPO performance-approximation gap bound), and Appendix C.2 (the
continuous-time clipped PPO algorithm for diffusion models) of *Score as Action: Fine-Tuning
Diffusion Generative Models by Continuous-time Reinforcement Learning* (`arXiv:2502.01819v1`) under
standard Lean axioms, building on `Papers.arxiv_2502_01819.PolicyGradient` and
`Papers.arxiv_2502_01819.ScoreAsAction`.

## Main declarations

* `Papers.arxiv_2502_01819.HasBoundedRewardAndQ`,
  `Papers.arxiv_2502_01819.abs_integral_reward_sub_le_mul_sqrt_klDiv`,
  `Papers.arxiv_2502_01819.klDiv_toReal_sub_klDiv_toReal_eq`,
  `Papers.arxiv_2502_01819.abs_klDiv_toReal_sub_le`,
  `Papers.arxiv_2502_01819.abs_terminalKLObjective_sub_le_sqrt_klDiv`,
  `Papers.arxiv_2502_01819.abs_integral_qValue_le_mul_sqrt_klDiv`,
  `Papers.arxiv_2502_01819.abs_localApproxObjective_sub_le_mul_sqrt_klDiv`,
  `Papers.arxiv_2502_01819.toReal_klDiv_terminalMarginal_le_mul_integral_policyKL`,
  `Papers.arxiv_2502_01819.abs_terminalKLObjective_sub_le_sqrt_policyKL`,
  `Papers.arxiv_2502_01819.abs_value_sub_localApprox_le_mul_sqrt_klDiv`,
  `Papers.arxiv_2502_01819.localApprox_sub_mul_sqrt_klDiv_le_value`:
  Bounded reward and $q$-value assumption, Pinsker-based reward, KL, and density-linked local
  approximation difference bounds, Girsanov terminal-to-policy KL bound, and the continuous-time
  TRPO/PPO difference bound.
* `Papers.arxiv_2502_01819.ppoClip`, `Papers.arxiv_2502_01819.ppoPointwiseSurrogate`,
  `Papers.arxiv_2502_01819.ppoSurrogateObjective`, `Papers.arxiv_2502_01819.ppoBatchObjective`,
  `Papers.arxiv_2502_01819.valueBatchMSELoss`:
  Continuous-time clipped PPO surrogate objective and minibatch update objectives.
* `Papers.arxiv_2502_01819.continuousTime_performance_difference_policyPerformance`:
  Performance-difference corollary in terms of `policyPerformance`.

## Source correspondence

* Section 4.2 (`CRL4DM_arxiv.tex`, lines 612–664).
* Appendix B.3 (`CRL4DM_arxiv.tex`, lines 1073–1185).
* Appendix C.2 (`CRL4DM_arxiv.tex`, lines 1201–1242).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2502_01819

variable {d p : ℕ} {A C : Type*}

/-! ### Section 4.2 and Appendix B.3: Continuous-Time TRPO/PPO Difference Bound -/

/-- Assumption of bounded terminal reward model and bounded continuous-time $q$-value function:
$0 < M$, $|\mathrm{RM}(c, x)| \le M$ for all $(c, x)$, and $|q(t, x, a)| \le M$ for all
$(t, x, a)$. -/
def HasBoundedRewardAndQ (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ (∀ c x, |RM c x| ≤ M) ∧ (∀ t x a, |q t x a| ≤ M)

theorem hasBoundedRewardAndQ_def (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (M : ℝ) :
    HasBoundedRewardAndQ RM q M ↔
      0 < M ∧ (∀ c x, |RM c x| ≤ M) ∧ (∀ t x a, |q t x a| ≤ M) := by rfl

@[grind =]
theorem hasBoundedRewardAndQ_iff (RM : C → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (M : ℝ) :
    HasBoundedRewardAndQ RM q M ↔
      0 < M ∧ (∀ c x, |RM c x| ≤ M) ∧ (∀ t x a, |q t x a| ≤ M) := by rfl

/-- For any two finite measures $\mu, \nu$ and any measurable function $f$ bounded by $|f(x)| \le M$
almost everywhere with respect to $\mu$ and $\nu$, the integral difference satisfies
$|\int f\,\mathrm{d}\nu - \int f\,\mathrm{d}\mu| \le M\,\mathrm{tvDist}(\mu, \nu)$. -/
private theorem abs_integral_sub_le_mul_tvDist_ae
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → ℝ} {M : ℝ} (hf : Measurable f)
    (hBdd_μ : ∀ᵐ x ∂μ, |f x| ≤ M) (hBdd_ν : ∀ᵐ x ∂ν, |f x| ≤ M) :
    |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ M * tvDist μ ν := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  set j := s.toJordanDecomposition
  have h_meas_eq : μ + j.negPart = ν + j.posPart := by
    ext A hA; rw [← measureReal_eq_measureReal_iff]
    simp only [Measure.real, FunLike.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hs1 : s A = μ.real A - ν.real A := Measure.toSignedMeasure_sub_apply hA
    have hs2 : s A = j.posPart.real A - j.negPart.real A :=
      s.apply_eq_posPart_real_sub_negPart_real hA
    simp only [Measure.real] at hs1 hs2; linarith
  obtain ⟨S, hS, hpos_S, hneg_Sc⟩ := j.mutuallySingular
  have hj_pos_le : j.posPart ≤ μ := by
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    have h1 : j.posPart (A ∩ S) = 0 :=
      nonpos_iff_eq_zero.mp (hpos_S ▸ measure_mono Set.inter_subset_right)
    have h2 : j.negPart (A \ S) = 0 := by
      rw [Set.sdiff_eq]; exact nonpos_iff_eq_zero.mp (hneg_Sc ▸ measure_mono Set.inter_subset_right)
    have h_eq : (ν + j.posPart) (A \ S) = (μ + j.negPart) (A \ S) := by rw [h_meas_eq]
    calc j.posPart A = j.posPart (A ∩ S) + j.posPart (A \ S) :=
          (measure_inter_add_sdiff A hS).symm
      _ = j.posPart (A \ S) := by rw [h1, zero_add]
      _ ≤ ν (A \ S) + j.posPart (A \ S) := le_add_self
      _ = (μ + j.negPart) (A \ S) := h_eq
      _ = μ (A \ S) := by rw [add_apply, h2, add_zero]
      _ ≤ μ A := measure_mono Set.sdiff_subset
  have hj_neg_le : j.negPart ≤ ν := by
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    have h1 : j.negPart (A ∩ Sᶜ) = 0 :=
      nonpos_iff_eq_zero.mp (hneg_Sc ▸ measure_mono Set.inter_subset_right)
    have h2 : j.posPart (A \ Sᶜ) = 0 := by
      rw [Set.sdiff_eq, compl_compl]
      exact nonpos_iff_eq_zero.mp (hpos_S ▸ measure_mono Set.inter_subset_right)
    have h_eq : (μ + j.negPart) (A \ Sᶜ) = (ν + j.posPart) (A \ Sᶜ) := by rw [h_meas_eq]
    calc j.negPart A = j.negPart (A ∩ Sᶜ) + j.negPart (A \ Sᶜ) :=
          (measure_inter_add_sdiff A hS.compl).symm
      _ = j.negPart (A \ Sᶜ) := by rw [h1, zero_add]
      _ ≤ μ (A \ Sᶜ) + j.negPart (A \ Sᶜ) := le_add_self
      _ = (ν + j.posPart) (A \ Sᶜ) := h_eq
      _ = ν (A \ Sᶜ) := by rw [add_apply, h2, add_zero]
      _ ≤ ν A := measure_mono Set.sdiff_subset
  have hBdd_pos : ∀ᵐ x ∂j.posPart, ‖f x‖ ≤ M := by
    filter_upwards [(Measure.absolutelyContinuous_of_le hj_pos_le).ae_le hBdd_μ] with x hx
    rwa [Real.norm_eq_abs]
  have hBdd_neg : ∀ᵐ x ∂j.negPart, ‖f x‖ ≤ M := by
    filter_upwards [(Measure.absolutelyContinuous_of_le hj_neg_le).ae_le hBdd_ν] with x hx
    rwa [Real.norm_eq_abs]
  have h_int_μ : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (by filter_upwards [hBdd_μ] with x hx; rwa [Real.norm_eq_abs])
  have h_int_ν : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable M
    (by filter_upwards [hBdd_ν] with x hx; rwa [Real.norm_eq_abs])
  have h_int_pos : Integrable f j.posPart := Integrable.of_bound hf.aestronglyMeasurable M hBdd_pos
  have h_int_neg : Integrable f j.negPart := Integrable.of_bound hf.aestronglyMeasurable M hBdd_neg
  have h_sum_eq :
      (∫ x, f x ∂μ) + (∫ x, f x ∂j.negPart) = (∫ x, f x ∂ν) + (∫ x, f x ∂j.posPart) := by
    rw [← integral_add_measure h_int_μ h_int_neg, h_meas_eq, integral_add_measure h_int_ν h_int_pos]
  have h_sub_eq : (∫ x, f x ∂ν) - (∫ x, f x ∂μ) = (∫ x, f x ∂j.negPart) - (∫ x, f x ∂j.posPart) :=
    by linarith
  have h_pos_bound : |∫ x, f x ∂j.posPart| ≤ M * j.posPart.real Set.univ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le_const hBdd_pos
  have h_neg_bound : |∫ x, f x ∂j.negPart| ≤ M * j.negPart.real Set.univ := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le_const hBdd_neg
  have h_tv : tvDist μ ν = j.posPart.real Set.univ + j.negPart.real Set.univ := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_def, measureReal_def]
  rw [h_sub_eq, h_tv]
  calc |(∫ x, f x ∂j.negPart) - (∫ x, f x ∂j.posPart)| ≤
        |∫ x, f x ∂j.negPart| + |∫ x, f x ∂j.posPart| := abs_sub _ _
    _ ≤ M * j.negPart.real Set.univ + M * j.posPart.real Set.univ :=
        add_le_add h_neg_bound h_pos_bound
    _ = M * (j.posPart.real Set.univ + j.negPart.real Set.univ) := by ring

/-- Real-valued Pinsker inequality for probability measures: whenever $\mathrm{klDiv}\;\mu\;\nu \neq
\infty$, $\mathrm{tvDist}\;\mu\;\nu \le \sqrt{2\,(\mathrm{klDiv}\;\mu\;\nu).\mathrm{toReal}}$. -/
private theorem tvDist_le_sqrt_two_mul_klDiv
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞) :
    tvDist μ ν ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have h_pinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have h_top : 2 * klDiv μ ν ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl
  have h_real := ENNReal.toReal_mono h_top h_pinsker
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h_real
  rw [← tvDist] at h_real; exact Real.le_sqrt_of_sq_le h_real

/-- General Pinsker integral difference bound under almost-everywhere boundedness: for any two
probability measures $\mu, \nu$ with $\mathrm{klDiv}\;\mu\;\nu \neq \infty$ and any measurable
function $f$ satisfying $|f(x)| \le M$ $\mu$-a.e. and $\nu$-a.e.,
$|\int f\,\mathrm{d}\nu - \int f\,\mathrm{d}\mu| \le
M\sqrt{2\,(\mathrm{klDiv}\;\mu\;\nu).\mathrm{toReal}}$. -/
private theorem abs_integral_sub_le_mul_sqrt_klDiv_ae
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ} {M : ℝ}
    (hkl : klDiv μ ν ≠ ∞) (hf : Measurable f)
    (hBdd_μ : ∀ᵐ x ∂μ, |f x| ≤ M) (hBdd_ν : ∀ᵐ x ∂ν, |f x| ≤ M) :
    |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ M * Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have hM : 0 ≤ M := by
    rcases Filter.Eventually.exists (hBdd_μ.and (ae_of_all μ fun x ↦ abs_nonneg (f x))) with
      ⟨x, hxM, hx0⟩
    exact hx0.trans hxM
  exact (abs_integral_sub_le_mul_tvDist_ae hf hBdd_μ hBdd_ν).trans
    (mul_le_mul_of_nonneg_left (tvDist_le_sqrt_two_mul_klDiv hkl) hM)

/-- General Pinsker integral difference bound: for any two probability measures $\mu, \nu$ with
$\mathrm{klDiv}\;\mu\;\nu \neq \infty$ and any measurable function $f$ bounded by $|f(x)| \le M$,
$|\int f\,\mathrm{d}\nu - \int f\,\mathrm{d}\mu| \le
M\sqrt{2\,(\mathrm{klDiv}\;\mu\;\nu).\mathrm{toReal}}$. -/
private theorem abs_integral_sub_le_mul_sqrt_klDiv
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ} {M : ℝ}
    (hkl : klDiv μ ν ≠ ∞) (hf : Measurable f) (hBdd : ∀ x, |f x| ≤ M) :
    |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ M * Real.sqrt (2 * (klDiv μ ν).toReal) :=
  abs_integral_sub_le_mul_sqrt_klDiv_ae hkl hf (ae_of_all _ hBdd) (ae_of_all _ hBdd)

/-- Bounded terminal reward difference bound via Pinsker's inequality: for any two terminal
probability distributions $p^{\hat{\theta}}, p^\theta$ with $\mathrm{KL}(p^\theta \,\|\,
p^{\hat{\theta}}) \neq \infty$ and any measurable reward model satisfying $|\mathrm{RM}(c, x)| \le
M$,
$|\int \mathrm{RM}(c, x)\,\mathrm{d}p^{\hat{\theta}}(x) - \int \mathrm{RM}(c,
x)\,\mathrm{d}p^\theta(x)| \le M \sqrt{2\,(\mathrm{KL}(p^\theta \,\|\,
p^{\hat{\theta}})).\mathrm{toReal}}$. -/
theorem abs_integral_reward_sub_le_mul_sqrt_klDiv
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (c : C)
    (pHat pTheta : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pHat] [IsProbabilityMeasure pTheta]
    {M : ℝ} (hkl : klDiv pTheta pHat ≠ ∞) (hMeas : Measurable (RM c)) (hBdd : ∀ x, |RM c x| ≤ M) :
    |(∫ x, RM c x ∂pHat) - (∫ x, RM c x ∂pTheta)| ≤
      M * Real.sqrt (2 * (klDiv pTheta pHat).toReal) :=
  abs_integral_sub_le_mul_sqrt_klDiv hkl hMeas hBdd

/-- Exact Kullback-Leibler divergence difference identity: for probability measures
$p^\theta \ll p^{\hat{\theta}} \ll p^{\theta_{\mathrm{pre}}}$ with integrable log-likelihood ratios,
$\mathrm{KL}(p^{\hat{\theta}} \,\|\, p^{\theta_{\mathrm{pre}}}) -
\mathrm{KL}(p^\theta \,\|\, p^{\theta_{\mathrm{pre}}}) =
-\mathrm{KL}(p^\theta \,\|\, p^{\hat{\theta}}) +
\left(\int \mathrm{llr}\;p^{\hat{\theta}}\;p^{\theta_{\mathrm{pre}}}\,\mathrm{d}p^{\hat{\theta}} -
\int \mathrm{llr}\;p^{\hat{\theta}}\;p^{\theta_{\mathrm{pre}}}\,\mathrm{d}p^\theta\right)$. -/
theorem klDiv_toReal_sub_klDiv_toReal_eq
    {pTheta pHat pPre : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure pTheta] [IsProbabilityMeasure pHat] [IsProbabilityMeasure pPre]
    (h_ac_hat : pTheta ≪ pHat) (h_ac_pre : pHat ≪ pPre)
    (h_int_theta_hat : Integrable (llr pTheta pHat) pTheta)
    (h_int_hat_pre_theta : Integrable (llr pHat pPre) pTheta) :
    (klDiv pHat pPre).toReal - (klDiv pTheta pPre).toReal =
      -(klDiv pTheta pHat).toReal +
        ((∫ x, llr pHat pPre x ∂pHat) - (∫ x, llr pHat pPre x ∂pTheta)) := by
  have h_ac_theta_pre : pTheta ≪ pPre := h_ac_hat.trans h_ac_pre
  have h1 : (klDiv pHat pPre).toReal = ∫ x, llr pHat pPre x ∂pHat :=
    toReal_klDiv_of_measure_eq h_ac_pre (by simp)
  have h2 : (klDiv pTheta pPre).toReal = ∫ x, llr pTheta pPre x ∂pTheta :=
    toReal_klDiv_of_measure_eq h_ac_theta_pre (by simp)
  have h3 : (klDiv pTheta pHat).toReal = ∫ x, llr pTheta pHat x ∂pTheta :=
    toReal_klDiv_of_measure_eq h_ac_hat (by simp)
  have h_chain := TauCeti.llr_add_llr h_ac_hat h_ac_theta_pre
  have h_int_sum : (∫ x, llr pTheta pPre x ∂pTheta) =
      (∫ x, llr pTheta pHat x ∂pTheta) + (∫ x, llr pHat pPre x ∂pTheta) := by
    rw [← integral_congr_ae h_chain, Pi.add_def, integral_add h_int_theta_hat h_int_hat_pre_theta]
  rw [h1, h2, h3, h_int_sum]; ring

/-- Under the bounded log-ratio hypothesis
$|\mathrm{llr}\;p^{\hat{\theta}}\;p^{\theta_{\mathrm{pre}}}(x)| \le C_3$
($p^{\theta_{\mathrm{pre}}}$-a.e.), the KL divergence difference is bounded by
$|\mathrm{KL}(p^{\hat{\theta}} \,\|\, p^{\theta_{\mathrm{pre}}}) -
\mathrm{KL}(p^\theta \,\|\, p^{\theta_{\mathrm{pre}}})| \le
\mathrm{KL}(p^\theta \,\|\, p^{\hat{\theta}}) +
C_3 \sqrt{2\,\mathrm{KL}(p^\theta \,\|\, p^{\hat{\theta}})}$. -/
theorem abs_klDiv_toReal_sub_le
    {pTheta pHat pPre : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure pTheta] [IsProbabilityMeasure pHat] [IsProbabilityMeasure pPre]
    {C₃ : ℝ} (h_ac_hat : pTheta ≪ pHat) (h_ac_pre : pHat ≪ pPre)
    (h_int_theta_hat : Integrable (llr pTheta pHat) pTheta)
    (h_llr_bdd : ∀ᵐ x ∂pPre, |llr pHat pPre x| ≤ C₃) :
    |(klDiv pHat pPre).toReal - (klDiv pTheta pPre).toReal| ≤
      (klDiv pTheta pHat).toReal + C₃ * Real.sqrt (2 * (klDiv pTheta pHat).toReal) := by
  have h_bdd_hat : ∀ᵐ x ∂pHat, |llr pHat pPre x| ≤ C₃ := h_ac_pre.ae_le h_llr_bdd
  have h_bdd_theta : ∀ᵐ x ∂pTheta, |llr pHat pPre x| ≤ C₃ := h_ac_hat.ae_le h_bdd_hat
  have h_int_hat_pre_theta : Integrable (llr pHat pPre) pTheta :=
    Integrable.of_bound (measurable_llr pHat pPre).aestronglyMeasurable C₃
      (by filter_upwards [h_bdd_theta] with x hx; rwa [Real.norm_eq_abs])
  have h_kl_ne_top : klDiv pTheta pHat ≠ ∞ := klDiv_ne_top h_ac_hat h_int_theta_hat
  have h_id :=
    klDiv_toReal_sub_klDiv_toReal_eq h_ac_hat h_ac_pre h_int_theta_hat h_int_hat_pre_theta
  have h_llr_diff : |(∫ x, llr pHat pPre x ∂pHat) - (∫ x, llr pHat pPre x ∂pTheta)| ≤
      C₃ * Real.sqrt (2 * (klDiv pTheta pHat).toReal) :=
    abs_integral_sub_le_mul_sqrt_klDiv_ae h_kl_ne_top (measurable_llr pHat pPre)
      h_bdd_theta h_bdd_hat
  rw [h_id]
  calc |-(klDiv pTheta pHat).toReal +
        ((∫ x, llr pHat pPre x ∂pHat) - (∫ x, llr pHat pPre x ∂pTheta))| ≤
        |-(klDiv pTheta pHat).toReal| +
          |(∫ x, llr pHat pPre x ∂pHat) - (∫ x, llr pHat pPre x ∂pTheta)| := abs_add_le _ _
    _ = (klDiv pTheta pHat).toReal +
          |(∫ x, llr pHat pPre x ∂pHat) - (∫ x, llr pHat pPre x ∂pTheta)| := by
      rw [abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ (klDiv pTheta pHat).toReal + C₃ * Real.sqrt (2 * (klDiv pTheta pHat).toReal) := by gcongr

/-- When $0 \le u \le 1$, we have $u \le \sqrt{u}$. -/
private theorem self_le_sqrt_of_le_one {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    u ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by nlinarith)

/-- Direct terminal KL-regularized performance difference bound in terms of the terminal KL
divergence $\mathrm{KL}(p^\theta \,\|\, p^{\hat{\theta}}) \le 1$:
$|V^{\hat{\theta}} - V^\theta| \le \left(M\sqrt{2} + |\beta|(1 + C_3\sqrt{2})\right)
\sqrt{(\mathrm{KL}(p^\theta \,\|\, p^{\hat{\theta}})).\mathrm{toReal}}$. -/
theorem abs_terminalKLObjective_sub_le_sqrt_klDiv
    (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pTheta pHat pPre : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pTheta] [IsProbabilityMeasure pHat] [IsProbabilityMeasure pPre]
    {M C₃ : ℝ} (hMeas : Measurable (RM c)) (hRM_bdd : ∀ x, |RM c x| ≤ M)
    (h_ac_hat : pTheta ≪ pHat) (h_ac_pre : pHat ≪ pPre)
    (h_int_theta_hat : Integrable (llr pTheta pHat) pTheta)
    (h_llr_bdd : ∀ᵐ x ∂pPre, |llr pHat pPre x| ≤ C₃)
    (h_kl_le_one : (klDiv pTheta pHat).toReal ≤ 1) :
    |terminalKLObjective RM β c pHat pPre - terminalKLObjective RM β c pTheta pPre| ≤
      (M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) *
        Real.sqrt (klDiv pTheta pHat).toReal := by
  have h_kl_ne_top : klDiv pTheta pHat ≠ ∞ := klDiv_ne_top h_ac_hat h_int_theta_hat
  have h_rew := abs_integral_reward_sub_le_mul_sqrt_klDiv RM c pHat pTheta h_kl_ne_top hMeas hRM_bdd
  have h_kl := abs_klDiv_toReal_sub_le h_ac_hat h_ac_pre h_int_theta_hat h_llr_bdd
  have h_sqrt_two : Real.sqrt (2 * (klDiv pTheta pHat).toReal) =
      Real.sqrt 2 * Real.sqrt (klDiv pTheta pHat).toReal := Real.sqrt_mul (by positivity) _
  have h_le_sqrt : (klDiv pTheta pHat).toReal ≤ Real.sqrt (klDiv pTheta pHat).toReal :=
    self_le_sqrt_of_le_one ENNReal.toReal_nonneg h_kl_le_one
  have h_split : terminalKLObjective RM β c pHat pPre - terminalKLObjective RM β c pTheta pPre =
      ((∫ x, RM c x ∂pHat) - (∫ x, RM c x ∂pTheta)) +
        (-(β * ((klDiv pHat pPre).toReal - (klDiv pTheta pPre).toReal))) := by
    simp only [terminalKLObjective_apply]; ring
  rw [h_split]
  calc |((∫ x, RM c x ∂pHat) - (∫ x, RM c x ∂pTheta)) +
        (-(β * ((klDiv pHat pPre).toReal - (klDiv pTheta pPre).toReal)))| ≤
        |(∫ x, RM c x ∂pHat) - (∫ x, RM c x ∂pTheta)| +
          |-(β * ((klDiv pHat pPre).toReal - (klDiv pTheta pPre).toReal))| := abs_add_le _ _
    _ = |(∫ x, RM c x ∂pHat) - (∫ x, RM c x ∂pTheta)| +
          |β| * |(klDiv pHat pPre).toReal - (klDiv pTheta pPre).toReal| := by rw [abs_neg, abs_mul]
    _ ≤ M * Real.sqrt (2 * (klDiv pTheta pHat).toReal) +
          |β| * ((klDiv pTheta pHat).toReal + C₃ * Real.sqrt (2 * (klDiv pTheta pHat).toReal)) :=
      add_le_add h_rew (mul_le_mul_of_nonneg_left h_kl (abs_nonneg β))
    _ ≤ M * (Real.sqrt 2 * Real.sqrt (klDiv pTheta pHat).toReal) +
          |β| * (Real.sqrt (klDiv pTheta pHat).toReal +
            C₃ * (Real.sqrt 2 * Real.sqrt (klDiv pTheta pHat).toReal)) := by
      rw [h_sqrt_two]; gcongr
    _ = (M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) *
          Real.sqrt (klDiv pTheta pHat).toReal := by ring

/-- Pointwise action-integral bound for the local approximation gap: when $\int q(t, x,
a)\,\mathrm{d}\pi^\theta(a \mid t, x) = 0$ and $|q(t, x, a)| \le M$, Pinsker's inequality gives
$|\int q(t, x, a)\,\mathrm{d}\pi^{\hat{\theta}}(a \mid t, x)| \le
M\sqrt{2\,(\mathrm{KL}(\pi^\theta(\cdot \mid t, x) \,\|\, \pi^{\hat{\theta}}(\cdot \mid t,
x))).\mathrm{toReal}}$. -/
theorem abs_integral_qValue_le_mul_sqrt_klDiv [MeasurableSpace A]
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (πTheta πHat : ℝ → EuclideanSpace ℝ (Fin d) → Measure A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    [IsProbabilityMeasure (πTheta t x)] [IsProbabilityMeasure (πHat t x)]
    (hkl : klDiv (πTheta t x) (πHat t x) ≠ ∞) (hq_meas : Measurable (q t x))
    (hq_bdd : ∀ a, |q t x a| ≤ M) (hq_zero : (∫ a, q t x a ∂(πTheta t x)) = 0) :
    |∫ a, q t x a ∂(πHat t x)| ≤
      M * Real.sqrt (2 * (klDiv (πTheta t x) (πHat t x)).toReal) := by
  simpa [hq_zero] using abs_integral_sub_le_mul_sqrt_klDiv hkl hq_meas hq_bdd

/-- Cauchy-Schwarz / Jensen inequality for the square-root function with respect to any finite
measure $\mu$: for any nonnegative integrable function $f$,
$\int \sqrt{f(z)}\,\mathrm{d}\mu(z) \le \sqrt{\mu.\mathrm{real}(\mathrm{univ})}
\sqrt{\int f(z)\,\mathrm{d}\mu(z)}$. -/
private theorem integral_sqrt_le_sqrt_measure_mul_sqrt_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hf_int : Integrable f μ)
    (hf_sqrt_int : Integrable (fun z ↦ Real.sqrt (f z)) μ) :
    (∫ z, Real.sqrt (f z) ∂μ) ≤
      Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ z, f z ∂μ) := by
  set S := ∫ z, Real.sqrt (f z) ∂μ
  set I := ∫ z, f z ∂μ
  set W := μ.real Set.univ
  have h_quad (u v : ℝ) : 2 * u * v * S ≤ v ^ 2 * I + u ^ 2 * W := by
    have h_point (z : α) : 2 * u * v * Real.sqrt (f z) ≤ v ^ 2 * f z + u ^ 2 := by
      have h_sq : 0 ≤ (v * Real.sqrt (f z) - u) ^ 2 := sq_nonneg _
      have h_s : Real.sqrt (f z) ^ 2 = f z := Real.sq_sqrt (hf_nonneg z)
      nlinarith
    have h_mono : (∫ z, 2 * u * v * Real.sqrt (f z) ∂μ) ≤ ∫ z, (v ^ 2 * f z + u ^ 2) ∂μ :=
      integral_mono (hf_sqrt_int.const_mul (2 * u * v))
        ((hf_int.const_mul (v ^ 2)).add (integrable_const (u ^ 2))) h_point
    rw [integral_const_mul, integral_add (hf_int.const_mul (v ^ 2)) (integrable_const (u ^ 2)),
      integral_const_mul, integral_const, smul_eq_mul] at h_mono
    linarith
  have hI : 0 ≤ I := integral_nonneg hf_nonneg
  have hW : 0 ≤ W := measureReal_nonneg
  by_cases hI0 : I = 0
  · rw [hI0, Real.sqrt_zero, mul_zero]; by_contra! hS
    have h := h_quad 1 ((W + 1) / (2 * S))
    have h_cancel : 2 * 1 * ((W + 1) / (2 * S)) * S = W + 1 := by field_simp [hS.ne']
    rw [hI0, h_cancel] at h; linarith
  · by_cases hW0 : W = 0
    · rw [hW0, Real.sqrt_zero, zero_mul]; by_contra! hS
      have h := h_quad ((I + 1) / (2 * S)) 1
      have h_cancel : 2 * ((I + 1) / (2 * S)) * 1 * S = I + 1 := by field_simp [hS.ne']
      rw [hW0, h_cancel] at h; linarith
    · have hI_pos : 0 < I := lt_of_le_of_ne hI (Ne.symm hI0)
      have hW_pos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
      have h := h_quad (Real.sqrt I) (Real.sqrt W)
      have hI_sq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
      have hW_sq : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
      have h_pos : 0 < Real.sqrt I * Real.sqrt W :=
        mul_pos (Real.sqrt_pos.mpr hI_pos) (Real.sqrt_pos.mpr hW_pos)
      nlinarith

/-- Monotonicity of Bochner integration when only the nonnegative upper bound is assumed
integrable. -/
private theorem integral_le_of_nonneg_of_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g h : α → ℝ} (hg : ∀ x, 0 ≤ g x) (hh : Integrable h μ) (hle : ∀ x, g x ≤ h x) :
    (∫ x, g x ∂μ) ≤ ∫ x, h x ∂μ := by
  by_cases hg_int : Integrable g μ
  · exact integral_mono hg_int hh hle
  · rw [integral_undef hg_int]; exact integral_nonneg fun x ↦ (hg x).trans (hle x)

/-- Local approximation difference bound: when $\pi^\theta(\cdot \mid t, x)$ and
$\pi^{\hat{\theta}}(\cdot \mid t, x)$ are probability densities with respect to $\nu$ with
$\int q(t, x, a)\,\pi^\theta(a \mid t, x)\,\mathrm{d}\nu(a) = 0$ and $|q(t, x, a)| \le M$,
applying importance sampling and Pinsker's inequality pointwise and Cauchy-Schwarz / Jensen over
$x \sim P_t$ and $t \in [0, T]$ yields
$|L^\theta(\hat{\theta}) - V^\theta| \le M\sqrt{2T}\left(\int_0^T \mathbb{E}[
\mathrm{KL}(\pi^\theta(\cdot \mid t, X_t) \,\|\, \pi^{\hat{\theta}}(\cdot \mid t,
X_t))]\,\mathrm{d}t\right)^{1/2}$. -/
theorem abs_localApproxObjective_sub_le_mul_sqrt_klDiv [MeasurableSpace A]
    (VTheta : ℝ) (πHat π : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) {M T : ℝ}
    (hP_prob : ∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (P t)) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hπ_meas : ∀ t ∈ Set.Icc 0 T, ∀ x, Measurable (π t x))
    (hπ_nn : ∀ t ∈ Set.Icc 0 T, ∀ x a, 0 ≤ π t x a)
    (hπHat_meas : ∀ t ∈ Set.Icc 0 T, ∀ x, Measurable (πHat t x))
    (hπHat_nn : ∀ t ∈ Set.Icc 0 T, ∀ x a, 0 ≤ πHat t x a)
    (hπ_prob : ∀ t ∈ Set.Icc 0 T, ∀ x,
      IsProbabilityMeasure (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a)))
    (hπHat_prob : ∀ t ∈ Set.Icc 0 T, ∀ x,
      IsProbabilityMeasure (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a)))
    (h_supp : ∀ t ∈ Set.Icc 0 T, ∀ x, ∀ᵐ a ∂ν, πHat t x a ≠ 0 → π t x a ≠ 0)
    (hq_meas : ∀ t ∈ Set.Icc 0 T, ∀ x, Measurable (q t x))
    (hq_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x a, |q t x a| ≤ M)
    (hq_zero : ∀ t ∈ Set.Icc 0 T, ∀ x, (∫ a, q t x a * π t x a ∂ν) = 0)
    (hkl_fin : ∀ t ∈ Set.Icc 0 T, ∀ x,
      klDiv (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a))
        (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a)) ≠ ∞)
    (h_kl_x_int : ∀ t ∈ Set.Icc 0 T,
      Integrable (fun x ↦
        (klDiv (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a))
          (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a))).toReal) (P t))
    (h_sqrt_x_int : ∀ t ∈ Set.Icc 0 T,
      Integrable (fun x ↦
        Real.sqrt (klDiv (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a))
          (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a))).toReal) (P t))
    (h_kl_t_int : IntegrableOn
      (fun t ↦ ∫ x,
        (klDiv (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a))
          (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a))).toReal ∂(P t)) (Set.Icc 0 T))
    (h_sqrt_t_int : IntegrableOn
      (fun t ↦ Real.sqrt (∫ x,
        (klDiv (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a))
          (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a))).toReal ∂(P t)))
      (Set.Icc 0 T)) :
    |localApproxObjective VTheta πHat π q P ν T - VTheta| ≤
      M * Real.sqrt (2 * T) *
        Real.sqrt (∫ t in Set.Icc 0 T, ∫ x,
          (klDiv (ν.withDensity fun a ↦ ENNReal.ofReal (π t x a))
            (ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a))).toReal ∂(P t)) := by
  let πM (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Measure A :=
    ν.withDensity fun a ↦ ENNReal.ofReal (π t x a)
  let πHatM (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Measure A :=
    ν.withDensity fun a ↦ ENNReal.ofReal (πHat t x a)
  have h_action_pinsker (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
      |∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν| ≤
        M * Real.sqrt (2 * (klDiv (πM t x) (πHatM t x)).toReal) := by
    let _ := hπ_prob t ht x
    let _ := hπHat_prob t ht x
    have h_eq_hat :
        (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) =
          ∫ a, q t x a ∂(πHatM t x) := by
      rw [integral_likelihoodRatio_mul_qValue_eq πHat π q ν t x (h_supp t ht x),
        integral_withDensity_eq_integral_toReal_smul₀
          (hπHat_meas t ht x).ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hπHat_nn t ht x a), smul_eq_mul, mul_comm]
    have h_eq_zero : (∫ a, q t x a ∂(πM t x)) = 0 := by
      rw [integral_withDensity_eq_integral_toReal_smul₀
          (hπ_meas t ht x).ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have h_rw : (fun a ↦ (ENNReal.ofReal (π t x a)).toReal • q t x a) =
          fun a ↦ q t x a * π t x a := by
        ext a; rw [ENNReal.toReal_ofReal (hπ_nn t ht x a), smul_eq_mul, mul_comm]
      rw [h_rw, hq_zero t ht x]
    rw [h_eq_hat]
    exact abs_integral_qValue_le_mul_sqrt_klDiv q πM πHatM t x (hkl_fin t ht x)
      (hq_meas t ht x) (hq_bdd t ht x) h_eq_zero
  have h_sub : localApproxObjective VTheta πHat π q P ν T - VTheta =
      ∫ t in Set.Icc 0 T,
        ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t) := by
    simp [localApproxObjective_apply]
  rw [h_sub]
  have h_step_x (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      |∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)| ≤
        (M * Real.sqrt 2) *
          Real.sqrt (∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) := by
    let _ := hP_prob t ht
    have h_point_x (x : EuclideanSpace ℝ (Fin d)) :
        |∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν| ≤
          (M * Real.sqrt 2) * Real.sqrt (klDiv (πM t x) (πHatM t x)).toReal := by
      have h := h_action_pinsker t ht x
      rw [Real.sqrt_mul (by positivity), ← mul_assoc] at h; exact h
    have h1 : |∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)| ≤
        ∫ x, |∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν| ∂(P t) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ ∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν)
    have h2 : (∫ x, |∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν| ∂(P t)) ≤
        (M * Real.sqrt 2) *
          ∫ x, Real.sqrt (klDiv (πM t x) (πHatM t x)).toReal ∂(P t) := by
      rw [← integral_const_mul]
      exact integral_le_of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        ((h_sqrt_x_int t ht).const_mul (M * Real.sqrt 2)) h_point_x
    have h3 : (∫ x, Real.sqrt (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) ≤
        Real.sqrt (∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) := by
      simpa using integral_sqrt_le_sqrt_measure_mul_sqrt_integral
        (fun _ ↦ ENNReal.toReal_nonneg) (h_kl_x_int t ht) (h_sqrt_x_int t ht)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hM (Real.sqrt_nonneg 2))))
  let μT : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hμT_real : μT.real Set.univ = T := by simp [μT, Measure.real, Real.volume_Icc, hT]
  have h_norm_t :
      |∫ t in Set.Icc 0 T,
          ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)| ≤
        ∫ t in Set.Icc 0 T,
          |∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μT)
      (fun t ↦ ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t))
  have h_ae_t : ∀ᵐ t ∂μT,
      |∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)| ≤
        (M * Real.sqrt 2) *
          Real.sqrt (∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h_step_x t ht
  have h_int_t_le :
      (∫ t in Set.Icc 0 T,
          |∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)|) ≤
        (M * Real.sqrt 2) * ∫ t in Set.Icc 0 T,
          Real.sqrt (∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) := by
    rw [← integral_const_mul]
    by_cases h_int_lhs : Integrable
        (fun t ↦ |∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)|) μT
    · exact integral_mono_ae h_int_lhs (h_sqrt_t_int.const_mul (M * Real.sqrt 2)) h_ae_t
    · rw [integral_undef h_int_lhs]; exact integral_nonneg fun _ ↦ by positivity
  have h_cs_t :
      (∫ t in Set.Icc 0 T,
          Real.sqrt (∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t))) ≤
        Real.sqrt T * Real.sqrt (∫ t in Set.Icc 0 T,
          ∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) := by
    simpa [hμT_real] using integral_sqrt_le_sqrt_measure_mul_sqrt_integral (μ := μT)
      (fun _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) h_kl_t_int h_sqrt_t_int
  calc |∫ t in Set.Icc 0 T,
        ∫ x, (∫ a, policyLikelihoodRatio πHat π t x a * q t x a * π t x a ∂ν) ∂(P t)| ≤
        (M * Real.sqrt 2) * ∫ t in Set.Icc 0 T,
          Real.sqrt (∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) :=
      h_norm_t.trans h_int_t_le
    _ ≤ (M * Real.sqrt 2) * (Real.sqrt T * Real.sqrt (∫ t in Set.Icc 0 T,
          ∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t))) :=
      mul_le_mul_of_nonneg_left h_cs_t (mul_nonneg hM (Real.sqrt_nonneg 2))
    _ = M * Real.sqrt (2 * T) * Real.sqrt (∫ t in Set.Icc 0 T,
          ∫ x, (klDiv (πM t x) (πHatM t x)).toReal ∂(P t)) := by
      rw [Real.sqrt_mul (by positivity)]; ring

/-- Exact isotropic covariance inverse identity: when $S = \sigma_{\mathrm{exp}}^2 I_d$ with
$\sigma_{\mathrm{exp}} \neq 0$, $\|v\|^2 = \sigma_{\mathrm{exp}}^2 \langle v, S^{-1} v \rangle$
for every $v \in \mathbb{R}^d$. -/
theorem isotropic_cov_inv_bound (S : Matrix (Fin d) (Fin d) ℝ) {σExp : ℝ} (hσ : σExp ≠ 0)
    (hS : S = σExp ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = σExp ^ 2 * ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  have hpos : σExp ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hS_inv : S⁻¹ = (σExp ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hS]; refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hpos, one_smul]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [hS_inv, map_smul, LinearMap.smul_apply, h1, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hpos]

/-- Girsanov-tilted path measure for the score-difference drift
$b_t(\omega) = g(T - t)(\mu(t, X_t(\omega), c) - \hat{\mu}(t, X_t(\omega), c))$ with stochastic
logarithm `L_T`. -/
def scoreGirsanovPathMeasure {Ω : Type*} [MeasurableSpace Ω]
    (Q_path : Measure Ω) (L_T : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Measure Ω :=
  Q_path.withDensity fun ω ↦ ENNReal.ofReal
    (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
      ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2))

theorem scoreGirsanovPathMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (Q_path : Measure Ω) (L_T : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X =
      Q_path.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)) := by rfl

@[simp, grind =]
theorem scoreGirsanovPathMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (Q_path : Measure Ω) (L_T : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (c : C) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X =
      Q_path.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
          ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)) := by rfl

/-- Girsanov terminal-to-policy KL bound: under Girsanov exponential tilting between the policies
$\pi^\theta = \mathcal{N}(\mu, S)$ and $\pi^{\hat{\theta}} = \mathcal{N}(\hat{\mu}, S)$ with
$g(T - t)^2 \le B_g^2$ and $\|v\|^2 \le \lambda_{\max}\langle v, S_t^{-1} v\rangle$, the
terminal-marginal KL divergence $\mathrm{KL}(P_{\mathrm{path}}.\mathrm{map}(X_T) \,\|\,
Q_{\mathrm{path}}.\mathrm{map}(X_T))$ is finite and bounded by
$(B_g^2 \lambda_{\max}) \int_0^T \mathbb{E}_{X_t \sim P_t}[
\mathrm{KL}(\pi^\theta(\cdot \mid t, X_t, c) \,\|\, \pi^{\hat{\theta}}(\cdot \mid t, X_t, c))]
\,\mathrm{d}t$. -/
theorem toReal_klDiv_terminalMarginal_le_mul_integral_policyKL
    {Ω : Type*} [MeasurableSpace Ω] (Q_path : Measure Ω) [IsProbabilityMeasure Q_path]
    (L_T L_tilde : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (c : C) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {lamMax B_g : ℝ}
    (hP_prob : IsProbabilityMeasure (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (h_meas : AEMeasurable (fun ω ↦ L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
      ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2) Q_path)
    (h_shift : ∀ᵐ ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X),
      L_T ω = L_tilde ω + ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
    (hL_tilde_int : Integrable L_tilde (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hL_tilde_zero :
      (∫ ω, L_tilde ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)) = 0)
    (hE_int : Integrable
      (fun ω ↦ ∫ t in Set.Icc 0 T, ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
      (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hXT_meas : Measurable (X T))
    (hX_meas : ∀ t ∈ Set.Icc 0 T,
      AEMeasurable (X t) (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hS_pos : ∀ t ∈ Set.Icc 0 T, (S t).PosDef) (_hlam : 0 ≤ lamMax)
    (hS_bdd : ∀ t ∈ Set.Icc 0 T, ∀ v, ‖v‖ ^ 2 ≤ lamMax * ⟪v, (S t)⁻¹.toEuclideanLin v⟫)
    (hBg : 0 ≤ B_g) (hg_bdd : ∀ t ∈ Set.Icc 0 T, (g (T - t)) ^ 2 ≤ B_g ^ 2)
    (hEnergy_prod : Integrable (Function.uncurry fun t ω ↦
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod
        (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)))
    (hkl_x_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ (klDiv
      (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal)
      ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))
    (hkl_t_int : IntegrableOn (fun t ↦ ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
        (exploratoryGaussianPolicy μHat S t x c)).toReal
        ∂((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t))) (Set.Icc 0 T)) :
    let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
    klDiv (P_path.map (X T)) (Q_path.map (X T)) ≠ ∞ ∧
      (klDiv (P_path.map (X T)) (Q_path.map (X T))).toReal ≤ (B_g ^ 2 * lamMax) *
        ∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
          (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t)) := by
  let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
  let _ := hP_prob
  have hP_eq : P_path = Q_path.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)) := rfl
  let b : ℝ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)
  have hkl_path : klDiv P_path Q_path =
      ENNReal.ofReal (2⁻¹ * ∫ ω, (∫ t in Set.Icc 0 T, ‖b t ω‖ ^ 2) ∂P_path) := by
    rw [hP_eq]
    exact klDiv_girsanovPathMeasure_eq_half_energy Q_path L_T L_tilde b T
      (hP_eq ▸ hP_prob) h_meas (hP_eq ▸ h_shift) (hP_eq ▸ hL_tilde_int)
      (hP_eq ▸ hL_tilde_zero) (hP_eq ▸ hE_int)
  have hkl_ne_top : klDiv P_path Q_path ≠ ⊤ := by rw [hkl_path]; exact ENNReal.ofReal_ne_top
  have hkl_marg_ne_top : klDiv (P_path.map (X T)) (Q_path.map (X T)) ≠ ∞ :=
    ne_top_of_le_ne_top hkl_ne_top (klDiv_map_le P_path Q_path hXT_meas)
  have hkl_toReal : (klDiv P_path Q_path).toReal = ∫ ω, (∫ t in Set.Icc 0 T,
      (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2) ∂P_path := by
    rw [hP_eq]
    exact toReal_klDiv_girsanovPathMeasure_eq_half_energy Q_path L_T L_tilde g μ μHat T c X
      (hP_eq ▸ hP_prob) h_meas (hP_eq ▸ h_shift) (hP_eq ▸ hL_tilde_int)
      (hP_eq ▸ hL_tilde_zero) (hP_eq ▸ hE_int)
  have h_marg_le := toReal_klDiv_terminalMarginal_le_half_energy P_path Q_path
    g μ μHat T c X hXT_meas hkl_ne_top hkl_toReal
  have h_t_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (∫ ω, (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2 ∂P_path) ≤
        (B_g ^ 2 * lamMax) * ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
          (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hEnergy_prod.prod_right_ae] with t ht h_int_ω
    have h_meas_kl := (hkl_x_int t ht).aestronglyMeasurable
    have h_int_kl : Integrable (fun ω ↦ (B_g ^ 2 * lamMax) *
        (klDiv (exploratoryGaussianPolicy μ S t (X t ω) c)
          (exploratoryGaussianPolicy μHat S t (X t ω) c)).toReal) P_path :=
      ((integrable_map_measure h_meas_kl (hX_meas t ht)).mp (hkl_x_int t ht)).const_mul _
    have h_mono := integral_mono h_int_ω h_int_kl fun ω ↦ by
      have h_mul : (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2 ≤
          (B_g ^ 2 / 2) * (lamMax * ⟪μ t (X t ω) c - μHat t (X t ω) c,
            (S t)⁻¹.toEuclideanLin (μ t (X t ω) c - μHat t (X t ω) c)⟫) :=
        mul_le_mul (by linarith [hg_bdd t ht]) (hS_bdd t ht _) (sq_nonneg _)
          (div_nonneg (pow_nonneg hBg 2) zero_le_two)
      rw [toReal_klDiv_exploratoryGaussianPolicy μ μHat S t (X t ω) c (hS_pos t ht)]
      dsimp only [Function.uncurry]; linarith
    rwa [integral_const_mul, ← integral_map (hX_meas t ht) h_meas_kl] at h_mono
  refine ⟨hkl_marg_ne_top, h_marg_le.trans ?_⟩
  rw [(integral_integral_swap hEnergy_prod).symm, ← integral_const_mul]
  exact integral_mono_ae hEnergy_prod.integral_prod_left (hkl_t_int.const_mul _) h_t_ae

/-- Direct performance difference bound in terms of the integrated expected policy KL divergence,
derived from `toReal_klDiv_terminalMarginal_le_mul_integral_policyKL`:
$|V^{\hat{\theta}} - V^\theta| \le \left(M\sqrt{2} + |\beta|(1 + C_3\sqrt{2})\right)
B_g \sqrt{\lambda_{\max}} \left(\int_0^T \mathbb{E}_{X_t \sim P_t}[\mathrm{KL}(
\pi^\theta(\cdot \mid t, X_t, c) \,\|\, \pi^{\hat{\theta}}(\cdot \mid t, X_t, c))]
\,\mathrm{d}t\right)^{1/2}$. -/
theorem abs_terminalKLObjective_sub_le_sqrt_policyKL
    {Ω : Type*} [MeasurableSpace Ω] (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pPre : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pPre]
    (Q_path : Measure Ω) [IsProbabilityMeasure Q_path] (L_T L_tilde : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {M C₃ lamMax B_g : ℝ} (hMeas : Measurable (RM c)) (hRM_bdd : ∀ x, |RM c x| ≤ M)
    (h_ac_pre : Q_path.map (X T) ≪ pPre)
    (h_llr_bdd : ∀ᵐ x ∂pPre, |llr (Q_path.map (X T)) pPre x| ≤ C₃)
    (hP_prob : IsProbabilityMeasure (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (h_meas : AEMeasurable (fun ω ↦ L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
      ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2) Q_path)
    (h_shift : ∀ᵐ ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X),
      L_T ω = L_tilde ω + ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
    (hL_tilde_int : Integrable L_tilde (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hL_tilde_zero :
      (∫ ω, L_tilde ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)) = 0)
    (hE_int : Integrable
      (fun ω ↦ ∫ t in Set.Icc 0 T, ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
      (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hXT_meas : Measurable (X T))
    (hX_meas : ∀ t ∈ Set.Icc 0 T,
      AEMeasurable (X t) (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hS_pos : ∀ t ∈ Set.Icc 0 T, (S t).PosDef) (hlam : 0 ≤ lamMax)
    (hS_bdd : ∀ t ∈ Set.Icc 0 T, ∀ v, ‖v‖ ^ 2 ≤ lamMax * ⟪v, (S t)⁻¹.toEuclideanLin v⟫)
    (hBg : 0 ≤ B_g) (hg_bdd : ∀ t ∈ Set.Icc 0 T, (g (T - t)) ^ 2 ≤ B_g ^ 2)
    (hEnergy_prod : Integrable (Function.uncurry fun t ω ↦
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod
        (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)))
    (hkl_x_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ (klDiv
      (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal)
      ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))
    (hkl_t_int : IntegrableOn (fun t ↦ ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
        (exploratoryGaussianPolicy μHat S t x c)).toReal
        ∂((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t))) (Set.Icc 0 T))
    (h_kl_le_one : (klDiv ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X T))
      (Q_path.map (X T))).toReal ≤ 1) :
    let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
    |terminalKLObjective RM β c (Q_path.map (X T)) pPre -
        terminalKLObjective RM β c (P_path.map (X T)) pPre| ≤
      (M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) * (B_g * Real.sqrt lamMax) *
        Real.sqrt (∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
          (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t))) := by
  let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
  let _ := hP_prob
  let _ : IsProbabilityMeasure (P_path.map (X T)) :=
    (Measure.isProbabilityMeasure_map_iff hXT_meas.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (Q_path.map (X T)) :=
    (Measure.isProbabilityMeasure_map_iff hXT_meas.aemeasurable).mpr inferInstance
  obtain ⟨hkl_ne_top, hGirsanov⟩ := toReal_klDiv_terminalMarginal_le_mul_integral_policyKL
    Q_path L_T L_tilde g μ μHat S T c X hP_prob h_meas h_shift hL_tilde_int hL_tilde_zero
    hE_int hXT_meas hX_meas hS_pos hlam hS_bdd hBg hg_bdd hEnergy_prod hkl_x_int hkl_t_int
  obtain ⟨h_ac_hat, h_int_theta_hat⟩ := klDiv_ne_top_iff.mp hkl_ne_top
  have h_M : 0 ≤ M := (abs_nonneg (RM c 0)).trans (hRM_bdd 0)
  have h_C3 : 0 ≤ C₃ := by
    rcases Filter.Eventually.exists
      (h_llr_bdd.and (ae_of_all pPre fun x ↦ abs_nonneg (llr (Q_path.map (X T)) pPre x))) with
      ⟨x, hxC, hx0⟩
    exact hx0.trans hxC
  have h_coeff_nonneg : 0 ≤ M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2) := by positivity
  have h_step := abs_terminalKLObjective_sub_le_sqrt_klDiv RM β c (P_path.map (X T))
    (Q_path.map (X T)) pPre hMeas hRM_bdd h_ac_hat h_ac_pre h_int_theta_hat h_llr_bdd h_kl_le_one
  have h_sqrt_girsanov : Real.sqrt (klDiv (P_path.map (X T)) (Q_path.map (X T))).toReal ≤
      (B_g * Real.sqrt lamMax) * Real.sqrt (∫ t in Set.Icc 0 T, ∫ x,
        (klDiv (exploratoryGaussianPolicy μ S t x c)
          (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t))) := by
    rw [← Real.sqrt_sq hBg, ← Real.sqrt_mul (sq_nonneg B_g), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hGirsanov
  calc |terminalKLObjective RM β c (Q_path.map (X T)) pPre -
        terminalKLObjective RM β c (P_path.map (X T)) pPre| ≤
        (M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) *
          Real.sqrt (klDiv (P_path.map (X T)) (Q_path.map (X T))).toReal := h_step
    _ ≤ (M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) * ((B_g * Real.sqrt lamMax) *
          Real.sqrt (∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
            (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t)))) :=
      mul_le_mul_of_nonneg_left h_sqrt_girsanov h_coeff_nonneg
    _ = _ := by ring

private lemma withDensity_multivariateGaussianPDFReal_eq
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (hS : (S t).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) (c : C) :
    volume.withDensity (fun a ↦ ENNReal.ofReal (multivariateGaussianPDFReal (μ t x c) (S t) a)) =
      exploratoryGaussianPolicy μ S t x c := by
  rw [exploratoryGaussianPolicy_apply, multivariateGaussian_eq_withDensity hS (μ t x c),
    multivariateGaussianPDF_def]

/-- Continuous-Time TRPO/PPO Performance-Approximation Gap Bound: under bounded reward and $q$-value
(`HasBoundedRewardAndQ RM q M`), bounded terminal log-density ratio $|\mathrm{llr}\;p^{\hat{\theta}}
\;p^{\theta_{\mathrm{pre}}}(x)| \le C_3$, $\mathrm{KL}(p^\theta \,\|\, p^{\hat{\theta}}) \le 1$,
and Girsanov tilting between the Gaussian exploratory policies $\pi^\theta = \mathcal{N}(\mu, S)$
and $\pi^{\hat{\theta}} = \mathcal{N}(\hat{\mu}, S)$, the gap between the true terminal
KL-regularized performance $V^{\hat{\theta}}$ and the local approximation $L^\theta(\hat{\theta})$
is bounded by
$C \left(\int_0^T \mathbb{E}[\mathrm{KL}(\pi^\theta(\cdot \mid t, X_t^\theta) \,\|\,
\pi^{\hat{\theta}}(\cdot \mid t, X_t^\theta))]\,\mathrm{d}t\right)^{1/2}$
with explicit constant $C = (M\sqrt{2} + |\beta|(1 + C_3\sqrt{2})) B_g \sqrt{\lambda_{\max}} +
M\sqrt{2T}$. -/
theorem abs_value_sub_localApprox_le_mul_sqrt_klDiv
    {Ω : Type*} [MeasurableSpace Ω] (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pPre : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pPre]
    (Q_path : Measure Ω) [IsProbabilityMeasure Q_path] (L_T L_tilde : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {M C₃ lamMax B_g : ℝ}
    (hBdd : HasBoundedRewardAndQ RM q M) (hMeasRM : Measurable (RM c))
    (h_ac_pre : Q_path.map (X T) ≪ pPre)
    (h_llr_bdd : ∀ᵐ x ∂pPre, |llr (Q_path.map (X T)) pPre x| ≤ C₃)
    (hP_prob : IsProbabilityMeasure (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (h_meas : AEMeasurable (fun ω ↦ L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
      ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2) Q_path)
    (h_shift : ∀ᵐ ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X),
      L_T ω = L_tilde ω + ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
    (hL_tilde_int : Integrable L_tilde (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hL_tilde_zero :
      (∫ ω, L_tilde ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)) = 0)
    (hE_int : Integrable
      (fun ω ↦ ∫ t in Set.Icc 0 T, ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
      (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hXT_meas : Measurable (X T))
    (hX_meas : ∀ t ∈ Set.Icc 0 T,
      AEMeasurable (X t) (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hS_pos : ∀ t ∈ Set.Icc 0 T, (S t).PosDef) (hlam : 0 ≤ lamMax)
    (hS_bdd : ∀ t ∈ Set.Icc 0 T, ∀ v, ‖v‖ ^ 2 ≤ lamMax * ⟪v, (S t)⁻¹.toEuclideanLin v⟫)
    (hBg : 0 ≤ B_g) (hg_bdd : ∀ t ∈ Set.Icc 0 T, (g (T - t)) ^ 2 ≤ B_g ^ 2)
    (hEnergy_prod : Integrable (Function.uncurry fun t ω ↦
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod
        (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)))
    (h_kl_le_one : (klDiv ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X T))
      (Q_path.map (X T))).toReal ≤ 1)
    (hT : 0 ≤ T) (hq_meas : ∀ t ∈ Set.Icc 0 T, ∀ x, Measurable (q t x))
    (hq_zero : ∀ t ∈ Set.Icc 0 T, ∀ x,
      (∫ a, q t x a * multivariateGaussianPDFReal (μ t x c) (S t) a) = 0)
    (hkl_x_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ (klDiv
      (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal)
      ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))
    (h_sqrt_x_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ Real.sqrt (klDiv
      (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal)
      ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))
    (hkl_t_int : IntegrableOn (fun t ↦ ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
        (exploratoryGaussianPolicy μHat S t x c)).toReal
        ∂((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t))) (Set.Icc 0 T))
    (h_sqrt_t_int : IntegrableOn (fun t ↦ Real.sqrt (∫ x, (klDiv
        (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal
        ∂((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))) (Set.Icc 0 T)) :
    let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
    let π : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x a ↦ multivariateGaussianPDFReal (μ t x c) (S t) a
    let πHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x a ↦ multivariateGaussianPDFReal (μHat t x c) (S t) a
    |terminalKLObjective RM β c (Q_path.map (X T)) pPre -
        localApproxObjective (terminalKLObjective RM β c (P_path.map (X T)) pPre)
          πHat π q (fun t ↦ P_path.map (X t)) volume T| ≤
      ((M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) * (B_g * Real.sqrt lamMax) +
        M * Real.sqrt (2 * T)) *
        Real.sqrt (∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
          (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t))) := by
  let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
  let π : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x a ↦ multivariateGaussianPDFReal (μ t x c) (S t) a
  let πHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x a ↦ multivariateGaussianPDFReal (μHat t x c) (S t) a
  obtain ⟨hM_pos, hRM_bdd, hQ_bdd⟩ := hBdd
  have h_direct := abs_terminalKLObjective_sub_le_sqrt_policyKL RM β c pPre Q_path L_T L_tilde
    g μ μHat S T X hMeasRM (hRM_bdd c) h_ac_pre h_llr_bdd hP_prob h_meas h_shift hL_tilde_int
    hL_tilde_zero hE_int hXT_meas hX_meas hS_pos hlam hS_bdd hBg hg_bdd hEnergy_prod hkl_x_int
    hkl_t_int h_kl_le_one
  have hP_map_prob (t : ℝ) (ht : t ∈ Set.Icc 0 T) : IsProbabilityMeasure (P_path.map (X t)) := by
    let _ := hP_prob; exact (Measure.isProbabilityMeasure_map_iff (hX_meas t ht)).mpr inferInstance
  have h_wd_π (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
      volume.withDensity (fun a ↦ ENNReal.ofReal (π t x a)) =
        exploratoryGaussianPolicy μ S t x c :=
    withDensity_multivariateGaussianPDFReal_eq μ S (hS_pos t ht) x c
  have h_wd_πHat (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
      volume.withDensity (fun a ↦ ENNReal.ofReal (πHat t x a)) =
        exploratoryGaussianPolicy μHat S t x c :=
    withDensity_multivariateGaussianPDFReal_eq μHat S (hS_pos t ht) x c
  have h_kl_congr :
      (∫ t in Set.Icc 0 T, ∫ x, (klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (π t x a))
          (volume.withDensity fun a ↦ ENNReal.ofReal (πHat t x a))).toReal ∂(P_path.map (X t))) =
      ∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
          (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t)) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦ integral_congr_ae
      (ae_of_all _ fun x ↦ by dsimp only; rw [h_wd_π t ht x, h_wd_πHat t ht x])
  have h_local := abs_localApproxObjective_sub_le_mul_sqrt_klDiv
    (terminalKLObjective RM β c (P_path.map (X T)) pPre) πHat π q
    (fun t ↦ P_path.map (X t)) volume (M := M) (T := T) hP_map_prob hM_pos.le hT
    (fun _ _ _ ↦ measurable_multivariateGaussianPDFReal _ _)
    (fun _ _ _ a ↦ multivariateGaussianPDFReal_nonneg _ _ a)
    (fun _ _ _ ↦ measurable_multivariateGaussianPDFReal _ _)
    (fun _ _ _ a ↦ multivariateGaussianPDFReal_nonneg _ _ a)
    (fun t ht x ↦ by rw [h_wd_π t ht x]; infer_instance)
    (fun t ht x ↦ by rw [h_wd_πHat t ht x]; infer_instance)
    (fun t ht x ↦ ae_of_all _ fun a _ ↦
      (multivariateGaussianPDFReal_pos (hS_pos t ht).det_pos (μ t x c) a).ne')
    hq_meas (fun t _ x a ↦ hQ_bdd t x a) hq_zero
    (fun t ht x ↦ by
      rw [h_wd_π t ht x, h_wd_πHat t ht x,
        klDiv_exploratoryGaussianPolicy μ μHat S t x c (hS_pos t ht)]
      exact ENNReal.ofReal_ne_top)
    (fun t ht ↦ (hkl_x_int t ht).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [h_wd_π t ht x, h_wd_πHat t ht x]))
    (fun t ht ↦ (h_sqrt_x_int t ht).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [h_wd_π t ht x, h_wd_πHat t ht x]))
    (hkl_t_int.congr_fun (fun t ht ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [h_wd_π t ht x, h_wd_πHat t ht x])) measurableSet_Icc)
    (h_sqrt_t_int.congr_fun (fun t ht ↦ congrArg Real.sqrt (integral_congr_ae
      (ae_of_all _ fun x ↦ by dsimp only; rw [h_wd_π t ht x, h_wd_πHat t ht x])))
      measurableSet_Icc)
  rw [h_kl_congr] at h_local
  set VTheta := terminalKLObjective RM β c (P_path.map (X T)) pPre
  set VHat := terminalKLObjective RM β c (Q_path.map (X T)) pPre
  set LHat := localApproxObjective VTheta πHat π q (fun t ↦ P_path.map (X t)) volume T
  have h_tri : |VHat - LHat| ≤ |VHat - VTheta| + |LHat - VTheta| := by
    have h_eq : VHat - LHat = (VHat - VTheta) - (LHat - VTheta) := by ring
    rw [h_eq]; exact abs_sub _ _
  calc |VHat - LHat| ≤ |VHat - VTheta| + |LHat - VTheta| := h_tri
    _ ≤ (M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) * (B_g * Real.sqrt lamMax) *
          Real.sqrt (∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
            (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t))) +
        M * Real.sqrt (2 * T) * Real.sqrt (∫ t in Set.Icc 0 T, ∫ x,
          (klDiv (exploratoryGaussianPolicy μ S t x c)
            (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t))) :=
      add_le_add h_direct h_local
    _ = _ := by ring

/-- Policy-improvement lower bound resulting from the continuous-time TRPO/PPO difference bound:
the true performance $V^{\hat{\theta}}$ is lower bounded by the local approximation
$L^\theta(\hat{\theta})$ minus the square-root policy KL penalty. -/
theorem localApprox_sub_mul_sqrt_klDiv_le_value
    {Ω : Type*} [MeasurableSpace Ω] (RM : C → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (c : C)
    (pPre : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pPre]
    (Q_path : Measure Ω) [IsProbabilityMeasure Q_path] (L_T L_tilde : Ω → ℝ) (g : ℝ → ℝ)
    (μ μHat : ℝ → EuclideanSpace ℝ (Fin d) → C → EuclideanSpace ℝ (Fin d))
    (S : ℝ → Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {M C₃ lamMax B_g : ℝ}
    (hBdd : HasBoundedRewardAndQ RM q M) (hMeasRM : Measurable (RM c))
    (h_ac_pre : Q_path.map (X T) ≪ pPre)
    (h_llr_bdd : ∀ᵐ x ∂pPre, |llr (Q_path.map (X T)) pPre x| ≤ C₃)
    (hP_prob : IsProbabilityMeasure (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (h_meas : AEMeasurable (fun ω ↦ L_T ω - 2⁻¹ * ∫ t in Set.Icc 0 T,
      ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2) Q_path)
    (h_shift : ∀ᵐ ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X),
      L_T ω = L_tilde ω + ∫ t in Set.Icc 0 T,
        ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
    (hL_tilde_int : Integrable L_tilde (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hL_tilde_zero :
      (∫ ω, L_tilde ω ∂(scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)) = 0)
    (hE_int : Integrable
      (fun ω ↦ ∫ t in Set.Icc 0 T, ‖g (T - t) • (μ t (X t ω) c - μHat t (X t ω) c)‖ ^ 2)
      (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hXT_meas : Measurable (X T))
    (hX_meas : ∀ t ∈ Set.Icc 0 T,
      AEMeasurable (X t) (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X))
    (hS_pos : ∀ t ∈ Set.Icc 0 T, (S t).PosDef) (hlam : 0 ≤ lamMax)
    (hS_bdd : ∀ t ∈ Set.Icc 0 T, ∀ v, ‖v‖ ^ 2 ≤ lamMax * ⟪v, (S t)⁻¹.toEuclideanLin v⟫)
    (hBg : 0 ≤ B_g) (hg_bdd : ∀ t ∈ Set.Icc 0 T, (g (T - t)) ^ 2 ≤ B_g ^ 2)
    (hEnergy_prod : Integrable (Function.uncurry fun t ω ↦
        (g (T - t)) ^ 2 / 2 * ‖μ t (X t ω) c - μHat t (X t ω) c‖ ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod
        (scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X)))
    (h_kl_le_one : (klDiv ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X T))
      (Q_path.map (X T))).toReal ≤ 1)
    (hT : 0 ≤ T) (hq_meas : ∀ t ∈ Set.Icc 0 T, ∀ x, Measurable (q t x))
    (hq_zero : ∀ t ∈ Set.Icc 0 T, ∀ x,
      (∫ a, q t x a * multivariateGaussianPDFReal (μ t x c) (S t) a) = 0)
    (hkl_x_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ (klDiv
      (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal)
      ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))
    (h_sqrt_x_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ Real.sqrt (klDiv
      (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal)
      ((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))
    (hkl_t_int : IntegrableOn (fun t ↦ ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
        (exploratoryGaussianPolicy μHat S t x c)).toReal
        ∂((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t))) (Set.Icc 0 T))
    (h_sqrt_t_int : IntegrableOn (fun t ↦ Real.sqrt (∫ x, (klDiv
        (exploratoryGaussianPolicy μ S t x c) (exploratoryGaussianPolicy μHat S t x c)).toReal
        ∂((scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X).map (X t)))) (Set.Icc 0 T)) :
    let P_path := scoreGirsanovPathMeasure Q_path L_T g μ μHat T c X
    let π : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x a ↦ multivariateGaussianPDFReal (μ t x c) (S t) a
    let πHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x a ↦ multivariateGaussianPDFReal (μHat t x c) (S t) a
    localApproxObjective (terminalKLObjective RM β c (P_path.map (X T)) pPre)
          πHat π q (fun t ↦ P_path.map (X t)) volume T -
        ((M * Real.sqrt 2 + |β| * (1 + C₃ * Real.sqrt 2)) * (B_g * Real.sqrt lamMax) +
          M * Real.sqrt (2 * T)) *
          Real.sqrt (∫ t in Set.Icc 0 T, ∫ x, (klDiv (exploratoryGaussianPolicy μ S t x c)
            (exploratoryGaussianPolicy μHat S t x c)).toReal ∂(P_path.map (X t))) ≤
      terminalKLObjective RM β c (Q_path.map (X T)) pPre := by
  have h := abs_value_sub_localApprox_le_mul_sqrt_klDiv RM β c pPre Q_path L_T L_tilde g μ μHat
    S T X q hBdd hMeasRM h_ac_pre h_llr_bdd hP_prob h_meas h_shift hL_tilde_int hL_tilde_zero
    hE_int hXT_meas hX_meas hS_pos hlam hS_bdd hBg hg_bdd hEnergy_prod h_kl_le_one hT hq_meas
    hq_zero hkl_x_int h_sqrt_x_int hkl_t_int h_sqrt_t_int
  linarith [(abs_le.mp h).1]

/-- Performance-difference formula in terms of `policyPerformance`: when `VHat` solves the
policy-evaluation PDE for $\hat{\pi}$ and `V` satisfies the terminal boundary condition `h`,
$V^{\hat{\pi}} - V^\pi = \int_0^T \mathbb{E}\!\left[\int_{\mathcal{A}} q(t, \hat{X}_t, a; V)\,
\hat{\pi}(\mathrm{d}a \mid t, \hat{X}_t)\right]\mathrm{d}t$. -/
theorem continuousTime_performance_difference_policyPerformance [MeasurableSpace A] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P_traj : Measure Ω) [IsFiniteMeasure P_traj] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_traj)
    (hc : ∀ r, ∀ᵐ ω ∂P_traj, Continuous (fun s ↦ B r s ω))
    (b : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)) (σ : ℝ → ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (πHat : ℝ → EuclideanSpace ℝ (Fin d) → Measure A) [∀ t x, IsProbabilityMeasure (πHat t x)]
    (V VHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hV : IsSpaceTimeC12 V) (hVHat : IsSpaceTimeC12 VHat)
    (XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (ρ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (hTerm : ∀ x, V (T : ℝ) x = h x) (hTermHat : ∀ x, VHat (T : ℝ) x = h x)
    (hPDEHat : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x,
      SatisfiesPolicyEvaluationPDE b σ r πHat VHat t x)
    (hρ : P_traj.map (XHat 0) = ρ) (hX0_meas : AEMeasurable (XHat 0) P_traj)
    (hV0_meas : AEStronglyMeasurable (V 0) ρ) (hVHat0_meas : AEStronglyMeasurable (VHat 0) ρ)
    (hSolHat : IsIsotropicSDESolution hB
      (fun u ω ↦ policyAvgDrift b u (XHat u ω) (πHat u (XHat u ω))) σ T XHat)
    (hH_bi : ∀ j : Fin d, BrownianIntegrable ℱ P_traj
      (fun (s : ℝ≥0) ω ↦ gradient (V (s : ℝ)) (XHat (s : ℝ) ω) j * σ (s : ℝ)))
    (hH_biHat : ∀ j : Fin d, BrownianIntegrable ℱ P_traj
      (fun (s : ℝ≥0) ω ↦ gradient (VHat (s : ℝ)) (XHat (s : ℝ) ω) j * σ (s : ℝ)))
    (hV0_int : Integrable (fun ω ↦ V 0 (XHat 0 ω)) P_traj)
    (hVT_int : Integrable (fun ω ↦ V (T : ℝ) (XHat (T : ℝ) ω)) P_traj)
    (hVHat0_int : Integrable (fun ω ↦ VHat 0 (XHat 0 ω)) P_traj)
    (hVHatT_int : Integrable (fun ω ↦ VHat (T : ℝ) (XHat (T : ℝ) ω)) P_traj)
    (hGen_prod : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ V s (XHat u ω)) u +
        ⟪policyAvgDrift b u (XHat u ω) (πHat u (XHat u ω)), gradient (V u) (XHat u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (V u) (XHat u ω) i i)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hGen_prodHat : Integrable (Function.uncurry fun u ω ↦ deriv (fun s ↦ VHat s (XHat u ω)) u +
        ⟪policyAvgDrift b u (XHat u ω) (πHat u (XHat u ω)), gradient (VHat u) (XHat u ω)⟫ +
        (2 : ℝ)⁻¹ * (σ u) ^ 2 * ∑ i : Fin d, hessianMatrix (VHat u) (XHat u ω) i i)
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hRew_prod : Integrable
      (Function.uncurry fun u ω ↦ policyAvgReward r u (XHat u ω) (πHat u (XHat u ω)))
      ((volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))).prod P_traj))
    (hb_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ ω,
      Integrable (fun a ↦ b t (XHat t ω) a) (πHat t (XHat t ω)))
    (hr_a : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ ω,
      Integrable (fun a ↦ r t (XHat t ω) a) (πHat t (XHat t ω))) :
    policyPerformance (VHat 0) ρ - policyPerformance (V 0) ρ =
      ∫ t in Set.Icc (0 : ℝ) (T : ℝ),
        ∫ ω, (∫ a, qValue b σ r V t (XHat t ω) a ∂(πHat t (XHat t ω))) ∂P_traj := by
  have h_fk := policyPerformance_eq_initialValue_of_pde P_traj hB hc b σ r h πHat VHat hVHat XHat
    ρ T hTermHat hPDEHat hρ hX0_meas hVHat0_meas hSolHat hH_biHat hVHat0_int hVHatT_int
    hGen_prodHat hRew_prod hb_a hr_a
  have h_pd := continuousTime_performance_difference P_traj hB hc b σ r h πHat V hV XHat T
    hTerm hSolHat hH_bi hV0_int hVT_int hGen_prod hRew_prod hb_a hr_a
  have hV0_eq : policyPerformance (V 0) ρ = ∫ ω, V 0 (XHat 0 ω) ∂P_traj := by
    rw [policyPerformance_apply, ← hρ, integral_map hX0_meas (by rwa [hρ])]
  linarith

/-! ### Section 4.2 and Appendix C.2: Continuous-Time Clipped PPO Surrogate Objective -/

/-- The PPO clipping operator
$\mathrm{clip}(\rho, 1 - \epsilon, 1 + \epsilon) = \max(1 - \epsilon, \min(1 + \epsilon, \rho))$
around $1$ with clipping radius $\epsilon$. -/
def ppoClip (ε ρ : ℝ) : ℝ := max (1 - ε) (min (1 + ε) ρ)

theorem ppoClip_def (ε ρ : ℝ) : ppoClip ε ρ = max (1 - ε) (min (1 + ε) ρ) := by rfl

@[simp, grind =]
theorem ppoClip_apply (ε ρ : ℝ) : ppoClip ε ρ = max (1 - ε) (min (1 + ε) ρ) := by rfl

/-- For $\epsilon \ge 0$, clipping at $\rho = 1$ leaves the unit likelihood ratio unchanged. -/
theorem ppoClip_one {ε : ℝ} (hε : 0 ≤ ε) : ppoClip ε 1 = 1 := by
  rw [ppoClip_apply, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- For $\epsilon \ge 0$, `ppoClip ε ρ` always lies in the interval
$[1 - \epsilon, 1 + \epsilon]$. -/
theorem ppoClip_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (ρ : ℝ) :
    ppoClip ε ρ ∈ Set.Icc (1 - ε) (1 + ε) := by
  rw [ppoClip_apply]; refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Whenever $\rho \in [1 - \epsilon, 1 + \epsilon]$, `ppoClip ε ρ = ρ`. -/
theorem ppoClip_eq_self {ε ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 - ε) (1 + ε)) : ppoClip ε ρ = ρ := by
  rw [ppoClip_apply, min_eq_right hρ.2, max_eq_right hρ.1]

/-- The pointwise clipped PPO surrogate integrand
$\min(\rho\, q, \mathrm{clip}(\rho, 1 - \epsilon, 1 + \epsilon)\, q)$. -/
def ppoPointwiseSurrogate (ε ρ q : ℝ) : ℝ := min (ρ * q) (ppoClip ε ρ * q)

theorem ppoPointwiseSurrogate_def (ε ρ q : ℝ) :
    ppoPointwiseSurrogate ε ρ q = min (ρ * q) (ppoClip ε ρ * q) := by rfl

@[simp, grind =]
theorem ppoPointwiseSurrogate_apply (ε ρ q : ℝ) :
    ppoPointwiseSurrogate ε ρ q = min (ρ * q) (ppoClip ε ρ * q) := by rfl

/-- At the reference policy ratio $\rho = 1$ with $\epsilon \ge 0$, the pointwise PPO surrogate
equals the advantage rate $q$. -/
theorem ppoPointwiseSurrogate_one {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ) :
    ppoPointwiseSurrogate ε 1 q = q := by
  rw [ppoPointwiseSurrogate_apply, ppoClip_one hε, one_mul, min_self]

/-- The pointwise clipped PPO surrogate is a pessimistic lower bound on the unclipped product
$\rho\, q$. -/
theorem ppoPointwiseSurrogate_le_mul (ε ρ q : ℝ) : ppoPointwiseSurrogate ε ρ q ≤ ρ * q :=
  min_le_left _ _

/-- Inside the trust region $\rho \in [1 - \epsilon, 1 + \epsilon]$, the pointwise PPO surrogate
coincides with the unclipped product $\rho\, q$. -/
theorem ppoPointwiseSurrogate_eq_mul_of_mem_Icc
    {ε ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 - ε) (1 + ε)) (q : ℝ) :
    ppoPointwiseSurrogate ε ρ q = ρ * q := by
  rw [ppoPointwiseSurrogate_apply, ppoClip_eq_self hρ, min_self]

/-- The continuous-time clipped PPO surrogate objective
$\int_0^T \int_{\mathbb{R}^d} \int_{\mathcal{A}}
\min\left(\rho_t^\theta(x, a)\,\tilde{q}_t^{\theta_n}(x, a),
\mathrm{clip}(\rho_t^\theta(x, a), 1 - \epsilon, 1 + \epsilon)\,\tilde{q}_t^{\theta_n}(x, a)\right)
\pi^{\theta_n}(a \mid t, x)\,\mathrm{d}\nu(a)\,\mathrm{d}P_t^{\theta_n}(x)\,\mathrm{d}t$. -/
def ppoSurrogateObjective [MeasurableSpace A] (ε : ℝ)
    (π πOld : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (qTilde : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) : ℝ :=
  ∫ t in Set.Icc 0 T, ∫ x, (∫ a,
    ppoPointwiseSurrogate ε (policyLikelihoodRatio π πOld t x a) (qTilde t x a) *
      πOld t x a ∂ν) ∂(P t)

theorem ppoSurrogateObjective_def [MeasurableSpace A] (ε : ℝ)
    (π πOld : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (qTilde : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    ppoSurrogateObjective ε π πOld qTilde P ν T = ∫ t in Set.Icc 0 T, ∫ x, (∫ a,
      ppoPointwiseSurrogate ε (policyLikelihoodRatio π πOld t x a) (qTilde t x a) *
        πOld t x a ∂ν) ∂(P t) := by rfl

@[simp, grind =]
theorem ppoSurrogateObjective_apply [MeasurableSpace A] (ε : ℝ)
    (π πOld : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (qTilde : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure A) (T : ℝ) :
    ppoSurrogateObjective ε π πOld qTilde P ν T = ∫ t in Set.Icc 0 T, ∫ x, (∫ a,
      ppoPointwiseSurrogate ε (policyLikelihoodRatio π πOld t x a) (qTilde t x a) *
        πOld t x a ∂ν) ∂(P t) := by rfl

/-- Empirical minibatch clipped PPO objective
$L(\theta) = \frac{1}{|\mathcal{B}_\pi|} \sum_{i \in \mathcal{B}_\pi}
\min(\rho_i^\theta q_i^{\theta_n}, \mathrm{clip}(\rho_i^\theta, 1 - \epsilon, 1 + \epsilon)
q_i^{\theta_n})$ from the policy optimization loop. -/
def ppoBatchObjective {ι : Type*} (B : Finset ι) (ε : ℝ) (ρ q : ι → ℝ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ i ∈ B, ppoPointwiseSurrogate ε (ρ i) (q i)

theorem ppoBatchObjective_def {ι : Type*} (B : Finset ι) (ε : ℝ) (ρ q : ι → ℝ) :
    ppoBatchObjective B ε ρ q =
      (B.card : ℝ)⁻¹ * ∑ i ∈ B, ppoPointwiseSurrogate ε (ρ i) (q i) := by rfl

@[simp, grind =]
theorem ppoBatchObjective_apply {ι : Type*} (B : Finset ι) (ε : ℝ) (ρ q : ι → ℝ) :
    ppoBatchObjective B ε ρ q =
      (B.card : ℝ)⁻¹ * ∑ i ∈ B, ppoPointwiseSurrogate ε (ρ i) (q i) := by rfl

/-- At the reference policy $\rho_i = 1$ with $\epsilon \ge 0$, the minibatch PPO objective
equals the sample mean of the advantage estimates $q_i$. -/
theorem ppoBatchObjective_one {ι : Type*} (B : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) (q : ι → ℝ) :
    ppoBatchObjective B ε (fun _ ↦ 1) q = (B.card : ℝ)⁻¹ * ∑ i ∈ B, q i := by
  simp [ppoBatchObjective_apply, hε]

/-- The minibatch PPO objective is bounded above by the unclipped importance-weighted sample
mean $\frac{1}{|\mathcal{B}_\pi|} \sum_{i \in \mathcal{B}_\pi} \rho_i^\theta q_i^{\theta_n}$. -/
theorem ppoBatchObjective_le_unclipped {ι : Type*} (B : Finset ι) (ε : ℝ) (ρ q : ι → ℝ) :
    ppoBatchObjective B ε ρ q ≤ (B.card : ℝ)⁻¹ * ∑ i ∈ B, ρ i * q i := by
  simp only [ppoBatchObjective_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ ↦ ppoPointwiseSurrogate_le_mul ε (ρ i) (q i)

/-- Empirical minibatch value-function regression loss
$\frac{1}{|\mathcal{B}_V|} \sum_{i \in \mathcal{B}_V} (V^\phi(t_i, X_{t_i}) - \hat{R}_i)^2$
from the critic training loop. -/
def valueBatchMSELoss {ι : Type*} (B : Finset ι) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (R : ι → ℝ) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ i ∈ B, (V (t i) (X i) - R i) ^ 2

theorem valueBatchMSELoss_def {ι : Type*} (B : Finset ι) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (R : ι → ℝ) :
    valueBatchMSELoss B V t X R = (B.card : ℝ)⁻¹ * ∑ i ∈ B, (V (t i) (X i) - R i) ^ 2 := by rfl

@[simp, grind =]
theorem valueBatchMSELoss_apply {ι : Type*} (B : Finset ι) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (R : ι → ℝ) :
    valueBatchMSELoss B V t X R = (B.card : ℝ)⁻¹ * ∑ i ∈ B, (V (t i) (X i) - R i) ^ 2 := by rfl

/-- The empirical value-function MSE loss is always nonnegative. -/
theorem valueBatchMSELoss_nonneg {ι : Type*} (B : Finset ι) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ι → ℝ) (X : ι → EuclideanSpace ℝ (Fin d)) (R : ι → ℝ) :
    0 ≤ valueBatchMSELoss B V t X R := by
  simp only [valueBatchMSELoss_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Papers.arxiv_2502_01819
