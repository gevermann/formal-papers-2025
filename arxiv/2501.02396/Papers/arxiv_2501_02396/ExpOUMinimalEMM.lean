module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.ExpOUModel
public import Papers.arxiv_2501_02396.ExpOUGirsanov

import Papers.arxiv_2501_02396.ExpOUMartingale
import Papers.arxiv_2501_02396.ExpOUEMMOrthogonality
import PaperLib.Probability.LogSobolev.Entropy
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.StochasticInterval

/-!
# Minimal Entropy Equivalent Martingale Measure for the Exponential OU Model (Sections 7–8)

This module formalizes Section 7 (`\label{Zo}`, `\label{11}`, `\label{21}`, `Sonin_03.01.2025.tex`,
lines 446–481) and the non-degenerate Section 8 parameter instantiation (`Sonin_03.01.2025.tex`,
line 508) of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the
exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`), building on
`ExpOUModel`, `ExpOUGirsanov`, `ExpOUMartingale`, and `ExpOUEMMOrthogonality`:

1. **Minimal entropy EMM density $Z^o_T$ and measure $Q^o = Z^o_T P$ (`(7.1)`)**:
   `expOUMinimalEMMDensity` and `expOUMinimalEMM` define the Doléans–Dade density
   $Z^o_t = \mathcal{E}(-\lambda \cdot B)_t$ and tilted measure $Q^o = Z^o_T P$, while
   `expOUMinimalEMMDensity_eq_exp` proves the explicit exponential formula `(7.1)`.
2. **Equivalence, exact minimal relative entropy, and optimality (Theorem 7.1)**:
   `expOUMinimalEMM_properties` proves $Q^o \sim P$ and
   $D_{\mathrm{KL}}(Q^o \| P) = \mathrm{ofReal}(f(0))$, and `expOUMinimalEMM_isEntropyMinimalEMM`
   proves `IsEntropyMinimalEMM` ($Q^o \in \mathcal{M}^e$ and
   $D_{\mathrm{KL}}(Q^o \| P) \le D_{\mathrm{KL}}(Q \| P)$ for all $Q \in \mathcal{M}^e$) for
   all $s_0 > 0$ and $\rho \in [-1, 0]$ (the sharp true-martingale regime; see `ExpOUErrata.lean`
   for strict local martingale failure when $\rho > 0$).
3. **Risk-neutral Brownian dynamics and SDEs `(7.2)`–`(7.3)`**:
   `expOUMinimalEMM_dynamics` proves that $(B^o, W^o)$ is a filtered $\rho$-correlated planar
   Brownian motion under $Q^o$ with $\mathbb{E}^{Q^o}[B^o_t W^o_t] = \rho t$, and
   `expOUMinimalEMM_sde_system` derives the risk-neutral SDEs `(7.2)`–`(7.3)` for $(S_t, Y_t)$
   on $[0, T]$.
4. **Non-degenerate Wiener-space instantiation (Section 8 benchmark)**:
   `expOUBenchmarkParams` and `exists_nontrivial_expOU_minimalEMM` instantiate the model with
   $Y_0 = 0.3, \mu = 0.25, \kappa = 0, \sigma = 0.5, \alpha = 0.75, \theta = 0.1, \beta = 0.2,
   \rho = -0.5$ on canonical planar Wiener space, proving $D_{\mathrm{KL}}(Q^o \| P) = 1/8$,
   $Q^o \ne P$, `IsEntropyMinimalEMM`, and the risk-neutral SDE system.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Minimal Entropy EMM $Q^o$ and Theorem 7.1 (`(7.1)`–`(7.3)`) -/

/-- The Doléans–Dade density process $Z^o_t = \mathcal{E}(-\lambda \cdot B)_t$ in `(7.1)`
(`\label{Zo}`, `Sonin_03.01.2025.tex:450-452`). -/
noncomputable def expOUMinimalEMMDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hB : IsFilteredPreBrownianReal ℱ B P) : ℝ≥0 → Ω → ℝ :=
  hB.stochasticExp (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ))

/-- Definitional unfolding of `expOUMinimalEMMDensity`. -/
theorem expOUMinimalEMMDensity_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hB : IsFilteredPreBrownianReal ℱ B P) :
    expOUMinimalEMMDensity p hB =
      hB.stochasticExp (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)) := rfl

/-- Pointwise evaluation of `expOUMinimalEMMDensity`. -/
@[simp, grind =]
theorem expOUMinimalEMMDensity_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hB : IsFilteredPreBrownianReal ℱ B P) (t : ℝ≥0) (ω : Ω) :
    expOUMinimalEMMDensity p hB t ω =
      hB.stochasticExp (fun s _ ↦ -expOUMarketPriceOfRisk p (s : ℝ)) t ω := rfl

/-- The minimal entropy equivalent martingale measure $Q^o = Z^o_T P$ on horizon $[0, T]$. -/
noncomputable def expOUMinimalEMM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (p : ExpOUParams) (P : Measure Ω) (hB : IsFilteredPreBrownianReal ℱ B P)
    (T : ℝ≥0) : Measure Ω :=
  girsanovMeasure P (expOUMinimalEMMDensity p hB) T

/-- Definitional unfolding of `expOUMinimalEMM`. -/
theorem expOUMinimalEMM_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (p : ExpOUParams) (P : Measure Ω) (hB : IsFilteredPreBrownianReal ℱ B P)
    (T : ℝ≥0) :
    expOUMinimalEMM p P hB T = girsanovMeasure P (expOUMinimalEMMDensity p hB) T := rfl

/-- Explicit exponential density representation `(7.1)` (`\label{Zo}`):
$$Z^o_T = \exp\Bigl(-\int_0^T \frac{\mu + \kappa t}{\sigma}\,dB_t -
  \frac{1}{2}\int_0^T \frac{(\mu + \kappa t)^2}{\sigma^2}\,dt\Bigr).$$ -/
theorem expOUMinimalEMMDensity_eq_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, expOUMinimalEMMDensity p hB T ω =
      Real.exp (-hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  let lam : ℝ≥0 → Ω → ℝ := fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)
  have hlam_bi := brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hlam_cont
  have hneg_eq : (fun (t : ℝ≥0) (_ : Ω) ↦ -expOUMarketPriceOfRisk p (t : ℝ)) = -lam := rfl
  filter_upwards
    [(hB.localItoIntegral_neg_indist hcB hlam_bi.locallyBrownianIntegrable).ae_eq_eval T,
     (hB.localItoIntegral_eq_itoIntegral_indist hcB hlam_bi).ae_eq_eval T] with ω hneg hito
  rw [expOUMinimalEMMDensity_apply, hneg_eq, hB.stochasticExp_apply, hneg]
  simp only [Pi.neg_apply, hito]
  have hqv : itoQuadVar (-lam) T ω =
      ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2 := by
    rw [itoQuadVar_apply, ← integral_Ioc_nnvolume_eq_interval]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; simp [lam]
  rw [hqv]

/-- Measure equivalence $Q^o \sim P$, finiteness of Kullback–Leibler divergence, and exact minimal
relative entropy $I(Q^o, P) = f(0) = \int_0^T \frac{(\mu + \kappa s)^2}{2\sigma^2}\,ds$ in
Theorem 7.1 (`Sonin_03.01.2025.tex:448-481`). -/
theorem expOUMinimalEMM_properties {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) :
    let Q₀ := expOUMinimalEMM p P hB T
    IsProbabilityMeasure Q₀ ∧ Q₀ ≪ P ∧ P ≪ Q₀ ∧
      InformationTheory.klDiv Q₀ P ≠ ⊤ ∧
      InformationTheory.klDiv Q₀ P = ENNReal.ofReal (expOUMinimalEntropy p (T : ℝ)) ∧
      relativeEntropy Q₀ P = expOUMinimalEntropy p (T : ℝ) := by
  intro Q₀
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  let H : ℝ≥0 → Ω → ℝ := fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)
  have hH_cont : Continuous (fun t : ℝ≥0 ↦ -expOUMarketPriceOfRisk p (t : ℝ)) :=
    hlam_cont.neg.comp NNReal.continuous_coe
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hH_cont.continuousOn
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hlam_cont.neg).locallyBrownianIntegrable
  have hbdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ max K₀ 0 := fun s hs _ ↦
    (hK₀ s ⟨zero_le, hs.2⟩).trans (le_max_left _ _)
  obtain ⟨hQ_prob, hQP, hPQ, hBo, hBo_bm⟩ :=
    hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hH_loc hbdd
  change IsProbabilityMeasure Q₀ at hQ_prob
  change Q₀ ≪ P at hQP
  change P ≪ Q₀ at hPQ
  let Bo := girsanovDrift B H T
  change IsFilteredPreBrownianReal ℱ Bo Q₀ at hBo
  change IsBrownianReal Bo Q₀ at hBo_bm
  have : IsProbabilityMeasure Q₀ := hQ_prob
  obtain ⟨hLp_Z, _, _, hZ_one⟩ :=
    hB.martingale_stochasticExp_of_bdd_on_Ioc hcB hH_loc T hbdd
  let g₀ : Ω → ℝ := expOUMinimalEMMDensity p hB T
  have hg₀_nn : 0 ≤ᵐ[P] g₀ := .of_forall fun ω ↦ (hB.stochasticExp_pos H T ω).le
  have hg₀_Lp1 : MemLp g₀ 1 P := by
    change MemLp (hB.stochasticExp H T) 1 P
    have h1 : (ENNReal.ofReal 1 : ℝ≥0∞) = 1 := by norm_num
    exact h1 ▸ (hLp_Z 1 le_rfl).1
  have hg₀_Lp2 : MemLp g₀ 2 P := by
    change MemLp (hB.stochasticExp H T) 2 P
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    exact h2 ▸ (hLp_Z 2 one_le_two).1
  have hg₀_int : Integrable g₀ P := hg₀_Lp1.integrable le_rfl
  let lam_proc : ℝ≥0 → Ω → ℝ := fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)
  have hlam_bi_P := brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hlam_cont
  have hlam_bi_Q := brownianIntegrable_det_continuous (ℱ := ℱ) (P := Q₀) hlam_cont
  let c_quad : ℝ := ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2
  have hlog_ae :
      ∀ᵐ ω ∂P, Real.log (g₀ ω) = -hB.itoIntegral lam_proc T ω - (1 / 2 : ℝ) * c_quad := by
    filter_upwards [expOUMinimalEMMDensity_eq_exp p hB hcB T] with ω hω
    rw [show g₀ ω = expOUMinimalEMMDensity p hB T ω from rfl, hω, Real.log_exp]
  have hg₀_ito_int : Integrable (fun ω ↦ g₀ ω * hB.itoIntegral lam_proc T ω) P :=
    hg₀_Lp2.integrable_mul (hB.memLp_itoIntegral hcB hlam_bi_P T)
  have hg₀_log_int : Integrable (fun ω ↦ g₀ ω * Real.log (g₀ ω)) P := by
    refine ((hg₀_ito_int.neg).sub (hg₀_int.const_mul ((1 / 2 : ℝ) * c_quad))).congr ?_
    filter_upwards [hlog_ae] with ω hlog
    dsimp only [Pi.neg_apply, Pi.sub_apply]; rw [hlog]; ring
  have hQ_eq : Q₀ = P.withDensity (fun ω ↦ ENNReal.ofReal (g₀ ω)) := by
    rw [show Q₀ = girsanovMeasure P (expOUMinimalEMMDensity p hB) T from rfl,
      girsanovMeasure_def]
  have hkl : InformationTheory.klDiv Q₀ P = ENNReal.ofReal (P.entropy g₀) := by
    rw [hQ_eq]; exact Measure.klDiv_withDensity_eq_ofReal_entropy hg₀_nn hg₀_int hg₀_log_int hZ_one
  let Bo := girsanovDrift B H T
  change IsFilteredPreBrownianReal ℱ Bo Q₀ at hBo
  change IsBrownianReal Bo Q₀ at hBo_bm
  have hBo_eq (u : ℝ≥0) (ω : Ω) :
      Bo u ω = B u ω + ∫ s in Ioc 0 (min u T), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
    rw [show Bo u ω = girsanovDrift B H T u ω from rfl, girsanovDrift_apply,
      sub_eq_add_neg, ← integral_neg]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [H]
  have hloc_diff := localItoIntegral_girsanovDrift_eq hB hcB hBo hBo_bm.2 hQP hPQ
    hlam_cont hBo_eq hlam_bi_P.isStronglyPredictable
    (.of_forall fun _ ↦ hlam_cont.comp NNReal.continuous_coe)
  have hito_Q : (fun ω ↦ hB.itoIntegral lam_proc T ω + c_quad) =ᵐ[Q₀]
      hBo.itoIntegral lam_proc T := by
    have hBo_Q : ∀ᵐ ω ∂Q₀, hBo.localItoIntegral lam_proc T ω = hBo.itoIntegral lam_proc T ω :=
      (hBo.localItoIntegral_eq_itoIntegral_indist hBo_bm.2 hlam_bi_Q).ae_eq_eval T
    have hBo_P : ∀ᵐ ω ∂P, hBo.localItoIntegral lam_proc T ω = hBo.itoIntegral lam_proc T ω :=
      hPQ.ae_eq hBo_Q
    have hae_P : ∀ᵐ ω ∂P, hB.itoIntegral lam_proc T ω + c_quad = hBo.itoIntegral lam_proc T ω := by
      filter_upwards [hloc_diff,
        (hB.localItoIntegral_eq_itoIntegral_indist hcB hlam_bi_P).ae_eq_eval T, hBo_P] with
        ω hloc h1 h2
      rw [← h1, ← h2, hloc T le_rfl]; congr 1
      dsimp only [c_quad, lam_proc]; rw [← integral_Ioc_nnvolume_eq_interval]
      refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    exact hQP.ae_eq hae_P
  have hBo_ito_mean : ∫ ω, hBo.itoIntegral lam_proc T ω ∂Q₀ = 0 := by
    have hset := (hBo.martingale_itoIntegral hBo_bm.2 hlam_bi_Q).setIntegral_eq
      (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hset
    have hbot0 : (⊥ : ℝ≥0) = 0 := rfl
    rw [hbot0, integral_congr_ae (hBo.itoIntegral_zero_ae_eq hBo_bm.2 hlam_bi_Q)] at hset
    change (∫ _ : Ω, (0 : ℝ) ∂Q₀) = ∫ ω, hBo.itoIntegral lam_proc T ω ∂Q₀ at hset
    rw [integral_zero] at hset
    exact hset.symm
  have hB_ito_Q_mean : ∫ ω, hB.itoIntegral lam_proc T ω ∂Q₀ = -c_quad := by
    have h1 : ∫ ω, (hB.itoIntegral lam_proc T ω + c_quad) ∂Q₀ = 0 := by
      rw [integral_congr_ae hito_Q, hBo_ito_mean]
    have hint_B_Q : Integrable (fun ω ↦ hB.itoIntegral lam_proc T ω) Q₀ := by
      rw [hQ_eq, integrable_withDensity_ofReal_iff hg₀_nn hg₀_int]; exact hg₀_ito_int
    rw [integral_add hint_B_Q (integrable_const c_quad), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h1
    linarith
  have hg₀_one : ∫ x, g₀ x ∂P = 1 := hZ_one
  have hent_eq : P.entropy g₀ = expOUMinimalEntropy p (T : ℝ) := by
    rw [Measure.entropy_def, hg₀_one, Real.log_one, mul_zero, sub_zero]
    have h1 : ∫ ω, g₀ ω * Real.log (g₀ ω) ∂P =
        ∫ ω, (-(g₀ ω * hB.itoIntegral lam_proc T ω) - ((1 / 2 : ℝ) * c_quad) * g₀ ω) ∂P := by
      refine integral_congr_ae (hlog_ae.mono fun ω hlog ↦ ?_); dsimp only; rw [hlog]; ring
    have h2 : ∫ ω, g₀ ω * hB.itoIntegral lam_proc T ω ∂P = -c_quad := by
      have hdens := integral_withDensity_ofReal_eq hg₀_nn hg₀_int
        (f := fun ω ↦ hB.itoIntegral lam_proc T ω)
      rw [← hQ_eq] at hdens; exact hdens.symm.trans hB_ito_Q_mean
    have hint_neg : Integrable (fun ω ↦ -(g₀ ω * hB.itoIntegral lam_proc T ω)) P :=
      hg₀_ito_int.neg
    have hsub : ∫ ω, (-(g₀ ω * hB.itoIntegral lam_proc T ω) - ((1 / 2 : ℝ) * c_quad) * g₀ ω) ∂P =
        (∫ ω, -(g₀ ω * hB.itoIntegral lam_proc T ω) ∂P) -
          ∫ ω, ((1 / 2 : ℝ) * c_quad) * g₀ ω ∂P :=
      integral_sub hint_neg (hg₀_int.const_mul _)
    have hneg : ∫ ω, -(g₀ ω * hB.itoIntegral lam_proc T ω) ∂P =
        -∫ ω, g₀ ω * hB.itoIntegral lam_proc T ω ∂P := integral_neg _
    rw [h1, hsub, hneg, h2, integral_const_mul, hg₀_one]
    have hf0 : expOUMinimalEntropy p (T : ℝ) = (1 / 2 : ℝ) * c_quad := by
      rw [expOUMinimalEntropy_def, expOUValueFn_def, intervalIntegral.integral_const_mul]
    linarith
  have hent_nn : 0 ≤ expOUMinimalEntropy p (T : ℝ) := by
    rw [expOUMinimalEntropy_def, expOUValueFn_def]
    exact intervalIntegral.integral_nonneg T.coe_nonneg fun s _ ↦ by positivity
  rw [hkl, hent_eq]
  refine ⟨hQ_prob, hQP, hPQ, ENNReal.ofReal_ne_top, rfl, ?_⟩
  rw [relativeEntropy_def, hkl, hent_eq, ENNReal.toReal_ofReal hent_nn]

/-- **Entropy minimality of $Q^o$ (Theorem 7.1, `\label{Zo}` & `\label{EMM}`,
`Sonin_03.01.2025.tex:448-462`)**: for every positive initial price `0 < s₀`, nonpositive
correlation `p.ρ ≤ 0`, continuous filtered `p.ρ`-correlated Brownian pair `(B, W)` under `P`,
and finite horizon `T : ℝ≥0`, `Q^o = expOUMinimalEMM p P hB T` is an entropy-minimal equivalent
martingale measure for `{expOUAssetPrice p s₀ hB W}` (`IsEntropyMinimalEMM`):
$Q^o \in \mathcal{M}^e$ (`martingale_expOUAssetPrice_of_rho_nonpos`), $I(Q^o, P) < \infty$, and
$D_{\mathrm{KL}}(Q^o \| P) \le D_{\mathrm{KL}}(Q \| P)$ for all $Q \in \mathcal{M}^e$
(`expOU_marketPrice_itoIntegral_zero_expectation_under_emm`). -/
theorem expOUMinimalEMM_isEntropyMinimalEMM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hs₀ : 0 < s₀) (hρ : p.ρ ≤ 0)
    (hBW : IsFilteredCorrelatedBrownian ℱ p.ρ B W P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω)) (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) :
    let hB := hBW.isFilteredPreBrownianReal_fst
    IsEntropyMinimalEMM ℱ P T {expOUAssetPrice p s₀ hB W} (expOUMinimalEMM p P hB T) := by
  intro hB
  let hW := hBW.isFilteredPreBrownianReal_snd
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := hBW.ae_continuous_fst
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hS_mart : Martingale (fun t ω ↦ expOUAssetPrice p s₀ hB W (min t T) ω) ℱ
      (expOUMinimalEMM p P hB T) :=
    martingale_expOUAssetPrice_of_rho_nonpos p s₀ hρ hBW hcB_all hcW_all T
  have hEMM_orth : ∀ Q, IsEquivMartingaleMeasure ℱ P T {expOUAssetPrice p s₀ hB W} Q →
      InformationTheory.klDiv Q P ≠ ⊤ →
      Integrable (fun ω ↦ hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω) Q ∧
      ∫ ω, (hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω +
        ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2) ∂Q = 0 := fun Q hQ hkl ↦
    expOU_marketPrice_itoIntegral_zero_expectation_under_emm p hs₀ hB hcB_all hW_adp hcW_all T Q
      hQ hkl
  let Q₀ := expOUMinimalEMM p P hB T
  obtain ⟨hQ₀_prob, hQ₀P, hPQ₀, hkl₀_top, hkl₀_eq, _⟩ :=
    expOUMinimalEMM_properties p hB hcB T
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨⟨⟨hQ₀_prob, hQ₀P, by rintro X rfl; exact hS_mart⟩, hPQ₀⟩, hkl₀_top, fun Q hQ ↦ ?_⟩
  by_cases hklQ_top : InformationTheory.klDiv Q P = ⊤
  · rw [hklQ_top]; exact le_top
  have : IsProbabilityMeasure Q := hQ.1.1
  have hQP : Q ≪ P := hQ.1.2.1
  let gQ : Ω → ℝ := fun ω ↦ (Q.rnDeriv P ω).toReal
  have hgQ_nn : 0 ≤ᵐ[P] gQ := .of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hgQ_int : Integrable gQ P := Measure.integrable_toReal_rnDeriv
  have hQ_dens : P.withDensity (fun ω ↦ ENNReal.ofReal (gQ ω)) = Q := by
    calc P.withDensity (fun ω ↦ ENNReal.ofReal (gQ ω))
        = P.withDensity (Q.rnDeriv P) :=
          withDensity_congr_ae
            ((Measure.rnDeriv_ne_top Q P).mono fun _ h ↦ ENNReal.ofReal_toReal h)
      _ = Q := Q.withDensity_rnDeriv_eq P hQP
  have hgQ_one : ∫ ω, gQ ω ∂P = 1 := by
    have h1 : Q univ = 1 := measure_univ
    rw [← hQ_dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgQ_int hgQ_nn, ENNReal.ofReal_eq_one] at h1
    exact h1
  have hklQ_fun := InformationTheory.klDiv_eq_integral_klFun (μ := Q) (ν := P)
  have hcond : Q ≪ P ∧ Integrable (MeasureTheory.llr Q P) Q := by
    by_contra hnc
    simp only [hnc, ↓reduceIte] at hklQ_fun
    exact hklQ_top hklQ_fun
  have hgQ_log_int : Integrable (fun ω ↦ gQ ω * Real.log (gQ ω)) P := by
    have hklfun_int : Integrable (fun ω ↦ InformationTheory.klFun (gQ ω)) P :=
      (InformationTheory.integrable_klFun_rnDeriv_iff hQP).mpr hcond.2
    refine ((hklfun_int.add hgQ_int).sub (integrable_const (1 : ℝ))).congr (.of_forall fun ω ↦ ?_)
    simp [InformationTheory.klFun_apply]
  have hklQ_eq : InformationTheory.klDiv Q P = ENNReal.ofReal (P.entropy gQ) := by
    rw [← hQ_dens]
    exact Measure.klDiv_withDensity_eq_ofReal_entropy hgQ_nn hgQ_int hgQ_log_int hgQ_one
  let lam_proc : ℝ≥0 → Ω → ℝ := fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)
  let c_quad : ℝ := ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2
  let u : Ω → ℝ := fun ω ↦ -hB.itoIntegral lam_proc T ω - (1 / 2 : ℝ) * c_quad
  obtain ⟨hint_ito_Q, horth_Q⟩ := hEMM_orth Q hQ hklQ_top
  have hgu_int : Integrable (fun ω ↦ gQ ω * u ω) P := by
    have hu_Q : Integrable u Q := (hint_ito_Q.neg).sub (integrable_const _)
    rwa [← hQ_dens, integrable_withDensity_ofReal_iff hgQ_nn hgQ_int] at hu_Q
  have hu_exp_ae : (fun ω ↦ Real.exp (u ω)) =ᵐ[P] expOUMinimalEMMDensity p hB T :=
    (expOUMinimalEMMDensity_eq_exp p hB hcB T).mono fun _ hω ↦ hω.symm
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  have hH_cont : Continuous (fun t : ℝ≥0 ↦ -expOUMarketPriceOfRisk p (t : ℝ)) :=
    hlam_cont.neg.comp NNReal.continuous_coe
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hH_cont.continuousOn
  have hH_loc : LocallyBrownianIntegrable ℱ P (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)) :=
    (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hlam_cont.neg).locallyBrownianIntegrable
  have hbdd : ∀ s ∈ Ioc 0 T, ∀ (_ : Ω), |-expOUMarketPriceOfRisk p (s : ℝ)| ≤ max K₀ 0 :=
    fun s hs _ ↦ (hK₀ s ⟨zero_le, hs.2⟩).trans (le_max_left K₀ 0)
  obtain ⟨hLp_Z, _, _, hZ_one⟩ :=
    hB.martingale_stochasticExp_of_bdd_on_Ioc hcB hH_loc T hbdd
  have hu_exp_Lp1 : MemLp (expOUMinimalEMMDensity p hB T) 1 P := by
    change MemLp (hB.stochasticExp _ T) 1 P
    simpa only [ENNReal.ofReal_one] using (hLp_Z 1 le_rfl).1
  have hu_exp_int : Integrable (fun ω ↦ Real.exp (u ω)) P :=
    (hu_exp_Lp1.integrable le_rfl).congr hu_exp_ae.symm
  have hu_exp_mean : ∫ ω, Real.exp (u ω) ∂P = 1 :=
    (integral_congr_ae hu_exp_ae).trans hZ_one
  have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
    hgQ_nn hgQ_int hgQ_log_int hgu_int hu_exp_int
  rw [hu_exp_mean, Real.log_one, mul_zero, sub_zero] at hdv
  have hgu_val : ∫ ω, gQ ω * u ω ∂P = expOUMinimalEntropy p (T : ℝ) := by
    have hdens := integral_withDensity_ofReal_eq hgQ_nn hgQ_int (f := u)
    rw [hQ_dens] at hdens
    have hu_mean : ∫ ω, u ω ∂Q = expOUMinimalEntropy p (T : ℝ) := by
      have hint_neg : Integrable (fun ω ↦ -hB.itoIntegral lam_proc T ω) Q := hint_ito_Q.neg
      have h1 : ∫ ω, u ω ∂Q = -(∫ ω, hB.itoIntegral lam_proc T ω ∂Q) - (1 / 2 : ℝ) * c_quad := by
        have hsub := integral_sub hint_neg (integrable_const ((1 / 2 : ℝ) * c_quad))
        have hneg : ∫ ω, -hB.itoIntegral lam_proc T ω ∂Q =
            -∫ ω, hB.itoIntegral lam_proc T ω ∂Q := integral_neg _
        change ∫ ω, (-hB.itoIntegral lam_proc T ω - (1 / 2 : ℝ) * c_quad) ∂Q = _
        rw [hsub, hneg, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h2 : ∫ ω, hB.itoIntegral lam_proc T ω ∂Q = -c_quad := by
        rw [integral_add hint_ito_Q (integrable_const c_quad), integral_const, probReal_univ,
          smul_eq_mul, one_mul] at horth_Q
        linarith
      have hf0 : expOUMinimalEntropy p (T : ℝ) = (1 / 2 : ℝ) * c_quad := by
        rw [expOUMinimalEntropy_def, expOUValueFn_def, intervalIntegral.integral_const_mul]
      linarith
    exact hdens.symm.trans hu_mean
  rw [hkl₀_eq, hklQ_eq]
  exact ENNReal.ofReal_le_ofReal (hgu_val ▸ hdv)

/-- **Girsanov Brownian dynamics under $Q^o$ (Theorem 7.1, `Sonin_03.01.2025.tex:454-462`)**:
under $Q^o = Z^o_T P$, the Girsanov-shifted processes
$B^o_t = B_t + \int_0^{t \wedge T} \lambda(s)\,ds$ and
$W^o_t = W_t + \int_0^{t \wedge T} \rho \lambda(s)\,ds$ form a continuous filtered
$\rho$-correlated planar Brownian motion (`IsFilteredCorrelatedBrownian ℱ p.ρ B^o W^o Q^o`), and
satisfy $\mathbb{E}^{Q^o}[B^o_t W^o_t] = \rho t$ for all $t \ge 0$. -/
theorem expOUMinimalEMM_dynamics {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hBW : IsFilteredCorrelatedBrownian ℱ p.ρ B W P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω)) (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) :
    let hB := hBW.isFilteredPreBrownianReal_fst
    let Q₀ := expOUMinimalEMM p P hB T
    let B₀ := girsanovDrift B (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)) T
    let W₀ := girsanovDrift W (fun t _ ↦ -p.ρ * expOUMarketPriceOfRisk p (t : ℝ)) T
    IsFilteredCorrelatedBrownian ℱ p.ρ B₀ W₀ Q₀ ∧
      IsFilteredPreBrownianReal ℱ B₀ Q₀ ∧ IsBrownianReal B₀ Q₀ ∧
      IsFilteredPreBrownianReal ℱ W₀ Q₀ ∧ IsBrownianReal W₀ Q₀ ∧
      ∀ t : ℝ≥0, ∫ ω, B₀ t ω * W₀ t ω ∂Q₀ = p.ρ * (t : ℝ) := by
  intro hB Q₀ B₀ W₀
  have : IsProbabilityMeasure P := hBW.isProbabilityMeasure
  have hW := hBW.isFilteredPreBrownianReal_snd
  have hcB := hBW.ae_continuous_fst
  have hcW := hBW.ae_continuous_snd
  have hadp_B : StronglyAdapted ℱ B := fun t ↦ (hB.adapted t).stronglyMeasurable
  have hadp_W : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hB_pred : IsStronglyPredictable ℱ B :=
    hadp_B.isStronglyPredictable_of_continuous hcB_all
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  have hH_cont : Continuous (fun t : ℝ≥0 ↦ -expOUMarketPriceOfRisk p (t : ℝ)) :=
    hlam_cont.neg.comp NNReal.continuous_coe
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hH_cont.continuousOn
  have hH_loc : LocallyBrownianIntegrable ℱ P (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)) :=
    (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hlam_cont.neg).locallyBrownianIntegrable
  have hbdd : ∀ s ∈ Ioc 0 T, ∀ (_ : Ω), |-expOUMarketPriceOfRisk p (s : ℝ)| ≤ max K₀ 0 :=
    fun s hs _ ↦ (hK₀ s ⟨zero_le, hs.2⟩).trans (le_max_left K₀ 0)
  obtain ⟨hQ_prob, hQP, _, hBo, hBo_bm⟩ :=
    hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hH_loc hbdd
  have : IsProbabilityMeasure Q₀ := hQ_prob
  have hBW_Q : IsFilteredCorrelatedBrownian ℱ p.ρ B₀ W₀ Q₀ := by
    have h_degen (hc2 : p.ρ ^ 2 = 1) : IsFilteredCorrelatedBrownian ℱ p.ρ B₀ W₀ Q₀ := by
      have hW_ae : W ≡ᵐ[P] fun t ω ↦ p.ρ * B t ω :=
        ae_eq_smul_of_martingale_mul_sub hB hW hcB hcW hc2 hBW.martingale_mul_sub
      have hW₀_ae : W₀ ≡ᵐ[Q₀] fun t ω ↦ p.ρ * B₀ t ω := by
        filter_upwards [hQP hW_ae] with ω hω t
        simp only [W₀, B₀, girsanovDrift_apply, hω t]
        have hint : (∫ s in Ioc 0 (min t T),
              -p.ρ * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
            p.ρ * ∫ s in Ioc 0 (min t T), -expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
        rw [hint]; ring
      have hW₀_adp : Adapted ℱ W₀ := fun t ↦
        (stronglyAdapted_girsanovDrift hadp_W
          ((brownianIntegrable_det_continuous (ℱ := ℱ) (P := P)
            (continuous_const.mul hlam_cont)).isStronglyPredictable) T t).measurable
      have h1 : IsFilteredCorrelatedBrownian ℱ 1 B₀ B₀ Q₀ :=
        ⟨by norm_num, hQ_prob, hBo, hBo, hBo_bm.2, hBo_bm.2,
          (hBo.martingale_sq_sub).congr
            (fun t ↦ (((hBo.adapted t).mul (hBo.adapted t)).sub
              measurable_const).stronglyMeasurable)
            fun t ↦ .of_forall fun ω ↦ by dsimp only [B₀]; simp [sq]⟩
      rcases sq_eq_one_iff.mp hc2 with hρ1 | hρm1
      · rw [hρ1]; exact h1.congr_snd (by simpa [hρ1] using hW₀_ae) hW₀_adp
      · rw [hρm1]
        have h1neg := h1.neg_right
        have hW₀_ae' : W₀ ≡ᵐ[Q₀] (-B₀) := by
          filter_upwards [hW₀_ae] with ω hω t
          change W₀ t ω = -B₀ t ω
          simpa [hρm1] using hω t
        exact (by simpa only [one_mul, neg_mul] using h1neg :
          IsFilteredCorrelatedBrownian ℱ (-1) B₀ (-B₀) Q₀).congr_snd hW₀_ae' hW₀_adp
    rcases eq_or_ne p.ρ (-1) with hρ_neg | hρ_ne_neg
    · exact h_degen (by rw [hρ_neg]; norm_num)
    · rcases eq_or_ne p.ρ 1 with hρ_one | hρ_ne_one
      · exact h_degen (by rw [hρ_one]; norm_num)
      · have hρ_ioo : p.ρ ∈ Ioo (-1 : ℝ) 1 :=
          ⟨lt_of_le_of_ne p.hρ.1 hρ_ne_neg.symm, lt_of_le_of_ne p.hρ.2 hρ_ne_one⟩
        let Bt := decorrelatedBMCoord p.ρ B W
        have hBBt : IsFilteredCorrelatedBrownian ℱ 0 B Bt P :=
          hBW.isFilteredCorrelatedBrownian_decorrelatedBMCoord hρ_ioo
        have hBt_cont_all : ∀ ω, Continuous (fun t ↦ Bt t ω) := fun ω ↦
          ((hcW_all ω).sub (continuous_const.mul (hcB_all ω))).div_const _
        have hBt_adap : StronglyAdapted ℱ Bt := fun t ↦
          (hBBt.isFilteredPreBrownianReal_snd.adapted t).stronglyMeasurable
        have hBt_pred : IsStronglyPredictable ℱ Bt :=
          hBt_adap.isStronglyPredictable_of_continuous hBt_cont_all
        have hBoBt_Q : IsFilteredCorrelatedBrownian ℱ 0 B₀ Bt Q₀ :=
          isFilteredCorrelatedBrownian_girsanovDrift_zero hBBt hB_pred hBt_pred hlam_cont T
        have hrot := hBoBt_Q.linearComb_of_zero
          (a₁ := 1) (b₁ := 0) (a₂ := p.ρ) (b₂ := p.barRho)
          (by norm_num) p.sq_rho_add_sq_barRho (by ring)
        have h1_eq : (1 : ℝ) • B₀ + (0 : ℝ) • Bt = B₀ := by ext t ω; simp
        have h2_eq : p.ρ • B₀ + p.barRho • Bt = W₀ := by
          ext t ω
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, B₀, W₀, girsanovDrift_apply]
          have hdecomp := eq_add_mul_decorrelatedBMCoord hρ_ioo B W t ω
          dsimp only [Bt] at hdecomp ⊢
          rw [ExpOUParams.barRho_def]
          have hint : (∫ s in Ioc 0 (min t T),
                -p.ρ * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
              p.ρ * ∫ s in Ioc 0 (min t T), -expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
          rw [hint]; linarith
        rwa [h1_eq, h2_eq] at hrot
  refine ⟨hBW_Q, hBW_Q.isFilteredPreBrownianReal_fst, hBW_Q.isBrownianReal_fst,
    hBW_Q.isFilteredPreBrownianReal_snd, hBW_Q.isBrownianReal_snd, fun t ↦ ?_⟩
  have hcov := hBW_Q.cov_eq t t
  rw [covariance_eq_sub
    (((hBW_Q.isFilteredPreBrownianReal_fst).hasLaw_eval t).memLp (memLp_id_gaussianReal 2))
    (((hBW_Q.isFilteredPreBrownianReal_snd).hasLaw_eval t).memLp (memLp_id_gaussianReal 2)),
    (hBW_Q.isFilteredPreBrownianReal_fst).integral_eval,
    (hBW_Q.isFilteredPreBrownianReal_snd).integral_eval, mul_zero, sub_zero, min_self] at hcov
  exact hcov

/-- **Minimal-entropy EMM dynamics `(7.2)`–`(7.3)` (`\label{11}` & `\label{21}`,
`Sonin_03.01.2025.tex:454-461`)**: on `[0, T]` under $Q^o = Z^o_T P$, the stopped processes
$S_{t \wedge T}$ and $Y_{t \wedge T}$ satisfy the risk-neutral exponential OU SDE system:
$$dS_t = S_t Y_t\,dB^o_t, \qquad
  dY_t = Y_t\Bigl(\theta + \frac{1}{2}\beta^2 + \alpha \ln \sigma -
    \beta\rho\frac{\mu + \kappa t}{\sigma} - \alpha \ln Y_t\Bigr)\,dt + \beta Y_t\,dW^o_t.$$ -/
theorem expOUMinimalEMM_sde_system {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hBW : IsFilteredCorrelatedBrownian ℱ p.ρ B W P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω)) (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) :
    let hB := hBW.isFilteredPreBrownianReal_fst
    let Q₀ := expOUMinimalEMM p P hB T
    let B₀ := girsanovDrift B (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)) T
    let W₀ := girsanovDrift W (fun t _ ↦ -p.ρ * expOUMarketPriceOfRisk p (t : ℝ)) T
    let S := expOUAssetPrice p s₀ hB W
    let Y := expOUStochasticVol p W
    let τT : Ω → WithTop ℝ≥0 := fun _ ↦ (T : WithTop ℝ≥0)
    IsItoProcess ℱ B₀ Q₀ (MeasureTheory.stoppedProcess S τT) 0
      (fun t ω ↦ if t ≤ T then S t ω * Y t ω else 0) ∧
    IsItoProcess ℱ W₀ Q₀ (MeasureTheory.stoppedProcess Y τT)
      (fun t ω ↦ if t ≤ T then Y t ω *
        (p.θ + (1 / 2 : ℝ) * p.β ^ 2 + p.α * Real.log p.σ -
          p.β * p.ρ * expOUMarketPriceOfRisk p (t : ℝ) - p.α * Real.log (Y t ω)) else 0)
      (fun t ω ↦ if t ≤ T then p.β * Y t ω else 0) := by
  intro hB Q₀ B₀ W₀ S Y τT
  have : IsProbabilityMeasure P := hBW.isProbabilityMeasure
  have hW := hBW.isFilteredPreBrownianReal_snd
  have hcB := hBW.ae_continuous_fst
  have hcW := hBW.ae_continuous_snd
  obtain ⟨_, hQP, hPQ, _, _, _⟩ := expOUMinimalEMM_properties p hB hcB T
  obtain ⟨_, hBo, hBo_bm, hWo, hWo_bm, _⟩ :=
    expOUMinimalEMM_dynamics p hBW hcB_all hcW_all T
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hV_pred := isStronglyPredictable_expOUVolatilityLog p hW_adap hcW_all
  have hV_cont : ∀ ω, Continuous (fun t ↦ expOUVolatilityLog p W t ω) :=
    fun ω ↦ continuous_expOUVolatilityLog p (hcW_all ω)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (Real.continuous_exp.comp_stronglyMeasurable hV_pred).const_mul p.σ
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) :=
    fun ω ↦ continuous_expOUStochasticVol p (hcW_all ω)
  refine ⟨?_, ?_⟩
  · have hS_ito := isItoProcess_expOUAssetPrice p s₀ hB hcB hW_adap hcW_all
    have hS_stop := hS_ito.stoppedProcess (isStoppingTime_const ℱ T)
    have hBo_eq (u : ℝ≥0) (ω : Ω) :
        B₀ u ω = B u ω + ∫ s in Ioc 0 (min u T), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
      rw [show B₀ u ω = girsanovDrift B (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)) T u ω from
        rfl, girsanovDrift_apply, sub_eq_add_neg, ← integral_neg]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hloc_Y := localItoIntegral_girsanovDrift_eq hB hcB hBo hBo_bm.2 hQP hPQ
      hlam_cont hBo_eq hY_pred (.of_forall hY_cont)
    have hSY_pred : IsStronglyPredictable ℱ (fun t ω ↦ S t ω * Y t ω) :=
      hS_ito.isStronglyPredictable_X.mul hY_pred
    have hSY_loc_Q : LocallyBrownianIntegrable ℱ Q₀
        (fun t ω ↦ if t ≤ T then S t ω * Y t ω else 0) := by
      have hbase : LocallyBrownianIntegrable ℱ Q₀ (fun t ω ↦ S t ω * Y t ω) :=
        locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous hSY_pred
          (hQP (hS_ito.ae_continuous_X.mono fun ω hc ↦ hc.mul (hY_cont ω)))
      simpa only [Function.const_apply, WithTop.coe_le_coe] using
        LocallyBrownianIntegrable.ite_le hbase (isStoppingTime_const ℱ T)
    have hSY_loc_P : LocallyBrownianIntegrable ℱ P (fun t ω ↦ S t ω * Y t ω) :=
      locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous hSY_pred
        (hS_ito.ae_continuous_X.mono fun ω hc ↦ hc.mul (hY_cont ω))
    have hloc_SY := localItoIntegral_girsanovDrift_eq hB hcB hBo hBo_bm.2 hQP hPQ
      hlam_cont hBo_eq hSY_pred (hS_ito.ae_continuous_X.mono fun ω hc ↦ hc.mul (hY_cont ω))
    refine ⟨hBo, hBo_bm.2, hS_stop.isStronglyPredictable_X, hQP hS_stop.ae_continuous_X,
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero, hSY_loc_Q, ?_⟩
    have hstop_Ito_Bo := hBo.stoppedProcess_localItoIntegral_indist hBo_bm.2
      (locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous hSY_pred
        (hQP (hS_ito.ae_continuous_X.mono fun ω hc ↦ hc.mul (hY_cont ω))))
      (isStoppingTime_const ℱ T)
    filter_upwards [hQP hS_ito.eq_indist, hQP hloc_SY, hstop_Ito_Bo] with ω hSω hSYω hstBo t
    rw [stoppedProcess_const_apply S T 0 ω, stoppedProcess_const_apply S T t ω]
    have hmin0 : min (0 : ℝ≥0) T = 0 := min_eq_left bot_le
    rw [hmin0]
    simp only [Pi.zero_apply, integral_zero, add_zero]
    have hst_Bo_eq : hBo.localItoIntegral (fun s ω' ↦ if s ≤ T then S s ω' * Y s ω' else 0) t ω =
        hBo.localItoIntegral (fun s ω' ↦ S s ω' * Y s ω') (min t T) ω := by
      have h1 := hstBo t; simp only [WithTop.coe_le_coe] at h1
      rw [← h1, stoppedProcess_const_apply]
    change ∀ t : ℝ≥0, S t ω = S 0 ω +
      (∫ s in Ioc 0 t, S s ω * expOUDrift p (s : ℝ) (expOUVolatilityLog p W s ω) ∂nnvolume) +
      hB.localItoIntegral (fun t ω ↦ S t ω * expOUVol p (expOUVolatilityLog p W t ω)) t ω at hSω
    rw [hst_Bo_eq, hSω (min t T), hSYω (min t T) (min_le_right t T)]
    have hint_cancel :
        (∫ s in Ioc 0 (min t T),
          S s ω * expOUDrift p (s : ℝ) (expOUVolatilityLog p W s ω) ∂nnvolume) =
        ∫ s in Ioc 0 (min t T),
          (S s ω * expOUVol p (expOUVolatilityLog p W s ω)) * expOUMarketPriceOfRisk p (s : ℝ)
            ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [expOUDrift_apply, expOUVol_apply, expOUMarketPriceOfRisk_apply]
      have hσ : p.σ ≠ 0 := p.sigma_ne_zero
      field_simp
    have hSY_fun_eq : (fun s ω' ↦ S s ω' * expOUVol p (expOUVolatilityLog p W s ω')) =
        fun s ω' ↦ S s ω' * Y s ω' := by
      ext s ω'; simp only [expOUVol_apply, show Y s ω' = expOUStochasticVol p W s ω' from rfl,
        expOUStochasticVol_apply]
    have hint_cancel' :
        (∫ s in Ioc 0 (min t T),
          S s ω * expOUDrift p (s : ℝ) (expOUVolatilityLog p W s ω) ∂nnvolume) =
        ∫ s in Ioc 0 (min t T), (S s ω * Y s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
      rw [hint_cancel]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [expOUVol_apply]; rfl
    rw [hSY_fun_eq, hint_cancel']; ring
  · have hV_ito := isItoProcess_expOUVolatilityLog p hW hcW_all
    have hV_stop := hV_ito.stoppedProcess (isStoppingTime_const ℱ T)
    have hWo_eq (u : ℝ≥0) (ω : Ω) :
        W₀ u ω = W u ω +
          ∫ s in Ioc 0 (min u T), p.ρ * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
      rw [show W₀ u ω =
            girsanovDrift W (fun t _ ↦ -p.ρ * expOUMarketPriceOfRisk p (t : ℝ)) T u ω from rfl,
        girsanovDrift_apply, sub_eq_add_neg, ← integral_neg]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hbeta_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ p.β) :=
      stronglyMeasurable_const
    have hloc_beta := localItoIntegral_girsanovDrift_eq hW hcW hWo hWo_bm.2 hQP hPQ
      (continuous_const.mul hlam_cont : Continuous (fun r : ℝ ↦ p.ρ * expOUMarketPriceOfRisk p r))
      hWo_eq hbeta_pred (.of_forall fun _ ↦ continuous_const)
    have hbeta_loc_Q : LocallyBrownianIntegrable ℱ Q₀ (fun (_ : ℝ≥0) (_ : Ω) ↦ p.β) :=
      (locallyBrownianIntegrable_const_iff (P := Q₀)).mpr stronglyMeasurable_const
    have hV_stop_Wo : IsItoProcess ℱ W₀ Q₀
        (MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT)
        (fun t ω ↦ if t ≤ T then
          p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (t : ℝ) -
            p.α * expOUVolatilityLog p W t ω else 0)
        (fun t _ ↦ if t ≤ T then p.β else 0) := by
      refine ⟨hWo, hWo_bm.2, hV_stop.isStronglyPredictable_X, hQP hV_stop.ae_continuous_X,
        ?_, ?_, ?_, ?_⟩
      · have hlam_p : IsStronglyPredictable ℱ
            (fun t (_ : Ω) ↦ p.β * p.ρ * expOUMarketPriceOfRisk p (t : ℝ)) :=
          (brownianIntegrable_det_continuous (ℱ := ℱ) (P := Q₀)
            (continuous_const.mul hlam_cont :
              Continuous fun s : ℝ ↦ p.β * p.ρ * expOUMarketPriceOfRisk p s)).isStronglyPredictable
        have h1 : IsStronglyPredictable ℱ
            (fun t ω ↦ p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (t : ℝ) -
              p.α * expOUVolatilityLog p W t ω) :=
          (stronglyMeasurable_const.sub hlam_p).sub (hV_pred.const_mul p.α)
        simpa only [Function.const_apply, WithTop.coe_le_coe] using
          IsStronglyPredictable.ite_le h1 (isStoppingTime_const ℱ T)
      · refine .of_forall fun ω R ↦ ?_
        rw [show (fun s : ℝ≥0 ↦ if s ≤ T then
              p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (s : ℝ) -
                p.α * expOUVolatilityLog p W s ω else 0) =
            (Iic T).indicator (fun s : ℝ≥0 ↦
              p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (s : ℝ) -
                p.α * expOUVolatilityLog p W s ω) by
          ext s; simp only [indicator_apply, mem_Iic]]
        refine (integrableOn_nnvolume_of_continuous ?_ R).indicator measurableSet_Iic
        exact (continuous_const.sub (continuous_const.mul
          (hlam_cont.comp NNReal.continuous_coe))).sub (continuous_const.mul (hV_cont ω))
      · simpa only [Function.const_apply, WithTop.coe_le_coe] using
          LocallyBrownianIntegrable.ite_le hbeta_loc_Q (isStoppingTime_const ℱ T)
      · have hstop_Ito_Wo := hWo.stoppedProcess_localItoIntegral_indist hWo_bm.2 hbeta_loc_Q
          (isStoppingTime_const ℱ T)
        filter_upwards [hQP hV_ito.eq_indist, hQP hloc_beta, hstop_Ito_Wo] with ω hVω hBω hstWo t
        have hmin0 : min (0 : ℝ≥0) T = 0 := min_eq_left bot_le
        rw [stoppedProcess_const_apply (expOUVolatilityLog p W) T 0 ω, hmin0]
        have hst_Wo_eq : hWo.localItoIntegral (fun s (_ : Ω) ↦ if s ≤ T then p.β else 0) t ω =
            hWo.localItoIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ p.β) (min t T) ω := by
          have h1 := hstWo t; simp only [WithTop.coe_le_coe] at h1
          rw [← h1, stoppedProcess_const_apply]
        rw [hst_Wo_eq, stoppedProcess_const_apply (expOUVolatilityLog p W) T t ω,
          setIntegral_Ioc_ite_le (fun s ↦
            p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (s : ℝ) -
              p.α * expOUVolatilityLog p W s ω) T t,
          hVω (min t T), hBω (min t T) (min_le_right t T)]
        have hint_sub : (∫ s in Ioc 0 (min t T),
              (p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (s : ℝ) -
                p.α * expOUVolatilityLog p W s ω) ∂nnvolume) =
            (∫ s in Ioc 0 (min t T), (p.θ - p.α * expOUVolatilityLog p W s ω) ∂nnvolume) -
              ∫ s in Ioc 0 (min t T),
                p.β * (p.ρ * expOUMarketPriceOfRisk p (s : ℝ)) ∂nnvolume := by
          rw [← integral_sub]
          · refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
          · exact integrableOn_nnvolume_of_continuous
              (continuous_const.sub (continuous_const.mul (hV_cont ω))) (min t T)
          · exact integrableOn_nnvolume_of_continuous
              (continuous_const.mul ((continuous_const.mul hlam_cont).comp NNReal.continuous_coe))
              (min t T)
        rw [hint_sub]
        have hint_eq :
            (∫ s in Ioc 0 (min t T), p.β * (p.ρ * expOUMarketPriceOfRisk p (s : ℝ)) ∂nnvolume) =
            ∫ s in Ioc 0 (min t T), p.β * ((fun _ : ℝ ↦ p.ρ) * expOUMarketPriceOfRisk p) (s : ℝ)
              ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp
        rw [hint_eq]; ring
    have hcomp := hV_stop_Wo.comp_contDiff (contDiff_const_mul_exp p.σ)
    have hY_stop_eq :
        (fun t ω ↦ p.σ * Real.exp
          (MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT t ω)) =
        MeasureTheory.stoppedProcess Y τT := by
      ext t ω
      rw [stoppedProcess_const_apply, stoppedProcess_const_apply,
        show Y = expOUStochasticVol p W from rfl, expOUStochasticVol_apply]
    have hdrift_eq :
        (fun t ω ↦ deriv (fun x : ℝ ↦ p.σ * Real.exp x)
            (MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT t ω) *
          (if t ≤ T then p.θ - p.β * p.ρ * expOUMarketPriceOfRisk p (t : ℝ) -
            p.α * expOUVolatilityLog p W t ω else 0) +
          (1 / 2 : ℝ) * deriv (deriv (fun x : ℝ ↦ p.σ * Real.exp x))
            (MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT t ω) *
            (if t ≤ T then p.β else 0) ^ 2) =
        fun t ω ↦ if t ≤ T then Y t ω *
          (p.θ + (1 / 2 : ℝ) * p.β ^ 2 + p.α * Real.log p.σ -
            p.β * p.ρ * expOUMarketPriceOfRisk p (t : ℝ) - p.α * Real.log (Y t ω)) else 0 := by
      ext t ω; rw [deriv2_const_mul_exp, deriv_const_mul_exp]
      by_cases hle : t ≤ T
      · have hst : MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT t ω =
            expOUVolatilityLog p W t ω := stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hle)
        simp only [hle, ↓reduceIte, hst]
        rw [show Y t ω = p.σ * Real.exp (expOUVolatilityLog p W t ω) from rfl,
          Real.log_mul p.sigma_ne_zero (Real.exp_ne_zero _), Real.log_exp]; ring
      · simp [hle]
    have hdiff_eq :
        (fun t ω ↦ deriv (fun x : ℝ ↦ p.σ * Real.exp x)
            (MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT t ω) *
          (if t ≤ T then p.β else 0)) =
        fun t ω ↦ if t ≤ T then p.β * Y t ω else 0 := by
      ext t ω; rw [deriv_const_mul_exp]
      by_cases hle : t ≤ T
      · have hst : MeasureTheory.stoppedProcess (expOUVolatilityLog p W) τT t ω =
            expOUVolatilityLog p W t ω := stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hle)
        simp only [hle, ↓reduceIte, hst]
        rw [show Y t ω = p.σ * Real.exp (expOUVolatilityLog p W t ω) from rfl]; ring
      · simp [hle]
    rwa [hY_stop_eq, hdrift_eq, hdiff_eq] at hcomp

/-! ### 2. Non-Degenerate Wiener-Space Instantiation (Section 8 Benchmark) -/

/-- The Section 8 numerical simulation parameter configuration (`Sonin_03.01.2025.tex`, line 508):
$Y_0 = 0.3, \mu = 0.25, \kappa = 0, \sigma = 0.5, \alpha = 0.75, \theta = 0.1, \beta = 0.2,
\rho = -0.5$ (so $v = \ln(Y_0/\sigma) = \ln(0.6)$). -/
noncomputable def expOUBenchmarkParams : ExpOUParams where
  μ := 1 / 4
  κ := 0
  θ := 1 / 10
  v := Real.log (3 / 5)
  ρ := -(1 / 2)
  σ := 1 / 2
  α := 3 / 4
  β := 1 / 5
  hσ := by norm_num
  hα := by norm_num
  hβ := by norm_num
  hρ := by norm_num

/-- Initial volatility $Y_0 = 0.3$ and unit-horizon minimal relative entropy
$I(Q^o, P) = 1/8$ for `expOUBenchmarkParams`. -/
theorem expOUBenchmarkParams_values {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    expOUStochasticVol expOUBenchmarkParams W 0 ω = 3 / 10 ∧
      expOUMinimalEntropy expOUBenchmarkParams 1 = 1 / 8 := by
  refine ⟨?_, ?_⟩
  · simp only [expOUStochasticVol_zero, expOUBenchmarkParams,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 / 5)]; norm_num
  · rw [expOUMinimalEntropy_eq_of_kappa_eq_zero expOUBenchmarkParams rfl 1]
    simp only [expOUBenchmarkParams]; norm_num

/-- **Non-degenerate Wiener-space witness**: on canonical planar glued Wiener space
`Ω = Fin 2 → ℕ → C(unitInterval, ℝ)` (`Nontrivial Ω`) with the Section 8 benchmark parameters
(`expOUBenchmarkParams`), initial price `s₀ = 1`, and unit horizon `T = 1`, there exists a filtered
correlated Brownian pair `(B, W)` under `P` such that the minimal-entropy EMM
`Q^o = expOUMinimalEMM` satisfies `Q^o ~ P`, `Q^o ≠ P`, `relativeEntropy Q^o P = 1 / 8`,
`IsEntropyMinimalEMM`, and `(B^o, W^o)` is a filtered `(-0.5)`-correlated Brownian motion under
`Q^o` driving the exponential OU SDE system `(7.2)`–`(7.3)`. -/
theorem exists_nontrivial_expOU_minimalEMM :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B W : ℝ≥0 → Ω → ℝ) (hBW : IsFilteredCorrelatedBrownian ℱ expOUBenchmarkParams.ρ B W P),
      Nontrivial Ω ∧
      let hB := hBW.isFilteredPreBrownianReal_fst
      let Q₀ := expOUMinimalEMM expOUBenchmarkParams P hB 1
      let B₀ := girsanovDrift B
        (fun t _ ↦ -expOUMarketPriceOfRisk expOUBenchmarkParams (t : ℝ)) 1
      let W₀ := girsanovDrift W
        (fun t _ ↦ -expOUBenchmarkParams.ρ * expOUMarketPriceOfRisk expOUBenchmarkParams (t : ℝ)) 1
      let S := expOUAssetPrice expOUBenchmarkParams 1 hB W
      let Y := expOUStochasticVol expOUBenchmarkParams W
      let τT : Ω → WithTop ℝ≥0 := fun _ ↦ (1 : WithTop ℝ≥0)
      IsProbabilityMeasure Q₀ ∧ Q₀ ≪ P ∧ P ≪ Q₀ ∧ Q₀ ≠ P ∧
      relativeEntropy Q₀ P = 1 / 8 ∧
      IsFilteredCorrelatedBrownian ℱ expOUBenchmarkParams.ρ B₀ W₀ Q₀ ∧
      IsEntropyMinimalEMM ℱ P 1 {S} Q₀ ∧
      IsItoProcess ℱ B₀ Q₀ (MeasureTheory.stoppedProcess S τT) 0
        (fun t ω ↦ if t ≤ 1 then S t ω * Y t ω else 0) ∧
      IsItoProcess ℱ W₀ Q₀ (MeasureTheory.stoppedProcess Y τT)
        (fun t ω ↦ if t ≤ 1 then Y t ω *
          (expOUBenchmarkParams.θ + (1 / 2 : ℝ) * expOUBenchmarkParams.β ^ 2 +
            expOUBenchmarkParams.α * Real.log expOUBenchmarkParams.σ -
            expOUBenchmarkParams.β * expOUBenchmarkParams.ρ *
              expOUMarketPriceOfRisk expOUBenchmarkParams (t : ℝ) -
            expOUBenchmarkParams.α * Real.log (Y t ω)) else 0)
        (fun t ω ↦ if t ≤ 1 then expOUBenchmarkParams.β * Y t ω else 0) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let X := piGluedWienerProcess (Fin 2)
  let B : ℝ≥0 → Ω → ℝ := X 0
  let W : ℝ≥0 → Ω → ℝ := correlatedBMCoord expOUBenchmarkParams.ρ X
  have hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (fun (ω : Ω) (i : Fin 2) ↦ X i t ω) := fun t ↦
    (measurable_pi_iff.mpr fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural _ hX_meas
  have hind := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hc_all : ∀ i : Fin 2, ∀ ω : Ω, Continuous (X i · ω) := fun i ω ↦
    continuous_gluedWienerProcess (ω i)
  have hBW : IsFilteredCorrelatedBrownian ℱ expOUBenchmarkParams.ρ B W P :=
    hind.isFilteredCorrelatedBrownian_correlatedBMCoord
      (fun i ↦ .of_forall (hc_all i)) expOUBenchmarkParams.hρ
  have hcB_all : ∀ ω : Ω, Continuous (fun t ↦ B t ω) := hc_all 0
  have hcW_all : ∀ ω : Ω, Continuous (fun t ↦ W t ω) := fun ω ↦
    (continuous_const.mul (hc_all 0 ω)).add (continuous_const.mul (hc_all 1 ω))
  let hB := hBW.isFilteredPreBrownianReal_fst
  obtain ⟨hQ_prob, hQP, hPQ, _, _, hrel⟩ :=
    expOUMinimalEMM_properties expOUBenchmarkParams hB (.of_forall hcB_all) 1
  obtain ⟨hBW_Q, _, _, _, _, _⟩ :=
    expOUMinimalEMM_dynamics expOUBenchmarkParams hBW hcB_all hcW_all 1
  have h_emm := expOUMinimalEMM_isEntropyMinimalEMM expOUBenchmarkParams 1 zero_lt_one
    (by norm_num [expOUBenchmarkParams]) hBW hcB_all hcW_all 1
  obtain ⟨hS_sde, hY_sde⟩ :=
    expOUMinimalEMM_sde_system expOUBenchmarkParams 1 hBW hcB_all hcW_all 1
  have hrel_val : relativeEntropy (expOUMinimalEMM expOUBenchmarkParams P hB 1) P = 1 / 8 := by
    rw [hrel]; exact (expOUBenchmarkParams_values W 0).2
  have hne : expOUMinimalEMM expOUBenchmarkParams P hB 1 ≠ P := by
    intro heq
    have h0 : relativeEntropy P P = 0 := by
      rw [relativeEntropy_def, InformationTheory.klDiv_self, ENNReal.toReal_zero]
    rw [heq, h0] at hrel_val; norm_num at hrel_val
  exact ⟨Ω, inferInstance, ℱ, P, B, W, hBW, inferInstance,
    hQ_prob, hQP, hPQ, hne, hrel_val, hBW_Q, h_emm, hS_sde, hY_sde⟩

end Papers.arxiv_2501_02396

end
