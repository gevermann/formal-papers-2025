module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.MultivariateCutoff
public import Papers.arxiv_2502_07911.MultivariateWasserstein
public import TauCeti.Probability.Distributions.Stable.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2502_07911.DistanceProperties
import Papers.arxiv_2502_07911.HartmanGrobman
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.PDF

/-!
# Deterministic-Integrand Brownian Itô Integrals and Non-Homogeneous Ornstein–Uhlenbeck Example

This module formalizes the Gaussian law of deterministic-integrand Brownian Itô integrals and
Subsection 4.6 of `arXiv:2502.07911v1` under standard Lean axioms, establishing the exact
marginal laws, limiting variance asymptotics, total variation and Wasserstein-$p$ ergodic mixing,
multivariate `EuclideanSpace ℝ (Fin 1)` linear-process lift and cut-off theorems (Theorems 3.2,
3.4, 3.5, and 3.6 at scale $\sigma \equiv 1$), and a concrete standard Brownian non-vacuity witness
for the non-homogeneous (simulated annealing) Ornstein–Uhlenbeck process.

## Main declarations

- **Deterministic Brownian Itô integrals**: `brownianIntegrable_of_continuous_det`,
  `hasLaw_itoIntegral_deterministic`.
- **One-dimensional Euclidean lift helpers**: `euclideanOneEquiv`,
  `linearDriftFlow_smul_one_fin_one`, `isHurwitzStable_neg_smul_one_fin_one`,
  `toLp_singleton_ne_zero`, `rvTvDist_euclideanOne_eq`, `rvWassersteinDist_euclideanOne_eq`,
  `map_gaussianReal_euclideanOne_ac`, `memLp_toLp_of_map_eq_gaussianReal`,
  `rvTvDist_euclideanOne_shift_gaussianReal`.
- **Subsection 4.6 (Non-homogeneous Ornstein–Uhlenbeck process)**:
  `inhomogeneousOUStochasticConv`, `inhomogeneousOUProcess`,
  `aemeasurable_inhomogeneousOUStochasticConv`, `aemeasurable_inhomogeneousOUProcess`,
  `map_inhomogeneousOUStochasticConv_eq_gaussianReal`,
  `map_inhomogeneousOUProcess_eq_gaussianReal`, `tendsto_inhomogeneousOU_variance_atTop`,
  `tendsto_probTvDist_inhomogeneousOUStochasticConv`,
  `tendsto_wassersteinDist_inhomogeneousOUStochasticConv`,
  `tendsto_probTvDist_inhomogeneousOUProcess`, `tendsto_wassersteinDist_inhomogeneousOUProcess`,
  `inhomogeneousOUStochasticConvVec`, `inhomogeneousOUProcessVec`,
  `hasLinearProcessLaw_inhomogeneousOUProcessVec`, `inhomogeneousOU_window_cutoff_tv`,
  `inhomogeneousOU_profile_cutoff_tv`, `hasProfileCutoff_inhomogeneousOU_tv`,
  `inhomogeneousOU_window_cutoff_wasserstein`, `hasProfileCutoff_inhomogeneousOU_wasserstein`,
  `inhomogeneousOU_profile_cutoff_wasserstein`, `exists_inhomogeneousOU_cutoff_witness`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), Subsection 4.6
(lines 815–827): in line 822, the marginal law of $X^\varepsilon_t$ is written
$\mathcal{N}(e^{-\lambda t} x, e^{-2\lambda t} \int_0^t e^{2\lambda s} (\tau(s))^2\,\mathrm{d}s)$,
omitting the factor $\varepsilon^2$ on the variance (whereas $S_t$ has variance without
$\varepsilon^2$); `map_inhomogeneousOUProcess_eq_gaussianReal` includes $\varepsilon^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Deterministic-Integrand Brownian Itô Integral Law -/

section DeterministicIto

/-- Any continuous deterministic integrand $s \mapsto h(s)$ is `BrownianIntegrable` with respect to
any filtered pre-Brownian motion `hW`. -/
theorem brownianIntegrable_of_continuous_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    {h : ℝ → ℝ} (hh : Continuous h) :
    TauCeti.BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ h (s : ℝ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadapt : StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ h (s : ℝ)) :=
    fun _ ↦ stronglyMeasurable_const
  refine ⟨hadapt.isStronglyPredictable_of_continuous fun _ ↦ hh.comp NNReal.continuous_coe,
    fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc T, ← TauCeti.Probability.timeMeasure_def T]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (T : ℝ)) hh.continuousOn
  have hnull : ((TauCeti.Probability.timeMeasure T).prod P)
      ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, TauCeti.Probability.timeMeasure_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, zero_mul]
  refine MemLp.of_bound
    ((hh.measurable.comp
      (NNReal.continuous_coe.measurable.comp measurable_fst)).aestronglyMeasurable)
    C ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, _⟩ hp
  have hu : u ∈ Set.Ioc 0 T := by simpa using hp
  exact hC (u : ℝ) ⟨u.coe_nonneg, hu.2⟩

private lemma integral_timeMeasure_prod_det {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    ∫ p, f (p.1 : ℝ) ∂((TauCeti.Probability.timeMeasure T).prod P) =
      ∫ s in (0 : ℝ)..(T : ℝ), f s := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hmap : (TauCeti.Probability.timeMeasure T).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
    rw [TauCeti.Probability.timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc T,
      he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr fun _ (hx : _ ∈ Ioc (0 : ℝ) (T : ℝ)) ↦ hx.1.le]
  have hint_f : Integrable f (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
    hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_u : Integrable (fun u : ℝ≥0 ↦ f (u : ℝ)) (TauCeti.Probability.timeMeasure T) := by
    rw [← hmap] at hint_f
    exact (integrable_map_measure hf.aestronglyMeasurable
      NNReal.continuous_coe.aemeasurable).mp hint_f
  have hint_prod : Integrable (fun p : ℝ≥0 × Ω ↦ f (p.1 : ℝ))
      ((TauCeti.Probability.timeMeasure T).prod P) :=
    hint_u.comp_fst P
  rw [MeasureTheory.integral_prod _ hint_prod]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← integral_map NNReal.continuous_coe.aemeasurable hf.aestronglyMeasurable, hmap,
    intervalIntegral.integral_of_le T.coe_nonneg]

private lemma hasLaw_sum_det_brownian_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (σ : ℕ → ℝ≥0) (c : ℕ → ℝ) :
    ∀ k : ℕ, MonotoneOn σ (Set.Iic k) →
      Measurable[ℱ (σ k)]
        (fun ω ↦ ∑ j ∈ Finset.range k, c j * (B (σ (j + 1)) ω - B (σ j) ω)) ∧
      HasLaw (fun ω ↦ ∑ j ∈ Finset.range k, c j * (B (σ (j + 1)) ω - B (σ j) ω))
        (gaussianReal 0
          (∑ j ∈ Finset.range k, NNReal.mk (c j ^ 2) (sq_nonneg _) * (σ (j + 1) - σ j))) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty]
      refine ⟨measurable_const, ⟨aemeasurable_const, ?_⟩⟩
      rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
      intro hσ
      have hσ_k : MonotoneOn σ (Set.Iic k) :=
        hσ.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k))
      obtain ⟨hmeas_k, hlaw_k⟩ := ih hσ_k
      have hle : σ k ≤ σ (k + 1) :=
        hσ (Set.mem_Iic.mpr (Nat.le_succ k)) (Set.mem_Iic.mpr le_rfl) (Nat.le_succ k)
      let Sk : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, c j * (B (σ (j + 1)) ω - B (σ j) ω)
      let Δk : Ω → ℝ := fun ω ↦ c k * (B (σ (k + 1)) ω - B (σ k) ω)
      have hmeas_next : Measurable[ℱ (σ (k + 1))] (fun ω ↦ Sk ω + Δk ω) :=
        (hmeas_k.mono (ℱ.mono hle) le_rfl).add
          (measurable_const.mul
            ((hW.adapted (σ (k + 1))).sub ((hW.adapted (σ k)).mono (ℱ.mono hle) le_rfl)))
      have hindep_raw : IndepFun (B (σ (k + 1)) - B (σ k)) Sk P := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_right (hW.indep_sub hle) hmeas_k.comap_le
      have hindep : IndepFun Sk Δk P :=
        (hindep_raw.comp (measurable_const_mul (c k)) measurable_id).symm
      have hlaw_sub : HasLaw (B (σ (k + 1)) - B (σ k)) (gaussianReal 0 (σ (k + 1) - σ k)) P :=
        hW.toIsPreBrownianReal.hasLaw_sub_of_le hle
      have hlaw_Δ : HasLaw Δk
          (gaussianReal 0 (NNReal.mk (c k ^ 2) (sq_nonneg _) * (σ (k + 1) - σ k))) P := by
        refine ⟨(measurable_const_mul (c k)).comp_aemeasurable hlaw_sub.aemeasurable, ?_⟩
        change P.map ((c k * ·) ∘ (B (σ (k + 1)) - B (σ k))) = _
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (c k)).aemeasurable
          hlaw_sub.aemeasurable, hlaw_sub.map_eq, gaussianReal_map_const_mul, mul_zero]
      have hlaw_sum := gaussianReal_add_gaussianReal_of_indepFun hindep hlaw_k hlaw_Δ
      simp only [add_zero] at hlaw_sum
      refine ⟨by simpa only [Finset.sum_range_succ, Sk, Δk] using hmeas_next, ⟨?_, ?_⟩⟩
      · exact ((hmeas_next.mono (ℱ.le _) le_rfl).aemeasurable).congr
          (Eventually.of_forall fun ω ↦ by simp [Finset.sum_range_succ, Sk, Δk])
      · rw [show (fun ω ↦ ∑ j ∈ Finset.range (k + 1), c j * (B (σ (j + 1)) ω - B (σ j) ω)) =
            Sk + Δk from funext fun ω ↦ by simp [Finset.sum_range_succ, Sk, Δk]]
        simpa only [Finset.sum_range_succ] using hlaw_sum

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let θ : ℝ := a - b
  have hfact : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; dsimp [θ]; push_cast; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I - 1).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re]; ring
  have him : (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I - 1).im = Real.sin θ := by
    rw [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im]; ring
  have hsq : ‖(↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I - 1 : ℂ)‖ ^ 2 ≤ θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hcs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq θ
      nlinarith
    nlinarith
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, θ] using Real.sqrt_le_sqrt hsq

/-- For any continuous deterministic function $h : \mathbb{R} \to \mathbb{R}$ and $t \ge 0$, the
Brownian Itô integral $\int_0^t h(s)\,\mathrm{d}B_s$ has law
$\mathcal{N}\!\left(0, \int_0^t h(s)^2\,\mathrm{d}s\right)$. -/
theorem hasLaw_itoIntegral_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω))
    {h : ℝ → ℝ} (hh : Continuous h) {t : ℝ} (ht : 0 ≤ t) :
    P.map (hW.itoIntegral (fun s _ ↦ h (s : ℝ)) t.toNNReal) =
      gaussianReal 0 (Real.toNNReal (∫ s in (0 : ℝ)..t, (h s) ^ 2)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ h (s : ℝ)
  have hH : TauCeti.BrownianIntegrable ℱ P H := brownianIntegrable_of_continuous_det hW hh
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Real.toNNReal_zero, intervalIntegral.integral_same]
    rw [Measure.map_congr (hW.itoIntegral_zero_ae_eq hc hH), gaussianReal_zero_var]
    exact Measure.map_const P (0 : ℝ) |>.trans (by simp)
  set T : ℝ≥0 := t.toNNReal
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht_pos
  let δ : ℕ → ℝ≥0 := fun m ↦ T / ((m : ℝ≥0) + 1)
  let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ (j : ℝ≥0) * δ m
  let a : ℕ → ℕ → Ω → ℝ := fun m j _ ↦ h (τ m j : ℝ)
  have hδ_pos (m : ℕ) : 0 < δ m := div_pos hT_pos (by positivity)
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (m + 1)) :=
    fun _ _ _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
  have hτ_end (m : ℕ) : τ m (m + 1) = T := by
    dsimp [τ, δ]
    rw [← Nat.cast_add_one]
    exact mul_div_cancel₀ T (by positivity)
  have ha_meas (m j : ℕ) (_ : j < m + 1) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    stronglyMeasurable_const
  have ha_lp (m j : ℕ) (_ : j < m + 1) : MemLp (a m j) 2 P := memLp_const _
  have hnull : ((TauCeti.Probability.timeMeasure T).prod P)
      ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, TauCeti.Probability.timeMeasure_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, zero_mul]
  have herr : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - H p.1 p.2) 2
        ((TauCeti.Probability.timeMeasure T).prod P)) atTop (𝓝 0) := by
    have hunif := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hh.continuousOn)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let ε' : ℝ≥0∞ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_fin : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let Cvol : ℝ≥0∞ := (((TauCeti.Probability.timeMeasure T).prod P) univ) ^ (1 / (2 : ℝ))
    have hCvol_fin : Cvol ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    let η : ℝ := (ε' / (Cvol + 1)).toReal / 2
    have hη_pos : 0 < η := by
      dsimp [η]
      refine half_pos (ENNReal.toReal_pos ?_ ?_)
      · exact (ENNReal.div_pos hε'_pos.ne'
          (ENNReal.add_ne_top.mpr ⟨hCvol_fin, ENNReal.one_ne_top⟩)).ne'
      · exact ENNReal.div_ne_top hε'_fin (by simp)
    obtain ⟨r, hr_pos, hr⟩ := hunif η hη_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (t / r)
    filter_upwards [eventually_ge_atTop M] with m hm
    have hmesh : (δ m : ℝ) < r := by
      dsimp [δ]
      push_cast
      rw [hT_coe, div_lt_iff₀ (by positivity)]
      have htr : t < (M : ℝ) * r := (div_lt_iff₀ hr_pos).mp hM
      have hMm : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hm.trans (Nat.le_succ m))
      nlinarith
    have hbound : ∀ᵐ p ∂((TauCeti.Probability.timeMeasure T).prod P),
        ‖TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - H p.1 p.2‖ ≤ η := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hp
      have hu : u ∈ Set.Ioc 0 T := by simpa using hp
      let k : ℕ := ⌈u / δ m⌉₊
      have hk_pos : 1 ≤ k := Nat.one_le_ceil_iff.mpr (div_pos hu.1 (hδ_pos m))
      have hk_le : k ≤ m + 1 := by
        refine Nat.ceil_le.mpr ?_
        rw [div_le_iff₀ (hδ_pos m), Nat.cast_add, Nat.cast_one]
        simpa [δ, mul_div_cancel₀ T (by positivity : ((m : ℝ≥0) + 1) ≠ 0)] using hu.2
      let j : ℕ := k - 1
      have hj_lt : j < m + 1 := by omega
      have hceil := (Nat.ceil_eq_iff (by omega : k ≠ 0)).mp (rfl : ⌈u / δ m⌉₊ = k)
      have hu_mem : u ∈ Set.Ioc (τ m j) (τ m (j + 1)) := by
        refine ⟨?_, ?_⟩
        · have h1 := (lt_div_iff₀ (hδ_pos m)).mp hceil.1
          simpa [τ, j, k] using h1
        · have h2 := (div_le_iff₀ (hδ_pos m)).mp hceil.2
          have hjk : j + 1 = k := by omega
          simpa [τ, hjk] using h2
      rw [TauCeti.Finance.simpleHolding_of_mem_Ioc (hτ_mono m) hj_lt hu_mem ω]
      dsimp [a, H]
      have hτj_mem : (τ m j : ℝ) ∈ Icc (0 : ℝ) t := by
        refine ⟨(τ m j).coe_nonneg, ?_⟩
        rw [← hT_coe]
        exact_mod_cast (hu_mem.1.le.trans hu.2)
      have hu_Icc : (u : ℝ) ∈ Icc (0 : ℝ) t := ⟨u.coe_nonneg, hT_coe ▸ NNReal.coe_le_coe.mpr hu.2⟩
      have hdist : dist (τ m j : ℝ) (u : ℝ) < r := by
        rw [Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu_mem.1.le))]
        have hstep : (u : ℝ) - (τ m j : ℝ) ≤ (δ m : ℝ) := by
          have h2 : (u : ℝ) ≤ (τ m (j + 1) : ℝ) := NNReal.coe_le_coe.mpr hu_mem.2
          have hτ_succ : (τ m (j + 1) : ℝ) = (τ m j : ℝ) + (δ m : ℝ) := by
            dsimp [τ]; push_cast; ring
          linarith
        exact hstep.trans_lt hmesh
      exact (hr _ hτj_mem _ hu_Icc hdist).le
    have hhold_meas : Measurable (fun p : ℝ≥0 × Ω ↦
        TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - H p.1 p.2) := by
      have h1 : Measurable (fun p : ℝ≥0 × Ω ↦
          ∑ j ∈ Finset.range (m + 1),
            (Set.Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ h (τ m j : ℝ)) p.1) :=
        Finset.measurable_sum _ fun j _ ↦
          (measurable_const.indicator measurableSet_Ioc).comp measurable_fst
      have h2 : Measurable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) :=
        hh.measurable.comp (NNReal.continuous_coe.measurable.comp measurable_fst)
      rw [show (fun p : ℝ≥0 × Ω ↦
          TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - H p.1 p.2) =
          (fun p : ℝ≥0 × Ω ↦ ∑ j ∈ Finset.range (m + 1),
            (Set.Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ h (τ m j : ℝ)) p.1) -
          (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) from
        funext fun p ↦ by simp [TauCeti.Finance.simpleHolding_def, a]]
      exact h1.sub h2
    have heLp := eLpNorm_le_of_ae_bound hhold_meas.aestronglyMeasurable (p := 2) hbound
    simp only [ENNReal.toReal_ofNat] at heLp
    have hC_le : Cvol ≤ Cvol + 1 := le_self_add
    have hη_enn : ENNReal.ofReal η ≤ ε' / (Cvol + 1) := by
      dsimp [η]
      rw [ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_toReal (ENNReal.div_ne_top hε'_fin (by simp)), ENNReal.ofReal_ofNat]
      exact ENNReal.half_le_self
    calc eLpNorm (fun p ↦ TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - H p.1 p.2)
          2 ((TauCeti.Probability.timeMeasure T).prod P)
        ≤ ((TauCeti.Probability.timeMeasure T).prod P univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal η :=
          heLp
      _ = ENNReal.ofReal η * Cvol := by rw [mul_comm]; simp [Cvol, one_div]
      _ ≤ (ε' / (Cvol + 1)) * (Cvol + 1) := mul_le_mul' hη_enn hC_le
      _ = ε' := ENNReal.div_mul_cancel (by simp)
          (ENNReal.add_ne_top.mpr ⟨hCvol_fin, ENNReal.one_ne_top⟩)
      _ ≤ ε := min_le_left _ _
  let G : ℕ → Ω → ℝ := fun m ↦ TauCeti.Finance.simpleGains (τ m) (m + 1) (a m) B T
  let I_T : Ω → ℝ := hW.itoIntegral H T
  have hG_lim : Tendsto (fun m ↦ eLpNorm (G m - I_T) 2 P) atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains
      T (fun m ↦ m + 1) τ a hτ_mono ha_meas ha_lp herr
  let vm : ℕ → ℝ≥0 := fun m ↦
    ∑ j ∈ Finset.range (m + 1),
      NNReal.mk (h (τ m j : ℝ) ^ 2) (sq_nonneg _) * (τ m (j + 1) - τ m j)
  have hG_law (m : ℕ) : HasLaw (G m) (gaussianReal 0 (vm m)) P := by
    have heq : G m = fun ω ↦
        ∑ j ∈ Finset.range (m + 1), h (τ m j : ℝ) * (B (τ m (j + 1)) ω - B (τ m j) ω) := by
      ext ω
      dsimp [G]
      rw [← hτ_end m, TauCeti.Finance.simpleGains_apply_eq_sum (hτ_mono m) le_rfl B ω]
    rw [heq]
    exact (hasLaw_sum_det_brownian_sub hW (τ m) (fun j ↦ h (τ m j : ℝ)) (m + 1) (hτ_mono m)).2
  have hG_mem (m : ℕ) : MemLp (G m) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hG_law m).aemeasurable).mp
      (by rw [(hG_law m).map_eq]; exact IsGaussian.memLp_id _ 2 ENNReal.ofNat_ne_top)
  have hI_mem : MemLp I_T 2 P := hW.memLp_itoIntegral hc hH T
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hnorm_lim : Tendsto (fun m ↦ ‖(hG_mem m).toLp (G m)‖ ^ 2) atTop
      (𝓝 (‖hI_mem.toLp I_T‖ ^ 2)) :=
    (((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG_mem I_T hI_mem).mpr hG_lim).norm).pow 2
  have hnorm_sq_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
      ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hnn]
    norm_num
  have hG_sq (m : ℕ) : ∫ ω, (G m ω) ^ 2 ∂P = (vm m : ℝ) := by
    have hcomp := (hG_law m).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp]
    have hvar : Var[id; gaussianReal 0 (vm m)] = (vm m : ℝ) := by simp
    have hmean : ∫ x, x ∂gaussianReal 0 (vm m) = 0 := by simp
    rw [variance_eq_integral aemeasurable_id] at hvar
    simpa [hmean] using hvar
  set v_int : ℝ := ∫ s in (0 : ℝ)..t, (h s) ^ 2
  have hv_int_nonneg : 0 ≤ v_int :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hI_sq : ∫ ω, (I_T ω) ^ 2 ∂P = v_int := by
    dsimp [I_T]
    rw [hW.integral_sq_itoIntegral hc hH T]
    simpa [H, hT_coe, v_int] using integral_timeMeasure_prod_det P (hh.pow 2) T
  have hvm_lim : Tendsto (fun m ↦ (vm m : ℝ)) atTop (𝓝 v_int) := by
    simpa only [hnorm_sq_eq, hG_sq, hI_sq] using hnorm_lim
  have hL1_lim : Tendsto (fun m ↦ ∫ ω, ‖G m ω - I_T ω‖ ∂P) atTop (𝓝 0) := by
    have he1 : Tendsto (fun m ↦ (eLpNorm (G m - I_T) 1 P).toReal) atTop (𝓝 0) := by
      have hle (m : ℕ) : eLpNorm (G m - I_T) 1 P ≤ eLpNorm (G m - I_T) 2 P := by
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (μ := P) (f := G m - I_T) (one_le_two : (1 : ℝ≥0∞) ≤ 2)
          ((hG_mem m).sub hI_mem).aestronglyMeasurable
      have he1_enn : Tendsto (fun m ↦ eLpNorm (G m - I_T) 1 P) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_lim
          (fun _ ↦ zero_le) hle
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he1_enn
    refine he1.congr fun m ↦ ?_
    have hsub_int : Integrable (G m - I_T) P := ((hG_mem m).sub hI_mem).integrable one_le_two
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    · rfl
    · exact hsub_int.aestronglyMeasurable
  have : IsProbabilityMeasure (P.map I_T) :=
    (Measure.isProbabilityMeasure_map_iff hI_mem.aestronglyMeasurable.aemeasurable).mpr ‹_›
  apply Measure.ext_of_charFun
  ext z
  have hcf_diff : Tendsto (fun m ↦ charFun (P.map (G m)) z) atTop (𝓝 (charFun (P.map I_T) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using hL1_lim.const_mul |z|)
    have hGm_exp : AEStronglyMeasurable
        (fun ω ↦ Complex.exp ((z : ℂ) * (G m ω : ℂ) * Complex.I)) P :=
      Complex.continuous_exp.comp_aestronglyMeasurable
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hG_mem m).aestronglyMeasurable).const_mul (z : ℂ)).mul_const Complex.I)
    have hIT_exp : AEStronglyMeasurable
        (fun ω ↦ Complex.exp ((z : ℂ) * (I_T ω : ℂ) * Complex.I)) P :=
      Complex.continuous_exp.comp_aestronglyMeasurable
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          hI_mem.aestronglyMeasurable).const_mul (z : ℂ)).mul_const Complex.I)
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (hG_mem m).aestronglyMeasurable.aemeasurable (by fun_prop),
      integral_map hI_mem.aestronglyMeasurable.aemeasurable (by fun_prop),
      ← integral_sub
        (Integrable.of_bound (by simpa [mul_assoc] using hGm_exp) 1 (.of_forall fun ω ↦ by
          simpa using (Complex.norm_exp_ofReal_mul_I (z * G m ω)).le))
        (Integrable.of_bound (by simpa [mul_assoc] using hIT_exp) 1 (.of_forall fun ω ↦ by
          simpa using (Complex.norm_exp_ofReal_mul_I (z * I_T ω)).le))]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (((hG_mem m).sub hI_mem).integrable one_le_two |>.norm.const_mul |z|)
      (.of_forall fun ω ↦ ?_)
    dsimp only
    have hlip := norm_cexp_ofReal_mul_I_sub_le (z * G m ω) (z * I_T ω)
    have hmul : |z * G m ω - z * I_T ω| = |z| * ‖G m ω - I_T ω‖ := by
      rw [← mul_sub, abs_mul, Real.norm_eq_abs]
    simpa [Complex.ofReal_mul, hmul] using hlip
  have hcf_gauss : Tendsto (fun m ↦ charFun (P.map (G m)) z) atTop
      (𝓝 (charFun (gaussianReal 0 v_int.toNNReal) z)) := by
    simp_rw [(hG_law _).map_eq, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
      zero_sub]
    have hexp_lim : Tendsto (fun m ↦ Complex.exp (-((vm m : ℝ) : ℂ) * (z : ℂ) ^ 2 / 2)) atTop
        (𝓝 (Complex.exp (-((v_int.toNNReal : ℝ) : ℂ) * (z : ℂ) ^ 2 / 2))) := by
      rw [Real.coe_toNNReal v_int hv_int_nonneg]
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((((Complex.continuous_ofReal.continuousAt.tendsto.comp hvm_lim).neg).mul_const
          ((z : ℂ) ^ 2)).div_const 2)
    simpa only [neg_mul, neg_div] using hexp_lim
  exact tendsto_nhds_unique hcf_diff hcf_gauss

end DeterministicIto

/-! ### 2. Non-Homogeneous Simulated Annealing Ornstein–Uhlenbeck Process (Subsection 4.6) -/

section NonhomogeneousOU

/-- Non-homogeneous Ornstein–Uhlenbeck stochastic convolution
$S_t = e^{-\lambda t} \int_0^t e^{\lambda s} \tau(s)\,\mathrm{d}B_s$
(`foup_arxiv.tex`, Subsection 4.6, line 818). -/
def inhomogeneousOUStochasticConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-lam * t) *
    hW.itoIntegral (fun s _ ↦ Real.exp (lam * (s : ℝ)) * τ (s : ℝ)) t.toNNReal ω

theorem inhomogeneousOUStochasticConv_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (t : ℝ) (ω : Ω) :
    inhomogeneousOUStochasticConv hW lam τ t ω =
      Real.exp (-lam * t) *
        hW.itoIntegral (fun s _ ↦ Real.exp (lam * (s : ℝ)) * τ (s : ℝ)) t.toNNReal ω := by
  rfl

/-- Non-homogeneous (simulated annealing) Ornstein–Uhlenbeck process
$X^\varepsilon_t(x) = e^{-\lambda t} x + \varepsilon S_t$
(`foup_arxiv.tex`, Subsection 4.6, line 818). -/
def inhomogeneousOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε : ℝ) (τ : ℝ → ℝ) (x t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-lam * t) * x + ε * inhomogeneousOUStochasticConv hW lam τ t ω

theorem inhomogeneousOUProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε : ℝ) (τ : ℝ → ℝ) (x t : ℝ) (ω : Ω) :
    inhomogeneousOUProcess hW lam ε τ x t ω =
      Real.exp (-lam * t) * x + ε * inhomogeneousOUStochasticConv hW lam τ t ω := by
  rfl

/-- Almost-everywhere measurability of the non-homogeneous OU stochastic convolution $S_t$ for
continuous $\tau$. -/
theorem aemeasurable_inhomogeneousOUStochasticConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (lam t : ℝ) :
    AEMeasurable (inhomogeneousOUStochasticConv hW lam τ t) P := by
  have hh : Continuous (fun s : ℝ ↦ Real.exp (lam * s) * τ s) := by fun_prop
  have hH := brownianIntegrable_of_continuous_det hW hh
  have hm := (hW.memLp_itoIntegral hc hH t.toNNReal).aestronglyMeasurable.aemeasurable
  exact hm.const_mul (Real.exp (-lam * t))

/-- Almost-everywhere measurability of the non-homogeneous OU process $X^\varepsilon_t(x)$ for
continuous $\tau$. -/
theorem aemeasurable_inhomogeneousOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (lam ε x t : ℝ) :
    AEMeasurable (inhomogeneousOUProcess hW lam ε τ x t) P :=
  aemeasurable_const.add ((aemeasurable_inhomogeneousOUStochasticConv hW hc hτ lam t).const_mul ε)

/-- Exact Gaussian law $S_t \sim \mathcal{N}\!\left(0, e^{-2\lambda t} \int_0^t e^{2\lambda s}
(\tau(s))^2\,\mathrm{d}s\right)$ of the non-homogeneous OU stochastic convolution
for $t \ge 0$. -/
theorem map_inhomogeneousOUStochasticConv_eq_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.map (inhomogeneousOUStochasticConv hW lam τ t) =
      gaussianReal 0 (Real.toNNReal (Real.exp (-2 * lam * t) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2)) := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * τ s
  have hh : Continuous h := by fun_prop
  have hH : TauCeti.BrownianIntegrable ℱ P (fun s _ ↦ h (s : ℝ)) :=
    brownianIntegrable_of_continuous_det hW hh
  have hm : AEMeasurable (hW.itoIntegral (fun s _ ↦ h (s : ℝ)) t.toNNReal) P :=
    (hW.memLp_itoIntegral hc hH t.toNNReal).aestronglyMeasurable.aemeasurable
  have hcomp : inhomogeneousOUStochasticConv hW lam τ t =
      (fun y : ℝ ↦ Real.exp (-lam * t) * y) ∘
        hW.itoIntegral (fun s _ ↦ h (s : ℝ)) t.toNNReal := by
    ext ω; rw [inhomogeneousOUStochasticConv_def]; rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hm,
    hasLaw_itoIntegral_deterministic hW hc hh ht, gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (h s) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hint_eq : (∫ s in (0 : ℝ)..t, (h s) ^ 2) =
      ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [h]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hexp_sq : Real.exp (-lam * t) ^ 2 = Real.exp (-2 * lam * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hint_nn,
    Real.coe_toNNReal _ (mul_nonneg (Real.exp_nonneg _) (hint_eq ▸ hint_nn)), hint_eq, hexp_sq]

/-- Exact Gaussian marginal law $X^\varepsilon_t(x) \sim \mathcal{N}\!\left(e^{-\lambda t} x,
\varepsilon^2 e^{-2\lambda t} \int_0^t e^{2\lambda s} (\tau(s))^2\,\mathrm{d}s\right)$ for
$t \ge 0$ (`foup_arxiv.tex`, line 822, with the variance factor $\varepsilon^2$ restored). -/
theorem map_inhomogeneousOUProcess_eq_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (lam ε x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.map (inhomogeneousOUProcess hW lam ε τ x t) =
      gaussianReal (Real.exp (-lam * t) * x)
        (Real.toNNReal (ε ^ 2 * (Real.exp (-2 * lam * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2))) := by
  have hm := aemeasurable_inhomogeneousOUStochasticConv hW hc hτ lam t
  have hcomp : inhomogeneousOUProcess hW lam ε τ x t =
      (fun y : ℝ ↦ Real.exp (-lam * t) * x + ε * y) ∘
        inhomogeneousOUStochasticConv hW lam τ t := by
    ext ω; rw [inhomogeneousOUProcess_def]; rfl
  have haff : Measurable (fun y : ℝ ↦ Real.exp (-lam * t) * x + ε * y) := by fun_prop
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable haff.aemeasurable hm,
    map_inhomogeneousOUStochasticConv_eq_gaussianReal hW hc hτ lam ht,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
  congr 1
  apply NNReal.eq
  have hint_nn : 0 ≤ Real.exp (-2 * lam * t) *
      ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2 :=
    mul_nonneg (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hint_nn,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg ε) hint_nn)]

private lemma integral_exp_two_mul_eq (lam a b : ℝ) (hlam : 0 < lam) :
    ∫ s in a..b, Real.exp (2 * lam * s) =
      (Real.exp (2 * lam * b) - Real.exp (2 * lam * a)) / (2 * lam) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ Real.exp (2 * lam * u) / (2 * lam)) (Real.exp (2 * lam * s)) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * lam * u) (2 * lam) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * lam)
      refine (h1.exp.div_const (2 * lam)).congr_deriv ?_
      field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (2 * lam * s)).intervalIntegrable a b)]
  ring

/-- Asymptotic variance limit $e^{-2\lambda t} \int_0^t e^{2\lambda s} (\tau(s))^2\,\mathrm{d}s
\to \frac{\tau(\infty)^2}{2\lambda}$ as $t \to +\infty$ for $\lambda > 0$, continuous $\tau$,
and $\tau(t) \to \tau(\infty)$ (`foup_arxiv.tex`, line 824). -/
theorem tendsto_inhomogeneousOU_variance_atTop {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf)) :
    Tendsto (fun t ↦ Real.exp (-2 * lam * t) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2)
      atTop (𝓝 (τ_inf ^ 2 / (2 * lam))) := by
  have hτ2 : Tendsto (fun s : ℝ ↦ (τ s) ^ 2) atTop (𝓝 (τ_inf ^ 2)) :=
    ((continuous_pow 2).tendsto τ_inf).comp hτ_lim
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ : ℝ := lam * η
  have hδ_pos : 0 < δ := mul_pos hlam hη
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hτ2 δ hδ_pos)
  set T₀ : ℝ := max T₁ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right T₁ 0
  let diffFun : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * |(τ s) ^ 2 - τ_inf ^ 2|
  have hdiff_cont : Continuous diffFun := by fun_prop
  set C : ℝ := ∫ s in (0 : ℝ)..T₀, diffFun s
  set A : ℝ := C + |τ_inf ^ 2 / (2 * lam)|
  have hA_lim : Tendsto (fun t : ℝ ↦ A * Real.exp (-2 * lam * t)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(2 * lam) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa [mul_assoc, neg_mul] using
      (Real.tendsto_exp_atBot.comp harg).const_mul A
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (hA_lim.eventually (gt_mem_nhds (half_pos hη)))
  refine eventually_atTop.mpr ⟨max T₀ T₂, fun t ht ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := (le_max_left T₀ T₂).trans ht
  have ht_T₂ : T₂ ≤ t := (le_max_right T₀ T₂).trans ht
  have ht_nonneg : 0 ≤ t := hT₀_nonneg.trans ht_T₀
  have hconst_int : ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * τ_inf ^ 2 =
      (τ_inf ^ 2 / (2 * lam)) * (Real.exp (2 * lam * t) - 1) := by
    rw [intervalIntegral.integral_mul_const, integral_exp_two_mul_eq lam 0 t hlam, mul_zero,
      Real.exp_zero]
    ring
  have hsub_int : (∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2) -
      (τ_inf ^ 2 / (2 * lam)) * (Real.exp (2 * lam * t) - 1) =
      ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * ((τ s) ^ 2 - τ_inf ^ 2) := by
    rw [← hconst_int, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s ↦ Real.exp (2 * lam * s) * (τ s) ^ 2).intervalIntegrable
        0 t)
      ((by fun_prop : Continuous fun s ↦ Real.exp (2 * lam * s) * τ_inf ^ 2).intervalIntegrable
        0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hexp_cancel : Real.exp (-2 * lam * t) * Real.exp (2 * lam * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hdecomp : Real.exp (-2 * lam * t) *
      (∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2) - τ_inf ^ 2 / (2 * lam) =
      Real.exp (-2 * lam * t) *
        (∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * ((τ s) ^ 2 - τ_inf ^ 2)) -
      (τ_inf ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t) := by
    calc Real.exp (-2 * lam * t) *
          (∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2) - τ_inf ^ 2 / (2 * lam)
        = Real.exp (-2 * lam * t) *
            ((∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * (τ s) ^ 2) -
              (τ_inf ^ 2 / (2 * lam)) * (Real.exp (2 * lam * t) - 1)) -
          (τ_inf ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t) := by
            rw [mul_sub, mul_left_comm (Real.exp (-2 * lam * t)) (τ_inf ^ 2 / (2 * lam)),
              mul_sub_one, hexp_cancel]; ring
      _ = _ := by rw [hsub_int]
  have hnorm_le : |∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * ((τ s) ^ 2 - τ_inf ^ 2)| ≤
      ∫ s in (0 : ℝ)..t, diffFun s := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s ↦ Real.exp (2 * lam * s) * ((τ s) ^ 2 - τ_inf ^ 2)) ht_nonneg
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using h1
  have hsplit : ∫ s in (0 : ℝ)..t, diffFun s = C + ∫ s in T₀..t, diffFun s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hdiff_cont.intervalIntegrable 0 T₀) (hdiff_cont.intervalIntegrable T₀ t)).symm
  have htail_le : ∫ s in T₀..t, diffFun s ≤ δ * (Real.exp (2 * lam * t) / (2 * lam)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht_T₀
      (hdiff_cont.intervalIntegrable T₀ t)
      ((by fun_prop : Continuous fun s ↦ Real.exp (2 * lam * s) * δ).intervalIntegrable T₀ t)
      fun s hs ↦ by
        dsimp only [diffFun]
        have hs_T₁ : T₁ ≤ s := (le_max_left T₁ 0).trans hs.1
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hT₁ s hs_T₁).le)
          (Real.exp_nonneg _)
    rw [intervalIntegral.integral_mul_const, integral_exp_two_mul_eq lam T₀ t hlam] at hmono
    have hdiv_le : (Real.exp (2 * lam * t) - Real.exp (2 * lam * T₀)) / (2 * lam) ≤
        Real.exp (2 * lam * t) / (2 * lam) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)
    exact hmono.trans (by rw [mul_comm _ δ]; exact mul_le_mul_of_nonneg_left hdiv_le hδ_pos.le)
  have hfirst : Real.exp (-2 * lam * t) * (∫ s in (0 : ℝ)..t, diffFun s) ≤
      C * Real.exp (-2 * lam * t) + η / 2 := by
    rw [hsplit, mul_add]
    have h2 : Real.exp (-2 * lam * t) * (∫ s in T₀..t, diffFun s) ≤ η / 2 := by
      calc Real.exp (-2 * lam * t) * (∫ s in T₀..t, diffFun s)
          ≤ Real.exp (-2 * lam * t) * (δ * (Real.exp (2 * lam * t) / (2 * lam))) :=
            mul_le_mul_of_nonneg_left htail_le (Real.exp_nonneg _)
        _ = (δ / (2 * lam)) * (Real.exp (-2 * lam * t) * Real.exp (2 * lam * t)) := by ring
        _ = η / 2 := by rw [hexp_cancel, mul_one]; dsimp only [δ]; field_simp [hlam.ne']
    linarith [mul_comm C (Real.exp (-2 * lam * t))]
  rw [Real.dist_eq, hdecomp]
  have htri : |Real.exp (-2 * lam * t) *
        (∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * ((τ s) ^ 2 - τ_inf ^ 2)) -
      (τ_inf ^ 2 / (2 * lam)) * Real.exp (-2 * lam * t)| ≤
      Real.exp (-2 * lam * t) * (∫ s in (0 : ℝ)..t, diffFun s) +
        |τ_inf ^ 2 / (2 * lam)| * Real.exp (-2 * lam * t) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg _)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hA_lt : A * Real.exp (-2 * lam * t) < η / 2 := hT₂ t ht_T₂
  have hA_eq : C * Real.exp (-2 * lam * t) + |τ_inf ^ 2 / (2 * lam)| * Real.exp (-2 * lam * t) =
      A * Real.exp (-2 * lam * t) := by dsimp only [A]; ring
  linarith

/-- Ergodic mixing of the non-homogeneous OU stochastic convolution $S_t \to \mathcal{N}(0,
\tau(\infty)^2 / (2\lambda))$ in total variation distance when $\tau(\infty) > 0$
(`foup_arxiv.tex`, Subsection 4.6, lines 824–826). -/
theorem tendsto_probTvDist_inhomogeneousOUStochasticConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) :
    Tendsto (fun t ↦ probTvDist (P.map (inhomogeneousOUStochasticConv hW lam τ t))
        (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))))
      atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp
    (tendsto_inhomogeneousOU_variance_atTop hlam hτ hτ_lim)
  have hv₀ : Real.toNNReal (τ_inf ^ 2 / (2 * lam)) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity)).ne'
  refine (tendsto_probTvDist_gaussianReal (tendsto_const_nhds (x := (0 : ℝ))) hv hv₀).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_inhomogeneousOUStochasticConv_eq_gaussianReal hW hc hτ lam ht]

/-- Ergodic mixing of the non-homogeneous OU stochastic convolution $S_t \to \mathcal{N}(0,
\tau(\infty)^2 / (2\lambda))$ in Wasserstein-$p$ distance ($p \ge 1$), requiring no strict
positivity on $\tau(\infty)$ (so $\tau(\infty) \ge 0$, including $\tau(\infty) = 0$, is covered).
-/
theorem tendsto_wassersteinDist_inhomogeneousOUStochasticConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf)) :
    Tendsto (fun t ↦ wassersteinDist p (P.map (inhomogeneousOUStochasticConv hW lam τ t))
        (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))))
      atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp
    (tendsto_inhomogeneousOU_variance_atTop hlam hτ hτ_lim)
  refine (tendsto_wassersteinDist_gaussianReal hp
    (tendsto_const_nhds (x := (0 : ℝ))) hv).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_inhomogeneousOUStochasticConv_eq_gaussianReal hW hc hτ lam ht]

/-- Fixed-$\varepsilon$ ergodic convergence $X^\varepsilon_t(x) \to \mathcal{N}(0,
\varepsilon^2 \tau(\infty)^2 / (2\lambda))$ in total variation distance for $\varepsilon > 0$ and
$\tau(\infty) > 0$. -/
theorem tendsto_probTvDist_inhomogeneousOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) (x : ℝ) :
    Tendsto (fun t ↦ probTvDist (P.map (inhomogeneousOUProcess hW lam ε τ x t))
        (gaussianReal 0 (Real.toNNReal (ε ^ 2 * (τ_inf ^ 2 / (2 * lam))))))
      atTop (𝓝 0) := by
  have hm : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * x) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
    simpa using (Real.tendsto_exp_atBot.comp harg).mul_const x
  have hv := (continuous_real_toNNReal.tendsto _).comp
    ((tendsto_inhomogeneousOU_variance_atTop hlam hτ hτ_lim).const_mul (ε ^ 2))
  have hv₀ : Real.toNNReal (ε ^ 2 * (τ_inf ^ 2 / (2 * lam))) ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity)).ne'
  refine (tendsto_probTvDist_gaussianReal hm hv hv₀).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_inhomogeneousOUProcess_eq_gaussianReal hW hc hτ lam ε x ht]

/-- Fixed-$\varepsilon$ ergodic convergence $X^\varepsilon_t(x) \to \mathcal{N}(0,
\varepsilon^2 \tau(\infty)^2 / (2\lambda))$ in Wasserstein-$p$ distance ($p \ge 1$). -/
theorem tendsto_wassersteinDist_inhomogeneousOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (ε : ℝ) {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (x : ℝ) :
    Tendsto (fun t ↦ wassersteinDist p (P.map (inhomogeneousOUProcess hW lam ε τ x t))
        (gaussianReal 0 (Real.toNNReal (ε ^ 2 * (τ_inf ^ 2 / (2 * lam))))))
      atTop (𝓝 0) := by
  have hm : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * x) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
    simpa using (Real.tendsto_exp_atBot.comp harg).mul_const x
  have hv := (continuous_real_toNNReal.tendsto _).comp
    ((tendsto_inhomogeneousOU_variance_atTop hlam hτ hτ_lim).const_mul (ε ^ 2))
  refine (tendsto_wassersteinDist_gaussianReal hp hm hv).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_inhomogeneousOUProcess_eq_gaussianReal hW hc hτ lam ε x ht]

/-- Linear isometry equivalence between $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 1)`. -/
def euclideanOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun y := WithLp.toLp 2 ![y]
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; fin_cases i; rfl
  map_smul' _ _ := by ext i; fin_cases i; rfl
  norm_map' x := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]; rfl

theorem euclideanOneEquiv_def :
    (euclideanOneEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) = fun y ↦ WithLp.toLp 2 ![y] := by rfl

@[simp, grind =]
theorem euclideanOneEquiv_apply (y : ℝ) : euclideanOneEquiv y = WithLp.toLp 2 ![y] := by rfl

@[simp, grind =]
theorem euclideanOneEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanOneEquiv.symm v = v 0 := by rfl

/-- Euclidean norm of a one-dimensional vector `WithLp.toLp 2 ![x]`. -/
theorem norm_toLp_singleton (x : ℝ) :
    ‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1))‖ = |x| := by
  simpa [euclideanOneEquiv_apply] using euclideanOneEquiv.norm_map x

/-- One-dimensional linear drift flow $e^{-(\lambda I_1) t} x = e^{-\lambda t} x$. -/
theorem linearDriftFlow_smul_one_fin_one (lam t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    linearDriftFlow (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t x = Real.exp (-lam * t) • x := by
  ext i
  have hof := congrFun (ofLp_linearDriftFlow (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t x) i
  have hsm : -t • (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (-lam * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [smul_smul, show -t * lam = -lam * t by ring]
  rw [hsm, Matrix.exp_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hof
  exact hof

/-- Lift of the non-homogeneous OU stochastic convolution $S_t$ to `EuclideanSpace ℝ (Fin 1)`. -/
def inhomogeneousOUStochasticConvVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![inhomogeneousOUStochasticConv hW lam τ t ω]

theorem inhomogeneousOUStochasticConvVec_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (t : ℝ) (ω : Ω) :
    inhomogeneousOUStochasticConvVec hW lam τ t ω =
      WithLp.toLp 2 ![inhomogeneousOUStochasticConv hW lam τ t ω] := by rfl

/-- Lift of the non-homogeneous OU process $X^\varepsilon_t(x)$ to `EuclideanSpace ℝ (Fin 1)`. -/
def inhomogeneousOUProcessVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (x ε t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![inhomogeneousOUProcess hW lam ε τ x t ω]

theorem inhomogeneousOUProcessVec_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (x ε t : ℝ) (ω : Ω) :
    inhomogeneousOUProcessVec hW lam τ x ε t ω =
      WithLp.toLp 2 ![inhomogeneousOUProcess hW lam ε τ x t ω] := by rfl

/-- Almost-everywhere measurability of the lifted non-homogeneous OU stochastic convolution. -/
theorem aemeasurable_inhomogeneousOUStochasticConvVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (lam t : ℝ) :
    AEMeasurable (inhomogeneousOUStochasticConvVec hW lam τ t) P :=
  euclideanOneEquiv.continuous.measurable.comp_aemeasurable
    (aemeasurable_inhomogeneousOUStochasticConv hW hc hτ lam t)

/-- Almost-everywhere measurability of the lifted non-homogeneous OU process. -/
theorem aemeasurable_inhomogeneousOUProcessVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (lam ε x t : ℝ) :
    AEMeasurable (inhomogeneousOUProcessVec hW lam τ x ε t) P :=
  euclideanOneEquiv.continuous.measurable.comp_aemeasurable
    (aemeasurable_inhomogeneousOUProcess hW hc hτ lam ε x t)

/-- The lifted non-homogeneous OU process satisfies `HasLinearProcessLaw` on
`EuclideanSpace ℝ (Fin 1)` with drift matrix $\Lambda = \lambda I_1$. -/
theorem hasLinearProcessLaw_inhomogeneousOUProcessVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam : ℝ) (τ : ℝ → ℝ) (x : ℝ) :
    HasLinearProcessLaw (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (WithLp.toLp 2 ![x])
      P (inhomogeneousOUProcessVec hW lam τ x) P (inhomogeneousOUStochasticConvVec hW lam τ) := by
  rw [hasLinearProcessLaw_iff]
  intro ε _ t _
  congr 1; ext ω i; fin_cases i
  simp [inhomogeneousOUProcessVec_def, inhomogeneousOUStochasticConvVec_def,
    inhomogeneousOUProcess_def, linearDriftFlow_smul_one_fin_one]

/-- Hurwitz stability of $-(\lambda I_1)$ for $\lambda > 0$. -/
theorem isHurwitzStable_neg_smul_one_fin_one {lam : ℝ} (hlam : 0 < lam) :
    (-(lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))).IsHurwitzStable := by
  rw [← neg_smul]
  exact (Matrix.isHurwitzStable_smul_one_iff (-lam)).mpr (neg_lt_zero.mpr hlam)

/-- Nonzeroness of `WithLp.toLp 2 ![x]` in `EuclideanSpace ℝ (Fin 1)` whenever `x ≠ 0`. -/
theorem toLp_singleton_ne_zero {x : ℝ} (hx : x ≠ 0) :
    WithLp.toLp 2 ![x] ≠ (0 : EuclideanSpace ℝ (Fin 1)) := by
  intro h0
  exact hx (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)

/-- Isometric transfer of `rvTvDist` from `EuclideanSpace ℝ (Fin 1)` to `ℝ`. -/
theorem rvTvDist_euclideanOne_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) {f₁ : Ω₁ → ℝ} (hf₁ : AEMeasurable f₁ P₁)
    (P₂ : Measure Ω₂) {f₂ : Ω₂ → ℝ} (hf₂ : AEMeasurable f₂ P₂) :
    rvTvDist P₁ (fun ω ↦ WithLp.toLp 2 ![f₁ ω]) P₂ (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) =
      probTvDist (P₁.map f₁) (P₂.map f₂) := by
  have h1 : P₁.map (fun ω ↦ WithLp.toLp 2 ![f₁ ω]) = (P₁.map f₁).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₁).symm
  have h2 : P₂.map (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) = (P₂.map f₂).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₂).symm
  rw [rvTvDist_def, h1, h2, probTvDist_def, probTvDist_def]
  congr 1
  exact MeasureTheory.tvDist_map_eq_of_measurableEquiv
    euclideanOneEquiv.toMeasurableEquiv (P₁.map f₁) (P₂.map f₂)

/-- Isometric transfer of `rvWassersteinDist` from `EuclideanSpace ℝ (Fin 1)` to `ℝ`. -/
theorem rvWassersteinDist_euclideanOne_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (p : ℝ)
    (P₁ : Measure Ω₁) {f₁ : Ω₁ → ℝ} (hf₁ : AEMeasurable f₁ P₁)
    (P₂ : Measure Ω₂) {f₂ : Ω₂ → ℝ} (hf₂ : AEMeasurable f₂ P₂) :
    rvWassersteinDist p P₁ (fun ω ↦ WithLp.toLp 2 ![f₁ ω])
        P₂ (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) =
      wassersteinDist p (P₁.map f₁) (P₂.map f₂) := by
  have h1 : P₁.map (fun ω ↦ WithLp.toLp 2 ![f₁ ω]) = (P₁.map f₁).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₁).symm
  have h2 : P₂.map (fun ω ↦ WithLp.toLp 2 ![f₂ ω]) = (P₂.map f₂).map euclideanOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable euclideanOneEquiv.continuous.measurable.aemeasurable
      hf₂).symm
  rw [rvWassersteinDist_def, wassersteinDist_def, wassersteinDist_def, h1, h2]
  congr 1
  exact TauCeti.wassersteinEDist_map_eq
    euclideanOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    euclideanOneEquiv.isometry (P₁.map f₁) (P₂.map f₂)

/-- Absolute continuity of the lifted centered Gaussian measure `gaussianReal 0 v₀` on
`EuclideanSpace ℝ (Fin 1)` with respect to Lebesgue measure when `v₀ ≠ 0`. -/
theorem map_gaussianReal_euclideanOne_ac {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    (gaussianReal 0 v₀).map (fun y : ℝ ↦ WithLp.toLp 2 ![y]) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have hmp : MeasurePreserving euclideanOneEquiv volume
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    euclideanOneEquiv.measurePreserving
  have hac : (gaussianReal 0 v₀).map euclideanOneEquiv ≪
      (volume : Measure ℝ).map euclideanOneEquiv :=
    (gaussianReal_absolutelyContinuous 0 hv₀).map euclideanOneEquiv.continuous.measurable
  rwa [hmp.map_eq] at hac

/-- Finite $p$-th moment lift for any real random variable whose pushforward law is a Gaussian
measure `gaussianReal m v`. -/
theorem memLp_toLp_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) {p m : ℝ} {v : ℝ≥0}
    (hmap : P.map f = gaussianReal m v) :
    MemLp (fun ω ↦ WithLp.toLp 2 ![f ω]) (ENNReal.ofReal p) P := by
  have hmem : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal m v) :=
    IsGaussian.memLp_id (gaussianReal m v) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  rw [← hmap] at hmem
  have hf_lp : MemLp f (ENNReal.ofReal p) P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf).mp hmem
  exact hf_lp.congr_norm
    (euclideanOneEquiv.continuous.measurable.comp_aemeasurable hf).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (euclideanOneEquiv.norm_map (f ω)).symm)

private lemma tendsto_rvTvDist_inhomogeneousOUStochasticConvVec
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) :
    Tendsto (fun t ↦ rvTvDist P (fun ω ↦ (1 : ℝ)⁻¹ •
        inhomogeneousOUStochasticConvVec hW lam τ t ω)
      (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam))))
      (fun y : ℝ ↦ WithLp.toLp 2 ![y])) atTop (𝓝 0) := by
  have hconv : (fun t ↦ rvTvDist P (fun ω ↦ (1 : ℝ)⁻¹ •
        inhomogeneousOUStochasticConvVec hW lam τ t ω)
      (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam))))
      (fun y : ℝ ↦ WithLp.toLp 2 ![y])) =
      fun t ↦ probTvDist (P.map (inhomogeneousOUStochasticConv hW lam τ t))
        (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))) := by
    ext t
    simp only [inv_one, one_smul]
    rw [show (fun ω ↦ inhomogeneousOUStochasticConvVec hW lam τ t ω) =
        fun ω ↦ WithLp.toLp 2 ![inhomogeneousOUStochasticConv hW lam τ t ω] from
      funext fun ω ↦ inhomogeneousOUStochasticConvVec_def hW lam τ t ω]
    simpa [Measure.map_id] using rvTvDist_euclideanOne_eq P
      (aemeasurable_inhomogeneousOUStochasticConv hW hc hτ lam t)
      (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))) aemeasurable_id
  rw [hconv]
  exact tendsto_probTvDist_inhomogeneousOUStochasticConv hW hc hlam hτ hτ_lim hτ_pos

/-- Evaluation of the shifted Gaussian total variation distance on `EuclideanSpace ℝ (Fin 1)` via
univariate `probTvDist`. -/
theorem rvTvDist_euclideanOne_shift_gaussianReal (c x : ℝ) (v₀ : ℝ≥0) :
    rvTvDist (gaussianReal 0 v₀)
      (fun ω : ℝ ↦ c • WithLp.toLp 2 ![x] + WithLp.toLp 2 ![ω])
      (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) =
      probTvDist (gaussianReal (c * x) v₀) (gaussianReal 0 v₀) := by
  have hfun : (fun ω : ℝ ↦ c • WithLp.toLp 2 ![x] + WithLp.toLp 2 ![ω]) =
      fun ω : ℝ ↦ WithLp.toLp 2 ![c * x + ω] := by
    ext ω i; fin_cases i; simp
  have heq := rvTvDist_euclideanOne_eq (gaussianReal 0 v₀)
    (measurable_const_add (c * x)).aemeasurable
    (gaussianReal 0 v₀) (aemeasurable_id (μ := gaussianReal 0 v₀))
  simp only [id_eq, Measure.map_id] at heq
  rw [hfun, heq, show (fun ω : ℝ ↦ c * x + ω) = fun ω : ℝ ↦ c * x + 1 * ω by ext ω; ring,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp

private lemma inhomogeneousOU_tv_cutoff_core {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
    let PZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    ((∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0)) ∧
    (let v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
    HasProfileCutoff
      (multivariateTvDiscrepancy P (inhomogeneousOUProcessVec hW lam τ x)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
      (baseCutoffTime lam) wF
      (fun r ↦ probTvDist (gaussianReal (Real.exp (-lam * r * w) * x) v₀) (gaussianReal 0 v₀))
      1) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Λ xVec PZ Z
  set v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
  have hΛ : (-Λ).IsHurwitzStable := isHurwitzStable_neg_smul_one_fin_one hlam
  have hxVec : xVec ≠ 0 := toLp_singleton_ne_zero hx
  have hv₀ : v₀ ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hX_meas : ∀ ε > 0, ∀ t ≥ 0,
      AEMeasurable (inhomogeneousOUProcessVec hW lam τ x ε t) P :=
    fun ε _ t _ ↦ aemeasurable_inhomogeneousOUProcessVec hW hc hτ lam ε x t
  have hS_meas : ∀ t ≥ 0, AEMeasurable (inhomogeneousOUStochasticConvVec hW lam τ t) P :=
    fun t _ ↦ aemeasurable_inhomogeneousOUStochasticConvVec hW hc hτ lam t
  have hZ_meas : AEMeasurable Z PZ := euclideanOneEquiv.continuous.measurable.aemeasurable
  have hZ_ac : PZ.map Z ≪ volume := map_gaussianReal_euclideanOne_ac hv₀
  have hσ : IsAsymptoticCutoffScale (fun _ : ℝ ↦ (1 : ℝ)) :=
    isAsymptoticCutoffScale_const zero_lt_one
  have hLaw := hasLinearProcessLaw_inhomogeneousOUProcessVec hW lam τ x
  have hS_lim := tendsto_rvTvDist_inhomogeneousOUStochasticConvVec hW hc hlam hτ hτ_lim hτ_pos
  refine ⟨window_cutoff_tv hΛ hxVec hX_meas hS_meas hZ_meas hZ_ac hσ hLaw hS_lim hw_pos hw, ?_⟩
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hxVec
  have hΛ00 : Λ 0 0 = lam := by simp [Λ]
  rw [hΛ00] at hrate
  have hmain := hasProfileCutoff_multivariate_tv hΛ hxVec hX_meas hS_meas hZ_meas hZ_ac hσ hLaw
    hS_lim hw_pos hw (homega ▸ mem_singleton xVec) (fun ρ _ v₁ hv₁ v₂ hv₂ ↦ by
      rw [homega, mem_singleton_iff] at hv₁ hv₂
      subst hv₁; subst hv₂; rfl)
  have htcut : multivariateCutoffTime Λ xVec (fun _ ↦ 1) = baseCutoffTime lam := funext fun ε ↦ by
    rw [multivariateCutoffTime_def, hrate, hsize, cutoffTime_one_const_one]
  have hcurve : (fun r ↦ rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 -
        (hartmanSize Λ xVec : ℤ)) * Real.exp (-hartmanRate Λ xVec * r * w)) • xVec + Z ω) PZ Z) =
      fun r ↦ probTvDist (gaussianReal (Real.exp (-lam * r * w) * x) v₀) (gaussianReal 0 v₀) :=
    funext fun r ↦ by
      rw [hrate, hsize]
      simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
      exact rvTvDist_euclideanOne_shift_gaussianReal (Real.exp (-lam * r * w)) x v₀
  rwa [htcut, hcurve] at hmain

/-- Instantiation of Theorem 3.2 (`window_cutoff_tv`) for the non-homogeneous OU process lifted to
`EuclideanSpace ℝ (Fin 1)` with scale $\sigma \equiv 1$ (`foup_arxiv.tex`, lines 825–827). -/
theorem inhomogeneousOU_window_cutoff_tv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
    let PZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) :=
  (inhomogeneousOU_tv_cutoff_core hW hc hlam hτ hτ_lim hτ_pos hx hw_pos hw).1

/-- Abstract `HasProfileCutoff` instantiation (Theorem 3.4 with asymptotic diameter `1`) for the
non-homogeneous OU process lifted to `EuclideanSpace ℝ (Fin 1)` with $\sigma \equiv 1$. -/
theorem hasProfileCutoff_inhomogeneousOU_tv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
    HasProfileCutoff
      (multivariateTvDiscrepancy P (inhomogeneousOUProcessVec hW lam τ x)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
      (baseCutoffTime lam) wF
      (fun r ↦ probTvDist (gaussianReal (Real.exp (-lam * r * w) * x) v₀) (gaussianReal 0 v₀))
      1 :=
  (inhomogeneousOU_tv_cutoff_core hW hc hlam hτ hτ_lim hτ_pos hx hw_pos hw).2

/-- Instantiation of Theorem 3.4 (`profile_cutoff_tv_iff`) for the non-homogeneous OU process
lifted to `EuclideanSpace ℝ (Fin 1)` with scale $\sigma \equiv 1$, showing that the singleton
$\omega$-limit set $\omega(x) = \{x\}$ yields a genuine total variation profile cut-off at
$t^{\mathsf{cut}}_\varepsilon = \lambda^{-1} \ln(1/\varepsilon)$ (`foup_arxiv.tex`,
lines 825–827). -/
theorem inhomogeneousOU_profile_cutoff_tv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    (hτ_pos : 0 < τ_inf) {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
    Tendsto (fun ε ↦ multivariateTvDiscrepancy P (inhomogeneousOUProcessVec hW lam τ x)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1) ε
        (baseCutoffTime lam ε + r * wF ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (probTvDist (gaussianReal (Real.exp (-lam * r * w) * x) v₀) (gaussianReal 0 v₀))) :=
  let h := hasProfileCutoff_inhomogeneousOU_tv hW hc hlam hτ hτ_lim hτ_pos hx hw_pos hw
  (hasProfileCutoff_iff.mp h).2.2.2.2.2.2.1 r

private lemma tendsto_rvWassersteinDist_inhomogeneousOUStochasticConvVec
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf)) :
    Tendsto (fun t ↦ rvWassersteinDist p P (fun ω ↦ (1 : ℝ)⁻¹ •
        inhomogeneousOUStochasticConvVec hW lam τ t ω)
      (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam))))
      (fun y : ℝ ↦ WithLp.toLp 2 ![y])) atTop (𝓝 0) := by
  have hconv : (fun t ↦ rvWassersteinDist p P (fun ω ↦ (1 : ℝ)⁻¹ •
        inhomogeneousOUStochasticConvVec hW lam τ t ω)
      (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam))))
      (fun y : ℝ ↦ WithLp.toLp 2 ![y])) =
      fun t ↦ wassersteinDist p (P.map (inhomogeneousOUStochasticConv hW lam τ t))
        (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))) := by
    ext t
    simp only [inv_one, one_smul]
    rw [show (fun ω ↦ inhomogeneousOUStochasticConvVec hW lam τ t ω) =
        fun ω ↦ WithLp.toLp 2 ![inhomogeneousOUStochasticConv hW lam τ t ω] from
      funext fun ω ↦ inhomogeneousOUStochasticConvVec_def hW lam τ t ω]
    simpa [Measure.map_id] using rvWassersteinDist_euclideanOne_eq p P
      (aemeasurable_inhomogeneousOUStochasticConv hW hc hτ lam t)
      (gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))) aemeasurable_id
  rw [hconv]
  exact tendsto_wassersteinDist_inhomogeneousOUStochasticConv hW hc hp hlam hτ hτ_lim

private lemma inhomogeneousOU_wp_cutoff_core {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
    let PZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    ((∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vHat‖)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0)) ∧
    (let v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
    HasProfileCutoff
      (multivariateWpDiscrepancy p P (inhomogeneousOUProcessVec hW lam τ x)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
      (baseCutoffTime lam) wF
      (fun r ↦ Real.exp (-lam * r * w) * |x|) ⊤) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Λ xVec PZ Z
  set v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
  have hΛ : (-Λ).IsHurwitzStable := isHurwitzStable_neg_smul_one_fin_one hlam
  have hxVec : xVec ≠ 0 := toLp_singleton_ne_zero hx
  have hX_meas : ∀ ε > 0, ∀ t ≥ 0,
      AEMeasurable (inhomogeneousOUProcessVec hW lam τ x ε t) P :=
    fun ε _ t _ ↦ aemeasurable_inhomogeneousOUProcessVec hW hc hτ lam ε x t
  have hS_lp : ∀ t ≥ 0, MemLp (inhomogeneousOUStochasticConvVec hW lam τ t) (ENNReal.ofReal p) P :=
    fun t ht ↦ by
      rw [show inhomogeneousOUStochasticConvVec hW lam τ t =
          fun ω ↦ WithLp.toLp 2 ![inhomogeneousOUStochasticConv hW lam τ t ω] from
        funext fun ω ↦ inhomogeneousOUStochasticConvVec_def hW lam τ t ω]
      exact memLp_toLp_of_map_eq_gaussianReal
        (aemeasurable_inhomogeneousOUStochasticConv hW hc hτ lam t)
        (map_inhomogeneousOUStochasticConv_eq_gaussianReal hW hc hτ lam ht)
  have hZ_lp : MemLp Z (ENNReal.ofReal p) PZ :=
    memLp_toLp_of_map_eq_gaussianReal (aemeasurable_id (μ := PZ)) Measure.map_id
  have hσ : IsAsymptoticCutoffScale (fun _ : ℝ ↦ (1 : ℝ)) :=
    isAsymptoticCutoffScale_const zero_lt_one
  have hLaw := hasLinearProcessLaw_inhomogeneousOUProcessVec hW lam τ x
  have hS_lim := tendsto_rvWassersteinDist_inhomogeneousOUStochasticConvVec
    hW hc hp hlam hτ hτ_lim
  refine ⟨window_cutoff_wasserstein hp hΛ hxVec hX_meas hS_lp hZ_lp hσ hLaw hS_lim hw_pos hw, ?_⟩
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hxVec
  have hΛ00 : Λ 0 0 = lam := by simp [Λ]
  rw [hΛ00] at hrate
  have hmain := hasProfileCutoff_multivariate_wasserstein hp hΛ hxVec hX_meas hS_lp hZ_lp hσ hLaw
    hS_lim hw_pos hw (homega ▸ mem_singleton xVec) (fun v₁ hv₁ v₂ hv₂ ↦ by
      rw [homega, mem_singleton_iff] at hv₁ hv₂
      subst hv₁; subst hv₂; rfl)
  have htcut : multivariateCutoffTime Λ xVec (fun _ ↦ 1) = baseCutoffTime lam := funext fun ε ↦ by
    rw [multivariateCutoffTime_def, hrate, hsize, cutoffTime_one_const_one]
  have hcurve : (fun r ↦ (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
        Real.exp (-hartmanRate Λ xVec * r * w) * ‖xVec‖) =
      fun r ↦ Real.exp (-lam * r * w) * |x| := funext fun r ↦ by
    rw [hrate, hsize, norm_toLp_singleton x]
    simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  rwa [htcut, hcurve] at hmain

/-- Instantiation of Theorem 3.5 (`window_cutoff_wasserstein`) for the non-homogeneous OU process
lifted to `EuclideanSpace ℝ (Fin 1)` with scale $\sigma \equiv 1$ (`foup_arxiv.tex`, lines
825–827), requiring no positivity assumption on $\tau(\infty)$. -/
theorem inhomogeneousOU_window_cutoff_wasserstein {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]
    let PZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (τ_inf ^ 2 / (2 * lam)))
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
          (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
          (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vHat‖)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
      (inhomogeneousOUProcessVec hW lam τ x) PZ Z (fun _ ↦ 1) ε
      (multivariateCutoffTime Λ xVec (fun _ ↦ 1) ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) :=
  (inhomogeneousOU_wp_cutoff_core hW hc hp hlam hτ hτ_lim hx hw_pos hw).1

/-- Abstract `HasProfileCutoff` instantiation (Theorem 3.6 with asymptotic diameter `⊤`) in
Wasserstein-$p$ distance ($p \ge 1$) for the non-homogeneous OU process lifted to
`EuclideanSpace ℝ (Fin 1)` with scale $\sigma \equiv 1$. -/
theorem hasProfileCutoff_inhomogeneousOU_wasserstein {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
    HasProfileCutoff
      (multivariateWpDiscrepancy p P (inhomogeneousOUProcessVec hW lam τ x)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
      (baseCutoffTime lam) wF
      (fun r ↦ Real.exp (-lam * r * w) * |x|) ⊤ :=
  (inhomogeneousOU_wp_cutoff_core hW hc hp hlam hτ hτ_lim hx hw_pos hw).2

/-- Instantiation of Theorem 3.6 (`profile_cutoff_wasserstein_iff`) for the non-homogeneous OU
process lifted to `EuclideanSpace ℝ (Fin 1)` with scale $\sigma \equiv 1$, showing Wasserstein-$p$
profile cut-off at $t^{\mathsf{cut}}_\varepsilon = \lambda^{-1} \ln(1/\varepsilon)$ with limit
$e^{-\lambda r w} |x|$ (`foup_arxiv.tex`, lines 825–827). -/
theorem inhomogeneousOU_profile_cutoff_wasserstein {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {τ_inf : ℝ} (hτ_lim : Tendsto τ atTop (𝓝 τ_inf))
    {x : ℝ} (hx : x ≠ 0) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let v₀ : ℝ≥0 := Real.toNNReal (τ_inf ^ 2 / (2 * lam))
    Tendsto (fun ε ↦ multivariateWpDiscrepancy p P (inhomogeneousOUProcessVec hW lam τ x)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1) ε
        (baseCutoffTime lam ε + r * wF ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-lam * r * w) * |x|)) :=
  let h := hasProfileCutoff_inhomogeneousOU_wasserstein hW hc hp hlam hτ hτ_lim hx hw_pos hw
  (hasProfileCutoff_iff.mp h).2.2.2.2.2.2.1 r

/-- Concrete non-vacuity witness on standard filtered Brownian motion (`gluedWienerProcess` on
`stdWienerInfinitePi`) with non-constant annealing coefficient $\tau(s) = 1 + e^{-s} \to 1$,
$\lambda = 1$, and $x = 1$, jointly satisfying `IsFilteredPreBrownianReal`, pathwise continuity,
strictly positive non-constant $\tau$, total variation and Wasserstein-$2$ mixing,
`HasLinearProcessLaw`, and `HasProfileCutoff` in both total variation and Wasserstein-$p$
($p \ge 1$). -/
theorem exists_inhomogeneousOU_cutoff_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P) (τ : ℝ → ℝ),
      (∀ ω, Continuous (fun s ↦ B s ω)) ∧
      Continuous τ ∧ (∀ s : ℝ, 0 < τ s) ∧ τ 0 ≠ 1 ∧ Tendsto τ atTop (𝓝 1) ∧
      HasLinearProcessLaw (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![1])
        P (inhomogeneousOUProcessVec hW 1 τ 1) P (inhomogeneousOUStochasticConvVec hW 1 τ) ∧
      Tendsto (fun t ↦ probTvDist (P.map (inhomogeneousOUStochasticConv hW 1 τ t))
        (gaussianReal 0 (Real.toNNReal (1 / 2)))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ wassersteinDist 2 (P.map (inhomogeneousOUStochasticConv hW 1 τ t))
        (gaussianReal 0 (Real.toNNReal (1 / 2)))) atTop (𝓝 0) ∧
      HasProfileCutoff
        (multivariateTvDiscrepancy P (inhomogeneousOUProcessVec hW 1 τ 1)
          (gaussianReal 0 (Real.toNNReal (1 / 2))) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
        (baseCutoffTime 1) (fun _ ↦ 1)
        (fun r ↦ probTvDist (gaussianReal (Real.exp (-1 * r * 1) * 1) (Real.toNNReal (1 / 2)))
          (gaussianReal 0 (Real.toNNReal (1 / 2))))
        1 ∧
      (∀ p : ℝ, 1 ≤ p → HasProfileCutoff
        (multivariateWpDiscrepancy p P (inhomogeneousOUProcessVec hW 1 τ 1)
          (gaussianReal 0 (Real.toNNReal (1 / 2))) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
        (baseCutoffTime 1) (fun _ ↦ 1) (fun r ↦ Real.exp (-r)) ⊤) := by
  let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas
  let hW : TauCeti.Probability.IsFilteredPreBrownianReal
      ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  let τ : ℝ → ℝ := fun s ↦ 1 + Real.exp (-s)
  have hτ_cont : Continuous τ := by fun_prop
  have hτ_pos : ∀ s : ℝ, 0 < τ s := fun s ↦ by dsimp only [τ]; positivity
  have hτ_ne : τ 0 ≠ 1 := by dsimp only [τ]; norm_num
  have hτ_lim : Tendsto τ atTop (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [τ] using tendsto_const_nhds.add h0
  have hLaw := hasLinearProcessLaw_inhomogeneousOUProcessVec hW 1 τ 1
  rw [one_smul] at hLaw
  have hS_tv := tendsto_probTvDist_inhomogeneousOUStochasticConv hW
    (Eventually.of_forall continuous_gluedWienerProcess) one_pos hτ_cont hτ_lim one_pos
  have hS_wp := tendsto_wassersteinDist_inhomogeneousOUStochasticConv hW
    (Eventually.of_forall continuous_gluedWienerProcess) one_le_two one_pos hτ_cont hτ_lim
  have hprof := hasProfileCutoff_inhomogeneousOU_tv hW
    (Eventually.of_forall continuous_gluedWienerProcess) one_pos hτ_cont hτ_lim one_pos
    one_ne_zero one_pos tendsto_const_nhds
  have hprof_wp : ∀ p : ℝ, 1 ≤ p → HasProfileCutoff
      (multivariateWpDiscrepancy p stdWienerInfinitePi (inhomogeneousOUProcessVec hW 1 τ 1)
        (gaussianReal 0 (Real.toNNReal (1 / 2))) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) (fun _ ↦ 1))
      (baseCutoffTime 1) (fun _ ↦ 1) (fun r ↦ Real.exp (-r)) ⊤ := fun p hp ↦ by
    have hwp := hasProfileCutoff_inhomogeneousOU_wasserstein hW
      (Eventually.of_forall continuous_gluedWienerProcess) hp one_pos hτ_cont hτ_lim
      one_ne_zero one_pos tendsto_const_nhds
    simpa [one_pow, mul_one, neg_mul, abs_one] using hwp
  rw [one_pow, mul_one] at hS_tv hS_wp hprof
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hW, τ, continuous_gluedWienerProcess, hτ_cont, hτ_pos, hτ_ne, hτ_lim,
    hLaw, hS_tv, hS_wp, hprof, hprof_wp⟩

end NonhomogeneousOU

end Papers.arxiv_2502_07911

end
