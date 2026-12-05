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

public import Papers.arxiv_2501_02396.Defs
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.StochasticInterval

/-!
# Exponential Ornstein–Uhlenbeck Stochastic Volatility Model and Hobson PDE (Sections 2, 6 & 7)

This module formalizes the exponential Ornstein–Uhlenbeck stochastic volatility model and the
reduced Hobson ODE / PDE verification of Yuri Kabanov and Mikhail A. Sonin, *"On the
entropy-minimal martingale measure in the exponential Ornstein--Uhlenbeck stochastic volatility
model"* (`arXiv:2501.02396v1`), together with reusable integral, predictability, and `C²`
exponential calculus lemmas:

1. **Integral, predictability, and `C²` exponential helpers**:
   `integral_Ioc_nnvolume_eq_interval`, `integrableOn_nnvolume_of_continuous`,
   `integrableOn_nnvolume_of_measurable_bdd`, `continuous_integral_Ioc_nnvolume`,
   `setIntegral_Ioc_ite_le`, `stoppedProcess_const_apply`,
   `locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous`,
   `locallyBrownianIntegrable_of_stronglyPredictable_continuous`,
   `brownianIntegrable_det_continuous`, `deriv_const_mul_exp`, `deriv2_const_mul_exp`, and
   `contDiff_const_mul_exp`.
2. **Ornstein–Uhlenbeck log-volatility process $V_t$ (`(2.2)` & `(2.4)`)**:
   `expOUVolatilityLog` realizes $V_t$ as Doob's pathwise Ornstein–Uhlenbeck process with
   mean-reversion speed $\alpha$, long-run mean $\theta/\alpha$, volatility $\beta$, and initial
   value $v$. We establish `expOUVolatilityLog_zero`, pathwise continuity, strong adaptedness and
   predictability, the integral SDE `(2.2)` (`expOUVolatilityLog_eq_integral`,
   `isItoProcess_expOUVolatilityLog`), the explicit Wiener representation `(2.4)`
   (`expOUVolatilityLog_eq_wiener_repr`), and the Gaussian marginal distribution
   $\mathcal{N}(m_t(v), v_t)$ (`hasLaw_expOUVolatilityLog`).
3. **Exponential OU volatility $Y_t = \sigma e^{V_t}$ and asset price $S_t$ (`(2.1)`, `(2.3)`,
   `(7.5)`)**:
   `expOUStochasticVol` defines $Y_t = \sigma e^{V_t}$ and derives its SDE `(7.5)` via Itô's
   formula (`isItoProcess_expOUStochasticVol`), while `expOUAssetPrice` constructs $S_t$ and
   verifies the model SDE `(2.1)`–`(2.3)` (`isItoProcess_expOUAssetPrice`).
4. **Reduced Hobson ODE `(7.4)` and full Hobson PDE `(6.1)`**:
   `expOUValueFn_solves_reduced_ode` and `expOUValueFn_solves_hobsonPDE` verify that
   $f(t) = \int_t^T \frac{1}{2}\lambda(s)^2\,ds$ solves both the reduced terminal-value ODE
   `(7.4)` and the two-variable Hobson PDE `(6.1)` with vanishing controls $H = 0$ and $\xi = 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### Shared Integral, Predictability, and `C²` Calculus Helpers -/

section SharedHelpers

private lemma map_coe_nnvolume_Ioc_local (T : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Ioc (0 : ℝ) T) := by
  have h1 : nnvolume.restrict (Ioc (0 : ℝ≥0) T) =
      Measure.comap NNReal.toReal (volume.restrict (Ioc (0 : ℝ) T)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc T]
  change (nnvolume.restrict (Ioc (0 : ℝ≥0) T)).map NNReal.toReal = _
  rw [h1, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici,
    inter_eq_right.mpr (fun _ (hx : _ ∈ Ioc (0 : ℝ) _) ↦ hx.1.le)]

/-- Rewrite an `nnvolume` set integral on `Ioc 0 T` as an interval integral on
`(0 : ℝ)..(T : ℝ)`. -/
theorem integral_Ioc_nnvolume_eq_interval (g : ℝ → ℝ) (T : ℝ≥0) :
    (∫ s in Ioc 0 T, g (s : ℝ) ∂nnvolume) = ∫ s in (0 : ℝ)..(T : ℝ), g s := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 T)) (g := g)
  rw [map_coe_nnvolume_Ioc_local] at hmap
  rw [← hmap, intervalIntegral.integral_of_le T.coe_nonneg]

/-- Any continuous function `g : ℝ≥0 → ℝ` is `nnvolume`-integrable on `Ioc 0 T`. -/
theorem integrableOn_nnvolume_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (T : ℝ≥0) :
    IntegrableOn g (Ioc 0 T) nnvolume := by
  have hiff := NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff
    (μ := nnvolume.restrict (Ioc 0 T)) (g := fun s : ℝ ↦ g s.toNNReal)
  rw [map_coe_nnvolume_Ioc_local] at hiff
  have hint_vol : Integrable (fun s : ℝ ↦ g s.toNNReal) (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
    (hg.comp continuous_real_toNNReal).integrableOn_Ioc
  exact (hiff.mp hint_vol).congr (.of_forall fun s ↦ by simp)

/-- Any globally bounded measurable function `g : ℝ≥0 → ℝ` is `nnvolume`-integrable on `Ioc 0 T`. -/
theorem integrableOn_nnvolume_of_measurable_bdd {g : ℝ≥0 → ℝ} (hm : Measurable g)
    {C : ℝ} (hC : ∀ s : ℝ≥0, |g s| ≤ C) (T : ℝ≥0) :
    IntegrableOn g (Ioc 0 T) nnvolume :=
  (integrableOn_const (C := max C 0) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
    hm.aestronglyMeasurable
    (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact (hC s).trans (le_max_left _ _))

/-- Continuity of the cumulative `nnvolume` integral `t ↦ ∫ s in Ioc 0 t, g s ∂nnvolume` for
continuous `g : ℝ≥0 → ℝ`. -/
theorem continuous_integral_Ioc_nnvolume {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, g s ∂nnvolume) := by
  have heq : (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, g s ∂nnvolume) =
      fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal := by
    ext t
    have h2 : (∫ s in Ioc 0 t, g (s : ℝ).toNNReal ∂nnvolume) = ∫ s in Ioc 0 t, g s ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
    rw [← h2, integral_Ioc_nnvolume_eq_interval (fun s : ℝ ↦ g s.toNNReal) t]
  rw [heq]
  have hcont : Continuous (fun s : ℝ ↦ g s.toNNReal) := hg.comp continuous_real_toNNReal
  exact (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

/-- Truncating an integrand by `if s ≤ T then g s else 0` over `Ioc 0 t` restricts the domain
of integration to `Ioc 0 (min t T)`. -/
theorem setIntegral_Ioc_ite_le (g : ℝ≥0 → ℝ) (T t : ℝ≥0) :
    (∫ s in Ioc 0 t, (if s ≤ T then g s else 0) ∂nnvolume) =
      ∫ s in Ioc 0 (min t T), g s ∂nnvolume := by
  by_cases hle : t ≤ T
  · rw [min_eq_left hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left (hs.2.trans hle)
  · have hgt : T < t := lt_of_not_ge hle
    rw [min_eq_right hgt.le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1 with s
    by_cases hs : s ∈ Ioc 0 T
    · have hs' : s ∈ Ioc 0 t := ⟨hs.1, hs.2.trans hgt.le⟩
      rw [indicator_of_mem hs, indicator_of_mem hs', ite_eq_left hs.2]
    · rw [indicator_of_notMem hs]
      by_cases hst : s ∈ Ioc 0 t
      · rw [indicator_of_mem hst, ite_eq_right (fun hsT ↦ hs ⟨hst.1, hsT⟩)]
      · rw [indicator_of_notMem hst]

/-- Stopping a process `X` at the deterministic time `T : ℝ≥0` evaluates to `X (min t T) ω`. -/
theorem stoppedProcess_const_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω = X (min t T) ω := by
  by_cases hle : t ≤ T
  · rw [min_eq_left hle]; exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hle)
  · have hgt : T < t := lt_of_not_ge hle
    rw [min_eq_right hgt.le]; exact stoppedProcess_eq_of_ge (WithTop.coe_le_coe.mpr hgt.le)

/-- A strongly predictable process with `P`-a.s. continuous sample paths is locally Brownian
integrable. -/
theorem locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    LocallyBrownianIntegrable ℱ P X := by
  refine ⟨hpred, hc.mono fun ω hcω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hcω.continuousOn
  exact MemLp.of_bound hcω.aestronglyMeasurable (max C 0)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (hC s ⟨zero_le, hs.2⟩).trans (le_max_left _ _))

/-- A strongly predictable process with everywhere continuous sample paths is locally Brownian
integrable. -/
theorem locallyBrownianIntegrable_of_stronglyPredictable_continuous {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ X) (hc : ∀ ω, Continuous (fun t ↦ X t ω)) :
    LocallyBrownianIntegrable ℱ P X :=
  locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous hpred (.of_forall hc)

/-- Any deterministic continuous integrand `t ↦ g (t : ℝ)` is `BrownianIntegrable` on any
probability space. -/
theorem brownianIntegrable_det_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg : Continuous g) :
    BrownianIntegrable ℱ P (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ g (t : ℝ)) := hg.comp NNReal.continuous_coe
  have hpred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ hcont
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (max C 0) ?_
  rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨s, _⟩ hs
  exact (hC s ⟨zero_le, hs.1.2⟩).trans (le_max_left _ _)

/-- First derivative of `x ↦ c * Real.exp x`. -/
theorem deriv_const_mul_exp (c : ℝ) :
    deriv (fun x : ℝ ↦ c * Real.exp x) = fun x : ℝ ↦ c * Real.exp x := by
  ext x; exact ((Real.hasDerivAt_exp x).const_mul c).deriv

/-- Second derivative of `x ↦ c * Real.exp x`. -/
theorem deriv2_const_mul_exp (c : ℝ) :
    deriv (deriv (fun x : ℝ ↦ c * Real.exp x)) = fun x : ℝ ↦ c * Real.exp x := by
  rw [deriv_const_mul_exp]; exact deriv_const_mul_exp c

/-- `C²` smoothness of `x ↦ c * Real.exp x`. -/
theorem contDiff_const_mul_exp (c : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ c * Real.exp x) :=
  contDiff_const.mul Real.contDiff_exp

end SharedHelpers

/-! ### 1. Ornstein–Uhlenbeck Log-Volatility Process $V_t$ (Section 2, `(2.2)` & `(2.4)`) -/

/-- The log-volatility Ornstein–Uhlenbeck process $V_t$ driven by $W$ in `(2.2)` and `(2.4)`,
realized via Doob's pathwise Ornstein–Uhlenbeck solution with rate $\alpha$, long-run mean
$\theta/\alpha$, volatility $\beta$, and initial state $v$. -/
noncomputable def expOUVolatilityLog {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  ProbabilityTheory.ornsteinUhlenbeckPathwise p.α (p.θ / p.α) p.β p.v W

/-- Definitional unfolding of `expOUVolatilityLog`. -/
theorem expOUVolatilityLog_def {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ) :
    expOUVolatilityLog p W =
      ProbabilityTheory.ornsteinUhlenbeckPathwise p.α (p.θ / p.α) p.β p.v W := rfl

/-- Pointwise evaluation of `expOUVolatilityLog`. -/
@[simp, grind =]
theorem expOUVolatilityLog_apply {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    expOUVolatilityLog p W t ω =
      (p.θ / p.α) + Real.exp (-p.α * (t : ℝ)) * (p.v - p.θ / p.α) +
        p.β * (W t ω - W 0 ω) -
        p.α * p.β * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-p.α * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω) := rfl

/-- Initial condition $V_0(\omega) = v$ of the log-volatility process `(2.2)`. -/
theorem expOUVolatilityLog_zero {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    expOUVolatilityLog p W 0 ω = p.v :=
  ornsteinUhlenbeckPathwise_zero p.α (p.θ / p.α) p.β p.v W ω

/-- Pathwise sample continuity of $V_t(\omega)$ for any continuous driving path
$W_\cdot(\omega)$. -/
theorem continuous_expOUVolatilityLog {Ω : Type*} (p : ExpOUParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ expOUVolatilityLog p W t ω :=
  continuous_ornsteinUhlenbeckPathwise p.α (p.θ / p.α) p.β p.v hWc

/-- Strong $(\mathcal{F}_t)$-adaptedness of $V_t$ when $W$ is strongly adapted and continuous. -/
theorem stronglyAdapted_expOUVolatilityLog {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (p : ExpOUParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    StronglyAdapted ℱ (expOUVolatilityLog p W) :=
  stronglyAdapted_ornsteinUhlenbeckPathwise p.α (p.θ / p.α) p.β p.v hW hWc

/-- Strong $(\mathcal{F}_t)$-predictability of $V_t$ when $W$ is strongly adapted and
everywhere continuous. -/
theorem isStronglyPredictable_expOUVolatilityLog {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (p : ExpOUParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    IsStronglyPredictable ℱ (expOUVolatilityLog p W) :=
  (stronglyAdapted_expOUVolatilityLog p hW hWc).isStronglyPredictable_of_continuous
    (fun ω ↦ continuous_expOUVolatilityLog p (hWc ω))

/-- Pathwise integral SDE `(2.2)`:
$V_t(\omega) = v + \int_0^t (\theta - \alpha V_s(\omega))\,ds +
\beta (W_t(\omega) - W_0(\omega))$. -/
theorem expOUVolatilityLog_eq_integral {Ω : Type*} (p : ExpOUParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) (t : ℝ≥0) :
    expOUVolatilityLog p W t ω =
      p.v + p.β * (W t ω - W 0 ω) +
        ∫ s in (0 : ℝ)..(t : ℝ), (p.θ - p.α * expOUVolatilityLog p W s.toNNReal ω) := by
  have hα : p.α ≠ 0 := p.alpha_ne_zero
  rw [expOUVolatilityLog_def, ornsteinUhlenbeckPathwise_eq_integral p.α (p.θ / p.α) p.β p.v hWc t,
    sub_eq_add_neg p.v, ← smul_eq_mul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_neg]
  have heq :
      (∫ s in (0 : ℝ)..(t : ℝ),
        -(p.α • (ornsteinUhlenbeckPathwise p.α (p.θ / p.α) p.β p.v W s.toNNReal ω - p.θ / p.α))) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (p.θ - p.α * ornsteinUhlenbeckPathwise p.α (p.θ / p.α) p.β p.v W s.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [smul_eq_mul]; field_simp; ring
  rw [heq, ← expOUVolatilityLog_def]; ring

/-- Itô process representation of `(2.2)`: $dV_t = (\theta - \alpha V_t)\,dt + \beta\,dW_t$. -/
theorem isItoProcess_expOUVolatilityLog {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    IsItoProcess ℱ W P (expOUVolatilityLog p W)
      (fun t ω ↦ p.θ - p.α * expOUVolatilityLog p W t ω)
      (fun _ _ ↦ p.β) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcW : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ W t ω := .of_forall hWc
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hV_pred := isStronglyPredictable_expOUVolatilityLog p hW_adap hWc
  have hV_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ expOUVolatilityLog p W t ω :=
    fun ω ↦ continuous_expOUVolatilityLog p (hWc ω)
  have hdrift_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ p.θ - p.α * expOUVolatilityLog p W t ω) :=
    stronglyMeasurable_const.sub (hV_pred.const_mul p.α)
  have hbeta_loc : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ p.β) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  refine ⟨hW, hcW, hV_pred, .of_forall hV_cont, hdrift_pred, ?_, hbeta_loc, ?_⟩
  · refine .of_forall fun ω T ↦ integrableOn_nnvolume_of_continuous
      (continuous_const.sub (continuous_const.mul (hV_cont ω))) T
  · filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist hcW (stronglyMeasurable_const (b := p.β))] with
      ω hW0 hIto t
    have hIto_t := hIto t; simp only [hW0, sub_zero] at hIto_t
    have hdrift_int :
        (∫ s in Ioc 0 t, (p.θ - p.α * expOUVolatilityLog p W s ω) ∂nnvolume) =
        ∫ s in (0 : ℝ)..(t : ℝ), (p.θ - p.α * expOUVolatilityLog p W s.toNNReal ω) := by
      have h2 :
          (∫ s in Ioc 0 t, (p.θ - p.α * expOUVolatilityLog p W (s : ℝ).toNNReal ω) ∂nnvolume) =
          ∫ s in Ioc 0 t, (p.θ - p.α * expOUVolatilityLog p W s ω) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
      rw [← h2, integral_Ioc_nnvolume_eq_interval
        (fun s : ℝ ↦ p.θ - p.α * expOUVolatilityLog p W s.toNNReal ω) t]
    rw [expOUVolatilityLog_zero, hdrift_int, hIto_t]
    have hsol := expOUVolatilityLog_eq_integral p (hWc ω) t
    simp only [hW0, sub_zero] at hsol; linarith [hsol]

/-- Explicit Wiener-integral representation `(2.4)` (`Sonin_03.01.2025.tex:243-246`):
$$V_t(\omega) = m_t(v) + \beta\Bigl(W_t(\omega) -
\alpha \int_0^t e^{-\alpha(t-s)} W_s(\omega)\,ds\Bigr)$$
when $W_0(\omega) = 0$. -/
theorem expOUVolatilityLog_eq_wiener_repr {Ω : Type*} (p : ExpOUParams) {W : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hW0 : W 0 ω = 0) (t : ℝ≥0) :
    expOUVolatilityLog p W t ω =
      ornsteinUhlenbeckMean p.α (p.θ / p.α) (t : ℝ) p.v +
        p.β * (W t ω - p.α * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-p.α * ((t : ℝ) - s)) * W s.toNNReal ω) := by
  simp only [expOUVolatilityLog_apply, ornsteinUhlenbeckMean_apply, hW0, sub_zero]; ring

/-- Marginal Gaussian law of $V_t$ under a Brownian motion $W$:
$V_t \sim \mathcal{N}(m_t(v), v_t)$ where
$m_t(v) = \theta/\alpha + e^{-\alpha t}(v - \theta/\alpha)$
and $v_t = \frac{\beta^2}{2\alpha}(1 - e^{-2\alpha t})$. -/
theorem hasLaw_expOUVolatilityLog {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (p : ExpOUParams) (hW : IsBrownianReal W P) (t : ℝ≥0) :
    HasLaw (fun ω ↦ expOUVolatilityLog p W t ω)
      (gaussianReal (ornsteinUhlenbeckMean p.α (p.θ / p.α) (t : ℝ) p.v)
        (ornsteinUhlenbeckVar p.α p.β (t : ℝ))) P :=
  hW.hasLaw_ornsteinUhlenbeckPathwise p.hα (p.θ / p.α) p.β p.v t

/-! ### 2. Exponential OU Volatility $Y_t = \sigma e^{V_t}$ and Asset Price $S_t$
(`(2.1)`, `(2.3)`, `(7.5)`) -/

/-- The stochastic volatility process $Y_t = \sigma e^{V_t}$ in `(2.3)`. -/
noncomputable def expOUStochasticVol {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  p.σ * Real.exp (expOUVolatilityLog p W t ω)

/-- Definitional unfolding of `expOUStochasticVol`. -/
theorem expOUStochasticVol_def {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ) :
    expOUStochasticVol p W = fun t ω ↦ p.σ * Real.exp (expOUVolatilityLog p W t ω) := rfl

/-- Pointwise evaluation of `expOUStochasticVol`. -/
@[simp, grind =]
theorem expOUStochasticVol_apply {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    expOUStochasticVol p W t ω = p.σ * Real.exp (expOUVolatilityLog p W t ω) := rfl

/-- Strict positivity $Y_t(\omega) > 0$ for all $t, \omega$. -/
theorem expOUStochasticVol_pos {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    0 < expOUStochasticVol p W t ω :=
  mul_pos p.hσ (Real.exp_pos _)

/-- Initial volatility $Y_0(\omega) = \sigma e^v$. -/
theorem expOUStochasticVol_zero {Ω : Type*} (p : ExpOUParams) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    expOUStochasticVol p W 0 ω = p.σ * Real.exp p.v := by
  simp [expOUStochasticVol_apply]

/-- Pathwise sample continuity of $Y_t(\omega)$ for any continuous driving path
$W_\cdot(\omega)$. -/
theorem continuous_expOUStochasticVol {Ω : Type*} (p : ExpOUParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ expOUStochasticVol p W t ω :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_expOUVolatilityLog p hWc))

/-- **SDE `(7.5)` for $Y_t = \sigma e^{V_t}$** (`Sonin_03.01.2025.tex:463-466`): applying Itô's
formula to $F(x) = \sigma e^x$ and $dV_t = (\theta - \alpha V_t)\,dt + \beta\,dW_t$ yields
$$dY_t = Y_t\Bigl(\theta + \frac{1}{2}\beta^2 + \alpha \ln \sigma - \alpha \ln Y_t\Bigr)\,dt
  + \beta Y_t\,dW_t.$$ -/
theorem isItoProcess_expOUStochasticVol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    IsItoProcess ℱ W P (expOUStochasticVol p W)
      (fun _ ω ↦ expOUVolProcessDrift p (expOUStochasticVol p W ‹_› ω))
      (fun _ ω ↦ expOUVolProcessVol p (expOUStochasticVol p W ‹_› ω)) := by
  have hcomp :=
    (isItoProcess_expOUVolatilityLog p hW hWc).comp_contDiff (contDiff_const_mul_exp p.σ)
  have hdrift : (fun t ω ↦
      deriv (fun x : ℝ ↦ p.σ * Real.exp x) (expOUVolatilityLog p W t ω) *
        (p.θ - p.α * expOUVolatilityLog p W t ω) +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ p.σ * Real.exp x)) (expOUVolatilityLog p W t ω) *
        p.β ^ 2) =
      fun t ω ↦ expOUVolProcessDrift p (expOUStochasticVol p W t ω) := by
    ext t ω; rw [deriv2_const_mul_exp, deriv_const_mul_exp]
    simp only [expOUVolProcessDrift_apply, expOUStochasticVol_apply]
    rw [Real.log_mul p.sigma_ne_zero (Real.exp_ne_zero _), Real.log_exp]; ring
  have hdiff : (fun t ω ↦
      deriv (fun x : ℝ ↦ p.σ * Real.exp x) (expOUVolatilityLog p W t ω) * p.β) =
      fun t ω ↦ expOUVolProcessVol p (expOUStochasticVol p W t ω) := by
    ext t ω; rw [deriv_const_mul_exp]
    simp only [expOUVolProcessVol_apply, expOUStochasticVol_apply]; ring
  rwa [hdrift, hdiff] at hcomp

/-- The risky asset price process $S_t$ solving `(2.1)`–`(2.3)` via exponential representation:
$$S_t = s_0 \exp\Bigl(\int_0^t \Bigl((\mu + \kappa s) e^{V_s} -
  \frac{1}{2}\sigma^2 e^{2 V_s}\Bigr)\,ds + \int_0^t \sigma e^{V_s}\,dB_s\Bigr).$$ -/
noncomputable def expOUAssetPrice {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp (
    (∫ s in Ioc 0 t,
      ((p.μ + p.κ * (s : ℝ)) * Real.exp (expOUVolatilityLog p W s ω) -
        (1 / 2 : ℝ) * (p.σ * Real.exp (expOUVolatilityLog p W s ω)) ^ 2) ∂nnvolume) +
    hB.localItoIntegral (fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p W s ω')) t ω)

/-- Definitional unfolding of `expOUAssetPrice`. -/
theorem expOUAssetPrice_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (W : ℝ≥0 → Ω → ℝ) :
    expOUAssetPrice p s₀ hB W = fun t ω ↦ s₀ * Real.exp (
      (∫ s in Ioc 0 t,
        ((p.μ + p.κ * (s : ℝ)) * Real.exp (expOUVolatilityLog p W s ω) -
          (1 / 2 : ℝ) * (p.σ * Real.exp (expOUVolatilityLog p W s ω)) ^ 2) ∂nnvolume) +
      hB.localItoIntegral (fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p W s ω')) t ω) := rfl

/-- Pointwise evaluation of `expOUAssetPrice`. -/
@[simp, grind =]
theorem expOUAssetPrice_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    expOUAssetPrice p s₀ hB W t ω = s₀ * Real.exp (
      (∫ s in Ioc 0 t,
        ((p.μ + p.κ * (s : ℝ)) * Real.exp (expOUVolatilityLog p W s ω) -
          (1 / 2 : ℝ) * (p.σ * Real.exp (expOUVolatilityLog p W s ω)) ^ 2) ∂nnvolume) +
      hB.localItoIntegral (fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p W s ω')) t ω) := rfl

/-- Strict positivity $S_t(\omega) > 0$ whenever $s_0 > 0$. -/
theorem expOUAssetPrice_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) {s₀ : ℝ} (hs₀ : 0 < s₀) (hB : IsFilteredPreBrownianReal ℱ B P)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < expOUAssetPrice p s₀ hB W t ω :=
  mul_pos hs₀ (Real.exp_pos _)

/-- Initial condition $S_0 = s_0$ $P$-almost surely. -/
theorem expOUAssetPrice_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω)
    {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    ∀ᵐ ω ∂P, expOUAssetPrice p s₀ hB W 0 ω = s₀ := by
  have hY_pred : IsStronglyPredictable ℱ
      (fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p W s ω')) :=
    (Real.continuous_exp.comp_stronglyMeasurable
      (isStronglyPredictable_expOUVolatilityLog p hW hWc)).const_mul p.σ
  have hY_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p W s ω')) :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous (P := P) hY_pred
      (fun ω ↦ continuous_expOUStochasticVol p (hWc ω))
  filter_upwards [hB.localItoIntegral_zero_time_ae_eq hcB hY_loc] with ω h0
  rw [expOUAssetPrice_apply, h0]; simp

/-- **Model asset price SDE `(2.1)`–`(2.3)`** (`Sonin_03.01.2025.tex:225-238`):
$S_t$ is an $(\mathcal{F}_t, P)$-Itô process driven by $B$ satisfying
$$dS_t = S_t (\mu + \kappa t) e^{V_t}\,dt + S_t \sigma e^{V_t}\,dB_t.$$ -/
theorem isItoProcess_expOUAssetPrice {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω)
    {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    IsItoProcess ℱ B P (expOUAssetPrice p s₀ hB W)
      (fun t ω ↦ expOUAssetPrice p s₀ hB W t ω * expOUDrift p (t : ℝ) (expOUVolatilityLog p W t ω))
      (fun t ω ↦ expOUAssetPrice p s₀ hB W t ω * expOUVol p (expOUVolatilityLog p W t ω)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p W s ω')
  let μL : ℝ≥0 → Ω → ℝ := fun s ω' ↦
    (p.μ + p.κ * (s : ℝ)) * Real.exp (expOUVolatilityLog p W s ω') - (1 / 2 : ℝ) * (Y s ω') ^ 2
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (∫ s in Ioc 0 t, μL s ω ∂nnvolume) + hB.localItoIntegral Y t ω
  have hV_pred := isStronglyPredictable_expOUVolatilityLog p hW hWc
  have hV_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ expOUVolatilityLog p W t ω :=
    fun ω ↦ continuous_expOUVolatilityLog p (hWc ω)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (Real.continuous_exp.comp_stronglyMeasurable hV_pred).const_mul p.σ
  have hY_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ Y t ω :=
    fun ω ↦ continuous_expOUStochasticVol p (hWc ω)
  have hY_loc :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous (P := P) hY_pred hY_cont
  have hμL_cont (ω : Ω) : Continuous fun s : ℝ≥0 ↦ μL s ω :=
    ((continuous_const.add (continuous_const.mul NNReal.continuous_coe)).mul
      (Real.continuous_exp.comp (hV_cont ω))).sub
      (continuous_const.mul ((hY_cont ω).pow 2))
  have hμL_pred : IsStronglyPredictable ℱ μL := by
    have hcoeff_pred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ p.μ + p.κ * (s : ℝ)) :=
      (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P)
        (continuous_const.add (continuous_const.mul continuous_id'))).isStronglyPredictable
    have hexp_pred : IsStronglyPredictable ℱ (fun s ω ↦ Real.exp (expOUVolatilityLog p W s ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable hV_pred
    exact (hcoeff_pred.mul hexp_pred).sub
      ((hY_pred.pow 2).const_mul (1 / 2 : ℝ))
  have hL_pred : IsStronglyPredictable ℱ L := by
    have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
      stronglyMeasurable_const
    have hcov := isStronglyPredictable_itoCovariation hμL_pred h1_pred
    have hcov_eq : itoCovariation μL (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) =
        fun t ω ↦ ∫ s in Ioc 0 t, μL s ω ∂nnvolume := by ext t ω; simp [itoCovariation_apply]
    rw [hcov_eq] at hcov; exact hcov.add (hB.isStronglyPredictable_localItoIntegral Y)
  have hL_ito : IsItoProcess ℱ B P L μL Y := by
    refine ⟨hB, hcB, hL_pred, ?_, hμL_pred, .of_forall fun ω T ↦
      integrableOn_nnvolume_of_continuous (hμL_cont ω) T, hY_loc, ?_⟩
    · filter_upwards [hB.ae_continuous_localItoIntegral hcB hY_loc] with ω hcI
      exact (continuous_integral_Ioc_nnvolume (hμL_cont ω)).add hcI
    · filter_upwards [hB.localItoIntegral_zero_time_ae_eq hcB hY_loc] with ω h0 t
      simp [L, h0]
  have hcomp := hL_ito.comp_contDiff (contDiff_const_mul_exp s₀)
  have hS_eq : (fun t ω ↦ s₀ * Real.exp (L t ω)) = expOUAssetPrice p s₀ hB W := rfl
  have hdrift_eq : (fun t ω ↦
      deriv (fun x : ℝ ↦ s₀ * Real.exp x) (L t ω) * μL t ω +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ s₀ * Real.exp x)) (L t ω) * (Y t ω) ^ 2) =
      fun t ω ↦ expOUAssetPrice p s₀ hB W t ω *
        expOUDrift p (t : ℝ) (expOUVolatilityLog p W t ω) := by
    ext t ω; rw [deriv2_const_mul_exp, deriv_const_mul_exp]
    dsimp only [μL, Y, expOUAssetPrice_apply, expOUDrift_apply]; ring
  have hdiff_eq : (fun t ω ↦
      deriv (fun x : ℝ ↦ s₀ * Real.exp x) (L t ω) * Y t ω) =
      fun t ω ↦ expOUAssetPrice p s₀ hB W t ω *
        expOUVol p (expOUVolatilityLog p W t ω) := by
    ext t ω; rw [deriv_const_mul_exp]; dsimp only [Y, expOUAssetPrice_apply, expOUVol_apply]
  rwa [hS_eq, hdrift_eq, hdiff_eq] at hcomp

/-! ### 3. Reduced Hobson ODE `(7.4)` and Full Hobson PDE `(6.1)` -/

/-- **Reduced Hobson terminal-value ODE `(7.4)` (`\label{PDE1}`, `Sonin_03.01.2025.tex:467-470`)**:
$f(t) = \frac{1}{2}\int_t^T \lambda(s)^2\,ds$ satisfies $f'(t) + \frac{1}{2}\lambda(t)^2 = 0$
for every $t \in \mathbb{R}$ and $f(T) = 0$. -/
theorem expOUValueFn_solves_reduced_ode (p : ExpOUParams) (T : ℝ) :
    (∀ t : ℝ, deriv (expOUValueFn p T) t + (1 / 2 : ℝ) * expOUMarketPriceOfRisk p t ^ 2 = 0) ∧
      expOUValueFn p T T = 0 := by
  refine ⟨fun t ↦ ?_, expOUValueFn_self p T⟩
  rw [(hasDerivAt_expOUValueFn p T t).deriv]; ring

/-- **Full Hobson PDE `(6.1)` (`\label{PDE}`, `Sonin_03.01.2025.tex:428-445`)**: since
$f(t, y) = f(t)$ is independent of $y$ ($\partial_y f = \partial_{yy} f = 0$), the minimizers
$H^*(t, y) = \beta\rho\,\partial_y f(t, y) = 0$ and $\xi^*(t, y) = 0$ reduce the full
two-variable Hobson PDE `(6.1)` identically to the reduced ODE `(7.4)`. -/
theorem expOUValueFn_solves_hobsonPDE (p : ExpOUParams) (T t y : ℝ) :
    let f : ℝ → ℝ → ℝ := fun s _ ↦ expOUValueFn p T s
    let dt_f := deriv (fun s ↦ f s y) t
    let dy_f := deriv (fun z ↦ f t z) y
    let dyy_f := deriv (deriv (fun z ↦ f t z)) y
    dt_f + expOUVolProcessDrift p y * dy_f +
      (1 / 2 : ℝ) * expOUVolProcessVol p y ^ 2 * dyy_f +
      (1 / 2 : ℝ) * expOUMarketPriceOfRisk p t ^ 2 -
      p.ρ * expOUMarketPriceOfRisk p t * expOUVolProcessVol p y * dy_f -
      (1 / 2 : ℝ) * (1 - p.ρ ^ 2) * expOUVolProcessVol p y ^ 2 * dy_f ^ 2 = 0 ∧
      f T y = 0 := by
  intro f dt_f dy_f dyy_f
  have hdy : dy_f = 0 := deriv_const y (expOUValueFn p T t)
  have hdyy : dyy_f = 0 := by
    have hfun : (deriv fun z : ℝ ↦ f t z) = fun _ ↦ (0 : ℝ) := by
      ext z; exact deriv_const z (expOUValueFn p T t)
    dsimp only [dyy_f]; rw [hfun]; exact deriv_const y (0 : ℝ)
  have hdt := (expOUValueFn_solves_reduced_ode p T).1 t
  refine ⟨?_, expOUValueFn_self p T⟩; rw [hdy, hdyy]; linarith

end Papers.arxiv_2501_02396

end
