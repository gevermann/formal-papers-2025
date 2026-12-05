module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.LinearQuadraticGaussian.NonAnticipatingL2
public import PaperLib.Probability.StochasticProcess.Optional.Hierarchy

/-!
# Ornstein–Uhlenbeck Market Model and Price-Impact Portfolio Wealth

This module formalizes the continuous-time normalized Ornstein–Uhlenbeck risky asset model with
linear temporary price impact, admissible $\mathcal{F}_t$-optional trading strategies,
self-financing and dynamic-programming portfolio accounting, exponential utility normalization, and
$(\kappa, \sigma)$ parameter rescaling in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».ouStockPrice`, `Papers.«arxiv-2509.25472».ouCenteredPrice`:
  normalized Ornstein–Uhlenbeck risky asset $S_t$ and centered increment process $B_t = S_t - S_0$,
  together with initial values, sample-path continuity, strong filtration adaptedness, pathwise
  Langevin integral equations, and Wiener-integral representation.
* `Papers.«arxiv-2509.25472».IsAdmissibleStrategy`, `Papers.«arxiv-2509.25472».sharePosition`,
  `Papers.«arxiv-2509.25472».portfolioWealth`, `Papers.«arxiv-2509.25472».intervalPortfolioWealth`,
  `Papers.«arxiv-2509.25472».expUtility`, `Papers.«arxiv-2509.25472».expectedExpUtility`:
  admissible $\mathcal{F}_t$-optional strategies, share holdings, mark-to-market terminal wealth,
  self-financing accounting identity, dynamic-programming interval decomposition, risk-aversion
  scaling, and general $(\kappa, \sigma)$ Ornstein–Uhlenbeck parameter rescaling.

## Source correspondence

* Section 1, `\eqref{model}`, `\eqref{por}`, `\eqref{problem}`, and Remark 1.2 of
  `arxiv.tex`: `ouStockPrice`, `ouCenteredPrice`,
  `IsAdmissibleStrategy`, `sharePosition`, `portfolioWealth`, `selfFinancing_portfolioWealth`,
  `portfolioWealth_sub_eq_intervalPortfolioWealth`, `alpha_mul_portfolioWealth`,
  `expUtility_portfolioWealth_eq_one`, `rescaledOUStock`, `rescaledBrownian`,
  `rescaledOUStock_eq_integral`, `portfolioWealth_eq_rescaled`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Normalized Ornstein–Uhlenbeck risky asset and centered increment process -/

section OrnsteinUhlenbeckAsset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Normalized Ornstein–Uhlenbeck risky asset price $S_t(\omega)$ with mean-reversion rate $1$,
long-term mean $\mu$, unit volatility $1$, and deterministic initial price $S_0$, driven by
$W : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$. -/
def ouStockPrice (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ProbabilityTheory.ornsteinUhlenbeckPathwise 1 μ 1 S₀ W t ω

/-- Function-level unfolding lemma for `ouStockPrice`. -/
theorem ouStockPrice_def (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ouStockPrice μ S₀ W = ProbabilityTheory.ornsteinUhlenbeckPathwise 1 μ 1 S₀ W := rfl

/-- Pointwise evaluation formula for `ouStockPrice`. -/
@[simp, grind =]
theorem ouStockPrice_apply (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouStockPrice μ S₀ W t ω = ProbabilityTheory.ornsteinUhlenbeckPathwise 1 μ 1 S₀ W t ω := rfl

/-- Centered risky asset increment process $B_t(\omega) = S_t(\omega) - S_0$. -/
def ouCenteredPrice (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ouStockPrice μ S₀ W t ω - S₀

/-- Function-level unfolding lemma for `ouCenteredPrice`. -/
theorem ouCenteredPrice_def (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ouCenteredPrice μ S₀ W = fun t ω ↦ ouStockPrice μ S₀ W t ω - S₀ := rfl

/-- Pointwise evaluation formula for `ouCenteredPrice`. -/
@[simp, grind =]
theorem ouCenteredPrice_apply (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouCenteredPrice μ S₀ W t ω = ouStockPrice μ S₀ W t ω - S₀ := rfl

/-- At time $t = 0$, the Ornstein–Uhlenbeck stock price equals $S_0$ for every sample point. -/
theorem ouStockPrice_zero (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ouStockPrice μ S₀ W 0 ω = S₀ :=
  ornsteinUhlenbeckPathwise_zero 1 μ 1 S₀ W ω

/-- At time $t = 0$, the centered increment process vanishes identically. -/
theorem ouCenteredPrice_zero (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ouCenteredPrice μ S₀ W 0 ω = 0 := by
  simp [ouCenteredPrice_apply]

/-- Sample-path continuity of `ouStockPrice` along every continuous trajectory of $W$. -/
theorem continuous_ouStockPrice (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ ouStockPrice μ S₀ W t ω :=
  continuous_ornsteinUhlenbeckPathwise 1 μ 1 S₀ hWc

/-- Sample-path continuity of `ouCenteredPrice` along every continuous trajectory of $W$. -/
theorem continuous_ouCenteredPrice (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ ouCenteredPrice μ S₀ W t ω :=
  (continuous_ouStockPrice μ S₀ hWc).sub continuous_const

/-- Strong $\mathcal{F}_t$-adaptedness of `ouStockPrice` when $W$ is strongly adapted and has
everywhere continuous sample paths. -/
theorem stronglyAdapted_ouStockPrice (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    StronglyAdapted ℱ (ouStockPrice μ S₀ W) :=
  stronglyAdapted_ornsteinUhlenbeckPathwise 1 μ 1 S₀ hW hWc

/-- Strong $\mathcal{F}_t$-adaptedness of `ouCenteredPrice` when $W$ is strongly adapted and has
everywhere continuous sample paths. -/
theorem stronglyAdapted_ouCenteredPrice (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) :
    StronglyAdapted ℱ (ouCenteredPrice μ S₀ W) := fun t ↦
  (stronglyAdapted_ouStockPrice μ S₀ hW hWc t).sub stronglyMeasurable_const

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 t, f (s : ℝ) ∂nnvolume) = ∫ u in (0 : ℝ)..(t : ℝ), f u := by
  have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) t = Set.Ioc (0 : ℝ) t :=
    Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc (0 : ℝ) t) ↦ Set.mem_Ici.mpr hu.1.le
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, hsub]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) t) volume
  · rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot : ¬ IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 t) nnvolume := fun h ↦
      hint (by
        rw [IntegrableOn, ← hmap]
        exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_undef hnot, integral_undef hint]

/-- Pathwise integral Langevin equation for the Ornstein–Uhlenbeck stock price:
$S_t(\omega) = S_0 + \int_{(0, t]} (\mu - S_s(\omega))\,\mathrm{d}s + (W_t(\omega) - W_0(\omega))$
whenever $t \mapsto W_t(\omega)$ is continuous. -/
theorem ouStockPrice_eq_integral (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) (t : ℝ≥0) :
    ouStockPrice μ S₀ W t ω =
      S₀ + (∫ s in Ioc 0 t, (μ - ouStockPrice μ S₀ W s ω) ∂nnvolume) +
        (W t ω - W 0 ω) := by
  have h1 := ornsteinUhlenbeckPathwise_eq_integral 1 μ 1 S₀ hWc t
  have h2 := setIntegral_Ioc_nnvolume_eq_intervalIntegral t
    (fun u : ℝ ↦ μ - ornsteinUhlenbeckPathwise 1 μ 1 S₀ W u.toNNReal ω)
  have hcoe : (∫ s in Ioc 0 t,
      (μ - ornsteinUhlenbeckPathwise 1 μ 1 S₀ W ((s : ℝ).toNNReal) ω) ∂nnvolume) =
      ∫ s in Ioc 0 t, (μ - ouStockPrice μ S₀ W s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [ouStockPrice_apply]
  have hneg : -(∫ u in (0 : ℝ)..(t : ℝ),
      (ornsteinUhlenbeckPathwise 1 μ 1 S₀ W u.toNNReal ω - μ)) =
      ∫ u in (0 : ℝ)..(t : ℝ), (μ - ornsteinUhlenbeckPathwise 1 μ 1 S₀ W u.toNNReal ω) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [ouStockPrice_apply]
  linarith [h1, h2, hcoe, hneg]

/-- Pathwise integral equation for the centered increment process $B_t = S_t - S_0$:
$B_t(\omega) = (W_t(\omega) - W_0(\omega)) + \int_{(0, t]} (\mu - S_0 - B_s(\omega))\,\mathrm{d}s$
whenever $t \mapsto W_t(\omega)$ is continuous. -/
theorem ouCenteredPrice_eq_integral (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) (t : ℝ≥0) :
    ouCenteredPrice μ S₀ W t ω =
      (W t ω - W 0 ω) +
        ∫ s in Ioc 0 t, (μ - S₀ - ouCenteredPrice μ S₀ W s ω) ∂nnvolume := by
  have hS := ouStockPrice_eq_integral μ S₀ hWc t
  have hcongr : (∫ s in Ioc 0 t, (μ - S₀ - ouCenteredPrice μ S₀ W s ω) ∂nnvolume) =
      ∫ s in Ioc 0 t, (μ - ouStockPrice μ S₀ W s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [ouCenteredPrice_apply]; ring
  rw [ouCenteredPrice_apply, hcongr]
  linarith

/-- Volterra / Paley–Wiener–Zygmund representation of the centered Ornstein–Uhlenbeck process:
for a Brownian motion $W$ under $P$ and $k \in L^2((0, t])$ representing $s \mapsto e^{-(t - s)}$,
$B_t = (S_0 - \mu)(e^{-t} - 1) + \int_0^t e^{-(t - s)}\,\mathrm{d}W_s$ $P$-almost surely. -/
theorem ouCenteredPrice_ae_eq_wienerIntegralL2 {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal W P) (μ S₀ : ℝ) (t : ℝ≥0) {kLp : Lp ℝ 2 (timeMeasure t)}
    (hkLp : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - s))) :
    ouCenteredPrice μ S₀ W t =ᵐ[P]
      fun ω ↦ (S₀ - μ) * (Real.exp (-(t : ℝ)) - 1) +
        hB.toIsPreBrownianReal.wienerIntegralL2 t kLp ω := by
  have hk' : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-1 * ((t : ℝ) - s)) :=
    hkLp.mono fun s hs ↦ by simpa using hs
  filter_upwards [hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 1 μ 1 S₀ t hk'] with ω hω
  rw [ouCenteredPrice_apply, ouStockPrice_apply, hω, ornsteinUhlenbeckMean_apply]
  simp only [neg_mul, one_mul]
  ring

end OrnsteinUhlenbeckAsset

/-! ### 2. Admissible strategies, portfolio wealth, exponential utility, and parameter rescaling -/

section PortfolioAndUtility

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An $\mathcal{F}_t$-optional trading rate $\phi : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$
is admissible on $[0, T]$ under $P$ (`\mathcal{A}`) when it is strongly $\mathcal{F}_t$-optional
and pathwise square-integrable on $(0, T]$ almost surely. -/
def IsAdmissibleStrategy (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (φ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyOptional ℱ φ ∧
    ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ≥0 ↦ (φ t ω) ^ 2) (Ioc 0 T) nnvolume

/-- Definitional expansion of `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (φ : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleStrategy ℱ P T φ =
      (IsStronglyOptional ℱ φ ∧
        ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ≥0 ↦ (φ t ω) ^ 2) (Ioc 0 T) nnvolume) := rfl

/-- Equivalence characterization of `IsAdmissibleStrategy`. -/
@[simp, grind =]
theorem isAdmissibleStrategy_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → ℝ} :
    IsAdmissibleStrategy ℱ P T φ ↔
      IsStronglyOptional ℱ φ ∧
        ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ≥0 ↦ (φ t ω) ^ 2) (Ioc 0 T) nnvolume := .rfl

private lemma aestronglyMeasurable_slice_of_isStronglyOptional {ℱ : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyOptional ℱ φ) (T : ℝ≥0) (ω : Ω) :
    AEStronglyMeasurable (fun t : ℝ≥0 ↦ φ t ω) (nnvolume.restrict (Ioc 0 T)) := by
  have hprog := (ℱ.stronglyMeasurable_progressive_iff).mpr hφ.isStronglyProgressive_nnreal
  have hmeas : Measurable (Function.uncurry φ) :=
    (hprog.mono ℱ.progressive_le_prod).measurable
  exact (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

/-- Equivalence between `IsAdmissibleStrategy` and `MemLp · 2 (timeMeasure T)` almost surely. -/
theorem isAdmissibleStrategy_iff_memLp_timeMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} :
    IsAdmissibleStrategy ℱ P T φ ↔
      IsStronglyOptional ℱ φ ∧ ∀ᵐ ω ∂P, MemLp (fun t : ℝ≥0 ↦ φ t ω) 2 (timeMeasure T) := by
  refine ⟨fun ⟨hopt, hsq⟩ ↦ ⟨hopt, hsq.mono fun ω hω ↦ ?_⟩,
    fun ⟨hopt, hlp⟩ ↦ ⟨hopt, hlp.mono fun ω hω ↦ ?_⟩⟩
  · rw [timeMeasure_def, ← nnvolume_def]
    exact (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_slice_of_isStronglyOptional hopt T ω)).mpr hω
  · rw [timeMeasure_def, ← nnvolume_def] at hω
    exact hω.integrable_sq

/-- Every admissible strategy is strongly progressively measurable on $\mathbb{R}_{\ge 0}$. -/
theorem IsAdmissibleStrategy.isStronglyProgressive {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    IsStronglyProgressive ℱ φ :=
  hφ.1.isStronglyProgressive_nnreal

/-- Every admissible strategy is strongly adapted to $\mathcal{F}$. -/
theorem IsAdmissibleStrategy.stronglyAdapted {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    StronglyAdapted ℱ φ :=
  hφ.1.stronglyAdapted_nnreal

/-- Almost every path of an admissible strategy is Lebesgue integrable on $(0, T]$. -/
theorem IsAdmissibleStrategy.ae_integrableOn {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ≥0 ↦ φ t ω) (Ioc 0 T) nnvolume := by
  have hlp := (isAdmissibleStrategy_iff_memLp_timeMeasure.mp hφ).2
  refine hlp.mono fun ω hω ↦ ?_
  rw [timeMeasure_def, ← nnvolume_def] at hω
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact hω.integrable one_le_two

/-- Admissibility is preserved under replacing $P$ by an absolutely continuous measure $Q \ll P$. -/
theorem IsAdmissibleStrategy.mono_ac {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω}
    {T : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) (hQP : Q ≪ P) :
    IsAdmissibleStrategy ℱ Q T φ :=
  ⟨hφ.1, hQP hφ.2⟩

/-- Admissibility on $[0, T]$ restricts to admissibility on $[0, S]$ whenever $S \le T$. -/
theorem IsAdmissibleStrategy.mono_horizon {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {S T : ℝ≥0} (hST : S ≤ T) {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) :
    IsAdmissibleStrategy ℱ P S φ :=
  ⟨hφ.1, hφ.2.mono fun _ hω ↦ hω.mono_set (Ioc_subset_Ioc_right hST)⟩

/-- The identically zero trading rate is admissible. -/
theorem isAdmissibleStrategy_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    IsAdmissibleStrategy ℱ P T 0 :=
  ⟨(isOptional_const ℱ (0 : ℝ)).isStronglyOptional, .of_forall fun _ ↦ by simp⟩

/-- Scalar multiples of admissible strategies are admissible. -/
theorem IsAdmissibleStrategy.const_mul {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ) (c : ℝ) :
    IsAdmissibleStrategy ℱ P T (fun t ω ↦ c * φ t ω) := by
  rw [isAdmissibleStrategy_iff_memLp_timeMeasure] at hφ ⊢
  exact ⟨((isOptional_const ℱ c).isStronglyOptional).mul hφ.1,
    hφ.2.mono fun _ hω ↦ hω.const_mul c⟩

/-- Pointwise sums of admissible strategies are admissible. -/
theorem IsAdmissibleStrategy.add {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {φ ψ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hψ : IsAdmissibleStrategy ℱ P T ψ) :
    IsAdmissibleStrategy ℱ P T (fun t ω ↦ φ t ω + ψ t ω) := by
  rw [isAdmissibleStrategy_iff_memLp_timeMeasure] at hφ hψ ⊢
  refine ⟨hφ.1.add hψ.1, ?_⟩
  filter_upwards [hφ.2, hψ.2] with _ h1 h2
  exact h1.add h2

/-- Pointwise differences of admissible strategies are admissible. -/
theorem IsAdmissibleStrategy.sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {φ ψ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hψ : IsAdmissibleStrategy ℱ P T ψ) :
    IsAdmissibleStrategy ℱ P T (fun t ω ↦ φ t ω - ψ t ω) := by
  rw [isAdmissibleStrategy_iff_memLp_timeMeasure] at hφ hψ ⊢
  refine ⟨hφ.1.sub hψ.1, ?_⟩
  filter_upwards [hφ.2, hψ.2] with _ h1 h2
  exact h1.sub h2

/-- Gluing two admissible strategies at an intermediate deterministic time $t_0 \le T$
(`if t < t₀ then φ t ω else ψ t ω`) preserves admissibility. -/
theorem IsAdmissibleStrategy.glue {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {t₀ T : ℝ≥0}
    {φ ψ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy ℱ P T φ)
    (hψ : IsAdmissibleStrategy ℱ P T ψ) :
    IsAdmissibleStrategy ℱ P T (fun t ω ↦ if t < t₀ then φ t ω else ψ t ω) := by
  have hIio : MeasurableSet[ℱ.optional] (stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))) :=
    (isStoppingTime_const ℱ t₀).measurableSet_optional_stochasticIntervalIio
  have hIci : MeasurableSet[ℱ.optional] (stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))) :=
    (isStoppingTime_const ℱ t₀).measurableSet_optional_stochasticIntervalIci
  have hopt : IsStronglyOptional ℱ (fun t ω ↦ if t < t₀ then φ t ω else ψ t ω) := by
    have heq : Function.uncurry (fun t ω ↦ if t < t₀ then φ t ω else ψ t ω) =
        (stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))).indicator (Function.uncurry φ) +
          (stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))).indicator
            (Function.uncurry ψ) := by
      ext ⟨t, ω⟩
      by_cases ht : t < t₀
      · have h1 : (t, ω) ∈ stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          WithTop.coe_lt_coe.mpr ht
        have h2 : (t, ω) ∉ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          fun h ↦ ht.not_ge (WithTop.coe_le_coe.mp h)
        rw [Function.uncurry_apply_pair, ite_eq_left ht, Pi.add_apply, indicator_of_mem h1,
          indicator_of_notMem h2, Function.uncurry_apply_pair, add_zero]
      · have h2 : (t, ω) ∈ stochasticIntervalIci (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          WithTop.coe_le_coe.mpr (le_of_not_gt ht)
        have h1 : (t, ω) ∉ stochasticIntervalIio (fun _ : Ω ↦ (t₀ : WithTop ℝ≥0)) :=
          fun h ↦ ht (WithTop.coe_lt_coe.mp h)
        rw [Function.uncurry_apply_pair, ite_eq_right ht, Pi.add_apply, indicator_of_notMem h1,
          indicator_of_mem h2, Function.uncurry_apply_pair, zero_add]
    have hsm_φ : StronglyMeasurable[ℱ.optional] (Function.uncurry φ) :=
      isStronglyOptional_iff.mp hφ.1
    have hsm_ψ : StronglyMeasurable[ℱ.optional] (Function.uncurry ψ) :=
      isStronglyOptional_iff.mp hψ.1
    exact isStronglyOptional_iff.mpr <|
      heq ▸ (hsm_φ.indicator hIio).add (hsm_ψ.indicator hIci)
  refine ⟨hopt, ?_⟩
  filter_upwards [hφ.2, hψ.2] with ω h1 h2
  refine ((h1.add h2).mono'
    ((aestronglyMeasurable_slice_of_isStronglyOptional hopt T ω).pow 2)
    (.of_forall fun t ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  by_cases ht : t < t₀
  · rw [ite_eq_left ht]; linarith [sq_nonneg (ψ t ω)]
  · rw [ite_eq_right ht]; linarith [sq_nonneg (φ t ω)]

/-- Every strongly $\mathcal{F}_t$-adapted process with everywhere continuous sample paths is
admissible on $[0, T]$. -/
theorem isAdmissibleStrategy_of_continuous {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) (T : ℝ≥0)
    {φ : ℝ≥0 → Ω → ℝ} (hadp : StronglyAdapted ℱ φ)
    (hc : ∀ ω, Continuous fun t : ℝ≥0 ↦ φ t ω) :
    IsAdmissibleStrategy ℱ P T φ := by
  refine ⟨hadp.isStronglyOptional_of_isCadlag_of_secondCountable fun ω ↦ (hc ω).isCadlag,
    .of_forall fun ω ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) ((hc ω).pow 2).continuousOn
  exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    (((hc ω).pow 2).measurable.aestronglyMeasurable) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t ⟨bot_le, ht.2⟩)

/-- Share position $\Phi_t(\omega) = \Phi_0 + \int_{(0, t]} \phi_s(\omega)\,\mathrm{d}s$ acquired by
time $t$ from initial share holding $\Phi_0$ and turnover rate $\phi$. -/
def sharePosition (Φ₀ : ℝ) (φ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Φ₀ + ∫ s in Ioc 0 t, φ s ω ∂nnvolume

/-- Function-level unfolding lemma for `sharePosition`. -/
theorem sharePosition_def (Φ₀ : ℝ) (φ : ℝ≥0 → Ω → ℝ) :
    sharePosition Φ₀ φ = fun t ω ↦ Φ₀ + ∫ s in Ioc 0 t, φ s ω ∂nnvolume := rfl

/-- Pointwise evaluation formula for `sharePosition`. -/
@[simp, grind =]
theorem sharePosition_apply (Φ₀ : ℝ) (φ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sharePosition Φ₀ φ t ω = Φ₀ + ∫ s in Ioc 0 t, φ s ω ∂nnvolume := rfl

/-- At time $t = 0$, the share position equals the initial holding $\Phi_0$. -/
theorem sharePosition_zero (Φ₀ : ℝ) (φ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    sharePosition Φ₀ φ 0 ω = Φ₀ := by
  simp [sharePosition_apply]

/-- Mark-to-market terminal portfolio wealth $V_T^{\Phi_0, \phi}$ under temporary linear price
impact with market depth $\delta$:
$V_T^{\Phi_0, \phi} = \Phi_0 (S_T - S_0) + \int_{(0, T]} \phi_t (S_T - S_t)\,\mathrm{d}t
- \frac{1}{2\delta} \int_{(0, T]} \phi_t^2\,\mathrm{d}t$. -/
def portfolioWealth (δ Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  Φ₀ * (S T ω - S 0 ω) + (∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume) -
    (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume

/-- Function-level unfolding lemma for `portfolioWealth`. -/
theorem portfolioWealth_def (δ Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) :
    portfolioWealth δ Φ₀ S φ = fun T ω ↦
      Φ₀ * (S T ω - S 0 ω) + (∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume) -
        (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume := rfl

/-- Pointwise evaluation formula for `portfolioWealth`. -/
@[simp, grind =]
theorem portfolioWealth_apply (δ Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    portfolioWealth δ Φ₀ S φ T ω =
      Φ₀ * (S T ω - S 0 ω) + (∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume) -
        (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume := rfl

/-- At horizon $T = 0$, the mark-to-market portfolio wealth vanishes identically. -/
theorem portfolioWealth_zero_horizon (δ Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    portfolioWealth δ Φ₀ S φ 0 ω = 0 := by
  simp [portfolioWealth_apply]

/-- For zero trading rate $\phi = 0$, the portfolio wealth reduces to buy-and-hold gains
$\Phi_0 (S_T - S_0)$. -/
theorem portfolioWealth_zero_strategy (δ Φ₀ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    portfolioWealth δ Φ₀ S 0 T ω = Φ₀ * (S T ω - S 0 ω) := by
  simp [portfolioWealth_apply]

private lemma integrableOn_of_integrableOn_sq_on_Ioc {a b : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg_meas : AEStronglyMeasurable g (nnvolume.restrict (Ioc a b)))
    (hg_sq : IntegrableOn (fun t ↦ (g t) ^ 2) (Ioc a b) nnvolume) :
    IntegrableOn g (Ioc a b) nnvolume := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact ((memLp_two_iff_integrable_sq hg_meas).mpr hg_sq).integrable one_le_two

private lemma integrableOn_mul_continuous_of_sq {a b : ℝ≥0} {g f : ℝ≥0 → ℝ}
    (hg_meas : AEStronglyMeasurable g (nnvolume.restrict (Ioc a b)))
    (hg_sq : IntegrableOn (fun t ↦ (g t) ^ 2) (Ioc a b) nnvolume) (hf : Continuous f) :
    IntegrableOn (fun t ↦ g t * f t) (Ioc a b) nnvolume := by
  have hg_int := integrableOn_of_integrableOn_sq_on_Ioc hg_meas hg_sq
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine (hg_int.norm.const_mul (max C 0)).mono'
    (hg_meas.mul hf.measurable.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hft : |f t| ≤ max C 0 := by
    have hct := hC t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs] at hct
    exact hct.trans (le_max_left C 0)
  nlinarith [abs_nonneg (g t)]

/-- Self-financing cash-and-shares accounting identity: for any continuous trajectory
$t \mapsto S_t(\omega)$ and any measurable square-integrable trading rate $t \mapsto \phi_t(\omega)$
on $(0, T]$, the terminal cash balance plus marked-to-market stock value equals
`portfolioWealth δ Φ₀ S φ T ω`. -/
theorem selfFinancing_portfolioWealth (δ Φ₀ : ℝ) {S φ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hSc : Continuous fun t : ℝ≥0 ↦ S t ω)
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ≥0 ↦ φ t ω) (nnvolume.restrict (Ioc 0 T)))
    (hφ_sq : IntegrableOn (fun t : ℝ≥0 ↦ (φ t ω) ^ 2) (Ioc 0 T) nnvolume) :
    -Φ₀ * S 0 ω - (∫ t in Ioc 0 T, φ t ω * (S t ω + φ t ω / (2 * δ)) ∂nnvolume) +
        sharePosition Φ₀ φ T ω * S T ω =
      portfolioWealth δ Φ₀ S φ T ω := by
  have hφ_int : IntegrableOn (fun t ↦ φ t ω) (Ioc 0 T) nnvolume :=
    integrableOn_of_integrableOn_sq_on_Ioc hφ_meas hφ_sq
  have hφS_int : IntegrableOn (fun t ↦ φ t ω * S t ω) (Ioc 0 T) nnvolume :=
    integrableOn_mul_continuous_of_sq hφ_meas hφ_sq hSc
  have hφST_int : IntegrableOn (fun t ↦ φ t ω * S T ω) (Ioc 0 T) nnvolume :=
    hφ_int.mul_const (S T ω)
  have hcost_int : IntegrableOn (fun t ↦ (φ t ω) ^ 2 / (2 * δ)) (Ioc 0 T) nnvolume :=
    hφ_sq.div_const (2 * δ)
  have hsplit1 : (∫ t in Ioc 0 T, φ t ω * (S t ω + φ t ω / (2 * δ)) ∂nnvolume) =
      (∫ t in Ioc 0 T, φ t ω * S t ω ∂nnvolume) +
        (1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume := by
    have heq : (fun t : ℝ≥0 ↦ φ t ω * (S t ω + φ t ω / (2 * δ))) =
        fun t ↦ φ t ω * S t ω + (φ t ω) ^ 2 / (2 * δ) := by ext t; ring
    rw [heq, integral_add hφS_int hcost_int,
      show (fun t : ℝ≥0 ↦ (φ t ω) ^ 2 / (2 * δ)) = fun t ↦ (1 / (2 * δ)) * (φ t ω) ^ 2 by
        ext t; ring,
      integral_const_mul]
  have hsplit2 : (∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume) =
      (∫ t in Ioc 0 T, φ t ω ∂nnvolume) * S T ω -
        ∫ t in Ioc 0 T, φ t ω * S t ω ∂nnvolume := by
    have heq : (fun t : ℝ≥0 ↦ φ t ω * (S T ω - S t ω)) =
        fun t ↦ φ t ω * S T ω - φ t ω * S t ω := by ext t; ring
    rw [heq, integral_sub hφST_int hφS_int, integral_mul_const]
  rw [sharePosition_apply, portfolioWealth_apply, hsplit1, hsplit2]
  ring

/-- Interval portfolio wealth contribution $V_{[t_0, T]}^{\Phi_{t_0}, \phi}$ accumulated over
$(t_0, T]$ starting from share position $\Phi_{t_0}$ at time $t_0$:
$V_{[t_0, T]}^{\Phi_{t_0}, \phi} = \Phi_{t_0}(S_T - S_{t_0})
+ \int_{(t_0, T]} \phi_t (S_T - S_t)\,\mathrm{d}t
- \frac{1}{2\delta}\int_{(t_0, T]} \phi_t^2\,\mathrm{d}t$. -/
def intervalPortfolioWealth (δ Φ_t₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (t₀ T : ℝ≥0) (ω : Ω) : ℝ :=
  Φ_t₀ * (S T ω - S t₀ ω) + (∫ t in Ioc t₀ T, φ t ω * (S T ω - S t ω) ∂nnvolume) -
    (1 / (2 * δ)) * ∫ t in Ioc t₀ T, (φ t ω) ^ 2 ∂nnvolume

/-- Function-level unfolding lemma for `intervalPortfolioWealth`. -/
theorem intervalPortfolioWealth_def (δ Φ_t₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) :
    intervalPortfolioWealth δ Φ_t₀ S φ = fun t₀ T ω ↦
      Φ_t₀ * (S T ω - S t₀ ω) + (∫ t in Ioc t₀ T, φ t ω * (S T ω - S t ω) ∂nnvolume) -
        (1 / (2 * δ)) * ∫ t in Ioc t₀ T, (φ t ω) ^ 2 ∂nnvolume := rfl

/-- Pointwise evaluation formula for `intervalPortfolioWealth`. -/
@[simp, grind =]
theorem intervalPortfolioWealth_apply (δ Φ_t₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ)
    (t₀ T : ℝ≥0) (ω : Ω) :
    intervalPortfolioWealth δ Φ_t₀ S φ t₀ T ω =
      Φ_t₀ * (S T ω - S t₀ ω) + (∫ t in Ioc t₀ T, φ t ω * (S T ω - S t ω) ∂nnvolume) -
        (1 / (2 * δ)) * ∫ t in Ioc t₀ T, (φ t ω) ^ 2 ∂nnvolume := rfl

/-- Over $[0, T]$, `intervalPortfolioWealth` coincides identically with `portfolioWealth`. -/
@[simp]
theorem intervalPortfolioWealth_zero_left (δ Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    intervalPortfolioWealth δ Φ₀ S φ 0 T ω = portfolioWealth δ Φ₀ S φ T ω := rfl

/-- Dynamic-programming wealth additivity across an intermediate horizon $t_0 \le T$:
$V_T^{\Phi_0, \phi} - V_{t_0}^{\Phi_0, \phi} = V_{[t_0, T]}^{\Phi_{t_0}, \phi}$. -/
theorem portfolioWealth_sub_eq_intervalPortfolioWealth (δ Φ₀ : ℝ) {S φ : ℝ≥0 → Ω → ℝ}
    {t₀ T : ℝ≥0} (ht₀ : t₀ ≤ T) {ω : Ω} (hSc : Continuous fun t : ℝ≥0 ↦ S t ω)
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ≥0 ↦ φ t ω) (nnvolume.restrict (Ioc 0 T)))
    (hφ_sq : IntegrableOn (fun t : ℝ≥0 ↦ (φ t ω) ^ 2) (Ioc 0 T) nnvolume) :
    portfolioWealth δ Φ₀ S φ T ω - portfolioWealth δ Φ₀ S φ t₀ ω =
      intervalPortfolioWealth δ (sharePosition Φ₀ φ t₀ ω) S φ t₀ T ω := by
  have hdisj : Disjoint (Ioc 0 t₀) (Ioc t₀ T) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hunion : Ioc 0 t₀ ∪ Ioc t₀ T = Ioc 0 T := Ioc_union_Ioc_eq_Ioc bot_le ht₀
  have hφ_int : IntegrableOn (fun t ↦ φ t ω) (Ioc 0 t₀) nnvolume :=
    (integrableOn_of_integrableOn_sq_on_Ioc hφ_meas hφ_sq).mono_set (Ioc_subset_Ioc_right ht₀)
  have hgT : IntegrableOn (fun t ↦ φ t ω * (S T ω - S t ω)) (Ioc 0 T) nnvolume :=
    integrableOn_mul_continuous_of_sq hφ_meas hφ_sq (continuous_const.sub hSc)
  have hgt₀ : IntegrableOn (fun t ↦ φ t ω * (S t₀ ω - S t ω)) (Ioc 0 t₀) nnvolume :=
    integrableOn_mul_continuous_of_sq
      (hφ_meas.mono_set (Ioc_subset_Ioc_right ht₀))
      (hφ_sq.mono_set (Ioc_subset_Ioc_right ht₀)) (continuous_const.sub hSc)
  have hsq_split : (∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) =
      (∫ t in Ioc 0 t₀, (φ t ω) ^ 2 ∂nnvolume) + ∫ t in Ioc t₀ T, (φ t ω) ^ 2 ∂nnvolume := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hφ_sq.mono_set (Ioc_subset_Ioc_right ht₀))
      (hφ_sq.mono_set (Ioc_subset_Ioc_left bot_le))
  have hg_split : (∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume) =
      (∫ t in Ioc 0 t₀, φ t ω * (S T ω - S t ω) ∂nnvolume) +
        ∫ t in Ioc t₀ T, φ t ω * (S T ω - S t ω) ∂nnvolume := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hgT.mono_set (Ioc_subset_Ioc_right ht₀))
      (hgT.mono_set (Ioc_subset_Ioc_left bot_le))
  have hg_diff : (∫ t in Ioc 0 t₀, φ t ω * (S T ω - S t ω) ∂nnvolume) -
      (∫ t in Ioc 0 t₀, φ t ω * (S t₀ ω - S t ω) ∂nnvolume) =
      (∫ t in Ioc 0 t₀, φ t ω ∂nnvolume) * (S T ω - S t₀ ω) := by
    rw [← integral_sub (hgT.mono_set (Ioc_subset_Ioc_right ht₀)) hgt₀,
      show (fun t : ℝ≥0 ↦ φ t ω * (S T ω - S t ω) - φ t ω * (S t₀ ω - S t ω)) =
        fun t ↦ φ t ω * (S T ω - S t₀ ω) by ext t; ring,
      integral_mul_const]
  rw [portfolioWealth_apply, portfolioWealth_apply, intervalPortfolioWealth_apply,
    sharePosition_apply, hsq_split, hg_split]
  linarith [hg_diff]

/-- Exponential utility function $u_\alpha(x) = -\exp(-\alpha x)$ with absolute risk-aversion
parameter $\alpha$. -/
def expUtility (α x : ℝ) : ℝ := -Real.exp (-α * x)

/-- Function-level unfolding lemma for `expUtility`. -/
theorem expUtility_def (α : ℝ) : expUtility α = fun x ↦ -Real.exp (-α * x) := rfl

/-- Pointwise evaluation formula for `expUtility`. -/
@[simp, grind =]
theorem expUtility_apply (α x : ℝ) : expUtility α x = -Real.exp (-α * x) := rfl

/-- Expected exponential utility $\mathbb{E}_P[-\exp(-\alpha V(\omega))]$ of a random wealth
$V : \Omega \to \mathbb{R}$. -/
def expectedExpUtility (P : Measure Ω) (α : ℝ) (V : Ω → ℝ) : ℝ :=
  ∫ ω, expUtility α (V ω) ∂P

/-- Function-level unfolding lemma for `expectedExpUtility`. -/
theorem expectedExpUtility_def (P : Measure Ω) (α : ℝ) :
    expectedExpUtility P α = fun V ↦ ∫ ω, expUtility α (V ω) ∂P := rfl

/-- Pointwise evaluation formula for `expectedExpUtility`. -/
@[simp, grind =]
theorem expectedExpUtility_apply (P : Measure Ω) (α : ℝ) (V : Ω → ℝ) :
    expectedExpUtility P α V = ∫ ω, expUtility α (V ω) ∂P := rfl

/-- Risk-aversion scaling identity for terminal wealth: for $\alpha \ne 0$,
$\alpha V_T^{\Phi_0, \phi}(\delta) = V_T^{\alpha\Phi_0, \alpha\phi}(\alpha\delta)$. -/
theorem alpha_mul_portfolioWealth {α : ℝ} (hα : α ≠ 0) (δ Φ₀ : ℝ)
    (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    α * portfolioWealth δ Φ₀ S φ T ω =
      portfolioWealth (α * δ) (α * Φ₀) S (fun t ω' ↦ α * φ t ω') T ω := by
  simp only [portfolioWealth_apply]
  have h1 : (∫ t in Ioc 0 T, α * φ t ω * (S T ω - S t ω) ∂nnvolume) =
      α * ∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume := by
    rw [show (fun t : ℝ≥0 ↦ α * φ t ω * (S T ω - S t ω)) =
        fun t ↦ α * (φ t ω * (S T ω - S t ω)) by ext t; ring, integral_const_mul]
  have h2 : (∫ t in Ioc 0 T, (α * φ t ω) ^ 2 ∂nnvolume) =
      α ^ 2 * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume := by
    rw [show (fun t : ℝ≥0 ↦ (α * φ t ω) ^ 2) = fun t ↦ α ^ 2 * (φ t ω) ^ 2 by ext t; ring,
      integral_const_mul]
  have h3 : (1 / (2 * (α * δ))) * (α ^ 2 * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) =
      α * ((1 / (2 * δ)) * ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) := by
    by_cases hδ : δ = 0
    · simp [hδ]
    · field_simp [hα, hδ]
  rw [h1, h2, h3]
  ring

/-- Risk-aversion normalization for exponential utility: for $\alpha \ne 0$,
$u_\alpha(V_T^{\Phi_0, \phi}(\delta)) = u_1(V_T^{\alpha\Phi_0, \alpha\phi}(\alpha\delta))$. -/
theorem expUtility_portfolioWealth_eq_one {α : ℝ} (hα : α ≠ 0) (δ Φ₀ : ℝ)
    (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    expUtility α (portfolioWealth δ Φ₀ S φ T ω) =
      expUtility 1 (portfolioWealth (α * δ) (α * Φ₀) S (fun t ω' ↦ α * φ t ω') T ω) := by
  simp only [expUtility_apply, ← alpha_mul_portfolioWealth hα]
  congr 2; ring

/-- Expected exponential utility normalization reducing general $\alpha \ne 0$ to $\alpha = 1$. -/
theorem expectedExpUtility_portfolioWealth_eq_one {P : Measure Ω} {α : ℝ} (hα : α ≠ 0)
    (δ Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    expectedExpUtility P α (fun ω ↦ portfolioWealth δ Φ₀ S φ T ω) =
      expectedExpUtility P 1
        (fun ω ↦ portfolioWealth (α * δ) (α * Φ₀) S (fun t ω' ↦ α * φ t ω') T ω) := by
  simp_rw [expectedExpUtility_apply, expUtility_portfolioWealth_eq_one hα]

/-- Rescaled Brownian motion $\hat{W}_t(\omega) = \frac{1}{\sqrt{\kappa}} W_{\kappa t}(\omega)$
associated with mean-reversion rate $\kappa : \mathbb{R}_{\ge 0}$. -/
def rescaledBrownian (κ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt (κ : ℝ))⁻¹ * W (κ * t) ω

/-- Function-level unfolding lemma for `rescaledBrownian`. -/
theorem rescaledBrownian_def (κ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) :
    rescaledBrownian κ W = fun t ω ↦ (Real.sqrt (κ : ℝ))⁻¹ * W (κ * t) ω := rfl

/-- Pointwise evaluation formula for `rescaledBrownian`. -/
@[simp, grind =]
theorem rescaledBrownian_apply (κ : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rescaledBrownian κ W t ω = (Real.sqrt (κ : ℝ))⁻¹ * W (κ * t) ω := rfl

/-- For $\kappa > 0$, `rescaledBrownian κ W` is a standard continuous Brownian motion under $P$
whenever $W$ is. -/
theorem isBrownianReal_rescaledBrownian {P : Measure Ω} {κ : ℝ≥0} (hκ : 0 < κ)
    {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal W P) :
    IsBrownianReal (rescaledBrownian κ W) P where
  toIsPreBrownianReal := by
    rw [rescaledBrownian_def]
    exact hB.toIsPreBrownianReal.smul hκ.ne'
  cont := hB.cont.mono fun ω hω ↦ by
    change Continuous fun t : ℝ≥0 ↦ (Real.sqrt (κ : ℝ))⁻¹ * W (κ * t) ω
    exact continuous_const.mul (hω.comp (continuous_const.mul continuous_id))

/-- Rescaled Ornstein–Uhlenbeck risky asset
$Y_t(\omega) = \frac{\sigma}{\sqrt{\kappa}} S_{\kappa t}(\omega)$ for general mean-reversion rate
$\kappa$ and volatility $\sigma$. -/
def rescaledOUStock (κ : ℝ≥0) (σ : ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (σ / Real.sqrt (κ : ℝ)) * S (κ * t) ω

/-- Function-level unfolding lemma for `rescaledOUStock`. -/
theorem rescaledOUStock_def (κ : ℝ≥0) (σ : ℝ) (S : ℝ≥0 → Ω → ℝ) :
    rescaledOUStock κ σ S = fun t ω ↦ (σ / Real.sqrt (κ : ℝ)) * S (κ * t) ω := rfl

/-- Pointwise evaluation formula for `rescaledOUStock`. -/
@[simp, grind =]
theorem rescaledOUStock_apply (κ : ℝ≥0) (σ : ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rescaledOUStock κ σ S t ω = (σ / Real.sqrt (κ : ℝ)) * S (κ * t) ω := rfl

/-- Rescaled trading rate
$\hat{\phi}_t(\omega) = \frac{\kappa^{3/2}}{\sigma}\phi_{\kappa t}(\omega)$. -/
def rescaledStrategy (κ : ℝ≥0) (σ : ℝ) (φ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ) * φ (κ * t) ω

/-- Function-level unfolding lemma for `rescaledStrategy`. -/
theorem rescaledStrategy_def (κ : ℝ≥0) (σ : ℝ) (φ : ℝ≥0 → Ω → ℝ) :
    rescaledStrategy κ σ φ = fun t ω ↦ ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ) * φ (κ * t) ω := rfl

/-- Pointwise evaluation formula for `rescaledStrategy`. -/
@[simp, grind =]
theorem rescaledStrategy_apply (κ : ℝ≥0) (σ : ℝ) (φ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rescaledStrategy κ σ φ t ω = ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ) * φ (κ * t) ω := rfl

private lemma setIntegral_Ioc_nnvolume_comp_mul {κ : ℝ≥0} (hκ : 0 < κ) (T : ℝ≥0) (g : ℝ≥0 → ℝ) :
    (∫ s in Ioc 0 (T / κ), g (κ * s) ∂nnvolume) =
      (κ : ℝ)⁻¹ * ∫ u in Ioc 0 T, g u ∂nnvolume := by
  have hκR : 0 < (κ : ℝ) := NNReal.coe_pos.mpr hκ
  let fR : ℝ → ℝ := fun x ↦ g x.toNNReal
  have h1 : (∫ s in Ioc 0 (T / κ), g (κ * s) ∂nnvolume) =
      ∫ x in (0 : ℝ)..((T / κ : ℝ≥0) : ℝ), fR ((κ : ℝ) * x) := by
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral (T / κ) (fun x ↦ fR ((κ : ℝ) * x))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp [fR]
    rw [show ((κ : ℝ) * (s : ℝ)).toNNReal = κ * s by
      rw [Real.toNNReal_mul hκR.le, Real.toNNReal_coe, Real.toNNReal_coe]]
  have h2 : (∫ u in Ioc 0 T, g u ∂nnvolume) = ∫ y in (0 : ℝ)..(T : ℝ), fR y := by
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral T fR]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [fR]
  rw [h1, h2, intervalIntegral.integral_comp_mul_left (f := fR) hκR.ne', mul_zero,
    NNReal.coe_div, mul_div_cancel₀ _ hκR.ne', smul_eq_mul]

/-- General $(\kappa, \sigma)$ Ornstein–Uhlenbeck integral SDE for
$Y_t = \frac{\sigma}{\sqrt{\kappa}} S_{\kappa t}$:
$Y_t(\omega) = \frac{\sigma S_0}{\sqrt{\kappa}} + \int_{(0, t]} \kappa
\bigl(\frac{\sigma\mu}{\sqrt{\kappa}} - Y_s(\omega)\bigr)\,\mathrm{d}s
+ \sigma(\hat{W}_t(\omega) - \hat{W}_0(\omega))$. -/
theorem rescaledOUStock_eq_integral {κ : ℝ≥0} (hκ : 0 < κ) (σ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) (t : ℝ≥0) :
    rescaledOUStock κ σ (ouStockPrice μ S₀ W) t ω =
      (σ * S₀ / Real.sqrt (κ : ℝ)) +
        (∫ s in Ioc 0 t, (κ : ℝ) *
          ((σ * μ / Real.sqrt (κ : ℝ)) -
            rescaledOUStock κ σ (ouStockPrice μ S₀ W) s ω) ∂nnvolume) +
        σ * (rescaledBrownian κ W t ω - rescaledBrownian κ W 0 ω) := by
  have hκR : 0 < (κ : ℝ) := NNReal.coe_pos.mpr hκ
  have hS := ouStockPrice_eq_integral μ S₀ hWc (κ * t)
  have ht_div : κ * t / κ = t := mul_div_cancel_left₀ t hκ.ne'
  have hchg := setIntegral_Ioc_nnvolume_comp_mul hκ (κ * t)
    (fun u ↦ μ - ouStockPrice μ S₀ W u ω)
  rw [ht_div] at hchg
  have hint_scale :
      (∫ s in Ioc 0 t, (κ : ℝ) *
        ((σ * μ / Real.sqrt (κ : ℝ)) -
          rescaledOUStock κ σ (ouStockPrice μ S₀ W) s ω) ∂nnvolume) =
      ((κ : ℝ) * σ / Real.sqrt (κ : ℝ)) *
        ∫ s in Ioc 0 t, (μ - ouStockPrice μ S₀ W (κ * s) ω) ∂nnvolume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [rescaledOUStock_apply]
    field_simp [ (Real.sqrt_pos.mpr hκR).ne' ]
  rw [rescaledOUStock_apply, rescaledBrownian_apply, rescaledBrownian_apply, mul_zero,
    hint_scale, hchg, hS]
  have hsq : Real.sqrt (κ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hκR).ne'
  field_simp [hκR.ne', hsq]

/-- Exact pathwise portfolio wealth invariance under $(\kappa, \sigma)$ Ornstein–Uhlenbeck
parameter rescaling: with $\hat{\Phi}_0 = \frac{\Phi_0\sqrt{\kappa}}{\sigma}$,
$\hat{T} = \frac{T}{\kappa}$, $\hat{\delta} = \frac{\kappa^2 \delta}{\sigma^2}$, and
$\hat{\phi}_t = \frac{\kappa^{3/2}}{\sigma}\phi_{\kappa t}$, one has
$V_T^{\Phi_0, \phi}(\delta, S) = V_{\hat{T}}^{\hat{\Phi}_0, \hat{\phi}}(\hat{\delta}, Y)$
for every path $\omega$ and every $\kappa > 0$, $\sigma \ne 0$, $\delta \ne 0$. -/
theorem portfolioWealth_eq_rescaled {κ : ℝ≥0} (hκ : 0 < κ) {σ δ : ℝ} (hσ : σ ≠ 0)
    (hδ : δ ≠ 0) (Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    portfolioWealth δ Φ₀ S φ T ω =
      portfolioWealth ((κ : ℝ) ^ 2 * δ / σ ^ 2) (Φ₀ * Real.sqrt (κ : ℝ) / σ)
        (rescaledOUStock κ σ S) (rescaledStrategy κ σ φ) (T / κ) ω := by
  have hκR : 0 < (κ : ℝ) := NNReal.coe_pos.mpr hκ
  have hsq_pos : 0 < Real.sqrt (κ : ℝ) := Real.sqrt_pos.mpr hκR
  have hsq_sq : Real.sqrt (κ : ℝ) ^ 2 = (κ : ℝ) := Real.sq_sqrt hκR.le
  have hT : κ * (T / κ) = T := mul_div_cancel₀ T hκ.ne'
  simp only [portfolioWealth_apply, rescaledOUStock_apply, rescaledStrategy_apply, mul_zero, hT]
  have hbuy : (Φ₀ * Real.sqrt (κ : ℝ) / σ) *
      (σ / Real.sqrt (κ : ℝ) * S T ω - σ / Real.sqrt (κ : ℝ) * S 0 ω) =
      Φ₀ * (S T ω - S 0 ω) := by
    field_simp [hσ, hsq_pos.ne']
  have hgain : (∫ t in Ioc 0 (T / κ),
      ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ * φ (κ * t) ω) *
        (σ / Real.sqrt (κ : ℝ) * S T ω - σ / Real.sqrt (κ : ℝ) * S (κ * t) ω) ∂nnvolume) =
      ∫ u in Ioc 0 T, φ u ω * (S T ω - S u ω) ∂nnvolume := by
    have hcongr : (∫ t in Ioc 0 (T / κ),
        ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ * φ (κ * t) ω) *
          (σ / Real.sqrt (κ : ℝ) * S T ω - σ / Real.sqrt (κ : ℝ) * S (κ * t) ω) ∂nnvolume) =
        ∫ t in Ioc 0 (T / κ), (κ : ℝ) * (φ (κ * t) ω * (S T ω - S (κ * t) ω)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        field_simp [hσ, hsq_pos.ne']
    rw [hcongr, integral_const_mul,
      setIntegral_Ioc_nnvolume_comp_mul hκ T (fun u ↦ φ u ω * (S T ω - S u ω)),
      ← mul_assoc, mul_inv_cancel₀ hκR.ne', one_mul]
  have hcost : (1 / (2 * ((κ : ℝ) ^ 2 * δ / σ ^ 2))) *
      (∫ t in Ioc 0 (T / κ), ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ * φ (κ * t) ω) ^ 2 ∂nnvolume) =
      (1 / (2 * δ)) * ∫ u in Ioc 0 T, (φ u ω) ^ 2 ∂nnvolume := by
    have hcongr : (∫ t in Ioc 0 (T / κ),
        ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ * φ (κ * t) ω) ^ 2 ∂nnvolume) =
        ∫ t in Ioc 0 (T / κ), ((κ : ℝ) ^ 3 / σ ^ 2) * (φ (κ * t) ω) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
        have : ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ * φ (κ * t) ω) ^ 2 =
            (κ : ℝ) ^ 2 * (Real.sqrt (κ : ℝ) ^ 2) / σ ^ 2 * (φ (κ * t) ω) ^ 2 := by ring
        rw [this, hsq_sq]; ring
    rw [hcongr, integral_const_mul,
      setIntegral_Ioc_nnvolume_comp_mul hκ T (fun u ↦ (φ u ω) ^ 2)]
    field_simp [hκR.ne', hσ, hδ]
  rw [hbuy, hgain, hcost]

end PortfolioAndUtility

end Papers.arxiv_2509_25472

end


