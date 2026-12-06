module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Selk, "Reweighting metric measure
   spaces and Onsager-Machlup", arXiv:2510.10591, https://arxiv.org/abs/2510.10591. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10591.ConformalMetric
public import Papers.arxiv_2510_10591.MeasureReweighting

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Joint Metric-Measure Reweighting of Onsager–Machlup Functionals

Given a geodesic metric measure space `(X, d₀, μ₀)` admitting an Onsager–Machlup functional `OM₀`
on `Z ⊆ X` and locally uniformly continuous potentials `U, V : X → ℝ`, this module proves the
joint metric-measure transformation formulas for `(X, e^{-U} d₀, e^{-V} μ₀)` in Lean with standard
axioms:

1. **Constant conformal potential**: if `U` is constant on `X`, then `OM₀ + V` is an
   Onsager–Machlup functional for `(X, e^{-U} d₀, e^{-V} μ₀)` on `Z` (unique up to an additive
   constant on `Z`).
2. **Polynomial small-ball scaling**: if `μ₀(B₀(C r, q)) / μ₀(B₀(r, q)) → C^p` as `r → 0⁺` for
   some `q ∈ Z`, `p ∈ ℝ`, and all `C > 0`, then `OM₀ - p • U + V` is an Onsager–Machlup functional
   for `(X, e^{-U} d₀, e^{-V} μ₀)` on `Z` (unique up to an additive constant on `Z`).
3. **Stretched-exponential small-ball asymptotics**: if `r^α log μ₀(B₀(r, q)) → -C` as `r → 0⁺`
   for some `q ∈ Z`, `C > 0`, and `α > 0`, then for any `x, y ∈ Z` the conformal small-ball ratio
   `(e^{-V} μ₀)(B(r, x)) / (e^{-V} μ₀)(B(r, y))` tends to `0` when `U x < U y` and to `∞` when
   `U y < U x`. Consequently, whenever `U` is nonconstant on `Z` (in particular whenever `Z` is
   dense in `X` and `U` is nonconstant on `X`), no Onsager–Machlup functional exists on `Z`.

## Main declarations

* `Papers.arxiv_2510_10591.isOnsagerMachlupOn_reweightMeasure`: fixed-metric measure reweighting
  `OM = OM₀ + V` for locally uniformly continuous `V`.
* `Papers.arxiv_2510_10591.HasPowerSmallBallAt`, `Papers.arxiv_2510_10591.HasExpSmallBallAt`:
  polynomial (`C^p`) and stretched-exponential (`r^α log μ₀(B₀(r, q)) → -C`) small-ball predicates,
  with invariance across `Z` and under exponential measure reweighting, plus Euclidean instances.
* `Papers.arxiv_2510_10591.isOnsagerMachlupWith_conformal_of_const`: joint reweighting theorem
  for constant conformal potential `U`.
* `Papers.arxiv_2510_10591.isOnsagerMachlupWith_conformal_of_powerSmallBall`: joint reweighting
  formula `OM = OM₀ - p • U + V` under polynomial small-ball scaling.
* `Papers.arxiv_2510_10591.tendsto_conformalBall_real_ratio_zero_of_expSmallBall`,
  `Papers.arxiv_2510_10591.tendsto_conformalBall_real_ratio_atTop_of_expSmallBall`: directional
  `0` and `∞` conformal small-ball ratio limits under stretched-exponential small-ball asymptotics.
* `Papers.arxiv_2510_10591.conformal_ball_ratio_zero_or_atTop_of_expSmallBall`,
  `Papers.arxiv_2510_10591.conformal_not_onsagerMachlup_of_expSmallBall`, and
  `Papers.arxiv_2510_10591.conformal_not_onsagerMachlup_of_expSmallBall_of_dense`: divergence of
  conformal small-ball ratios and non-existence of an Onsager–Machlup functional when `U` is
  nonconstant on `Z` (or nonconstant on `X` with `Z` dense).

## Source correspondence

* Fixed-metric measure reweighting (Theorem 1.2, `main.tex`, lines 42–44):
  `isOnsagerMachlupOn_reweightMeasure`, `isOnsagerMachlupOn_reweightMeasure_iff`.
* Small-ball scaling hypotheses (Eq. (2), Eq. (3), and
  Euclidean remark, `main.tex`, lines 50–67, 82–96, 112–126): `HasPowerSmallBallAt`,
  `HasExpSmallBallAt`, `hasPowerSmallBallAt_euclidean_volume`,
  `hasPowerSmallBallAt_euclidean_reweight`.
* Main joint reweighting theorem (Theorem 1.3 (a)–(c) and Section 2 proof, `main.tex`,
  lines 46–64, 77–147): `isOnsagerMachlupWith_conformal_of_const`,
  `isOnsagerMachlupWith_conformal_of_powerSmallBall`,
  `conformal_ball_ratio_zero_or_atTop_of_expSmallBall`,
  `conformal_not_onsagerMachlup_of_expSmallBall`,
  `conformal_not_onsagerMachlup_of_expSmallBall_of_dense`.

## Formalization Notes

In `arXiv:2510.10591v1`, Theorem 1.3 part (c) (`main.tex`, lines 59–63 and 128–144) assumes
`U` is nonconstant on `X` rather than on `Z` (if `U` is constant on `Z`, e.g. when `Z = {q}`, the
Onsager–Machlup functional remains defined on `Z`), and lines 128 and 140–143 invert the sign in
comparing `(e^{U(y) - ω(R)})^{-α}` with `(e^{U(x) + ω(R)})^{-α}`: the conformal ball ratio
`μ(B(r, x)) / μ(B(r, y))` converges to `0` when `U(x) < U(y)` and to `∞` when `U(y) < U(x)`. Both
the sharp `U`-nonconstant-on-`Z` formulation and the dense-`Z` specialization are proved below; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_10591

open Filter Topology MeasureTheory Set
open scoped ENNReal

/-! ### Fixed-metric measure reweighting with `IsLocallyUniformContinuous` -/

/-- If `(X, d, μ₀)` admits an Onsager–Machlup functional `OM₀` on `Z` and `V : X → ℝ` is locally
uniformly continuous, then `OM₀ + V` is an Onsager–Machlup functional for the exponentially
reweighted measure `e^{-V} μ₀` on `Z`. -/
theorem isOnsagerMachlupOn_reweightMeasure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ V : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) (hV : IsLocallyUniformContinuous V) :
    IsOnsagerMachlupOn (reweightMeasure μ₀ V) Z (OM₀ + V) :=
  fixed_metric_onsagerMachlup hOM₀ ((isLocallyUniformContinuous_def V).1 hV)

/-- Uniqueness up to an additive constant for fixed-metric exponential measure reweighting: under
the hypotheses of `isOnsagerMachlupOn_reweightMeasure`, a function `OM` is an Onsager–Machlup
functional for `e^{-V} μ₀` on `Z` if and only if `OM` agrees with `OM₀ + V + C` on `Z` for some
real constant `C`. -/
theorem isOnsagerMachlupOn_reweightMeasure_iff
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ V OM : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) (hV : IsLocallyUniformContinuous V) :
    IsOnsagerMachlupOn (reweightMeasure μ₀ V) Z OM ↔
      ∃ C : ℝ, ∀ z ∈ Z, OM z = OM₀ z + V z + C :=
  (isOnsagerMachlupOn_reweightMeasure hOM₀ hV).iff_exists_eq_add_const

/-! ### Polynomial and stretched-exponential small-ball predicates -/

/-- Polynomial small-ball scaling of exponent `p ∈ ℝ` at a point `q ∈ X`: for every `C > 0`, the
ball-measure ratio `μ₀(B(C r, q)) / μ₀(B(r, q))` converges to `C ^ p` as `r → 0⁺`. -/
@[nolint defsWithUnderscore]
def HasPowerSmallBallAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (q : X) (p : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C →
    Filter.Tendsto (fun r ↦ μ₀.real (Metric.ball q (C * r)) / μ₀.real (Metric.ball q r))
      (𝓝[>] (0 : ℝ)) (𝓝 (C ^ p))

/-- Unfolding characterization of `HasPowerSmallBallAt`. -/
theorem hasPowerSmallBallAt_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (q : X) (p : ℝ) :
    HasPowerSmallBallAt μ₀ q p ↔
      ∀ C : ℝ, 0 < C →
        Filter.Tendsto (fun r ↦ μ₀.real (Metric.ball q (C * r)) / μ₀.real (Metric.ball q r))
          (𝓝[>] (0 : ℝ)) (𝓝 (C ^ p)) :=
  Iff.rfl

/-- If `(X, d, μ₀)` admits an Onsager–Machlup functional on `Z`, polynomial small-ball scaling of
exponent `p` transfers from any point `q ∈ Z` to every point `z ∈ Z`. -/
theorem HasPowerSmallBallAt.of_mem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ : X → ℝ} {q z : X} {p : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) (hq : q ∈ Z) (hz : z ∈ Z)
    (hscale : HasPowerSmallBallAt μ₀ q p) :
    HasPowerSmallBallAt μ₀ z p :=
  fun C hC ↦ hOM₀.tendsto_ball_scaling_of_mem hq hz hC (hscale C hC)

/-- Polynomial small-ball scaling of exponent `p` at `x` is preserved under exponential measure
reweighting `e^{-V} μ₀` whenever `V` is continuous at `x` and small balls at `x` have positive
measure. -/
theorem HasPowerSmallBallAt.reweightMeasure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {p : ℝ}
    (hV : ContinuousAt V x) (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ₀.real (Metric.ball x r))
    (hscale : HasPowerSmallBallAt μ₀ x p) :
    HasPowerSmallBallAt (reweightMeasure μ₀ V) x p :=
  fun C hC ↦ tendsto_reweightMeasure_ball_scaling_of_continuousAt hV hC hpos (hscale C hC)

/-- Lebesgue volume on `EuclideanSpace ℝ (Fin n)` satisfies polynomial small-ball scaling of
exponent `(n : ℝ)` at every point `x` and in every dimension `n : ℕ`. -/
theorem hasPowerSmallBallAt_euclidean_volume (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasPowerSmallBallAt
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) x (n : ℝ) :=
  fun _ hC ↦ tendsto_euclidean_volume_ball_ratio n x hC

/-- For any continuous potential `f : EuclideanSpace ℝ (Fin n) → ℝ`, the exponentially weighted
Lebesgue measure `e^{-f} λ` satisfies polynomial small-ball scaling of exponent `(n : ℝ)` at every
point `x` and in every dimension `n : ℕ`. -/
theorem hasPowerSmallBallAt_euclidean_reweight {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (x : EuclideanSpace ℝ (Fin n)) :
    HasPowerSmallBallAt (reweightMeasure MeasureTheory.volume f) x (n : ℝ) :=
  (hasPowerSmallBallAt_euclidean_volume n x).reweightMeasure hf.continuousAt
    ((isOnsagerMachlupOn_euclidean_volume n).eventually_ball_real_pos (Set.mem_univ x))

/-- Stretched-exponential small-ball logarithmic asymptotic at `q ∈ X` with parameters `α, C ∈ ℝ`:
`r ^ α * log (μ₀.real (B(r, q))) → -C` as `r → 0⁺`. -/
@[nolint defsWithUnderscore]
def HasExpSmallBallAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (q : X) (α C : ℝ) : Prop :=
  Filter.Tendsto (fun r ↦ r ^ α * Real.log (μ₀.real (Metric.ball q r)))
    (𝓝[>] (0 : ℝ)) (𝓝 (-C))

/-- Unfolding characterization of `HasExpSmallBallAt`. -/
theorem hasExpSmallBallAt_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (q : X) (α C : ℝ) :
    HasExpSmallBallAt μ₀ q α C ↔
      Filter.Tendsto (fun r ↦ r ^ α * Real.log (μ₀.real (Metric.ball q r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-C)) :=
  Iff.rfl

/-- If `(X, d, μ₀)` admits an Onsager–Machlup functional on `Z` and `α > 0`, stretched-exponential
small-ball asymptotics transfer from any point `q ∈ Z` to every point `z ∈ Z`. -/
theorem HasExpSmallBallAt.of_mem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ : X → ℝ} {q z : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) (hq : q ∈ Z) (hz : z ∈ Z) (hα : 0 < α)
    (hest : HasExpSmallBallAt μ₀ q α C) :
    HasExpSmallBallAt μ₀ z α C :=
  hOM₀.tendsto_rpow_mul_log_ball_of_mem hq hz hα hest

/-- Stretched-exponential small-ball asymptotics (with `α > 0`) at `q` are preserved under
exponential measure reweighting `e^{-V} μ₀` whenever `V` is continuous at `q` and small balls at
`q` have positive measure. -/
theorem HasExpSmallBallAt.reweightMeasure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {q : X} {α C : ℝ}
    (hV : ContinuousAt V q) (hα : 0 < α)
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ₀.real (Metric.ball q r))
    (hest : HasExpSmallBallAt μ₀ q α C) :
    HasExpSmallBallAt (reweightMeasure μ₀ V) q α C :=
  tendsto_rpow_mul_log_reweightMeasure_ball_of_continuousAt hV hα hpos hest

/-! ### Private small-ball helpers for conformal metrics -/

/-- Positive rescaling `r ↦ c * r` maps `𝓝[>] 0` into `𝓝[>] 0`. -/
private theorem tendsto_const_mul_nhdsGT_zero' {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ c * r) := continuous_const.mul continuous_id'
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hc hr

/-- Eventual positivity and finiteness of `μ (conformalBall U z r)` together with real-measure
sandwich bounds against ambient balls of radii `e^{U z ± δ} * r`. -/
private theorem eventually_conformalBall_real_bounds
    {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM U : X → ℝ}
    (hOM : IsOnsagerMachlupOn μ Z OM) (hU : Continuous U) {z : X} (hz : z ∈ Z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < μ.real (Metric.ball z (Real.exp (U z - δ) * r)) ∧
      μ.real (Metric.ball z (Real.exp (U z - δ) * r)) ≤ μ.real (conformalBall U z r) ∧
      μ.real (conformalBall U z r) ≤ μ.real (Metric.ball z (Real.exp (U z + δ) * r)) ∧
      μ (conformalBall U z r) ≠ ⊤ := by
  obtain ⟨R₀, hR₀, hsand⟩ := conformalBall_subset_and_subset hU z hδ
  have hlo_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball z (Real.exp (U z - δ) * r)) :=
    (tendsto_const_mul_nhdsGT_zero' (Real.exp_pos _)).eventually (hOM.eventually_ball_real_pos hz)
  have hhi_fin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < μ (Metric.ball z (Real.exp (U z + δ) * r)) ∧
        μ (Metric.ball z (Real.exp (U z + δ) * r)) ≠ ⊤ :=
    (tendsto_const_mul_nhdsGT_zero' (Real.exp_pos _)).eventually
      (hOM.eventually_ball_pos_and_ne_top hz)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR₀), hlo_pos, hhi_fin]
    with r (hr : 0 < r) (hrR₀ : r < R₀) hlo hhi
  obtain ⟨hsub₁, hsub₂⟩ := hsand r hr hrR₀
  rw [mul_comm r (Real.exp (U z - δ))] at hsub₁
  rw [mul_comm r (Real.exp (U z + δ))] at hsub₂
  have hconf_fin : μ (conformalBall U z r) ≠ ⊤ :=
    ne_top_of_le_ne_top hhi.2 (measure_mono hsub₂)
  exact ⟨hlo, measureReal_mono hsub₁ hconf_fin, measureReal_mono hsub₂ hhi.2, hconf_fin⟩

/-- At any `z ∈ Z`, conformal balls around `z` eventually have strictly positive real measure and
strictly positive, finite `ℝ≥0∞`-measure. -/
private theorem eventually_conformalBall_pos_and_ne_top
    {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM U : X → ℝ}
    (hOM : IsOnsagerMachlupOn μ Z OM) (hU : Continuous U) {z : X} (hz : z ∈ Z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < μ.real (conformalBall U z r) ∧
      0 < μ (conformalBall U z r) ∧
      μ (conformalBall U z r) ≠ ⊤ := by
  filter_upwards [eventually_conformalBall_real_bounds hOM hU hz zero_lt_one] with r hr
  have hreal_pos : 0 < μ.real (conformalBall U z r) := lt_of_lt_of_le hr.1 hr.2.1
  have hne : (μ (conformalBall U z r)).toReal ≠ 0 := hreal_pos.ne'
  rw [ENNReal.toReal_ne_zero] at hne
  exact ⟨hreal_pos, pos_iff_ne_zero.mpr hne.1, hr.2.2.2⟩

/-! ### Main Reweighting Theorem — Part (a): Constant conformal potential -/

/-- Characterization of `IsOnsagerMachlupWith (conformalMetricSpace hU)` directly in terms of
`conformalBall U` small-ball measure ratios. -/
theorem isOnsagerMachlupWith_conformalMetricSpace_iff
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z : Set X} {U OM : X → ℝ} (hU : Continuous U) :
    IsOnsagerMachlupWith (conformalMetricSpace hU) μ Z OM ↔
      ∀ x ∈ Z, ∀ y ∈ Z,
        Filter.Tendsto
          (fun r ↦ μ.real (conformalBall U x r) / μ.real (conformalBall U y r))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (OM y - OM x))) := by
  rw [isOnsagerMachlupWith_def,
    @isOnsagerMachlupOn_def X (conformalMetricSpace hU).toPseudoMetricSpace _ μ Z OM]
  simp only [conformalMetricSpace_ball]

/-- **Joint metric-measure reweighting for constant conformal potential.** If `(X, d₀, μ₀)` is a
geodesic metric measure space with Onsager–Machlup functional `OM₀` on `Z`, `U, V : X → ℝ` are
locally uniformly continuous, and `U` takes a single constant value across `X`, then `OM₀ + V` is
an Onsager–Machlup functional for `(X, e^{-U} d₀, e^{-V} μ₀)` on `Z`. -/
theorem isOnsagerMachlupWith_conformal_of_const
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hU_const : ∀ x y : X, U x = U y) :
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
      (reweightMeasure μ₀ V) Z (OM₀ + V) := by
  rw [isOnsagerMachlupWith_conformalMetricSpace_iff]
  intro x hx y hy
  have hU_eq : U = Function.const X (U x) := funext fun z ↦ hU_const z x
  have hOM := isOnsagerMachlupOn_reweightMeasure hOM₀ hV
  have hlim := hOM.tendsto_comp_mul_pos hx hy (Real.exp_pos (U x))
  refine hlim.congr fun r ↦ ?_
  rw [hU_eq, conformalBall_const, conformalBall_const]
  simp only [Function.const_apply, mul_comm r (Real.exp (U x))]

/-- Variant of `isOnsagerMachlupWith_conformal_of_const` phrased with `∃ c : ℝ, U = const X c`. -/
theorem isOnsagerMachlupWith_conformal_of_exists_const
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hU_const : ∃ c : ℝ, U = Function.const X c) :
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
      (reweightMeasure μ₀ V) Z (OM₀ + V) := by
  obtain ⟨c, rfl⟩ := hU_const
  exact isOnsagerMachlupWith_conformal_of_const hOM₀ hU hV fun _ _ ↦ rfl

/-- Additive-constant uniqueness characterization for joint reweighting under a constant conformal
potential `U`: `OM` is an Onsager–Machlup functional for `(X, e^{-U} d₀, e^{-V} μ₀)` on `Z` if and
only if `OM` agrees with `OM₀ + V + C` on `Z` for some `C : ℝ`. -/
theorem isOnsagerMachlupWith_conformal_of_const_iff
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V OM : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hU_const : ∀ x y : X, U x = U y) :
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
        (reweightMeasure μ₀ V) Z OM ↔
      ∃ C : ℝ, ∀ z ∈ Z, OM z = OM₀ z + V z + C :=
  (isOnsagerMachlupWith_conformal_of_const hOM₀ hU hV hU_const).iff_exists_eq_add_const

/-! ### Main Reweighting Theorem — Part (b): Polynomial small-ball scaling -/

/-- **Joint metric-measure reweighting under polynomial small-ball scaling.** Let `(X, d₀, μ₀)` be
a geodesic metric measure space admitting an Onsager–Machlup functional `OM₀` on `Z`, let
`U, V : X → ℝ` be locally uniformly continuous, and suppose `μ₀` satisfies polynomial small-ball
scaling of exponent `p ∈ ℝ` at some `q ∈ Z`. Then `OM₀ - p • U + V` is an Onsager–Machlup
functional for `(X, e^{-U} d₀, e^{-V} μ₀)` on `Z`. -/
theorem isOnsagerMachlupWith_conformal_of_powerSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {p : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hscale : HasPowerSmallBallAt μ₀ q p) :
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
      (reweightMeasure μ₀ V) Z (OM₀ - p • U + V) := by
  let μ := reweightMeasure μ₀ V
  have hOM : IsOnsagerMachlupOn μ Z (OM₀ + V) := isOnsagerMachlupOn_reweightMeasure hOM₀ hV
  have hscale_μ : ∀ z ∈ Z, HasPowerSmallBallAt μ z p := fun z hz ↦
    (hscale.of_mem hOM₀ hq hz).reweightMeasure hV.continuous.continuousAt
      (hOM₀.eventually_ball_real_pos hz)
  rw [isOnsagerMachlupWith_conformalMetricSpace_iff]
  intro x hx y hy
  let L := Real.exp ((OM₀ - p • U + V) y - (OM₀ - p • U + V) x)
  have hratio_bounds : ∀ δ > 0,
      Filter.Tendsto
        (fun r ↦ μ.real (Metric.ball x (Real.exp (U x - δ) * r)) /
          μ.real (Metric.ball y (Real.exp (U y + δ) * r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (L * Real.exp (-2 * p * δ))) ∧
      Filter.Tendsto
        (fun r ↦ μ.real (Metric.ball x (Real.exp (U x + δ) * r)) /
          μ.real (Metric.ball y (Real.exp (U y - δ) * r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (L * Real.exp (2 * p * δ))) := by
    intro δ hδ
    have hx_lo := hscale_μ x hx (Real.exp (U x - δ)) (Real.exp_pos _)
    have hx_hi := hscale_μ x hx (Real.exp (U x + δ)) (Real.exp_pos _)
    have hy_lo := (hscale_μ y hy (Real.exp (U y - δ)) (Real.exp_pos _)).inv₀
      (Real.rpow_pos_of_pos (Real.exp_pos _) p).ne'
    have hy_hi := (hscale_μ y hy (Real.exp (U y + δ)) (Real.exp_pos _)).inv₀
      (Real.rpow_pos_of_pos (Real.exp_pos _) p).ne'
    have hxy_om := (isOnsagerMachlupOn_def _ _ _).1 hOM x hx y hy
    have hprod_lo := (hx_lo.mul hy_hi).mul hxy_om
    have hprod_hi := (hx_hi.mul hy_lo).mul hxy_om
    have hlim_lo :
        Real.exp (U x - δ) ^ p * (Real.exp (U y + δ) ^ p)⁻¹ *
            Real.exp ((OM₀ + V) y - (OM₀ + V) x) =
          L * Real.exp (-2 * p * δ) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      dsimp only [L]
      rw [← Real.exp_add]
      congr 1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hlim_hi :
        Real.exp (U x + δ) ^ p * (Real.exp (U y - δ) ^ p)⁻¹ *
            Real.exp ((OM₀ + V) y - (OM₀ + V) x) =
          L * Real.exp (2 * p * δ) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      dsimp only [L]
      rw [← Real.exp_add]
      congr 1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlim_lo] at hprod_lo
    rw [hlim_hi] at hprod_hi
    have hx_pos := hOM.eventually_ball_real_pos hx
    have hy_pos := hOM.eventually_ball_real_pos hy
    have hy_lo_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < μ.real (Metric.ball y (Real.exp (U y - δ) * r)) :=
      (tendsto_const_mul_nhdsGT_zero' (Real.exp_pos _)).eventually hy_pos
    have hy_hi_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < μ.real (Metric.ball y (Real.exp (U y + δ) * r)) :=
      (tendsto_const_mul_nhdsGT_zero' (Real.exp_pos _)).eventually hy_pos
    refine ⟨hprod_lo.congr' ?_, hprod_hi.congr' ?_⟩
    · filter_upwards [hx_pos, hy_pos, hy_hi_pos] with r hxr hyr hyhi
      have h1 : μ.real (Metric.ball x r) ≠ 0 := hxr.ne'
      have h2 : μ.real (Metric.ball y r) ≠ 0 := hyr.ne'
      have h3 : μ.real (Metric.ball y (Real.exp (U y + δ) * r)) ≠ 0 := hyhi.ne'
      field_simp
    · filter_upwards [hx_pos, hy_pos, hy_lo_pos] with r hxr hyr hylo
      have h1 : μ.real (Metric.ball x r) ≠ 0 := hxr.ne'
      have h2 : μ.real (Metric.ball y r) ≠ 0 := hyr.ne'
      have h3 : μ.real (Metric.ball y (Real.exp (U y - δ) * r)) ≠ 0 := hylo.ne'
      field_simp
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcont : Continuous (fun δ : ℝ ↦ L * Real.exp (-2 * p * δ)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
    obtain ⟨δ₀, hδ₀, hclose⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (L - a) (sub_pos.mpr ha)
    let δ := δ₀ / 2
    have hδ : 0 < δ := half_pos hδ₀
    have hd : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact half_lt_self hδ₀
    have hdist := hclose hd
    rw [Real.dist_eq, mul_zero, Real.exp_zero, mul_one] at hdist
    have ha_lt : a < L * Real.exp (-2 * p * δ) := by linarith [(abs_lt.mp hdist).1]
    have hev_lim := (hratio_bounds δ hδ).1.eventually (Ioi_mem_nhds ha_lt)
    filter_upwards [hev_lim, eventually_conformalBall_real_bounds hOM hU.continuous hx hδ,
      eventually_conformalBall_real_bounds hOM hU.continuous hy hδ] with r hr_gt hxb hyb
    have hy_conf_pos : 0 < μ.real (conformalBall U y r) := lt_of_lt_of_le hyb.1 hyb.2.1
    exact lt_of_lt_of_le hr_gt (div_le_div₀ measureReal_nonneg hxb.2.1 hy_conf_pos hyb.2.2.1)
  · have hcont : Continuous (fun δ : ℝ ↦ L * Real.exp (2 * p * δ)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
    obtain ⟨δ₀, hδ₀, hclose⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (b - L) (sub_pos.mpr hb)
    let δ := δ₀ / 2
    have hδ : 0 < δ := half_pos hδ₀
    have hd : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact half_lt_self hδ₀
    have hdist := hclose hd
    rw [Real.dist_eq, mul_zero, Real.exp_zero, mul_one] at hdist
    have hb_gt : L * Real.exp (2 * p * δ) < b := by linarith [(abs_lt.mp hdist).2]
    have hev_lim := (hratio_bounds δ hδ).2.eventually (Iio_mem_nhds hb_gt)
    filter_upwards [hev_lim, eventually_conformalBall_real_bounds hOM hU.continuous hx hδ,
      eventually_conformalBall_real_bounds hOM hU.continuous hy hδ] with r hr_lt hxb hyb
    exact lt_of_le_of_lt (div_le_div₀ measureReal_nonneg hxb.2.2.1 hyb.1 hyb.2.1) hr_lt

/-- Additive-constant uniqueness characterization under polynomial small-ball scaling: `OM` is an
Onsager–Machlup functional for `(X, e^{-U} d₀, e^{-V} μ₀)` on `Z` if and only if `OM` agrees with
`OM₀ - p • U + V + C` on `Z` for some real constant `C`. -/
theorem isOnsagerMachlupWith_conformal_of_powerSmallBall_iff
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V OM : X → ℝ} {q : X} {p : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hscale : HasPowerSmallBallAt μ₀ q p) :
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
        (reweightMeasure μ₀ V) Z OM ↔
      ∃ C : ℝ, ∀ z ∈ Z, OM z = OM₀ z - p * U z + V z + C :=
  (isOnsagerMachlupWith_conformal_of_powerSmallBall hOM₀ hU hV hq hscale).iff_exists_eq_add_const

/-! ### Main Reweighting Theorem — Part (c): Stretched-exponential small-ball asymptotics -/

/-- Rescaling the ball radius by `e^a` in `HasExpSmallBallAt` scales the logarithmic limit `-C` by
`e^{-α a}`. -/
private theorem HasExpSmallBallAt.tendsto_comp_exp_mul
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {z : X} {α C : ℝ}
    (hest : HasExpSmallBallAt μ z α C) (a : ℝ) :
    Filter.Tendsto
      (fun r ↦ r ^ α * Real.log (μ.real (Metric.ball z (Real.exp a * r))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-C * Real.exp (-α * a))) := by
  have hcomp := (hest.comp (tendsto_const_mul_nhdsGT_zero' (Real.exp_pos a))).const_mul
    (Real.exp (-α * a))
  have hlim_eq : Real.exp (-α * a) * (-C) = -C * Real.exp (-α * a) := by ring
  rw [hlim_eq] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow (Real.exp_nonneg a) hr.le, ← Real.exp_mul]
  calc
    Real.exp (-α * a) * (Real.exp (a * α) * r ^ α *
        Real.log (μ.real (Metric.ball z (Real.exp a * r))))
      = (Real.exp (-α * a) * Real.exp (a * α)) *
          (r ^ α * Real.log (μ.real (Metric.ball z (Real.exp a * r)))) := by ring
    _ = r ^ α * Real.log (μ.real (Metric.ball z (Real.exp a * r))) := by
          rw [← Real.exp_add]
          ring_nf
          simp

/-- **Sharp directional limit (`0`) under stretched-exponential small-ball asymptotics.** If
`(X, d₀, μ₀)` is a geodesic metric measure space with Onsager–Machlup functional `OM₀` on `Z`,
`U, V : X → ℝ` are locally uniformly continuous, and `HasExpSmallBallAt μ₀ q α C` holds at some
`q ∈ Z` with `C > 0` and `α > 0`, then for any `x, y ∈ Z` with `U x < U y`, the conformal
small-ball measure ratio `(e^{-V} μ₀).real (B(r, x)) / (e^{-V} μ₀).real (B(r, y))` tends to `0`
as `r → 0⁺`. -/
theorem tendsto_conformalBall_real_ratio_zero_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (hxy : U x < U y) :
    Filter.Tendsto
      (fun r ↦ (reweightMeasure μ₀ V).real (conformalBall U x r) /
        (reweightMeasure μ₀ V).real (conformalBall U y r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := reweightMeasure μ₀ V
  have hOM : IsOnsagerMachlupOn μ Z (OM₀ + V) := isOnsagerMachlupOn_reweightMeasure hOM₀ hV
  have hest_x : HasExpSmallBallAt μ x α C :=
    (hest.of_mem hOM₀ hq hx hα).reweightMeasure hV.continuous.continuousAt hα
      (hOM₀.eventually_ball_real_pos hx)
  have hest_y : HasExpSmallBallAt μ y α C :=
    (hest.of_mem hOM₀ hq hy hα).reweightMeasure hV.continuous.continuousAt hα
      (hOM₀.eventually_ball_real_pos hy)
  let δ := (U y - U x) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsep : U x + δ < U y - δ := by dsimp [δ]; linarith
  have hdiff_lim := (hest_x.tendsto_comp_exp_mul (U x + δ)).sub
    (hest_y.tendsto_comp_exp_mul (U y - δ))
  let L_diff := -C * Real.exp (-α * (U x + δ)) - -C * Real.exp (-α * (U y - δ))
  have hL_neg : L_diff < 0 := by
    have hexp_lt : Real.exp (-α * (U y - δ)) < Real.exp (-α * (U x + δ)) := by
      apply Real.exp_lt_exp.mpr
      have hmul := mul_lt_mul_of_pos_left hsep hα
      linarith
    have hrewrite : L_diff = C * (Real.exp (-α * (U y - δ)) - Real.exp (-α * (U x + δ))) := by
      dsimp [L_diff]; ring
    rw [hrewrite]
    exact mul_neg_of_pos_of_neg hC (sub_neg.mpr hexp_lt)
  let η := -L_diff / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hL_lt : L_diff < -η := by dsimp [η]; linarith
  have hev_diff := hdiff_lim.eventually (Iio_mem_nhds hL_lt)
  have hrpow_gt : Filter.Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ r ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
      simpa [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact Real.rpow_pos_of_pos hr α
  have hexp_zero : Filter.Tendsto (fun r : ℝ ↦ Real.exp (-(η * (r ^ α)⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_inv_nhdsGT_zero.comp hrpow_gt).const_mul_atTop hη))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · exact Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
  · filter_upwards [self_mem_nhdsWithin, hev_diff,
      eventually_conformalBall_real_bounds hOM hU.continuous hx hδ,
      eventually_conformalBall_real_bounds hOM hU.continuous hy hδ] with r (hr : 0 < r) hlt hxb hyb
    have hx_conf_pos : 0 < μ.real (conformalBall U x r) := lt_of_lt_of_le hxb.1 hxb.2.1
    have hy_conf_pos : 0 < μ.real (conformalBall U y r) := lt_of_lt_of_le hyb.1 hyb.2.1
    have hx_hi_pos : 0 < μ.real (Metric.ball x (Real.exp (U x + δ) * r)) :=
      lt_of_lt_of_le hx_conf_pos hxb.2.2.1
    have hdiv_pos : 0 < μ.real (conformalBall U x r) / μ.real (conformalBall U y r) :=
      div_pos hx_conf_pos hy_conf_pos
    have hdiv_le :
        μ.real (conformalBall U x r) / μ.real (conformalBall U y r) ≤
          μ.real (Metric.ball x (Real.exp (U x + δ) * r)) /
            μ.real (Metric.ball y (Real.exp (U y - δ) * r)) :=
      div_le_div₀ measureReal_nonneg hxb.2.2.1 hyb.1 hyb.2.1
    have hlog_le := Real.log_le_log hdiv_pos hdiv_le
    rw [Real.log_div hx_hi_pos.ne' hyb.1.ne'] at hlog_le
    have hrpow_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    have hmul_lt :
        r ^ α * Real.log (μ.real (conformalBall U x r) / μ.real (conformalBall U y r)) < -η := by
      have hmul_le := mul_le_mul_of_nonneg_left hlog_le hrpow_pos.le
      linarith [hlt]
    have hlog_bound :
        Real.log (μ.real (conformalBall U x r) / μ.real (conformalBall U y r)) ≤
          -(η * (r ^ α)⁻¹) := by
      have hdiv :
          Real.log (μ.real (conformalBall U x r) / μ.real (conformalBall U y r)) < -η / r ^ α :=
        (lt_div_iff₀' hrpow_pos).mpr hmul_lt
      have heq : -η / r ^ α = -(η * (r ^ α)⁻¹) := by ring
      exact le_of_lt (heq ▸ hdiv)
    simpa only [Real.exp_log hdiv_pos] using Real.exp_le_exp.mpr hlog_bound

/-- `ℝ≥0∞`-valued version of `tendsto_conformalBall_real_ratio_zero_of_expSmallBall`. -/
theorem tendsto_conformalBall_ennreal_ratio_zero_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (hxy : U x < U y) :
    Filter.Tendsto
      (fun r ↦ reweightMeasure μ₀ V (conformalBall U x r) /
        reweightMeasure μ₀ V (conformalBall U y r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := reweightMeasure μ₀ V
  have hOM : IsOnsagerMachlupOn μ Z (OM₀ + V) := isOnsagerMachlupOn_reweightMeasure hOM₀ hV
  have hreal := tendsto_conformalBall_real_ratio_zero_of_expSmallBall
    hOM₀ hU hV hq hC hα hest hx hy hxy
  have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [ENNReal.ofReal_zero] at hcont
  refine hcont.congr' ?_
  filter_upwards [eventually_conformalBall_pos_and_ne_top hOM hU.continuous hx,
    eventually_conformalBall_pos_and_ne_top hOM hU.continuous hy] with r hxr hyr
  dsimp only [Function.comp_def]
  rw [ENNReal.ofReal_div_of_pos hyr.1, ofReal_measureReal hxr.2.2, ofReal_measureReal hyr.2.2]

/-- **Sharp directional limit (`atTop`) under stretched-exponential small-ball asymptotics.** Under
the hypotheses of `tendsto_conformalBall_real_ratio_zero_of_expSmallBall`, for any `x, y ∈ Z` with
`U y < U x`, the conformal small-ball measure ratio
`(e^{-V} μ₀).real (B(r, x)) / (e^{-V} μ₀).real (B(r, y))` diverges to `Filter.atTop` as `r → 0⁺`. -/
theorem tendsto_conformalBall_real_ratio_atTop_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (hyx : U y < U x) :
    Filter.Tendsto
      (fun r ↦ (reweightMeasure μ₀ V).real (conformalBall U x r) /
        (reweightMeasure μ₀ V).real (conformalBall U y r))
      (𝓝[>] (0 : ℝ)) Filter.atTop := by
  let μ := reweightMeasure μ₀ V
  have hOM : IsOnsagerMachlupOn μ Z (OM₀ + V) := isOnsagerMachlupOn_reweightMeasure hOM₀ hV
  have hyx_zero := tendsto_conformalBall_real_ratio_zero_of_expSmallBall
    hOM₀ hU hV hq hC hα hest hy hx hyx
  have hyx_gt : Filter.Tendsto
      (fun r ↦ μ.real (conformalBall U y r) / μ.real (conformalBall U x r))
      (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hyx_zero, ?_⟩
    filter_upwards [eventually_conformalBall_pos_and_ne_top hOM hU.continuous hx,
      eventually_conformalBall_pos_and_ne_top hOM hU.continuous hy] with r hxr hyr
    exact div_pos hyr.1 hxr.1
  refine (tendsto_inv_nhdsGT_zero.comp hyx_gt).congr fun r ↦ ?_
  simp only [Function.comp_def, inv_div, μ]

/-- `ℝ≥0∞`-valued version of `tendsto_conformalBall_real_ratio_atTop_of_expSmallBall`, converging
to `𝓝 ⊤`. -/
theorem tendsto_conformalBall_ennreal_ratio_top_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (hyx : U y < U x) :
    Filter.Tendsto
      (fun r ↦ reweightMeasure μ₀ V (conformalBall U x r) /
        reweightMeasure μ₀ V (conformalBall U y r))
      (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
  let μ := reweightMeasure μ₀ V
  have hOM : IsOnsagerMachlupOn μ Z (OM₀ + V) := isOnsagerMachlupOn_reweightMeasure hOM₀ hV
  have hreal := tendsto_conformalBall_real_ratio_atTop_of_expSmallBall
    hOM₀ hU hV hq hC hα hest hx hy hyx
  refine (ENNReal.tendsto_ofReal_atTop.comp hreal).congr' ?_
  filter_upwards [eventually_conformalBall_pos_and_ne_top hOM hU.continuous hx,
    eventually_conformalBall_pos_and_ne_top hOM hU.continuous hy] with r hxr hyr
  dsimp only [Function.comp_def]
  rw [ENNReal.ofReal_div_of_pos hyr.1, ofReal_measureReal hxr.2.2, ofReal_measureReal hyr.2.2]

/-- **Conformal small-ball ratio dichotomy (`0` or `∞`) when `U` is nonconstant on `Z`.** Under
stretched-exponential small-ball asymptotics `HasExpSmallBallAt μ₀ q α C` (`C > 0`, `α > 0`), if
`U` takes at least two distinct values on `Z`, then for every `x ∈ Z` there exists `y ∈ Z` such
that `(e^{-V} μ₀).real (B(r, x)) / (e^{-V} μ₀).real (B(r, y))` tends either to `0` or to `atTop`
as `r → 0⁺`. -/
theorem conformal_ball_ratio_zero_or_atTop_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hU_nonconst : ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, U z₁ ≠ U z₂) :
    ∀ x ∈ Z, ∃ y ∈ Z,
      Filter.Tendsto
        (fun r ↦ (reweightMeasure μ₀ V).real (conformalBall U x r) /
          (reweightMeasure μ₀ V).real (conformalBall U y r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∨
      Filter.Tendsto
        (fun r ↦ (reweightMeasure μ₀ V).real (conformalBall U x r) /
          (reweightMeasure μ₀ V).real (conformalBall U y r))
        (𝓝[>] (0 : ℝ)) Filter.atTop := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hU_nonconst
  intro x hx
  have ⟨y, hy, hxy_ne⟩ : ∃ y ∈ Z, U x ≠ U y := by
    by_cases hx₁ : U x = U z₁
    · exact ⟨z₂, hz₂, hx₁ ▸ hne⟩
    · exact ⟨z₁, hz₁, hx₁⟩
  refine ⟨y, hy, ?_⟩
  rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
  · exact Or.inl (tendsto_conformalBall_real_ratio_zero_of_expSmallBall
      hOM₀ hU hV hq hC hα hest hx hy hlt)
  · exact Or.inr (tendsto_conformalBall_real_ratio_atTop_of_expSmallBall
      hOM₀ hU hV hq hC hα hest hx hy hgt)

/-- `ℝ≥0∞`-valued version of `conformal_ball_ratio_zero_or_atTop_of_expSmallBall`: for every
`x ∈ Z` there exists `y ∈ Z` such that the `ℝ≥0∞` conformal ball ratio converges either to `0` or
to `⊤`. -/
theorem conformal_ball_ennreal_ratio_zero_or_top_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hU_nonconst : ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, U z₁ ≠ U z₂) :
    ∀ x ∈ Z, ∃ y ∈ Z,
      Filter.Tendsto
        (fun r ↦ reweightMeasure μ₀ V (conformalBall U x r) /
          reweightMeasure μ₀ V (conformalBall U y r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∨
      Filter.Tendsto
        (fun r ↦ reweightMeasure μ₀ V (conformalBall U x r) /
          reweightMeasure μ₀ V (conformalBall U y r))
        (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hU_nonconst
  intro x hx
  have ⟨y, hy, hxy_ne⟩ : ∃ y ∈ Z, U x ≠ U y := by
    by_cases hx₁ : U x = U z₁
    · exact ⟨z₂, hz₂, hx₁ ▸ hne⟩
    · exact ⟨z₁, hz₁, hx₁⟩
  refine ⟨y, hy, ?_⟩
  rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
  · exact Or.inl (tendsto_conformalBall_ennreal_ratio_zero_of_expSmallBall
      hOM₀ hU hV hq hC hα hest hx hy hlt)
  · exact Or.inr (tendsto_conformalBall_ennreal_ratio_top_of_expSmallBall
      hOM₀ hU hV hq hC hα hest hx hy hgt)

/-- **Non-existence of an Onsager–Machlup functional under stretched-exponential small-ball
asymptotics.** If `(X, d₀, μ₀)` is a geodesic metric measure space with Onsager–Machlup functional
`OM₀` on `Z`, `U, V : X → ℝ` are locally uniformly continuous, `HasExpSmallBallAt μ₀ q α C` holds
at some `q ∈ Z` with `C > 0` and `α > 0`, and `U` is nonconstant on `Z`, then
`(X, e^{-U} d₀, e^{-V} μ₀)` admits no Onsager–Machlup functional on `Z`. -/
theorem conformal_not_onsagerMachlup_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hU_nonconst : ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, U z₁ ≠ U z₂) :
    ¬ ∃ OM : X → ℝ,
      IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) (reweightMeasure μ₀ V) Z OM := by
  rintro ⟨OM, hOM_conf⟩
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hU_nonconst
  have ⟨x, hx, y, hy, hlt⟩ : ∃ x ∈ Z, ∃ y ∈ Z, U x < U y := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨z₁, hz₁, z₂, hz₂, h⟩
    · exact ⟨z₂, hz₂, z₁, hz₁, h⟩
  have hzero := tendsto_conformalBall_real_ratio_zero_of_expSmallBall
    hOM₀ hU hV hq hC hα hest hx hy hlt
  have hpos_lim := (isOnsagerMachlupWith_conformalMetricSpace_iff hU.continuous).1
    hOM_conf x hx y hy
  exact (Real.exp_pos (OM y - OM x)).ne' (tendsto_nhds_unique hzero hpos_lim).symm

/-- A continuous real-valued map that is nonconstant on `X` must also be nonconstant on any dense
subset `Z ⊆ X`. -/
private theorem exists_mem_ne_of_dense {X : Type*} [TopologicalSpace X] {Z : Set X} {U : X → ℝ}
    (hZ : Dense Z) (hU : Continuous U) (hU_nonconst : ∃ x₁ x₂ : X, U x₁ ≠ U x₂) :
    ∃ z₁ ∈ Z, ∃ z₂ ∈ Z, U z₁ ≠ U z₂ := by
  by_contra hconst
  push Not at hconst
  obtain ⟨x₁, x₂, hne⟩ := hU_nonconst
  obtain ⟨z₀, _, hz₀⟩ := hZ.inter_open_nonempty Set.univ isOpen_univ ⟨x₁, Set.mem_univ x₁⟩
  have hS_closed : IsClosed {x : X | U x = U z₀} := isClosed_eq hU continuous_const
  have hsub : closure Z ⊆ {x : X | U x = U z₀} :=
    closure_minimal (fun z hz ↦ hconst z hz z₀ hz₀) hS_closed
  have hx₁ : U x₁ = U z₀ := hsub (hZ x₁)
  have hx₂ : U x₂ = U z₀ := hsub (hZ x₂)
  exact hne (hx₁.trans hx₂.symm)

/-- **Dense-`Z` specialization under stretched-exponential small-ball asymptotics.** When `Z` is
dense in `X` and `U` is nonconstant on `X`, conformal small-ball ratios diverge to `0` or `atTop`
from every `x ∈ Z`, and `(X, e^{-U} d₀, e^{-V} μ₀)` admits no Onsager–Machlup functional on `Z`. -/
theorem conformal_not_onsagerMachlup_of_expSmallBall_of_dense
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U V : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hU : IsLocallyUniformContinuous U) (hV : IsLocallyUniformContinuous V)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hZ : Dense Z) (hU_nonconst : ∃ x₁ x₂ : X, U x₁ ≠ U x₂) :
    (∀ x ∈ Z, ∃ y ∈ Z,
      Filter.Tendsto
        (fun r ↦ (reweightMeasure μ₀ V).real (conformalBall U x r) /
          (reweightMeasure μ₀ V).real (conformalBall U y r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∨
      Filter.Tendsto
        (fun r ↦ (reweightMeasure μ₀ V).real (conformalBall U x r) /
          (reweightMeasure μ₀ V).real (conformalBall U y r))
        (𝓝[>] (0 : ℝ)) Filter.atTop) ∧
    ¬ ∃ OM : X → ℝ,
      IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) (reweightMeasure μ₀ V) Z OM := by
  have hZ_nonconst := exists_mem_ne_of_dense hZ hU.continuous hU_nonconst
  exact ⟨conformal_ball_ratio_zero_or_atTop_of_expSmallBall
      hOM₀ hU hV hq hC hα hest hZ_nonconst,
    conformal_not_onsagerMachlup_of_expSmallBall hOM₀ hU hV hq hC hα hest hZ_nonconst⟩

end Papers.arxiv_2510_10591
end
