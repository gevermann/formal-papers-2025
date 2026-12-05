module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, Alice Contat, "Blow-up
   rate of solution to generalised Blasius equation", arXiv:2502.15673,
   https://arxiv.org/abs/2502.15673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.BooleanModel
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2502_15673.MainTheorem
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Poissonian Burning in Euclidean Space (`arxiv-2502.15673`)

Formalizes the probabilistic motivation (lines 112–158) and Section 1 (`\label{sec:poisson}`,
lines 209–246, `\label{eq:goalweak}`, `\label{cor:probabilistic}`) of Guillaume Blanc and
Alice Contat, *Blow-up rate of solution to generalised Blasius equation*
(`blasiusVbis.tex`).

1. **Canonical `ℓ¹` Lebesgue measure `ProbabilityTheory.l1Volume`**: pushing forward Lebesgue
   volume on `Fin d → ℝ` to the genuine `1`-normed space `PiLp 1 (fun _ : Fin d ↦ ℝ)` gives a
   locally finite, σ-finite left-invariant measure with exact closed-ball volume
   `(2^d / d!) * r^d` for all `d : ℕ` and `0 ≤ r`.
2. **Poissonian burning process & intensity compensation**: equipping
   `PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)` with the product intensity
   `dx ⊗ y^(d)(t) dt` (`burningIntensity d T y`), successive integration by parts yields exact
   point non-coverage `P {ω | z ∉ burnedByTime d T (N ω) t} = exp(-∫_0^t y)` and intensity
   compensation `y^(d)(t) * P.real {ω | z ∉ burnedByTime d T (N ω) t} = 1` on `[0, T)`.
3. **Sub-polynomial decay (`eq:goalweak`) and Corollary `cor:probabilistic`**: combining the
   unconditional integral blow-up rate `eq:goal` from `MainTheorem.lean` with a finite `ℓ¹`-ball
   cover gives `∀ᵐ ω ∂P, eventuallyBurned d T (N ω) = Set.univ` (and equivalently
   `⋃ t ∈ Set.Ico 0 T, burnedByTime d T (N ω) t = Set.univ`) for every `d ≥ 1`, maximal Blasius
   solution `(T, y)`, and Poisson random measure `N` of intensity `burningIntensity d T y`.
4. **Joint intended-domain witnesses**: `(burningIntensity 1 (π / √2) blasiusSolOne).poissonLaw`
   and general `(burningIntensity d T y).poissonLaw` realize all hypotheses simultaneously, while
   a zero point configuration shows `eventuallyBurned = Set.univ` is non-tautological.

## Main declarations

- **Ambient `ℓ¹` measure and ball volume**: `ProbabilityTheory.l1Volume`,
  `ProbabilityTheory.l1Volume_def`, `ProbabilityTheory.isFiniteMeasureOnCompacts_l1Volume`,
  `ProbabilityTheory.sigmaFinite_l1Volume`, `ProbabilityTheory.isAddLeftInvariant_l1Volume`,
  `ProbabilityTheory.l1Volume_closedBall`.
- **Space–time intensity & burning sets**: `ProbabilityTheory.icoVolume`,
  `ProbabilityTheory.burningTimeMeasure`, `ProbabilityTheory.burningIntensity`,
  `ProbabilityTheory.burningGrainAt`, `ProbabilityTheory.burningGrain`,
  `ProbabilityTheory.burnedByTime`, `ProbabilityTheory.eventuallyBurned`,
  `ProbabilityTheory.iUnion_burnedByTime_eq_eventuallyBurned`.
- **Poisson compensation & ball containment**:
  `ProbabilityTheory.burningIntensity_hittingLocus_burningGrainAt`,
  `ProbabilityTheory.prob_notMem_burnedByTime`,
  `ProbabilityTheory.iteratedDerivWithin_mul_probReal_notMem_burnedByTime`,
  `ProbabilityTheory.ball_half_subset_eventuallyBurned_of_mem_burnedByTime`,
  `ProbabilityTheory.prob_not_ball_half_subset_eventuallyBurned_le`.
- **`eq:goalweak`, `cor:probabilistic`, and witnesses**:
  `ProbabilityTheory.exists_tendsto_zero_exp_neg_integral_eq_rpow`,
  `ProbabilityTheory.isLittleO_exp_neg_integral_rpow`,
  `ProbabilityTheory.tendsto_poly_mul_exp_neg_integral`,
  `ProbabilityTheory.prob_closedBall_not_subset_eventuallyBurned_eq_zero`,
  `ProbabilityTheory.ae_eventuallyBurned_eq_univ`,
  `ProbabilityTheory.ae_iUnion_burnedByTime_eq_univ`,
  `ProbabilityTheory.cor_probabilistic_witness`,
  `ProbabilityTheory.cor_probabilistic_one_witness`,
  `ProbabilityTheory.not_eventuallyBurned_eq_univ_zero`.

## Source correspondence

`blasiusVbis.tex`: lines 112–158 (`dx ⊗ y^(d)(t) dt`,
`P(z ∉ B(t))`, intensity compensation), Section 1 `\label{sec:poisson}` (lines 209–246),
`\label{eq:goalweak}` (lines 230–233), `\label{cor:probabilistic}` (lines 150–153).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function intervalIntegral MeasureTheory Set TauCeti.Probability
open ProbabilityTheory
open scoped ENNReal Interval Nat NNReal Pointwise Topology

namespace Papers.arxiv_2502_15673
open _root_.Papers.arxiv_2502_15673.ODE
namespace ProbabilityTheory

/-! ## 1. Canonical `ℓ¹` Lebesgue Measure and Ball Volume -/
section L1Volume

/-- Canonical Lebesgue measure on `PiLp 1 (fun _ : Fin d ↦ ℝ)`, pushed forward from product
Lebesgue volume on `Fin d → ℝ` via `WithLp.toLp 1`. -/
def l1Volume (d : ℕ) : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
  (volume : Measure (Fin d → ℝ)).map (WithLp.toLp 1)

/-- Defining equation for `ProbabilityTheory.l1Volume`. -/
lemma l1Volume_def (d : ℕ) :
    l1Volume d = (volume : Measure (Fin d → ℝ)).map (WithLp.toLp 1) := (rfl)

private def toLpHomeomorph (d : ℕ) : (Fin d → ℝ) ≃ₜ PiLp 1 (fun _ : Fin d ↦ ℝ) :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph

/-- `ProbabilityTheory.l1Volume d` is finite on compact subsets of `PiLp 1 (fun _ : Fin d ↦ ℝ)`. -/
instance isFiniteMeasureOnCompacts_l1Volume (d : ℕ) :
    IsFiniteMeasureOnCompacts (l1Volume d) := by
  have h : IsFiniteMeasureOnCompacts ((volume : Measure (Fin d → ℝ)).map (toLpHomeomorph d)) :=
    Measure.IsFiniteMeasureOnCompacts.map (volume : Measure (Fin d → ℝ)) (toLpHomeomorph d)
  exact h

/-- `ProbabilityTheory.l1Volume d` is σ-finite. -/
instance sigmaFinite_l1Volume (d : ℕ) : SigmaFinite (l1Volume d) :=
  inferInstance

/-- `ProbabilityTheory.l1Volume d` is left translation-invariant on
`PiLp 1 (fun _ : Fin d ↦ ℝ)`. -/
instance isAddLeftInvariant_l1Volume (d : ℕ) : (l1Volume d).IsAddLeftInvariant where
  map_add_left_eq_self z := by
    have hto : Measurable (WithLp.toLp 1 : (Fin d → ℝ) → PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
      WithLp.measurable_toLp 1 _
    have hadd : Measurable ((z + ·) : PiLp 1 (fun _ : Fin d ↦ ℝ) → _) :=
      measurable_const_add z
    have hcomp : (z + ·) ∘ (WithLp.toLp 1 : (Fin d → ℝ) → _) =
        WithLp.toLp 1 ∘ (WithLp.ofLp z + ·) := by
      ext x i
      rfl
    rw [l1Volume_def, Measure.map_map hadd hto, hcomp,
      ← Measure.map_map hto (measurable_const_add (WithLp.ofLp z)),
      map_add_left_eq_self (volume : Measure (Fin d → ℝ)) (WithLp.ofLp z)]

/-- Exact `ℓ¹` Lebesgue volume of a closed ball `Metric.closedBall x r` of radius `r ≥ 0` in
`PiLp 1 (fun _ : Fin d ↦ ℝ)`: `2^d / d! * r^d` for every `d : ℕ`. -/
theorem l1Volume_closedBall (d : ℕ) (x : PiLp 1 (fun _ : Fin d ↦ ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    l1Volume d (Metric.closedBall x r) = ENNReal.ofReal ((2 ^ d / (d ! : ℝ)) * r ^ d) := by
  have htr : Metric.closedBall x r = ((-x) + ·) ⁻¹' Metric.closedBall 0 r := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm, add_comm, sub_eq_add_neg]
  rw [htr, measure_preimage_add (l1Volume d) (-x) (Metric.closedBall 0 r), l1Volume_def,
    Measure.map_apply (WithLp.measurable_toLp 1 _) measurableSet_closedBall]
  have hpre : (WithLp.toLp 1 : (Fin d → ℝ) → PiLp 1 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Metric.closedBall 0 r = {u : Fin d → ℝ | ∑ i : Fin d, |u i| ≤ r} := by
    ext u
    simp [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1]
  rw [hpre]
  cases d with
  | zero =>
    have huniv : {u : Fin 0 → ℝ | ∑ i : Fin 0, |u i| ≤ r} = Set.univ := by
      ext u
      simp [hr]
    rw [huniv, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simp
  | succ d =>
    have hball := MeasureTheory.volume_sum_rpow_le (ι := Fin (d + 1)) (p := 1) le_rfl r
    simp only [Real.rpow_one, div_one, Fintype.card_fin] at hball
    rw [hball]
    have hgamma1 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    have hgamma_d : Real.Gamma (((d + 1 : ℕ) : ℝ) + 1) = ((d + 1)! : ℝ) :=
      Real.Gamma_nat_eq_factorial (d + 1)
    rw [hgamma1, mul_one, hgamma_d, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr _), mul_comm (r ^ (d + 1))]

end L1Volume

/-! ## 2. Space–Time Intensity `dx ⊗ y^(d)(t) dt` and Burning Sets -/
section BurningModel

private lemma polishSpace_Ico (T : ℝ) : PolishSpace ↥(Set.Ico (0 : ℝ) T) :=
  (isClosed_Ici.isGδ.inter isOpen_Iio.isGδ).polishSpace

private lemma locallyCompactSpace_Ico (T : ℝ) : LocallyCompactSpace ↥(Set.Ico (0 : ℝ) T) :=
  (isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed).locallyCompactSpace

/-- Canonical Lebesgue measure on the half-open time horizon `[0, T)`. -/
def icoVolume (T : ℝ) : Measure ↥(Set.Ico (0 : ℝ) T) :=
  (volume : Measure ℝ).comap Subtype.val

/-- Defining equation for `ProbabilityTheory.icoVolume`. -/
lemma icoVolume_def (T : ℝ) : icoVolume T = (volume : Measure ℝ).comap Subtype.val := (rfl)

/-- `ProbabilityTheory.icoVolume T` is finite on compact subsets of `↥(Set.Ico (0 : ℝ) T)`. -/
instance isFiniteMeasureOnCompacts_icoVolume (T : ℝ) :
    IsFiniteMeasureOnCompacts (icoVolume T) :=
  IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ico)

/-- `ProbabilityTheory.icoVolume T` is σ-finite. -/
instance sigmaFinite_icoVolume (T : ℝ) : SigmaFinite (icoVolume T) := by
  have := locallyCompactSpace_Ico T
  exact inferInstance

/-- Temporal intensity measure `y^(d)(t) dt` on `[0, T)`. -/
def burningTimeMeasure (d : ℕ) (T : ℝ) (y : ℝ → ℝ) : Measure ↥(Set.Ico (0 : ℝ) T) :=
  (icoVolume T).withDensity fun t ↦ ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) t.1)

/-- Defining equation for `ProbabilityTheory.burningTimeMeasure`. -/
lemma burningTimeMeasure_def (d : ℕ) (T : ℝ) (y : ℝ → ℝ) :
    burningTimeMeasure d T y = (icoVolume T).withDensity fun t ↦
      ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) t.1) := (rfl)

/-- Space–time Poisson intensity measure `dx ⊗ y^(d)(t) dt` on `ℝ^d × [0, T)` equipped with the
`ℓ¹`-norm on `ℝ^d`. -/
def burningIntensity (d : ℕ) (T : ℝ) (y : ℝ → ℝ) :
    Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) :=
  (l1Volume d).prod (burningTimeMeasure d T y)

/-- Defining equation for `ProbabilityTheory.burningIntensity`. -/
lemma burningIntensity_def (d : ℕ) (T : ℝ) (y : ℝ → ℝ) :
    burningIntensity d T y = (l1Volume d).prod (burningTimeMeasure d T y) := (rfl)

end BurningModel
end ProbabilityTheory
namespace ODE
open ProbabilityTheory

/-- For any solution `(T, y)` of the Blasius Cauchy problem on `[0, T)`, the temporal intensity
`burningTimeMeasure d T y` is finite on compact subsets of `[0, T)`. -/
theorem IsBlasiusSolIco.isFiniteMeasureOnCompacts_burningTimeMeasure {d : ℕ}
    {T : ℝ} {y : ℝ → ℝ} (hy : IsBlasiusSolIco d T y) :
    IsFiniteMeasureOnCompacts (burningTimeMeasure d T y) := by
  refine ⟨fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hKc : IsCompact (Subtype.val '' K : Set ℝ) := hK.image continuous_subtype_val
    obtain ⟨M, hMK, hMmax⟩ := hKc.exists_isMaxOn (hne.image Subtype.val) continuousOn_id
    rcases hMK with ⟨tM, _, rfl⟩
    have hbd : ∀ t ∈ K, ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) t.1) ≤
        ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) tM.1) := fun t ht ↦
      ENNReal.ofReal_le_ofReal <|
        (hy.strictMonoOn_iteratedDerivWithin le_rfl).monotoneOn t.2 tM.2
          (hMmax ⟨t, ht, rfl⟩)
    rw [burningTimeMeasure_def, withDensity_apply _ hK.measurableSet]
    have hle : ∫⁻ t in K, ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) t.1) ∂icoVolume T ≤
        ∫⁻ _ in K, ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) tM.1) ∂icoVolume T := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
      exact hbd t ht
    rw [setLIntegral_const] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- For any solution `(T, y)` of the Blasius Cauchy problem on `[0, T)`,
`burningTimeMeasure d T y` is σ-finite. -/
theorem IsBlasiusSolIco.sigmaFinite_burningTimeMeasure {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : SigmaFinite (burningTimeMeasure d T y) := by
  have := locallyCompactSpace_Ico T
  have := hy.isFiniteMeasureOnCompacts_burningTimeMeasure
  exact inferInstance

/-- For any solution `(T, y)` of the Blasius Cauchy problem on `[0, T)`, the space–time intensity
`burningIntensity d T y` is finite on compact subsets. -/
theorem IsBlasiusSolIco.isFiniteMeasureOnCompacts_burningIntensity {d : ℕ}
    {T : ℝ} {y : ℝ → ℝ} (hy : IsBlasiusSolIco d T y) :
    IsFiniteMeasureOnCompacts (burningIntensity d T y) := by
  have := hy.isFiniteMeasureOnCompacts_burningTimeMeasure
  have := hy.sigmaFinite_burningTimeMeasure
  rw [burningIntensity_def]
  exact inferInstance

/-- For any solution `(T, y)` of the Blasius Cauchy problem on `[0, T)`,
`burningIntensity d T y` is σ-finite. -/
theorem IsBlasiusSolIco.sigmaFinite_burningIntensity {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : SigmaFinite (burningIntensity d T y) := by
  have := hy.sigmaFinite_burningTimeMeasure
  rw [burningIntensity_def]
  exact inferInstance

end ODE
namespace ProbabilityTheory
section BurningModel

/-- Closed `ℓ¹`-ball grain burned by time `t` from a space–time germ `(x, s)`:
`overline{B}(x, (t - s) / 2)` when `s ≤ t`, and `∅` otherwise. -/
def burningGrainAt (d : ℕ) (T t : ℝ)
    (p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) :
    Set (PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
  if (p.2 : ℝ) ≤ t then Metric.closedBall p.1 ((t - (p.2 : ℝ)) / 2) else ∅

/-- Defining equation for `ProbabilityTheory.burningGrainAt`. -/
lemma burningGrainAt_def (d : ℕ) (T t : ℝ)
    (p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) :
    burningGrainAt d T t p =
      if (p.2 : ℝ) ≤ t then Metric.closedBall p.1 ((t - (p.2 : ℝ)) / 2) else ∅ := (rfl)

/-- Membership characterization for `ProbabilityTheory.burningGrainAt`. -/
@[simp, grind =]
lemma mem_burningGrainAt_iff {d : ℕ} {T t : ℝ}
    {p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)}
    {z : PiLp 1 (fun _ : Fin d ↦ ℝ)} :
    z ∈ burningGrainAt d T t p ↔ (p.2 : ℝ) ≤ t ∧ dist z p.1 ≤ (t - (p.2 : ℝ)) / 2 := by
  rw [burningGrainAt_def]
  split_ifs with h
  · simp [h, Metric.mem_closedBall]
  · simp [h]

/-- Eventual open `ℓ¹`-ball grain burned by horizon `T` from a space–time germ `(x, s)`:
`B(x, (T - s) / 2)`. -/
def burningGrain (d : ℕ) (T : ℝ)
    (p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) :
    Set (PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
  Metric.ball p.1 ((T - (p.2 : ℝ)) / 2)

/-- Defining equation for `ProbabilityTheory.burningGrain`. -/
lemma burningGrain_def (d : ℕ) (T : ℝ)
    (p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) :
    burningGrain d T p = Metric.ball p.1 ((T - (p.2 : ℝ)) / 2) := (rfl)

/-- Membership characterization for `ProbabilityTheory.burningGrain`. -/
@[simp, grind =]
lemma mem_burningGrain_iff {d : ℕ} {T : ℝ}
    {p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)}
    {z : PiLp 1 (fun _ : Fin d ↦ ℝ)} :
    z ∈ burningGrain d T p ↔ dist z p.1 < (T - (p.2 : ℝ)) / 2 :=
  Metric.mem_ball

/-- Set `B(t)` of points burned by time `t` in configuration `μ`. -/
def burnedByTime (d : ℕ) (T : ℝ)
    (μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))) (t : ℝ) :
    Set (PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
  germGrainSet (burningGrainAt d T t) μ

/-- Defining equation for `ProbabilityTheory.burnedByTime`. -/
lemma burnedByTime_def (d : ℕ) (T : ℝ)
    (μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))) (t : ℝ) :
    burnedByTime d T μ t = germGrainSet (burningGrainAt d T t) μ := (rfl)

/-- Membership characterization for `ProbabilityTheory.burnedByTime`. -/
@[simp, grind =]
lemma mem_burnedByTime_iff {d : ℕ} {T : ℝ}
    {μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))} {t : ℝ}
    {z : PiLp 1 (fun _ : Fin d ↦ ℝ)} :
    z ∈ burnedByTime d T μ t ↔
      ∃ x s, (x, s) ∈ μ.support ∧ (s : ℝ) ≤ t ∧ dist z x ≤ (t - (s : ℝ)) / 2 := by
  simp [burnedByTime_def]

/-- Set `B` of points eventually burned before explosion time `T` in configuration `μ`. -/
def eventuallyBurned (d : ℕ) (T : ℝ)
    (μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))) :
    Set (PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
  germGrainSet (burningGrain d T) μ

/-- Defining equation for `ProbabilityTheory.eventuallyBurned`. -/
lemma eventuallyBurned_def (d : ℕ) (T : ℝ)
    (μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))) :
    eventuallyBurned d T μ = germGrainSet (burningGrain d T) μ := (rfl)

/-- Membership characterization for `ProbabilityTheory.eventuallyBurned`. -/
@[simp, grind =]
lemma mem_eventuallyBurned_iff {d : ℕ} {T : ℝ}
    {μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    {z : PiLp 1 (fun _ : Fin d ↦ ℝ)} :
    z ∈ eventuallyBurned d T μ ↔
      ∃ x s, (x, s) ∈ μ.support ∧ dist z x < (T - (s : ℝ)) / 2 := by
  simp [eventuallyBurned_def]

/-- **Deterministic union identity (line 217)**:
`⋃ t ∈ [0, T), B(t) = B = ⋃ (x, s) ∈ supp(μ), B_{‖·‖₁}(x, (T - s) / 2)`. -/
theorem iUnion_burnedByTime_eq_eventuallyBurned (d : ℕ) (T : ℝ)
    (μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))) :
    (⋃ t ∈ Set.Ico 0 T, burnedByTime d T μ t) = eventuallyBurned d T μ := by
  ext z
  simp only [mem_iUnion, exists_prop, mem_burnedByTime_iff, mem_eventuallyBurned_iff]
  constructor
  · rintro ⟨t, ht, x, s, hsupp, _, hdist⟩
    exact ⟨x, s, hsupp, hdist.trans_lt (by linarith [ht.2])⟩
  · rintro ⟨x, s, hsupp, hdist⟩
    refine ⟨(s : ℝ) + 2 * dist z x, ⟨add_nonneg s.2.1 (by positivity), by linarith⟩,
      x, s, hsupp, ?_, ?_⟩
    · linarith [dist_nonneg (x := z) (y := x)]
    · linarith

/-- The singleton hitting locus for `burningGrainAt d T t` is closed in
`PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)`. -/
theorem isClosed_hittingLocus_burningGrainAt (d : ℕ) (T t : ℝ)
    (z : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    IsClosed (hittingLocus (burningGrainAt d T t) {z}) := by
  have heq : hittingLocus (burningGrainAt d T t) {z} =
      {p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T) |
        (p.2 : ℝ) ≤ t ∧ dist z p.1 ≤ (t - (p.2 : ℝ)) / 2} := by
    ext p
    simp
  rw [heq]
  have h1 : IsClosed {p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T) | (p.2 : ℝ) ≤ t} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have h2 : IsClosed {p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T) |
      dist z p.1 ≤ (t - (p.2 : ℝ)) / 2} :=
    isClosed_le (continuous_const.dist continuous_fst)
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 2)
  exact h1.inter h2

/-- The singleton hitting locus for `burningGrain d T` is open in
`PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)`. -/
theorem isOpen_hittingLocus_burningGrain (d : ℕ) (T : ℝ) (z : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    IsOpen (hittingLocus (burningGrain d T) {z}) := by
  have heq : hittingLocus (burningGrain d T) {z} =
      {p : PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T) |
        dist z p.1 < (T - (p.2 : ℝ)) / 2} := by
    ext p
    simp
  rw [heq]
  exact isOpen_lt (continuous_const.dist continuous_fst)
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 2)

end BurningModel

/-! ## 3. Exact Non-Coverage Probability & Intensity Compensation -/
section Compensation

/-- **Space–time intensity of the burning hitting locus (lines 133–136 & 142–144)**:
for every `d : ℕ`, Blasius solution `(T, y)` on `[0, T)`, time `t ∈ [0, T)`, and point `z`,
`burningIntensity d T y (hittingLocus (burningGrainAt d T t) {z}) = ENNReal.ofReal (∫_0^t y)`. -/
theorem burningIntensity_hittingLocus_burningGrainAt {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (z : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    burningIntensity d T y (hittingLocus (burningGrainAt d T t) {z}) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, y s) := by
  let H : Set (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) :=
    hittingLocus (burningGrainAt d T t) {z}
  have hH_meas : MeasurableSet H := (isClosed_hittingLocus_burningGrainAt d T t z).measurableSet
  have := hy.sigmaFinite_burningTimeMeasure
  rw [burningIntensity_def, Measure.prod_apply_symm hH_meas]
  have hsec (s : ↥(Set.Ico (0 : ℝ) T)) :
      l1Volume d ((fun x ↦ (x, s)) ⁻¹' H) =
        (Set.Iic t).indicator (fun r : ℝ ↦ ENNReal.ofReal ((t - r) ^ d / (d ! : ℝ))) s.1 := by
    by_cases hst : (s : ℝ) ≤ t
    · have hpre : ((fun x ↦ (x, s)) ⁻¹' H) = Metric.closedBall z ((t - s.1) / 2) := by
        ext x
        simp [H, hst, Metric.mem_closedBall, dist_comm]
      have hvol := l1Volume_closedBall d z (by linarith : 0 ≤ (t - s.1) / 2)
      have hpow : (2 ^ d / (d ! : ℝ)) * ((t - s.1) / 2) ^ d = (t - s.1) ^ d / (d ! : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
      rw [hpre, hvol, hpow, Set.indicator_of_mem (Set.mem_Iic.mpr hst)]
    · have hpre : ((fun x ↦ (x, s)) ⁻¹' H) = ∅ := by
        ext x
        simp [H, hst]
      rw [hpre, measure_empty, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hst)]
  simp_rw [hsec]
  have hf_meas : Measurable (fun s : ↥(Set.Ico (0 : ℝ) T) ↦
      (Set.Iic t).indicator (fun r : ℝ ↦ ENNReal.ofReal ((t - r) ^ d / (d ! : ℝ))) s.1) := by
    have hcont : Measurable (fun r : ℝ ↦ ENNReal.ofReal ((t - r) ^ d / (d ! : ℝ))) :=
      ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    exact (hcont.indicator measurableSet_Iic).comp measurable_subtype_coe
  have hdens_meas : Measurable (fun s : ↥(Set.Ico (0 : ℝ) T) ↦
      ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) s.1)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuousOn_iff_continuous_domRestrict.mp
        (hy.continuousOn_iteratedDerivWithin (Nat.le_succ d))).measurable
  rw [burningTimeMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf_meas]
  have hprod_eq (s : ↥(Set.Ico (0 : ℝ) T)) :
      ENNReal.ofReal (iteratedDerivWithin d y (Set.Ico 0 T) s.1) *
          (Set.Iic t).indicator (fun r : ℝ ↦ ENNReal.ofReal ((t - r) ^ d / (d ! : ℝ))) s.1 =
        (Set.Iic t).indicator (fun r : ℝ ↦
          ENNReal.ofReal (((t - r) ^ d / (d ! : ℝ)) *
            iteratedDerivWithin d y (Set.Ico 0 T) r)) s.1 := by
    by_cases hst : s.1 ≤ t
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hst)]
      have hnn : 0 ≤ iteratedDerivWithin d y (Set.Ico 0 T) s.1 :=
        zero_le_one.trans (hy.one_le_iteratedDerivWithin_last s.2)
      rw [← ENNReal.ofReal_mul hnn, mul_comm]
    · have hnot : s.1 ∉ Set.Iic t := Set.mem_Iic.not.mpr hst
      rw [Set.indicator_of_notMem hnot, mul_zero, Set.indicator_of_notMem hnot]
  simp_rw [Pi.mul_apply, hprod_eq, icoVolume_def]
  rw [MeasureTheory.lintegral_subtype_comap measurableSet_Ico,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic t ∩ Set.Ico (0 : ℝ) T = Set.Icc 0 t := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
    exact ⟨fun ⟨hrt, h0, _⟩ ↦ ⟨h0, hrt⟩, fun ⟨h0, hrt⟩ ↦ ⟨hrt, h0, hrt.trans_lt ht.2⟩⟩
  rw [hinter, setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have hcont : ContinuousOn (fun r ↦ ((t - r) ^ d / (d ! : ℝ)) *
      iteratedDerivWithin d y (Set.Ico 0 T) r) (Set.Icc 0 t) := by
    refine ContinuousOn.mul ?_ ((hy.continuousOn_iteratedDerivWithin (Nat.le_succ d)).mono
      (Set.Icc_subset_Ico_right ht.2))
    exact ((continuousOn_const.sub continuousOn_id).pow d).div_const _
  have hint : IntegrableOn (fun r ↦ ((t - r) ^ d / (d ! : ℝ)) *
      iteratedDerivWithin d y (Set.Ico 0 T) r) (Set.Ioc 0 t) volume :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 t)),
      0 ≤ ((t - r) ^ d / (d ! : ℝ)) * iteratedDerivWithin d y (Set.Ico 0 T) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_ico : r ∈ Set.Ico 0 T := ⟨hr.1.le, hr.2.trans_lt ht.2⟩
    have hy_nn : 0 ≤ iteratedDerivWithin d y (Set.Ico 0 T) r :=
      zero_le_one.trans (hy.one_le_iteratedDerivWithin_last hr_ico)
    exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hr.2) d) (by positivity)) hy_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le ht.1, ODE.integral_blasius_ibp hy ht]

/-- **Exact point non-coverage probability (lines 132–137 & 143)**:
`P {ω | z ∉ B(t)} = exp(-∫_0^t y(s) ds)` for every `t ∈ [0, T)` and `z ∈ ℝ^d`. -/
theorem prob_notMem_burnedByTime {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    (hN : IsPoissonRandomMeasure P N (burningIntensity d T y))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (z : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    P {ω | z ∉ burnedByTime d T (N ω) t} = ENNReal.ofReal (Real.exp (-∫ s in (0 : ℝ)..t, y s)) := by
  have := polishSpace_Ico T
  have := locallyCompactSpace_Ico T
  have := hy.isFiniteMeasureOnCompacts_burningIntensity
  have := hy.sigmaFinite_burningIntensity
  let G := burningGrainAt d T t
  let H := hittingLocus G {z}
  have hH_meas : MeasurableSet H := (isClosed_hittingLocus_burningGrainAt d T t z).measurableSet
  have hae : ({ω | z ∉ burnedByTime d T (N ω) t} : Set Ω) =ᵐ[P] {ω | N ω H = 0} := by
    filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued] with ω hloc hint
    have hsf : SigmaFinite (N ω) := inferInstance
    have hreg : (N ω).OuterRegular := inferInstance
    have hiff : (germGrainSet G (N ω) ∩ {z}).Nonempty ↔ N ω H ≠ 0 :=
      Measure.IsIntegerValued.germGrainSet_inter_nonempty_iff hint hH_meas
    simpa only [burnedByTime_def, Set.inter_singleton_nonempty, ne_eq, not_not,
      Set.mem_ofPred_eq] using hiff.not
  rw [measure_congr hae, ← P.laplaceFunctional_indicator_top hN.measurable hH_meas,
    hN.laplaceFunctional_eq_expNeg (measurable_const.indicator hH_meas)]
  have hfun : (fun p ↦ 1 - (ENNReal.expNeg (H.indicator (fun _ ↦ (∞ : ℝ≥0∞)) p) : ℝ≥0∞)) =
      H.indicator 1 := by
    ext p
    by_cases hp : p ∈ H <;> simp [hp]
  rw [hfun, lintegral_indicator_one hH_meas]
  change (ENNReal.expNeg (burningIntensity d T y H) : ℝ≥0∞) =
    ENNReal.ofReal (Real.exp (-∫ s in (0 : ℝ)..t, y s))
  rw [burningIntensity_hittingLocus_burningGrainAt hy ht z]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, y s := intervalIntegral.integral_nonneg ht.1 fun s hs ↦ by
    cases d with
    | zero =>
      simpa [iteratedDerivWithin_zero] using
        zero_le_one.trans (hy.one_le_iteratedDerivWithin_last ⟨hs.1, hs.2.trans_lt ht.2⟩)
    | succ d =>
      simpa [iteratedDerivWithin_zero] using
        hy.iteratedDerivWithin_nonneg_of_lt (Nat.zero_lt_succ d) ⟨hs.1, hs.2.trans_lt ht.2⟩
  let r : ℝ≥0 := ⟨∫ s in (0 : ℝ)..t, y s, hint_nn⟩
  have hr : ENNReal.ofReal (∫ s in (0 : ℝ)..t, y s) = (r : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal hint_nn
  rw [hr, ENNReal.expNeg_coe]
  dsimp [r]
  rfl

/-- **Exact intensity compensation (lines 140–144 & 155–158)**:
at every time `t ∈ [0, T)` and point `z ∈ ℝ^d`, `y^(d)(t) * P(z ∉ B(t)) = 1`. -/
theorem iteratedDerivWithin_mul_probReal_notMem_burnedByTime
    {d : ℕ} {T : ℝ} {y : ℝ → ℝ} (hy : IsBlasiusSolIco d T y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    (hN : IsPoissonRandomMeasure P N (burningIntensity d T y))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (z : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    iteratedDerivWithin d y (Set.Ico 0 T) t * P.real {ω | z ∉ burnedByTime d T (N ω) t} = 1 := by
  rw [measureReal_def, prob_notMem_burnedByTime hy hN ht z,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ODE.iteratedDerivWithin_blasius_last_eq_exp_integral hy ht,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **Open ball containment from time `(T - ε)` burning (line 225, speed `1/2` corrected)**:
if `z ∈ B(T - ε)`, then `B_{‖·‖₁}(z, ε / 2) ⊆ B`. -/
theorem ball_half_subset_eventuallyBurned_of_mem_burnedByTime {d : ℕ} {T ε : ℝ}
    {μ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    {z : PiLp 1 (fun _ : Fin d ↦ ℝ)} (hz : z ∈ burnedByTime d T μ (T - ε)) :
    Metric.ball z (ε / 2) ⊆ eventuallyBurned d T μ := by
  intro w hw
  rw [mem_burnedByTime_iff] at hz
  rw [mem_eventuallyBurned_iff]
  obtain ⟨x, s, hsupp, _, hzx⟩ := hz
  refine ⟨x, s, hsupp, ?_⟩
  rw [Metric.mem_ball] at hw
  calc dist w x ≤ dist w z + dist z x := dist_triangle w z x
    _ < ε / 2 + (T - ε - s.1) / 2 := add_lt_add_of_lt_of_le hw hzx
    _ = (T - s.1) / 2 := by ring

/-- **Half-radius non-coverage bound (lines 225–227)**:
`P(¬ B_{‖·‖₁}(z, ε / 2) ⊆ B) ≤ exp(-∫_0^{T - ε} y(s) ds)` for `0 < ε ≤ T`. -/
theorem prob_not_ball_half_subset_eventuallyBurned_le
    {d : ℕ} {T : ℝ} {y : ℝ → ℝ} (hy : IsBlasiusSolIco d T y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    (hN : IsPoissonRandomMeasure P N (burningIntensity d T y))
    {ε : ℝ} (hε0 : 0 < ε) (hεT : ε ≤ T) (z : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    P {ω | ¬ Metric.ball z (ε / 2) ⊆ eventuallyBurned d T (N ω)} ≤
      ENNReal.ofReal (Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)) := by
  have hsub : {ω | ¬ Metric.ball z (ε / 2) ⊆ eventuallyBurned d T (N ω)} ⊆
      {ω | z ∉ burnedByTime d T (N ω) (T - ε)} := fun ω hω hz ↦
    hω (ball_half_subset_eventuallyBurned_of_mem_burnedByTime hz)
  exact (measure_mono hsub).trans_eq <|
    prob_notMem_burnedByTime hy hN ⟨sub_nonneg.mpr hεT, sub_lt_self T hε0⟩ z

end Compensation

/-! ## 4. Sub-Polynomial Decay (`eq:goalweak`) and Finite `ℓ¹` Covering -/
section GoalWeakAndCovering

/-- **Equation `eq:goalweak` (exact exponent form, lines 231–233)**:
for `d ≥ 1` and maximal Blasius solution `(T, y)`, there exists `g(ε) → 0` as `ε → 0⁺` with
`exp(-∫_0^{T - ε} y) = ε^(d + 1 + g(ε))` near `0⁺`. -/
theorem exists_tendsto_zero_exp_neg_integral_eq_rpow {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] 0,
        Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s) = ε ^ ((d + 1 : ℝ) + g ε) := by
  let g : ℝ → ℝ := fun ε ↦ -(∫ s in (0 : ℝ)..(T - ε), y s) / Real.log ε - (d + 1 : ℝ)
  refine ⟨g, ?_, ?_⟩
  · have hsub : Tendsto (fun ε : ℝ ↦ T - ε) (𝓝[>] 0) (𝓝[<] T) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun ε : ℝ ↦ T - ε) (𝓝 0) (𝓝 (T - 0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        rw [sub_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact sub_lt_self T hε
    have hcomp := ((hy.tendsto_integral_div_log hd).comp hsub).sub_const (d + 1 : ℝ)
    rw [sub_self] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, sub_sub_cancel, one_div, Real.log_inv, g]
    rw [div_neg, neg_div]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hlog : Real.log ε ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hε.1 hε.2.ne
    rw [Real.rpow_def_of_pos hε.1]
    dsimp only [g]
    have hexp : Real.log ε * (-(∫ s in (0 : ℝ)..(T - ε), y s) / Real.log ε - (d + 1 : ℝ) +
        (d + 1 : ℝ)) = -∫ s in (0 : ℝ)..(T - ε), y s := by
      field_simp [hlog]
      ring
    rw [add_comm (d + 1 : ℝ), hexp]

/-- **Equation `eq:goalweak` (little-o form)**:
for every `α < d + 1`, `exp(-∫_0^{T - ε} y) = o(ε^α)` as `ε → 0⁺`. -/
theorem isLittleO_exp_neg_integral_rpow {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) {α : ℝ} (hα : α < (d + 1 : ℝ)) :
    (fun ε : ℝ ↦ Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)) =o[𝓝[>] 0] fun ε ↦ ε ^ α := by
  obtain ⟨g, hg_lim, hg_eq⟩ := exists_tendsto_zero_exp_neg_integral_eq_rpow hd hy
  let δ : ℝ := ((d + 1 : ℝ) - α) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hg_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -δ ≤ g ε :=
    hg_lim.eventually (Ici_mem_nhds (neg_lt_zero.mpr hδ_pos))
  have hp_zero : Tendsto (fun ε : ℝ ↦ ε ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ δ) 0 :=
      Real.continuousAt_rpow_const 0 δ (Or.inr hδ_pos.le)
    simpa [Real.zero_rpow hδ_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) hzero
    exact False.elim ((Real.rpow_pos_of_pos hε α).ne' hzero)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_zero ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hε.le α)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hg_eq, hg_ev] with ε hε heq hge
      rw [heq, ← Real.rpow_sub hε.1]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by dsimp [δ] at hge ⊢; linarith)

/-- **Vanishing polynomial–exponential product (line 245)**:
for every `C : ℝ`, `(C / ε + 1)^d * exp(-∫_0^{T - ε} y) → 0` as `ε → 0⁺`. -/
theorem tendsto_poly_mul_exp_neg_integral {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) (C : ℝ) :
    Tendsto (fun ε : ℝ ↦ (C / ε + 1) ^ d * Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s))
      (𝓝[>] 0) (𝓝 0) := by
  have hα : (d : ℝ) < (d + 1 : ℝ) := by linarith
  have ho := (isLittleO_exp_neg_integral_rpow hd hy hα).tendsto_div_nhds_zero
  have hpoly : Tendsto (fun ε : ℝ ↦ (C + ε) ^ d) (𝓝[>] 0) (𝓝 (C ^ d)) := by
    have hc : Tendsto (fun ε : ℝ ↦ (C + ε) ^ d) (𝓝 0) (𝓝 ((C + 0) ^ d)) :=
      ((continuous_const.add continuous_id).pow d).tendsto 0
    rw [add_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hmul := hpoly.mul ho
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpow : (C + ε) ^ d / ε ^ (d : ℝ) = (C / ε + 1) ^ d := by
    rw [Real.rpow_natCast, ← div_pow, add_div, div_self hε.ne']
  calc (C + ε) ^ d * (Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s) / ε ^ (d : ℝ))
      = ((C + ε) ^ d / ε ^ (d : ℝ)) * Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s) := by ring
    _ = (C / ε + 1) ^ d * Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s) := by rw [hpow]

/-- **Finite `ℓ¹`-ball cover bound (lines 236–237)**:
every closed ball `overline{B}_{‖·‖₁}(0, R)` (`R ≥ 0`) is covered by a finite family of open
balls `B_{‖·‖₁}(z, ε / 2)` (`ε > 0`) with cardinality at most `(8 * R / ε + 1)^d`. -/
lemma exists_finset_cover_ball_half_l1 (d : ℕ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ Z : Finset (PiLp 1 (fun _ : Fin d ↦ ℝ)),
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) R ⊆ (⋃ z ∈ Z, Metric.ball z (ε / 2)) ∧
        (Z.card : ℝ) ≤ (8 * R / ε + 1) ^ d := by
  let δ : ℝ≥0 := ⟨ε / 4, by positivity⟩
  let A : Set (PiLp 1 (fun _ : Fin d ↦ ℝ)) := Metric.closedBall 0 R
  let m : ℝ≥0∞ := ENNReal.ofReal ((2 ^ d / (d ! : ℝ)) * (ε / 8) ^ d)
  have hm_pos : 0 < (2 ^ d / (d ! : ℝ)) * (ε / 8) ^ d := by positivity
  have hm_ne0 : m ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
  have hm_ball : ∀ x : PiLp 1 (fun _ : Fin d ↦ ℝ),
      x ∈ A → m ≤ l1Volume d (Metric.closedBall x ((δ : ℝ) / 2)) := fun x _ ↦ by
    have hrad : (δ : ℝ) / 2 = ε / 8 := by change (ε / 4) / 2 = ε / 8; ring
    rw [hrad, l1Volume_closedBall d x (by positivity)]
  have hcthick : Metric.cthickening ((δ : ℝ) / 2) A ⊆
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) (R + ε / 8) := by
    intro x hx
    rw [Metric.mem_closedBall]
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hinf : Metric.infEDist x A < ENNReal.ofReal (ε / 8 + η) := by
      refine (Metric.mem_cthickening_iff.mp hx).trans_lt ?_
      have hrad : (δ : ℝ) / 2 = ε / 8 := by change (ε / 4) / 2 = ε / 8; ring
      rw [hrad]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hη)
    obtain ⟨y, hyA, hyx⟩ := Metric.infEDist_lt_iff.mp hinf
    have hdy : dist x y < ε / 8 + η := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hyx
    have hy0 : dist y 0 ≤ R := Metric.mem_closedBall.mp hyA
    linarith [dist_triangle x y 0]
  have hthick_le : l1Volume d (Metric.cthickening ((δ : ℝ) / 2) A) ≤
      ENNReal.ofReal ((2 ^ d / (d ! : ℝ)) * (R + ε / 8) ^ d) :=
    (measure_mono hcthick).trans_eq (l1Volume_closedBall d 0 (by positivity))
  have hthick_fin : l1Volume d (Metric.cthickening ((δ : ℝ) / 2) A) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hthick_le
  obtain ⟨Z, _, hZcov, _, hZcard⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall (μ := l1Volume d)
      hm_ball hm_ne0 hthick_fin
  refine ⟨Z, ?_, ?_⟩
  · refine (Metric.isCover_iff_subset_iUnion_closedBall.mp hZcov).trans ?_
    refine Set.iUnion₂_mono fun z _ ↦ Metric.closedBall_subset_ball ?_
    change ε / 4 < ε / 2
    linarith
  · have hmul_le : ENNReal.ofReal ((Z.card : ℝ) * ((2 ^ d / (d ! : ℝ)) * (ε / 8) ^ d)) ≤
        ENNReal.ofReal ((2 ^ d / (d ! : ℝ)) * (R + ε / 8) ^ d) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact hZcard.trans hthick_le
    have hreal : (Z.card : ℝ) * ((2 ^ d / (d ! : ℝ)) * (ε / 8) ^ d) ≤
        (2 ^ d / (d ! : ℝ)) * (R + ε / 8) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_le
    have hcoeff : (0 : ℝ) < 2 ^ d / (d ! : ℝ) := by positivity
    have he8 : (0 : ℝ) < (ε / 8) ^ d := by positivity
    have hdiv : (Z.card : ℝ) ≤ (R + ε / 8) ^ d / (ε / 8) ^ d := by
      rw [le_div_iff₀ he8]
      exact le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm, mul_comm] using hreal)
        hcoeff
    refine hdiv.trans_eq ?_
    rw [← div_pow]
    congr 1
    field_simp [hε.ne']

end GoalWeakAndCovering

/-! ## 5. Corollary `cor:probabilistic` and Joint Intended-Domain Witnesses -/
section ProbabilisticCorollary

/-- Every bounded closed ball `overline{B}_{‖·‖₁}(0, R)` (`R ≥ 0`) is almost surely contained
in the eventually burned set `B` (lines 235–245). -/
theorem prob_closedBall_not_subset_eventuallyBurned_eq_zero
    {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    (hN : IsPoissonRandomMeasure P N (burningIntensity d T y))
    {R : ℝ} (hR : 0 ≤ R) :
    P {ω | ¬ Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) R ⊆ eventuallyBurned d T (N ω)} =
      0 := by
  have hlim : Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal ((8 * R / ε + 1) ^ d * Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_poly_mul_exp_neg_integral hd hy (8 * R))
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P {ω | ¬ Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) R ⊆
        eventuallyBurned d T (N ω)} ≤
        ENNReal.ofReal ((8 * R / ε + 1) ^ d * Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)) := by
    filter_upwards [Ioo_mem_nhdsGT hy.1.pos] with ε hε
    obtain ⟨Z, hZcov, hZcard⟩ := exists_finset_cover_ball_half_l1 d hR hε.1
    have hsub : {ω | ¬ Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) R ⊆
        eventuallyBurned d T (N ω)} ⊆
        ⋃ z ∈ Z, {ω | ¬ Metric.ball z (ε / 2) ⊆ eventuallyBurned d T (N ω)} := by
      intro ω hω
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnone
      exact hω (hZcov.trans (Set.iUnion₂_subset hnone))
    have hunion := (measure_mono hsub).trans (measure_biUnion_finset_le (μ := P) Z
      (fun z ↦ {ω | ¬ Metric.ball z (ε / 2) ⊆ eventuallyBurned d T (N ω)}))
    have hterm : ∀ z ∈ Z,
        P {ω | ¬ Metric.ball z (ε / 2) ⊆ eventuallyBurned d T (N ω)} ≤
          ENNReal.ofReal (Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)) := fun z _ ↦
      prob_not_ball_half_subset_eventuallyBurned_le hy.1 hN hε.1 hε.2.le z
    refine hunion.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (Z.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s))
        ≤ ENNReal.ofReal ((8 * R / ε + 1) ^ d) *
            ENNReal.ofReal (Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)) := by
          gcongr
          simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hZcard
      _ = ENNReal.ofReal ((8 * R / ε + 1) ^ d * Real.exp (-∫ s in (0 : ℝ)..(T - ε), y s)) := by
          rw [← ENNReal.ofReal_mul
            (pow_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hR) hε.1.le) zero_le_one)
              d)]
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle_ev) bot_le

/-- **Corollary `cor:probabilistic` (eventual set form, lines 150–153 & 219)**:
almost surely, `eventuallyBurned d T (N ω) = Set.univ` for every `d ≥ 1`, maximal Blasius solution
`(T, y)`, and Poisson random measure `N` of intensity `dx ⊗ y^(d)(t) dt`. -/
theorem ae_eventuallyBurned_eq_univ
    {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    (hN : IsPoissonRandomMeasure P N (burningIntensity d T y)) :
    ∀ᵐ ω ∂P, eventuallyBurned d T (N ω) = Set.univ := by
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂P,
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) n ⊆ eventuallyBurned d T (N ω) := fun n ↦
    prob_closedBall_not_subset_eventuallyBurned_eq_zero hd hy hN (Nat.cast_nonneg n)
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  ext z
  simp only [Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge (dist z (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)))
  exact hω n (Metric.mem_closedBall.mpr hn)

/-- **Corollary `cor:probabilistic` (lines 150–153)**:
almost surely, the whole of `ℝ^d` is burned eventually by the process:
`⋃ t ∈ [0, T), B(t) = ℝ^d`. -/
theorem ae_iUnion_burnedByTime_eq_univ
    {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))}
    (hN : IsPoissonRandomMeasure P N (burningIntensity d T y)) :
    ∀ᵐ ω ∂P, (⋃ t ∈ Set.Ico 0 T, burnedByTime d T (N ω) t) = Set.univ := by
  filter_upwards [ae_eventuallyBurned_eq_univ hd hy hN] with ω hω
  simpa only [iUnion_burnedByTime_eq_eventuallyBurned] using hω

/-- **Joint intended-domain witness (general `d ≥ 1`)**:
`(burningIntensity d T y).poissonLaw` jointly realizes `IsProbabilityMeasure`,
`IsPoissonRandomMeasure`, exact intensity compensation, and `cor:probabilistic`. -/
theorem cor_probabilistic_witness {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    ∃ (P : Measure (Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))))
      (N : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T)) →
        Measure (PiLp 1 (fun _ : Fin d ↦ ℝ) × ↥(Set.Ico (0 : ℝ) T))),
      IsProbabilityMeasure P ∧
      IsPoissonRandomMeasure P N (burningIntensity d T y) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ z,
        iteratedDerivWithin d y (Set.Ico 0 T) t * P.real {ω | z ∉ burnedByTime d T (N ω) t} = 1) ∧
      (∀ᵐ ω ∂P, (⋃ t ∈ Set.Ico 0 T, burnedByTime d T (N ω) t) = Set.univ) := by
  have := hy.1.sigmaFinite_burningIntensity
  let Λ := burningIntensity d T y
  have hN : IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Λ.laplaceFunctional_poissonLaw hf
  refine ⟨Λ.poissonLaw, id, hN.isProbabilityMeasure, hN, fun t ht z ↦ ?_, ?_⟩
  · exact iteratedDerivWithin_mul_probReal_notMem_burnedByTime hy.1 hN ht z
  · exact ae_iUnion_burnedByTime_eq_univ hd hy hN

/-- **Joint intended-domain witness (`d = 1`, explicit `y(t) = √2 * tan(t / √2)`)**:
`(burningIntensity 1 (π / √2) blasiusSolOne).poissonLaw` realizes all hypotheses of
`cor:probabilistic` and exact intensity compensation on `[0, π / √2)`. -/
theorem cor_probabilistic_one_witness :
    ∃ P : Measure (Measure (PiLp 1 (fun _ : Fin 1 ↦ ℝ) ×
        ↥(Set.Ico (0 : ℝ) (Real.pi / Real.sqrt 2)))),
      IsProbabilityMeasure P ∧
      IsPoissonRandomMeasure P id (burningIntensity 1 (Real.pi / Real.sqrt 2) blasiusSolOne) ∧
      (∀ t ∈ Set.Ico 0 (Real.pi / Real.sqrt 2), ∀ z,
        iteratedDerivWithin 1 blasiusSolOne (Set.Ico 0 (Real.pi / Real.sqrt 2)) t *
          P.real {ω | z ∉ burnedByTime 1 (Real.pi / Real.sqrt 2) ω t} = 1) ∧
      (∀ᵐ ω ∂P,
        (⋃ t ∈ Set.Ico 0 (Real.pi / Real.sqrt 2), burnedByTime 1 (Real.pi / Real.sqrt 2) ω t) =
          Set.univ) := by
  let T := Real.pi / Real.sqrt 2
  let Λ := burningIntensity 1 T blasiusSolOne
  have hy := isMaximalBlasiusSol_one
  have := hy.1.sigmaFinite_burningIntensity
  have hN : IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
      Λ.laplaceFunctional_poissonLaw hf
  refine ⟨Λ.poissonLaw, hN.isProbabilityMeasure, hN, fun t ht z ↦ ?_, ?_⟩
  · exact iteratedDerivWithin_mul_probReal_notMem_burnedByTime hy.1 hN ht z
  · exact ae_iUnion_burnedByTime_eq_univ le_rfl hy hN

/-- **Non-tautological negative witness**: the zero point configuration burns nothing, so
`eventuallyBurned d T 0 ≠ Set.univ`. -/
theorem not_eventuallyBurned_eq_univ_zero (d : ℕ) (T : ℝ) :
    eventuallyBurned d T 0 ≠ Set.univ := by
  intro h
  have hmem : (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) ∈ eventuallyBurned d T 0 := h.symm ▸ Set.mem_univ _
  simp [eventuallyBurned_def] at hmem

end ProbabilisticCorollary

end ProbabilityTheory
end Papers.arxiv_2502_15673
