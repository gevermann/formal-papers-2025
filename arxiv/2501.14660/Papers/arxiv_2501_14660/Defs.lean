module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Constructions.SumProd
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Ambient Torus, Wasserstein Geometry, Empirical Measures, and Torus Derivatives

This module defines the `d`-dimensional `2π`-periodic `ℓ¹` torus `Torus d`, its `ℓ¹` tangent
space `TangentL1 d`, minimal-norm coordinate lifts, the normalized Haar probability measure, the
`p`-Wasserstein distance and its equivalence with narrow convergence on the compact torus,
empirical particle measures, the quantitative propagation-of-chaos rate `chaosRate`, and
first-order tangent-space derivatives along torus curves for `arXiv:2501.14660v1`. All results in
this module are proved under standard Lean axioms.

## Source correspondence

* Section 2.1–2.2 (`sec:prelim`, `sub:trdata`): `Torus`, `TangentL1`, `toTorus`, `liftMinNorm`,
  `uniformTorusMeasure`, `wassersteinDist`, `empiricalTorusMeasure`, `chaosRate`.
* Section 2.3 (`particleN`, `MKV`): `HasTorusDerivWithinAt`,
  `hasTorusDerivWithinAt_Icc_iff_eq_add_toTorus_integral`.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal

/-- Scoped positivity witness for the torus period `2 * π`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Ambient torus and tangent space -/

/-- The `d`-dimensional `2π`-periodic torus endowed with the `ℓ¹` metric and norm. -/
abbrev Torus (d : ℕ) : Type := PiLp 1 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))

/-- The `d`-dimensional real tangent space endowed with the `ℓ¹` norm. -/
abbrev TangentL1 (d : ℕ) : Type := PiLp 1 (fun _ : Fin d ↦ ℝ)

/-- Compactness of the `d`-dimensional `2π`-periodic `ℓ¹` torus. -/
scoped instance instCompactSpaceTorus (d : ℕ) : CompactSpace (Torus d) :=
  (PiLp.homeomorph 1 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))).symm.compactSpace

/-- Metric boundedness of the `d`-dimensional `2π`-periodic `ℓ¹` torus. -/
scoped instance instBoundedSpaceTorus (d : ℕ) : BoundedSpace (Torus d) :=
  ⟨isCompact_univ.isBounded⟩

/-- Second-countability of the `d`-dimensional `2π`-periodic `ℓ¹` torus. -/
scoped instance instSecondCountableTopologyTorus (d : ℕ) : SecondCountableTopology (Torus d) :=
  PiLp.secondCountableTopology 1 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))

/-- Borel sigma-algebra shortcut on the `d`-dimensional `2π`-periodic `ℓ¹` torus. -/
scoped instance instBorelSpaceTorus (d : ℕ) : BorelSpace (Torus d) :=
  PiLp.borelSpace 1

/-- Coordinatewise quotient homomorphism projecting the `ℓ¹` tangent space onto the `2π`-periodic
`ℓ¹` torus. -/
noncomputable def toTorus (d : ℕ) : TangentL1 d →+ Torus d where
  toFun v := WithLp.toLp 1 (fun i ↦ (v i : AddCircle (2 * Real.pi)))
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

theorem toTorus_def (d : ℕ) :
    (toTorus d : TangentL1 d → Torus d) =
      fun v ↦ WithLp.toLp 1 (fun i ↦ (v i : AddCircle (2 * Real.pi))) := by rfl

/-- Explicit `WithLp.toLp` representation of `toTorus`. -/
theorem toTorus_eq_toLp {d : ℕ} (v : TangentL1 d) :
    toTorus d v = WithLp.toLp 1 (fun i ↦ (v i : AddCircle (2 * Real.pi))) := by rfl

@[simp]
theorem toTorus_apply {d : ℕ} (v : TangentL1 d) (i : Fin d) :
    toTorus d v i = (v i : AddCircle (2 * Real.pi)) := by rfl

/-- The quotient projection `toTorus` does not increase the `ℓ¹` norm. -/
theorem norm_toTorus_le {d : ℕ} (v : TangentL1 d) : ‖toTorus d v‖ ≤ ‖v‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum fun i _ ↦ QuotientAddGroup.norm_mk_le_norm

/-- The quotient projection `toTorus` is `1`-Lipschitz. -/
theorem lipschitzWith_toTorus (d : ℕ) : LipschitzWith 1 (toTorus d) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_toTorus_le (u - v)

/-- Continuity of the quotient projection `toTorus`. -/
theorem continuous_toTorus (d : ℕ) : Continuous (toTorus d) :=
  (lipschitzWith_toTorus d).continuous

/-- Borel measurability of the quotient projection `toTorus`. -/
theorem measurable_toTorus (d : ℕ) : Measurable (toTorus d) :=
  (continuous_toTorus d).measurable

/-- Uniform `ℓ¹` norm bound `‖θ‖ ≤ d * π` on the `d`-dimensional `2π`-periodic torus. -/
theorem norm_torus_le {d : ℕ} (θ : Torus d) : ‖θ‖ ≤ d * Real.pi := by
  rw [PiLp.norm_eq_of_L1]
  have hcoord : ∀ i : Fin d, ‖θ i‖ ≤ Real.pi := fun i ↦ by
    have h := AddCircle.norm_le_half_period (p := 2 * Real.pi) (x := θ i) Real.two_pi_pos.ne'
    rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at h
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)

/-- Uniform `ℓ¹` diameter bound `dist θ η ≤ 2 * d * π` on the `d`-dimensional torus. -/
theorem dist_torus_le {d : ℕ} (θ η : Torus d) : dist θ η ≤ 2 * d * Real.pi := by
  rw [dist_eq_norm]
  have h := norm_torus_le (θ - η)
  have hpi : 0 ≤ (d : ℝ) * Real.pi := by positivity
  linarith

/-- Minimal-norm representative in `[-π, π)^d` of a point on the `2π`-periodic `ℓ¹` torus. -/
noncomputable def liftMinNorm {d : ℕ} (θ : Torus d) : TangentL1 d :=
  WithLp.toLp 1 (fun i ↦ (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ i) : ℝ))

theorem liftMinNorm_def (d : ℕ) :
    (@liftMinNorm d : Torus d → TangentL1 d) =
      fun θ ↦ WithLp.toLp 1 (fun i ↦ (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ i) : ℝ)) := by
  rfl

@[simp]
theorem liftMinNorm_apply {d : ℕ} (θ : Torus d) (i : Fin d) :
    liftMinNorm θ i = (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ i) : ℝ) := by rfl

/-- Each coordinate of `liftMinNorm θ` has absolute value at most `π`. -/
theorem abs_liftMinNorm_apply_le {d : ℕ} (θ : Torus d) (i : Fin d) :
    |liftMinNorm θ i| ≤ Real.pi := by
  have hmem := (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ i)).2
  rw [liftMinNorm_apply, abs_le]
  exact ⟨hmem.1, by linarith [hmem.2]⟩

@[simp]
theorem toTorus_liftMinNorm {d : ℕ} (θ : Torus d) : toTorus d (liftMinNorm θ) = θ := by
  ext i; rw [toTorus_apply, liftMinNorm_apply, AddCircle.coe_equivIco]

@[simp]
theorem norm_liftMinNorm {d : ℕ} (θ : Torus d) : ‖liftMinNorm θ‖ = ‖θ‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have habs : |liftMinNorm θ i| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
    exact abs_liftMinNorm_apply_le θ i
  have hcoe : ((liftMinNorm θ i : ℝ) : AddCircle (2 * Real.pi)) = θ i := by
    rw [liftMinNorm_apply, AddCircle.coe_equivIco]
  rw [Real.norm_eq_abs, ← hcoe,
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs]

/-- Borel measurability of the minimal-norm representative map `liftMinNorm`. -/
theorem measurable_liftMinNorm (d : ℕ) : Measurable (@liftMinNorm d) := by
  refine (WithLp.measurable_toLp 1 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hcoord : Measurable fun θ : Torus d ↦ θ i :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 1 _)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable.comp hcoord)

/-- Normalized uniform Haar probability measure on the `d`-dimensional `2π`-periodic torus. -/
noncomputable def uniformTorusMeasure (d : ℕ) : ProbabilityMeasure (Torus d) :=
  ⟨(Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle)).map (WithLp.toLp 1),
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 1 _).aemeasurable).mpr
      inferInstance⟩

theorem uniformTorusMeasure_def (d : ℕ) :
    uniformTorusMeasure d =
      ⟨(Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle)).map (WithLp.toLp 1),
        (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 1 _).aemeasurable).mpr
          inferInstance⟩ := by rfl

@[simp]
theorem uniformTorusMeasure_toMeasure (d : ℕ) :
    (uniformTorusMeasure d : Measure (Torus d)) =
      (Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle)).map (WithLp.toLp 1) := by rfl

/-! ### Wasserstein distance and equivalence with narrow convergence on the torus -/

private theorem measurable_edist_torus (d : ℕ) :
    Measurable fun z : Torus d × Torus d ↦ edist z.1 z.2 :=
  continuous_edist.measurable

/-- Real-valued `p`-Wasserstein distance between probability measures on the `ℓ¹` torus. -/
noncomputable def wassersteinDist (p : ℝ≥0∞) {d : ℕ}
    (μ ν : ProbabilityMeasure (Torus d)) : ℝ :=
  (TauCeti.wassersteinEDist p (μ : Measure (Torus d)) (ν : Measure (Torus d))).toReal

theorem wassersteinDist_def (p : ℝ≥0∞) (d : ℕ) :
    (@wassersteinDist p d) =
      fun (μ ν : ProbabilityMeasure (Torus d)) ↦
        (TauCeti.wassersteinEDist p (μ : Measure (Torus d)) (ν : Measure (Torus d))).toReal := by
  rfl

theorem wassersteinDist_apply (p : ℝ≥0∞) {d : ℕ} (μ ν : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ ν =
      (TauCeti.wassersteinEDist p (μ : Measure (Torus d)) (ν : Measure (Torus d))).toReal := by
  rfl

/-- Finiteness of the extended `p`-Wasserstein distance on the bounded torus. -/
theorem wassersteinEDist_torus_ne_top {d : ℕ} {p : ℝ≥0∞}
    (μ ν : ProbabilityMeasure (Torus d)) :
    TauCeti.wassersteinEDist p (μ : Measure (Torus d)) (ν : Measure (Torus d)) ≠ ∞ := by
  have hμ : TauCeti.HasFiniteMoment p (μ : Measure (Torus d)) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure (Torus d))
  have hν : TauCeti.HasFiniteMoment p (ν : Measure (Torus d)) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (ν : Measure (Torus d))
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (measurable_edist_torus d) hμ).mp hν

@[simp]
theorem ofReal_wassersteinDist {d : ℕ} (p : ℝ≥0∞) (μ ν : ProbabilityMeasure (Torus d)) :
    ENNReal.ofReal (wassersteinDist p μ ν) =
      TauCeti.wassersteinEDist p (μ : Measure (Torus d)) (ν : Measure (Torus d)) :=
  ENNReal.ofReal_toReal (wassersteinEDist_torus_ne_top μ ν)

/-- Nonnegativity of `wassersteinDist`. -/
theorem wassersteinDist_nonneg {d : ℕ} (p : ℝ≥0∞) (μ ν : ProbabilityMeasure (Torus d)) :
    0 ≤ wassersteinDist p μ ν :=
  ENNReal.toReal_nonneg

@[simp]
theorem wassersteinDist_self {d : ℕ} (p : ℝ≥0∞) (μ : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ μ = 0 := by
  rw [wassersteinDist_apply,
    TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_edist_torus d),
    ENNReal.toReal_zero]

/-- Symmetry of `wassersteinDist`. -/
theorem wassersteinDist_comm {d : ℕ} (p : ℝ≥0∞) (μ ν : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ ν = wassersteinDist p ν μ := by
  rw [wassersteinDist_apply, wassersteinDist_apply,
    TauCeti.wassersteinEDist_comm (measurable_edist_torus d)]

/-- Definiteness of `wassersteinDist` for nonzero exponents `p ≠ 0`. -/
theorem wassersteinDist_eq_zero_iff {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (μ ν : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ ν = 0 ↔ μ = ν := by
  rw [wassersteinDist_apply, ENNReal.toReal_eq_zero_iff]
  simp only [wassersteinEDist_torus_ne_top μ ν, or_false]
  refine ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective
    (TauCeti.eq_of_wassersteinEDist_eq_zero hp _ _ h), fun h ↦ ?_⟩
  subst h
  exact TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_edist_torus d) p _

/-- Triangle inequality for `wassersteinDist` when `1 ≤ p`. -/
theorem wassersteinDist_triangle {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν ρ : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ ρ ≤ wassersteinDist p μ ν + wassersteinDist p ν ρ := by
  rw [wassersteinDist_apply, wassersteinDist_apply, wassersteinDist_apply,
    ← ENNReal.toReal_add (wassersteinEDist_torus_ne_top μ ν) (wassersteinEDist_torus_ne_top ν ρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨wassersteinEDist_torus_ne_top μ ν,
      wassersteinEDist_torus_ne_top ν ρ⟩)
    (TauCeti.wassersteinEDist_triangle (measurable_edist_torus d) hp _ _ _)

/-- Monotonicity of `wassersteinDist` in the exponent `p`. -/
theorem wassersteinDist_mono_exponent {d : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (μ ν : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ ν ≤ wassersteinDist q μ ν :=
  ENNReal.toReal_mono (wassersteinEDist_torus_ne_top μ ν)
    (TauCeti.wassersteinEDist_mono_exponent hpq _ _)

/-- Comparison `W₁(μ, ν) ≤ W₂(μ, ν)` between first and second Wasserstein distances. -/
theorem wassersteinDist_one_le_two {d : ℕ} (μ ν : ProbabilityMeasure (Torus d)) :
    wassersteinDist 1 μ ν ≤ wassersteinDist 2 μ ν :=
  wassersteinDist_mono_exponent one_le_two μ ν

/-- Uniform bound `W_p(μ, ν) ≤ 2 * d * π` from the `ℓ¹` diameter of the torus. -/
theorem wassersteinDist_le_diam {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (_hp_top : p ≠ ∞)
    (μ ν : ProbabilityMeasure (Torus d)) :
    wassersteinDist p μ ν ≤ 2 * d * Real.pi := by
  have hprod := TauCeti.isCoupling_prod (μ : Measure (Torus d)) (ν : Measure (Torus d))
  have hprob : IsProbabilityMeasure ((μ : Measure (Torus d)).prod (ν : Measure (Torus d))) :=
    hprod.isProbabilityMeasure
  have hle : TauCeti.wassersteinEDist p (μ : Measure (Torus d)) (ν : Measure (Torus d)) ≤
      ENNReal.ofReal (2 * d * Real.pi) := by
    refine (TauCeti.wassersteinEDist_le hprod p).trans ?_
    refine (eLpNorm_mono_eNorm_ae (measurable_edist_torus d).aestronglyMeasurable
      (g := fun _ : Torus d × Torus d ↦ ENNReal.ofReal (2 * d * Real.pi))
      (Filter.Eventually.of_forall fun z ↦ ?_)).trans ?_
    · simp only [eNorm_eq_self, edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_torus_le z.1 z.2)
    · rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
      simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Kantorovich–Rubinstein Lipschitz integral inequality on the `ℓ¹` torus. -/
theorem abs_integral_sub_integral_le_mul_wassersteinDist_one {d : ℕ}
    {g : Torus d → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (μ ν : ProbabilityMeasure (Torus d)) :
    |∫ θ, g θ ∂(μ : Measure (Torus d)) - ∫ θ, g θ ∂(ν : Measure (Torus d))| ≤
      (K : ℝ) * wassersteinDist 1 μ ν := by
  have hμ_int : Integrable g (μ : Measure (Torus d)) :=
    (TauCeti.hasFiniteMoment_of_boundedSpace (p := 1) _).integrable_of_lipschitzWith hg
  have hν_int : Integrable g (ν : Measure (Torus d)) :=
    (TauCeti.hasFiniteMoment_of_boundedSpace (p := 1) _).integrable_of_lipschitzWith hg
  rcases eq_or_ne K 0 with rfl | hK
  · let c : ℝ := g 0
    have hconst : ∀ θ, g θ = c :=
      fun y ↦ dist_le_zero.mp (by simpa using hg.dist_le_mul y 0)
    simp [hconst]
  · have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    have hbound : ∀ π, TauCeti.IsCoupling π (μ : Measure (Torus d)) (ν : Measure (Torus d)) →
        ENNReal.ofReal ((K : ℝ)⁻¹ *
          |∫ θ, g θ ∂(μ : Measure (Torus d)) - ∫ θ, g θ ∂(ν : Measure (Torus d))|) ≤
          ∫⁻ z, edist z.1 z.2 ∂π := by
      intro π hπ
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hdist_int : Integrable (fun z : Torus d × Torus d ↦ dist z.1 z.2) π :=
        Integrable.of_bound continuous_dist.aestronglyMeasurable (2 * d * Real.pi)
          (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg dist_nonneg]; exact dist_torus_le z.1 z.2)
      have hreal : (K : ℝ)⁻¹ *
          |∫ θ, g θ ∂(μ : Measure (Torus d)) - ∫ θ, g θ ∂(ν : Measure (Torus d))| ≤
          ∫ z, dist z.1 z.2 ∂π := by
        rw [← hπ.integral_comp_fst hμ_int.aestronglyMeasurable,
          ← hπ.integral_comp_snd hν_int.aestronglyMeasurable,
          ← integral_sub (hπ.integrable_comp_fst hμ_int) (hπ.integrable_comp_snd hν_int),
          inv_mul_le_iff₀ hKpos, ← integral_const_mul]
        refine abs_integral_le_integral_abs.trans
          (integral_mono ((hπ.integrable_comp_fst hμ_int).sub
            (hπ.integrable_comp_snd hν_int)).abs (hdist_int.const_mul K) fun z ↦ ?_)
        simpa [Real.dist_eq] using hg.dist_le_mul z.1 z.2
      exact (ENNReal.ofReal_le_ofReal hreal).trans <| by
        rw [ofReal_integral_eq_lintegral_ofReal hdist_int
          (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)]
        exact lintegral_mono fun z ↦ le_of_eq (edist_dist z.1 z.2).symm
    have htc := TauCeti.le_transportCost hbound
    rw [← TauCeti.wassersteinEDist_one_eq_transportCost (measurable_edist_torus d)] at htc
    have hle := ENNReal.toReal_mono (wassersteinEDist_torus_ne_top μ ν) htc
    rw [ENNReal.toReal_ofReal (by positivity), ← wassersteinDist_apply] at hle
    exact (inv_mul_le_iff₀ hKpos).mp hle

/-- Squared `2`-Wasserstein coupling inequality for random variables with prescribed laws. -/
theorem wassersteinDist_two_sq_le_of_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F G : Ω → Torus d} {μ ν : ProbabilityMeasure (Torus d)}
    (hF : Measurable F) (hG : Measurable G)
    (hF_law : HasLaw F (μ : Measure (Torus d)) P)
    (hG_law : HasLaw G (ν : Measure (Torus d)) P) :
    wassersteinDist 2 μ ν ^ 2 ≤ ∫ ω, dist (F ω) (G ω) ^ 2 ∂P := by
  let π : Measure (Torus d × Torus d) := P.map (fun ω ↦ (F ω, G ω))
  have hFG : Measurable (fun ω ↦ (F ω, G ω)) := hF.prodMk hG
  have hπ : TauCeti.IsCoupling π (μ : Measure (Torus d)) (ν : Measure (Torus d)) :=
    ⟨(Measure.map_map measurable_fst hFG).trans hF_law.map_eq,
      (Measure.map_map measurable_snd hFG).trans hG_law.map_eq⟩
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (measurable_edist_torus d)
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top hπ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
  have hlhs : ENNReal.ofReal (wassersteinDist 2 μ ν ^ 2) =
      TauCeti.wassersteinEDist 2 (μ : Measure (Torus d)) (ν : Measure (Torus d)) ^ 2 := by
    rw [ENNReal.ofReal_pow (wassersteinDist_nonneg 2 μ ν) 2, ofReal_wassersteinDist]
  have hint : Integrable (fun ω ↦ dist (F ω) (G ω) ^ 2) P :=
    Integrable.of_bound ((continuous_dist.measurable.comp hFG).pow_const 2).aestronglyMeasurable
      ((2 * d * Real.pi) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ dist_nonneg (dist_torus_le (F ω) (G ω)) 2)
  have hrhs : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π =
      ENNReal.ofReal (∫ ω, dist (F ω) (G ω) ^ 2 ∂P) := by
    rw [lintegral_map ((measurable_edist_torus d).pow_const 2) hFG,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [edist_dist, ENNReal.ofReal_pow dist_nonneg 2]
  rw [← hlhs, hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hle

/-- Squared `2`-Wasserstein coupling inequality for pushforward probability measures. -/
theorem wassersteinDist_two_sq_map_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F G : Ω → Torus d} (hF : Measurable F) (hG : Measurable G) :
    wassersteinDist 2
        ⟨P.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance⟩
        ⟨P.map G, (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance⟩ ^ 2 ≤
      ∫ ω, dist (F ω) (G ω) ^ 2 ∂P :=
  wassersteinDist_two_sq_le_of_hasLaw P hF hG ⟨hF.aemeasurable, rfl⟩ ⟨hG.aemeasurable, rfl⟩

/-- Equivalence between narrow convergence in `ProbabilityMeasure (Torus d)` and convergence in
`wassersteinDist p` (`1 ≤ p < ∞`) on the compact `d`-dimensional torus. -/
theorem tendsto_probabilityMeasure_iff_tendsto_wassersteinDist {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {γ : Type*} {l : Filter γ}
    {μs : γ → ProbabilityMeasure (Torus d)} {μ : ProbabilityMeasure (Torus d)} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ wassersteinDist p (μs i) μ) l (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  constructor
  · intro h
    let C : ℝ≥0 := ⟨2 * d * Real.pi, by positivity⟩
    have hmin : (fun z : Torus d × Torus d ↦ min (edist z.1 z.2) C ^ p.toReal) =
        fun z ↦ edist z.1 z.2 ^ p.toReal := by
      ext z
      have hle : edist z.1 z.2 ≤ (C : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (dist_torus_le z.1 z.2)
      rw [min_eq_left hle]
    have hc := TauCeti.tendsto_transportCost_min_edist_rpow_of_tendsto_probabilityMeasure
      hp0 hp_top C h
    rw [hmin] at hc
    have hW : Tendsto
        (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure (Torus d)) (μ : Measure (Torus d)))
        l (𝓝 0) := by
      simp_rw [TauCeti.wassersteinEDist_eq_transportCost_rpow
        (measurable_edist_torus d) hp0 hp_top]
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)] using
        ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hc
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← wassersteinDist_apply] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW
  · intro hW
    let f : γ → LevyProkhorov (ProbabilityMeasure (Torus d)) :=
      fun i ↦ LevyProkhorov.ofMeasure (μs i)
    have hf : Tendsto f l (𝓝 (LevyProkhorov.ofMeasure μ)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [hW.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))] with i hi
      have hlt : TauCeti.wassersteinEDist p (μs i : Measure (Torus d)) (μ : Measure (Torus d)) <
          ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
        rw [← ofReal_wassersteinDist, ← ENNReal.ofReal_mul (half_pos hε).le, ← sq]
        exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (half_pos hε))).mpr hi
      have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
        (measurable_edist_torus d) hp hlt
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
      exact (ENNReal.toReal_mono (by finiteness) hLP).trans_lt <| by
        simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε
    exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
      (LevyProkhorov.ofMeasure μ)).comp hf

/-- Joint continuity of `wassersteinDist p` (`1 ≤ p < ∞`) with respect to the narrow topology on
`ProbabilityMeasure (Torus d)`. -/
theorem continuous_wassersteinDist {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Continuous (fun z : ProbabilityMeasure (Torus d) × ProbabilityMeasure (Torus d) ↦
      wassersteinDist p z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z : ProbabilityMeasure (Torus d) × ProbabilityMeasure (Torus d) ↦
      wassersteinDist p z.1 z₀.1) (𝓝 z₀) (𝓝 0) :=
    (tendsto_probabilityMeasure_iff_tendsto_wassersteinDist hp hp_top).mp continuousAt_fst
  have h2 : Tendsto (fun z : ProbabilityMeasure (Torus d) × ProbabilityMeasure (Torus d) ↦
      wassersteinDist p z.2 z₀.2) (𝓝 z₀) (𝓝 0) :=
    (tendsto_probabilityMeasure_iff_tendsto_wassersteinDist hp hp_top).mp continuousAt_snd
  have hsum : Tendsto (fun z : ProbabilityMeasure (Torus d) × ProbabilityMeasure (Torus d) ↦
      wassersteinDist p z.1 z₀.1 + wassersteinDist p z.2 z₀.2) (𝓝 z₀) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have htri1 : wassersteinDist p z.1 z.2 ≤
      wassersteinDist p z.1 z₀.1 + wassersteinDist p z₀.1 z₀.2 + wassersteinDist p z.2 z₀.2 := by
    calc wassersteinDist p z.1 z.2
        ≤ wassersteinDist p z.1 z₀.1 + wassersteinDist p z₀.1 z.2 :=
          wassersteinDist_triangle hp z.1 z₀.1 z.2
      _ ≤ wassersteinDist p z.1 z₀.1 +
            (wassersteinDist p z₀.1 z₀.2 + wassersteinDist p z₀.2 z.2) :=
          add_le_add_right (wassersteinDist_triangle hp z₀.1 z₀.2 z.2) _
      _ = wassersteinDist p z.1 z₀.1 + wassersteinDist p z₀.1 z₀.2 +
            wassersteinDist p z.2 z₀.2 := by
          rw [wassersteinDist_comm p z₀.2 z.2]; ring
  have htri2 : wassersteinDist p z₀.1 z₀.2 ≤
      wassersteinDist p z.1 z₀.1 + wassersteinDist p z.1 z.2 + wassersteinDist p z.2 z₀.2 := by
    calc wassersteinDist p z₀.1 z₀.2
        ≤ wassersteinDist p z₀.1 z.1 + wassersteinDist p z.1 z₀.2 :=
          wassersteinDist_triangle hp z₀.1 z.1 z₀.2
      _ ≤ wassersteinDist p z₀.1 z.1 +
            (wassersteinDist p z.1 z.2 + wassersteinDist p z.2 z₀.2) :=
          add_le_add_right (wassersteinDist_triangle hp z.1 z.2 z₀.2) _
      _ = wassersteinDist p z.1 z₀.1 + wassersteinDist p z.1 z.2 +
            wassersteinDist p z.2 z₀.2 := by
          rw [wassersteinDist_comm p z₀.1 z.1]; ring
  exact ⟨by linarith, by linarith⟩

/-- Joint continuity on product sets for `wassersteinDist p` along narrowly continuous measure
curves. -/
theorem continuousOn_wassersteinDist_of_continuousOn {d : ℕ} {p : ℝ≥0∞}
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {t : Set β}
    {μ : α → ProbabilityMeasure (Torus d)} {ν : β → ProbabilityMeasure (Torus d)}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hμ : ContinuousOn μ s) (hν : ContinuousOn ν t) :
    ContinuousOn (fun z : α × β ↦ wassersteinDist p (μ z.1) (ν z.2)) (s ×ˢ t) :=
  (continuous_wassersteinDist hp hp_top).comp_continuousOn (hμ.prodMap hν)

/-- Uniform continuity on `[0, T] × [0, T]` of `(s₁, s₂) ↦ wassersteinDist p (μ s₁) (μ s₂)` for a
narrowly continuous curve `μ` on `[0, T]`. -/
theorem uniformContinuousOn_wassersteinDist_of_continuousOn {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {μ : ℝ → ProbabilityMeasure (Torus d)} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hμ : ContinuousOn μ (Icc 0 T)) :
    UniformContinuousOn (fun z : ℝ × ℝ ↦ wassersteinDist p (μ z.1) (μ z.2))
      (Icc 0 T ×ˢ Icc 0 T) :=
  (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (continuousOn_wassersteinDist_of_continuousOn hp hp_top hμ hμ)

/-! ### Empirical torus measure and propagation-of-chaos rate -/

/-- Empirical probability measure associated with `N` particles on the `d`-dimensional torus. -/
noncomputable def empiricalTorusMeasure {d N : ℕ} [NeZero N]
    (Θ : Fin N → Torus d) : ProbabilityMeasure (Torus d) :=
  TauCeti.Probability.empiricalMeasureOfFintype Θ

theorem empiricalTorusMeasure_def (d N : ℕ) [NeZero N] :
    (@empiricalTorusMeasure d N _) = TauCeti.Probability.empiricalMeasureOfFintype := by rfl

/-- Explicit representation of `empiricalTorusMeasure Θ` as an average of Dirac point masses. -/
theorem empiricalTorusMeasure_toMeasure {d N : ℕ} [NeZero N] (Θ : Fin N → Torus d) :
    (empiricalTorusMeasure Θ : Measure (Torus d)) =
      ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (Θ i) := by
  simp [empiricalTorusMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]

@[simp]
theorem integral_empiricalTorusMeasure {d N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Θ : Fin N → Torus d) (f : Torus d → E) :
    ∫ y, f y ∂(empiricalTorusMeasure Θ : Measure (Torus d)) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, f (Θ i) := by
  rw [empiricalTorusMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin]

/-- Continuity of the empirical torus measure map in the narrow topology. -/
theorem continuous_empiricalTorusMeasure (d N : ℕ) [NeZero N] :
    Continuous (@empiricalTorusMeasure d N _) :=
  TauCeti.Probability.continuous_empiricalMeasureOfFintype

/-- Borel measurability of the empirical torus measure map. -/
theorem measurable_empiricalTorusMeasure (d N : ℕ) [NeZero N] :
    Measurable (@empiricalTorusMeasure d N _) :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype

/-- Continuity of `Θ ↦ wassersteinDist p (empiricalTorusMeasure Θ) μ` for `1 ≤ p < ∞`. -/
theorem continuous_wassersteinDist_empiricalTorusMeasure {d N : ℕ} [NeZero N] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ : ProbabilityMeasure (Torus d)) :
    Continuous (fun Θ : Fin N → Torus d ↦ wassersteinDist p (empiricalTorusMeasure Θ) μ) :=
  (continuous_wassersteinDist hp hp_top).comp
    ((continuous_empiricalTorusMeasure d N).prodMk continuous_const)

/-- Measurability of `Θ ↦ wassersteinDist p (empiricalTorusMeasure Θ) μ` for `1 ≤ p < ∞`. -/
theorem measurable_wassersteinDist_empiricalTorusMeasure {d N : ℕ} [NeZero N] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ : ProbabilityMeasure (Torus d)) :
    Measurable (fun Θ : Fin N → Torus d ↦ wassersteinDist p (empiricalTorusMeasure Θ) μ) :=
  (continuous_wassersteinDist_empiricalTorusMeasure hp hp_top μ).measurable

/-- Empirical `2`-Wasserstein coupling inequality bounding the squared distance between two
`N`-particle empirical measures by the average squared particle displacement. -/
theorem wassersteinDist_sq_empiricalTorusMeasure_le {d N : ℕ} [NeZero N]
    (Θ Ξ : Fin N → Torus d) :
    wassersteinDist 2 (empiricalTorusMeasure Θ) (empiricalTorusMeasure Ξ) ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Θ i - Ξ i‖ ^ 2 := by
  let P : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  have hP : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hΘ : HasLaw Θ (empiricalTorusMeasure Θ : Measure (Torus d)) P :=
    ⟨(measurable_of_countable Θ).aemeasurable,
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn Θ).symm⟩
  have hΞ : HasLaw Ξ (empiricalTorusMeasure Ξ : Measure (Torus d)) P :=
    ⟨(measurable_of_countable Ξ).aemeasurable,
      (TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn Ξ).symm⟩
  refine (wassersteinDist_two_sq_le_of_hasLaw P (measurable_of_countable Θ)
    (measurable_of_countable Ξ) hΘ hΞ).trans_eq ?_
  have hP_emp : P = (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin N → Fin N) :
      Measure (Fin N)) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id]
  rw [hP_emp, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fintype.card_fin, dist_eq_norm, smul_eq_mul]

/-- Quantitative dimension-dependent convergence rate `N ^ (-2 / d) + N ^ (-1 / 2)` for
propagation of chaos on the `d`-dimensional torus. -/
noncomputable def chaosRate (d N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) + (N : ℝ) ^ (-(1 : ℝ) / 2)

theorem chaosRate_def (d : ℕ) :
    chaosRate d =
      fun N : ℕ ↦ (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) + (N : ℝ) ^ (-(1 : ℝ) / 2) := by rfl

@[simp]
theorem chaosRate_apply (d N : ℕ) :
    chaosRate d N = (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) + (N : ℝ) ^ (-(1 : ℝ) / 2) := by rfl

/-- Nonnegativity of `chaosRate d N`. -/
theorem chaosRate_nonneg (d N : ℕ) : 0 ≤ chaosRate d N := by rw [chaosRate_apply]; positivity

/-- Strict positivity of `chaosRate d N` for `0 < N`. -/
theorem chaosRate_pos (d : ℕ) {N : ℕ} (hN : 0 < N) : 0 < chaosRate d N := by
  rw [chaosRate_apply]; have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN; positivity

/-- Decay `chaosRate d N → 0` as `N → ∞` for any positive dimension `0 < d`. -/
theorem tendsto_chaosRate_atTop_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (chaosRate d) atTop (𝓝 0) := by
  have hd_pos : 0 < (2 : ℝ) / (d : ℝ) := div_pos zero_lt_two (Nat.cast_pos.mpr hd)
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hd_pos).comp tendsto_natCast_atTop_atTop).congr
      fun N ↦ by rw [Function.comp_apply, neg_div]
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr fun N ↦ by rw [Function.comp_apply, neg_div]
  rw [chaosRate_def]
  simpa only [add_zero] using h1.add h2

/-! ### First-order tangent-space derivatives along torus curves -/

/-- First-order tangent-space differentiability of a torus-valued curve within a real subset. -/
def HasTorusDerivWithinAt {d : ℕ} (γ : ℝ → Torus d) (v : TangentL1 d)
    (s : Set ℝ) (t : ℝ) : Prop :=
  Tendsto (fun t' ↦ (|t' - t|)⁻¹ * ‖γ t' - γ t - toTorus d ((t' - t) • v)‖)
    (𝓝[s \ {t}] t) (𝓝 0)

theorem hasTorusDerivWithinAt_def {d : ℕ} :
    (@HasTorusDerivWithinAt d) = fun γ v s t ↦
      Tendsto (fun t' ↦ (|t' - t|)⁻¹ * ‖γ t' - γ t - toTorus d ((t' - t) • v)‖)
        (𝓝[s \ {t}] t) (𝓝 0) := by rfl

@[simp]
theorem hasTorusDerivWithinAt_iff {d : ℕ} {γ : ℝ → Torus d} {v : TangentL1 d}
    {s : Set ℝ} {t : ℝ} :
    HasTorusDerivWithinAt γ v s t ↔
      Tendsto (fun t' ↦ (|t' - t|)⁻¹ * ‖γ t' - γ t - toTorus d ((t' - t) • v)‖)
        (𝓝[s \ {t}] t) (𝓝 0) := by rfl

private theorem hasDerivWithinAt_integral_of_continuousOn {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → TangentL1 d} (hw : ContinuousOn w (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, w s) (w t) (Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min T u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc 0 T := fun u ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_id : ∀ u ∈ Icc 0 T, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  let wExt : ℝ → TangentL1 d := fun u ↦ w (clamp u)
  have hwExt_cont : Continuous wExt := hw.comp_continuous hclamp_cont hclamp_mem
  have hderivExt : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, wExt s) (wExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hwExt_cont.intervalIntegrable _ _)
      hwExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hwExt_cont.continuousAt
  have hderivExt' : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, wExt s) (w t) t := by
    simpa only [wExt, hclamp_id t ht] using hderivExt
  have hcongr : ∀ u ∈ Icc 0 T, (∫ s in (0 : ℝ)..u, w s) = ∫ s in (0 : ℝ)..u, wExt s := by
    intro u hu
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hs
    exact congr_arg w (hclamp_id s ⟨hs.1, hs.2.trans hu.2⟩).symm
  exact hderivExt'.hasDerivWithinAt.congr hcongr (hcongr t ht)

private theorem norm_quotientDerivWithinAt_Icc_iff_of_primitive
    {G E : Type*} [NormedAddCommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (proj : E →+ G) (hproj_norm : ∀ v, ‖proj v‖ ≤ ‖v‖) (hproj_cont : Continuous proj)
    {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → G} {w W : ℝ → E} (hW0 : W 0 = 0)
    (hW_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (w t) (Icc 0 T) t) :
    ((∀ t ∈ Icc 0 T,
        Tendsto (fun t' ↦ (|t' - t|)⁻¹ * ‖γ t' - γ t - proj ((t' - t) • w t)‖)
          (𝓝[Icc 0 T \ {t}] t) (𝓝 0)) ∧
      ContinuousOn γ (Icc 0 T)) ↔
      ∀ t ∈ Icc 0 T, γ t = γ 0 + proj (W t) := by
  constructor
  · rintro ⟨hγ_deriv, -⟩
    let δ : ℝ → G := fun t ↦ γ t - γ 0 - proj (W t)
    let φ : ℝ → ℝ := fun t ↦ ‖δ t‖
    have hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ 0 (Icc 0 T) t := by
      intro t ht
      rw [hasDerivWithinAt_iff_tendsto]
      have hW_tend := (hasDerivWithinAt_iff_tendsto.mp (hW_deriv t ht)).mono_left
        (nhdsWithin_mono t (s := Icc 0 T \ {t}) Set.sdiff_subset)
      have hsum := (hγ_deriv t ht).add hW_tend
      rw [add_zero] at hsum
      have hdiff : Tendsto (fun t' ↦ ‖t' - t‖⁻¹ * ‖φ t' - φ t - (t' - t) • (0 : ℝ)‖)
          (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
          (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
        filter_upwards [self_mem_nhdsWithin] with t' _
        simp only [Real.norm_eq_abs, smul_zero, sub_zero, ← mul_add]
        have hsub : δ t' - δ t = (γ t' - γ t - proj ((t' - t) • w t)) -
            proj (W t' - W t - (t' - t) • w t) := by
          dsimp only [δ]
          rw [map_sub, map_sub]
          abel
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
        refine (abs_norm_sub_norm_le (δ t') (δ t)).trans ?_
        rw [hsub]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hproj_norm _))
      have hpure : Tendsto (fun t' ↦ ‖t' - t‖⁻¹ * ‖φ t' - φ t - (t' - t) • (0 : ℝ)‖)
          (pure t) (𝓝 0) := by
        simpa using
          tendsto_pure_nhds (fun t' ↦ ‖t' - t‖⁻¹ * ‖φ t' - φ t - (t' - t) • (0 : ℝ)‖) t
      have hsup : 𝓝[Icc 0 T] t ≤ 𝓝[Icc 0 T \ {t}] t ⊔ pure t := by
        rw [← nhdsWithin_singleton, ← nhdsWithin_union]
        refine nhdsWithin_mono t fun x hx ↦ ?_
        by_cases hxt : x = t
        · exact Or.inr (Set.mem_singleton_iff.mpr hxt)
        · exact Or.inl ⟨hx, hxt⟩
      exact (hdiff.sup hpure).mono_left hsup
    intro t ht
    have hφ0 : φ 0 = 0 := by simp [φ, δ, hW0]
    have hφt : φ t = 0 := hφ0 ▸
      isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hφ_deriv ht ⟨le_rfl, hT⟩
    have hδt : γ t - γ 0 - proj (W t) = 0 := norm_eq_zero.mp hφt
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hδt)
  · intro hγ
    refine ⟨fun t ht ↦ ?_, ContinuousOn.congr
      (continuousOn_const.add (hproj_cont.comp_continuousOn
        fun t ht ↦ (hW_deriv t ht).continuousWithinAt)) hγ⟩
    have hW_tend := (hasDerivWithinAt_iff_tendsto.mp (hW_deriv t ht)).mono_left
      (nhdsWithin_mono t (s := Icc 0 T \ {t}) Set.sdiff_subset)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_tend
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    rw [hγ t' ht'.1, hγ t ht, Real.norm_eq_abs]
    have hsub : γ 0 + proj (W t') - (γ 0 + proj (W t)) -
        proj ((t' - t) • w t) = proj (W t' - W t - (t' - t) • w t) := by
      rw [map_sub, map_sub]
      abel
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (hproj_norm _) (inv_nonneg.mpr (abs_nonneg _))

/-- Integral characterization of torus differential equations on `[0, T]` with continuous
tangent-space velocity. -/
theorem hasTorusDerivWithinAt_Icc_iff_eq_add_toTorus_integral {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → Torus d} {w : ℝ → TangentL1 d} (hw : ContinuousOn w (Icc 0 T)) :
    ((∀ t ∈ Icc 0 T, HasTorusDerivWithinAt γ (w t) (Icc 0 T) t) ∧
      ContinuousOn γ (Icc 0 T)) ↔
      ∀ t ∈ Icc 0 T, γ t = γ 0 + toTorus d (∫ s in (0 : ℝ)..t, w s) :=
  norm_quotientDerivWithinAt_Icc_iff_of_primitive (toTorus d) norm_toTorus_le
    (continuous_toTorus d) hT intervalIntegral.integral_same
    (fun _ ht ↦ hasDerivWithinAt_integral_of_continuousOn hT hw ht)

end Papers.arxiv_2501_14660
