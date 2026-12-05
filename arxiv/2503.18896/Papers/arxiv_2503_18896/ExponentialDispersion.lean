module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Delong, Selim Gatti, Mario V.
   Wüthrich, "Calibration Bands for Mean Estimates within the Exponential Dispersion Family",
   arXiv:2503.18896, https://arxiv.org/abs/2503.18896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Moments.Determinacy

/-!
# Exponential Dispersion Family Foundations and Convolution

This module formalizes the foundational theory of reproductive Exponential Dispersion Families
(EDFs), canonical parameter domains, cumulant analyticity and strict convexity, mean and variance
identities via exponential tilting, the canonical link bijection, the variance function, and the
reproductive weighted-average convolution formula for `arXiv:2503.18896` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily`: reproductive EDF carrier with effective
  domain `Θ`, cumulant `κ`, additively closed positive weight-ratio set `Λ`, reference `σ`-finite
  measures `ν_w`, and normalizing functions `a(y; w)`.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.edfDensityReal` and `edfMeasure`:
  EDF density and induced probability measure on `ℝ`, bridged to `MeasureTheory.Measure.tilted`.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.IsNondegenerate`: non-empty interior of
  `Θ` and non-degenerate reference measures `ν_w` (no single point mass).
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.integral_id_edfMeasure` and
  `variance_id_edfMeasure`: mean `𝔼[Y] = κ'(θ)` and variance `Var(Y) = (φ / v) κ''(θ)` on `Θ°`.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.strictConvexOn_cumulant`, `meanSpace`,
  `canonicalLink`, and `varianceFun`: strict convexity of `κ` on `Θ°`, bijective strictly
  increasing canonical link `h = (κ')⁻¹ : κ'(Θ°) → Θ°`, open interval property of `κ'(Θ°)`, and
  variance function `V = κ'' ∘ h`.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.mgf_id_edfMeasure`,
  `hasLaw_weightedAvg_two_edfMeasure`, and `hasLaw_weightedAvg_edfMeasure`: moment-generating
  function and reproductive weighted-average convolution theorem.

## Source correspondence

* Section 2, `\label{density EDF}` (`Manuscript_ArXiv.tex`, lines 202–208):
  `ExponentialDispersionFamily`, `edfDensityReal`, `edfMeasure`, `isProbabilityMeasure_edfMeasure`,
  `edfMeasure_eq_tilted`.
* Section 3.1, `\label{assumption EDF}` and `\label{canonical link}` (`Manuscript_ArXiv.tex`,
  lines 230–243): `IsNondegenerate`, `convex_domain`, `ordConnected_domain`,
  `analyticOnNhd_cumulant`, `contDiffOn_cumulant`, `strictConvexOn_cumulant`,
  `integral_id_edfMeasure`, `meanSpace`, `canonicalLink`, `canonicalLink_integral_edfMeasure`,
  `strictMonoOn_canonicalLink`, `isOpen_meanSpace`, `ordConnected_meanSpace`.
* Section 3.2 / Appendix (`Manuscript_ArXiv.tex`, lines 324–330, 1695–1703):
  `mgf_id_edfMeasure`, `hasLaw_weightedAvg_two_edfMeasure`, `hasLaw_weightedAvg_edfMeasure`.
* Section 7.4, `\label{sec dispersion}` (`Manuscript_ArXiv.tex`, lines 889–898):
  `variance_id_edfMeasure`, `varianceFun`, `variance_edfMeasure_eq_varianceFun`, `varianceFun_pos`.

-/

public section

namespace Papers.arxiv_2503_18896

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### Reproductive Exponential Dispersion Family -/

/-- A reproductive Exponential Dispersion Family (EDF) on `ℝ`, parameterized by canonical parameter
`θ ∈ domain`, positive volume `v`, dispersion `φ`, cumulant function `cumulant`, additively closed
admissible weight-ratio set `indexSet ⊆ (0, ∞)` (representing ratios `w = v / φ`), `σ`-finite
reference measures `baseMeasure w`, and normalizing functions `normalizer w`. -/
@[ext]
structure ExponentialDispersionFamily where
  /-- Effective domain `Θ ⊆ ℝ` of canonical parameters. -/
  domain : Set ℝ
  /-- Cumulant function `κ : ℝ → ℝ`. -/
  cumulant : ℝ → ℝ
  /-- Set `Λ ⊆ (0, ∞)` of admissible weight ratios `w = v / φ`, closed under addition. -/
  indexSet : Set ℝ
  /-- Reference `σ`-finite measure `ν_w` on `ℝ` indexed by `w = v / φ`. -/
  baseMeasure : ℝ → Measure ℝ
  /-- Normalizing function `a(y; w)` indexed by `w = v / φ` and outcome `y : ℝ`. -/
  normalizer : ℝ → ℝ → ℝ
  /-- The set of admissible weight ratios is nonempty. -/
  indexSet_nonempty : indexSet.Nonempty
  /-- Every admissible weight ratio `w ∈ Λ` is strictly positive. -/
  indexSet_pos : ∀ ⦃w : ℝ⦄, w ∈ indexSet → 0 < w
  /-- Admissible weight ratios are closed under addition. -/
  add_mem_indexSet : ∀ ⦃w₁ w₂ : ℝ⦄, w₁ ∈ indexSet → w₂ ∈ indexSet → w₁ + w₂ ∈ indexSet
  /-- Each reference measure `ν_w` (`w ∈ Λ`) is `σ`-finite. -/
  sigmaFinite_baseMeasure : ∀ ⦃w : ℝ⦄, w ∈ indexSet → SigmaFinite (baseMeasure w)
  /-- Each normalizing function `y ↦ a(y; w)` (`w ∈ Λ`) is measurable. -/
  measurable_normalizer : ∀ ⦃w : ℝ⦄, w ∈ indexSet → Measurable (normalizer w)
  /-- Membership in the effective domain is characterized by exponential integrability. -/
  mem_domain_iff : ∀ ⦃w : ℝ⦄, w ∈ indexSet → ∀ θ : ℝ,
    θ ∈ domain ↔ Integrable (fun y ↦ Real.exp (w * θ * y + normalizer w y)) (baseMeasure w)
  /-- The exponential dispersion density integrates to `1` on `Θ` against `baseMeasure w`. -/
  integral_density_eq_one : ∀ ⦃w : ℝ⦄, w ∈ indexSet → ∀ ⦃θ : ℝ⦄, θ ∈ domain →
    ∫ y, Real.exp ((y * θ - cumulant θ) * w + normalizer w y) ∂(baseMeasure w) = 1

namespace ExponentialDispersionFamily

section Basic

variable (F : ExponentialDispersionFamily)

/-- Real-valued density `y ↦ exp((y * θ - κ(θ)) / (φ / v) + a(y; v / φ))` of an EDF with respect
to `F.baseMeasure (v / φ)`. -/
noncomputable def edfDensityReal (θ v φ y : ℝ) : ℝ :=
  Real.exp ((y * θ - F.cumulant θ) / (φ / v) + F.normalizer (v / φ) y)

lemma edfDensityReal_def (θ v φ y : ℝ) :
    F.edfDensityReal θ v φ y =
      Real.exp ((y * θ - F.cumulant θ) / (φ / v) + F.normalizer (v / φ) y) := by
  rfl

/-- The EDF real-valued density is strictly positive everywhere. -/
lemma edfDensityReal_pos (θ v φ y : ℝ) : 0 < F.edfDensityReal θ v φ y := by
  rw [edfDensityReal_def]
  exact Real.exp_pos _

/-- The EDF real-valued density is nonnegative everywhere. -/
lemma edfDensityReal_nonneg (θ v φ y : ℝ) : 0 ≤ F.edfDensityReal θ v φ y :=
  (F.edfDensityReal_pos θ v φ y).le

/-- Measurability of `y ↦ F.edfDensityReal θ v φ y` for `v / φ ∈ F.indexSet`. -/
lemma measurable_edfDensityReal {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet) :
    Measurable (F.edfDensityReal θ v φ) := by
  have hm := F.measurable_normalizer hw
  unfold edfDensityReal
  fun_prop

/-- The EDF measure on `ℝ` with density `edfDensityReal θ v φ` with respect to
`F.baseMeasure (v / φ)`. -/
noncomputable def edfMeasure (θ v φ : ℝ) : Measure ℝ :=
  (F.baseMeasure (v / φ)).withDensity (fun y ↦ ENNReal.ofReal (F.edfDensityReal θ v φ y))

lemma edfMeasure_def (θ v φ : ℝ) :
    F.edfMeasure θ v φ =
      (F.baseMeasure (v / φ)).withDensity (fun y ↦ ENNReal.ofReal (F.edfDensityReal θ v φ y)) := by
  rfl

/-- Exponentially weighted reference measure `dμ_w(y) = exp(a(y; w)) dν_w(y)` for `w = v / φ`. -/
noncomputable def weightedBaseMeasure (w : ℝ) : Measure ℝ :=
  (F.baseMeasure w).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (F.normalizer w y)))

lemma weightedBaseMeasure_def (w : ℝ) :
    F.weightedBaseMeasure w =
      (F.baseMeasure w).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (F.normalizer w y))) := by
  rfl

/-- For `w ∈ F.indexSet`, `F.weightedBaseMeasure w` is `σ`-finite. -/
lemma sigmaFinite_weightedBaseMeasure {w : ℝ} (hw : w ∈ F.indexSet) :
    SigmaFinite (F.weightedBaseMeasure w) := by
  have := F.sigmaFinite_baseMeasure hw
  rw [weightedBaseMeasure_def]
  infer_instance

/-! #### Finite-sum closure of `indexSet` -/

/-- If `φ > 0` and `v / φ ∈ F.indexSet`, then `v > 0`. -/
lemma pos_of_div_mem_indexSet {v φ : ℝ} (hφ : 0 < φ) (hw : v / φ ∈ F.indexSet) : 0 < v := by
  have hpos := mul_pos (F.indexSet_pos hw) hφ
  rwa [div_mul_cancel₀ _ hφ.ne'] at hpos

/-- Nonempty finite sums of elements in `F.indexSet` remain in `F.indexSet`. -/
lemma sum_mem_indexSet {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ}
    (hw : ∀ i ∈ s, w i ∈ F.indexSet) : (∑ i ∈ s, w i) ∈ F.indexSet := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hw a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [Finset.sum_cons]
    exact F.add_mem_indexSet (hw a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hw i (Finset.mem_cons_of_mem hi))

/-- If `v i / φ ∈ F.indexSet` for all `i` in a nonempty `Finset` `s`, then
`(∑ i ∈ s, v i) / φ ∈ F.indexSet`. -/
lemma sum_div_mem_indexSet {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → ℝ} {φ : ℝ}
    (hw : ∀ i ∈ s, v i / φ ∈ F.indexSet) : (∑ i ∈ s, v i) / φ ∈ F.indexSet := by
  rw [Finset.sum_div]
  exact F.sum_mem_indexSet hs hw

/-- If `φ > 0` and `v i / φ ∈ F.indexSet` for all `i` in a nonempty `Finset` `s`, then
`0 < ∑ i ∈ s, v i`. -/
lemma sum_pos_of_div_mem_indexSet {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → ℝ}
    {φ : ℝ} (hφ : 0 < φ) (hw : ∀ i ∈ s, v i / φ ∈ F.indexSet) : 0 < ∑ i ∈ s, v i :=
  F.pos_of_div_mem_indexSet hφ (F.sum_div_mem_indexSet hs hw)

/-! #### Bridge to `Measure.tilted`, `mgf`, and `cgf` -/

private lemma integrable_exp_weightedBaseMeasure_iff {w t : ℝ} (hw : w ∈ F.indexSet) :
    Integrable (fun y ↦ Real.exp (t * y)) (F.weightedBaseMeasure w) ↔ t / w ∈ F.domain := by
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  have hm : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (F.normalizer w y))) :=
    (F.measurable_normalizer hw).exp.ennreal_ofReal
  rw [weightedBaseMeasure_def, integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ by simp),
    F.mem_domain_iff hw (t / w)]
  refine integrable_congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
  congr 1
  rw [mul_div_cancel₀ _ hw0]

/-- The exponential integrability set of `id` under `F.weightedBaseMeasure w` (`w ∈ F.indexSet`) is
the scaled effective domain `(w * ·) '' F.domain`. -/
theorem integrableExpSet_weightedBaseMeasure {w : ℝ} (hw : w ∈ F.indexSet) :
    integrableExpSet id (F.weightedBaseMeasure w) = (w * ·) '' F.domain := by
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  ext t
  simp only [integrableExpSet, mem_ofPred_eq, id_eq, F.integrable_exp_weightedBaseMeasure_iff hw,
    mem_image]
  constructor
  · intro ht
    exact ⟨t / w, ht, mul_div_cancel₀ t hw0⟩
  · rintro ⟨θ, hθ, rfl⟩
    rwa [mul_div_cancel_left₀ θ hw0]

/-- For `w ∈ F.indexSet` and `θ ∈ F.domain`, the moment-generating function of `id` under
`F.weightedBaseMeasure w` at `w * θ` equals `exp (w * F.cumulant θ)`. -/
theorem mgf_weightedBaseMeasure {w θ : ℝ} (hw : w ∈ F.indexSet) (hθ : θ ∈ F.domain) :
    mgf id (F.weightedBaseMeasure w) (w * θ) = Real.exp (w * F.cumulant θ) := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (F.normalizer w y))) :=
    (F.measurable_normalizer hw).exp.ennreal_ofReal
  rw [mgf, weightedBaseMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ by simp)]
  have h1 := F.integral_density_eq_one hw hθ
  have heq : (fun y ↦ Real.exp ((y * θ - F.cumulant θ) * w + F.normalizer w y)) =
      fun y ↦ Real.exp (-(w * F.cumulant θ)) *
        ((ENNReal.ofReal (Real.exp (F.normalizer w y))).toReal • Real.exp (w * θ * id y)) := by
    ext y
    rw [id_eq, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul, Real.exp_neg] at h1
  exact inv_mul_eq_one₀ (Real.exp_pos _).ne' |>.mp h1 |>.symm

/-- For `w ∈ F.indexSet` and `θ ∈ F.domain`, the cumulant-generating function of `id` under
`F.weightedBaseMeasure w` at `w * θ` equals `w * F.cumulant θ`. -/
theorem cgf_weightedBaseMeasure {w θ : ℝ} (hw : w ∈ F.indexSet) (hθ : θ ∈ F.domain) :
    cgf id (F.weightedBaseMeasure w) (w * θ) = w * F.cumulant θ := by
  rw [cgf, F.mgf_weightedBaseMeasure hw hθ, Real.log_exp]

/-- Representation of `F.edfMeasure θ v φ` as the exponential tilting of
`F.weightedBaseMeasure (v / φ)` by `y ↦ (v / φ) * θ * y`. -/
theorem edfMeasure_eq_tilted {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ F.domain) :
    F.edfMeasure θ v φ = (F.weightedBaseMeasure (v / φ)).tilted (fun y ↦ (v / φ) * θ * y) := by
  set w := v / φ
  have hm₁ : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (F.normalizer w y))) :=
    (F.measurable_normalizer hw).exp.ennreal_ofReal
  have hint : ∫ y, Real.exp (w * θ * y) ∂(F.weightedBaseMeasure w) =
      Real.exp (w * F.cumulant θ) := by
    simpa [mgf] using F.mgf_weightedBaseMeasure hw hθ
  have hm₂ : Measurable (fun y ↦ ENNReal.ofReal
      (Real.exp (w * θ * y) / Real.exp (w * F.cumulant θ))) := by
    fun_prop
  rw [Measure.tilted]
  simp_rw [hint]
  rw [weightedBaseMeasure_def, ← withDensity_mul _ hm₁ hm₂, edfMeasure_def]
  congr 1 with y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, edfDensityReal_def]
  congr 1
  rw [div_eq_mul_inv (y * θ - F.cumulant θ), inv_div, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  ring

/-- For `v / φ ∈ F.indexSet` and `θ ∈ F.domain`, `F.edfMeasure θ v φ` is a probability measure. -/
theorem isProbabilityMeasure_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ F.domain) : IsProbabilityMeasure (F.edfMeasure θ v φ) := by
  set w := v / φ
  have hmgf := F.mgf_weightedBaseMeasure hw hθ
  have hne : NeZero (F.weightedBaseMeasure w) := ⟨by
    intro h0
    rw [h0, mgf_zero_measure, Pi.zero_apply] at hmgf
    exact (Real.exp_pos _).ne hmgf⟩
  have hint : Integrable (fun y ↦ Real.exp (w * θ * y)) (F.weightedBaseMeasure w) := by
    refine (F.integrable_exp_weightedBaseMeasure_iff hw).mpr ?_
    rwa [mul_div_cancel_left₀ _ (F.indexSet_pos hw).ne']
  rw [F.edfMeasure_eq_tilted hw hθ]
  exact isProbabilityMeasure_tilted hint

/-! ### Domain Convexity, Cumulant Smoothness, Moments, Nondegeneracy & Canonical Link -/

/-- The effective domain `F.domain` is convex. -/
theorem convex_domain : Convex ℝ F.domain := by
  obtain ⟨w, hw⟩ := F.indexSet_nonempty
  have hpre : F.domain = (LinearMap.lsmul ℝ ℝ w) ⁻¹'
      integrableExpSet id (F.weightedBaseMeasure w) := by
    ext θ
    rw [mem_preimage, LinearMap.lsmul_apply, smul_eq_mul,
      F.integrableExpSet_weightedBaseMeasure hw, mem_image]
    exact ⟨fun h ↦ ⟨θ, h, rfl⟩,
      fun ⟨u, hu, heq⟩ ↦ mul_left_cancel₀ (F.indexSet_pos hw).ne' heq ▸ hu⟩
  rw [hpre]
  exact convex_integrableExpSet.linear_preimage _

/-- The effective domain `F.domain` is an interval (`OrdConnected`) in `ℝ`. -/
theorem ordConnected_domain : F.domain.OrdConnected :=
  F.convex_domain.isPreconnected.ordConnected

/-- The interior of the effective domain `F.domain` is convex. -/
theorem convex_interior_domain : Convex ℝ (interior F.domain) :=
  F.convex_domain.interior

private lemma mul_mem_interior_integrableExpSet {w θ : ℝ} (hw : w ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    w * θ ∈ interior (integrableExpSet id (F.weightedBaseMeasure w)) := by
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  refine mem_interior.mpr ⟨(fun t ↦ w⁻¹ * t) ⁻¹' interior F.domain, ?_,
    isOpen_interior.preimage (by fun_prop), ?_⟩
  · intro t ht
    rw [F.integrableExpSet_weightedBaseMeasure hw]
    exact ⟨w⁻¹ * t, interior_subset ht, mul_inv_cancel_left₀ hw0 t⟩
  · simpa [inv_mul_cancel_left₀ hw0] using hθ

/-- The cumulant function `F.cumulant` is real-analytic on `interior F.domain`. -/
theorem analyticOnNhd_cumulant : AnalyticOnNhd ℝ F.cumulant (interior F.domain) := by
  obtain ⟨w, hw⟩ := F.indexSet_nonempty
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  intro θ hθ
  have hcgf : AnalyticAt ℝ (cgf id (F.weightedBaseMeasure w)) (w * θ) :=
    analyticAt_cgf (F.mul_mem_interior_integrableExpSet hw hθ)
  have hcomp : AnalyticAt ℝ (fun u ↦ w⁻¹ * cgf id (F.weightedBaseMeasure w) (w * u)) θ :=
    analyticAt_const.mul (hcgf.comp (analyticAt_const.mul analyticAt_id))
  refine hcomp.congr ?_
  filter_upwards [isOpen_interior.mem_nhds hθ] with u hu
  rw [F.cgf_weightedBaseMeasure hw (interior_subset hu), inv_mul_cancel_left₀ hw0]

/-- The cumulant function `F.cumulant` is smooth (`C^n` for all `n`) on `interior F.domain`. -/
theorem contDiffOn_cumulant {n : WithTop ℕ∞} : ContDiffOn ℝ n F.cumulant (interior F.domain) :=
  F.analyticOnNhd_cumulant.contDiffOn isOpen_interior.uniqueDiffOn

/-- The derivative `deriv F.cumulant` is continuous on `interior F.domain`. -/
theorem continuousOn_deriv_cumulant : ContinuousOn (deriv F.cumulant) (interior F.domain) :=
  fun θ hθ ↦ ((F.analyticOnNhd_cumulant θ hθ).deriv).continuousAt.continuousWithinAt

/-- Every polynomial/Lp moment of `id` under `F.edfMeasure θ v φ` is finite when
`θ ∈ interior F.domain`. -/
theorem memLp_id_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) (p : ℝ≥0) : MemLp id p (F.edfMeasure θ v φ) := by
  rw [F.edfMeasure_eq_tilted hw (interior_subset hθ)]
  simpa [mul_assoc] using memLp_tilted_mul (F.mul_mem_interior_integrableExpSet hw hθ) p

/-- `id` is integrable under `F.edfMeasure θ v φ` when `θ ∈ interior F.domain`. -/
theorem integrable_id_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) : Integrable id (F.edfMeasure θ v φ) :=
  memLp_one_iff_integrable.mp (by simpa using F.memLp_id_edfMeasure hw hθ 1)

private lemma deriv_cgf_weightedBaseMeasure {w θ : ℝ} (hw : w ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    deriv (cgf id (F.weightedBaseMeasure w)) (w * θ) = deriv F.cumulant θ := by
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  have heq : cgf id (F.weightedBaseMeasure w) =ᶠ[𝓝 (w * θ)] fun s ↦ w * F.cumulant (w⁻¹ * s) := by
    have hnhds : (fun s ↦ w⁻¹ * s) ⁻¹' interior F.domain ∈ 𝓝 (w * θ) :=
      (isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa [hw0] using hθ)
    filter_upwards [hnhds] with s hs
    have hsw : w * (w⁻¹ * s) = s := mul_inv_cancel_left₀ hw0 s
    rw [← F.cgf_weightedBaseMeasure hw (interior_subset hs), hsw]
  rw [heq.deriv_eq]
  have hd : HasDerivAt F.cumulant (deriv F.cumulant θ) (w⁻¹ * (w * θ)) := by
    rw [inv_mul_cancel_left₀ hw0]
    exact (F.analyticOnNhd_cumulant θ hθ).differentiableAt.hasDerivAt
  have hchain : HasDerivAt (fun s ↦ w * F.cumulant (w⁻¹ * s))
      (w * (deriv F.cumulant θ * w⁻¹)) (w * θ) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ w⁻¹ * s) w⁻¹ (w * θ) := by
      simpa using (hasDerivAt_id (w * θ)).const_mul w⁻¹
    exact (hd.comp (w * θ) hlin).const_mul w
  rw [hchain.deriv]
  field_simp

/-- Mean identity for an EDF: for `θ ∈ interior F.domain`, the expectation under
`F.edfMeasure θ v φ` equals `deriv F.cumulant θ`. -/
theorem integral_id_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) : ∫ y, y ∂(F.edfMeasure θ v φ) = deriv F.cumulant θ := by
  rw [F.edfMeasure_eq_tilted hw (interior_subset hθ)]
  have h := integral_tilted_mul_self (F.mul_mem_interior_integrableExpSet hw hθ)
  simpa [mul_assoc, F.deriv_cgf_weightedBaseMeasure hw hθ] using h

/-- Random-variable form of the EDF mean identity: if `HasLaw Y (F.edfMeasure θ v φ) P` with
`θ ∈ interior F.domain`, then `∫ ω, Y ω ∂P = deriv F.cumulant θ`. -/
theorem integral_of_hasLaw_edfMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ v φ : ℝ} (hY : HasLaw Y (F.edfMeasure θ v φ) P) (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) : ∫ ω, Y ω ∂P = deriv F.cumulant θ := by
  rw [hY.integral_eq, F.integral_id_edfMeasure hw hθ]

/-- Variance identity for an EDF: for `θ ∈ interior F.domain`, the variance under
`F.edfMeasure θ v φ` equals `(φ / v) * iteratedDeriv 2 F.cumulant θ`. -/
theorem variance_id_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    variance id (F.edfMeasure θ v φ) = (φ / v) * iteratedDeriv 2 F.cumulant θ := by
  set w := v / φ
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  rw [F.edfMeasure_eq_tilted hw (interior_subset hθ)]
  have h := variance_tilted_mul (F.mul_mem_interior_integrableExpSet hw hθ)
  have heq : deriv (cgf id (F.weightedBaseMeasure w)) =ᶠ[𝓝 (w * θ)]
      fun s ↦ deriv F.cumulant (w⁻¹ * s) := by
    have hnhds : (fun s ↦ w⁻¹ * s) ⁻¹' interior F.domain ∈ 𝓝 (w * θ) :=
      (isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa [hw0] using hθ)
    filter_upwards [hnhds] with s hs
    have hsw : w * (w⁻¹ * s) = s := mul_inv_cancel_left₀ hw0 s
    simpa [hsw] using F.deriv_cgf_weightedBaseMeasure hw hs
  have h2 : iteratedDeriv 2 (cgf id (F.weightedBaseMeasure w)) (w * θ) =
      (φ / v) * iteratedDeriv 2 F.cumulant θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    have hd : HasDerivAt (deriv F.cumulant) (deriv (deriv F.cumulant) θ) (w⁻¹ * (w * θ)) := by
      rw [inv_mul_cancel_left₀ hw0]
      exact (F.analyticOnNhd_cumulant θ hθ).deriv.differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ w⁻¹ * s) w⁻¹ (w * θ) := by
      simpa using (hasDerivAt_id (w * θ)).const_mul w⁻¹
    have hcomp : HasDerivAt (fun s ↦ deriv F.cumulant (w⁻¹ * s))
        (deriv (deriv F.cumulant) θ * w⁻¹) (w * θ) := hd.comp (w * θ) hlin
    have hdd : deriv (deriv F.cumulant) θ = iteratedDeriv 2 F.cumulant θ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hcomp.deriv, hdd, show w⁻¹ = φ / v from inv_div v φ, mul_comm]
  simpa [mul_assoc, h2] using h

/-- Random-variable form of the EDF variance identity: if `HasLaw Y (F.edfMeasure θ v φ) P` with
`θ ∈ interior F.domain`, then `variance Y P = (φ / v) * iteratedDeriv 2 F.cumulant θ`. -/
theorem variance_of_hasLaw_edfMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ v φ : ℝ} (hY : HasLaw Y (F.edfMeasure θ v φ) P) (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    variance Y P = (φ / v) * iteratedDeriv 2 F.cumulant θ := by
  rw [hY.variance_eq, F.variance_id_edfMeasure hw hθ]

/-! #### Nondegeneracy, Strict Convexity & Canonical Link -/

/-- Nondegeneracy condition on an EDF: the effective domain has nonempty interior and no reference
measure `F.baseMeasure w` (`w ∈ F.indexSet`) is supported on a single point. -/
def IsNondegenerate : Prop :=
  (interior F.domain).Nonempty ∧ ∀ ⦃w : ℝ⦄, w ∈ F.indexSet → ∀ c : ℝ, F.baseMeasure w ({c}ᶜ) ≠ 0

lemma isNondegenerate_def :
    F.IsNondegenerate =
      ((interior F.domain).Nonempty ∧
        ∀ ⦃w : ℝ⦄, w ∈ F.indexSet → ∀ c : ℝ, F.baseMeasure w ({c}ᶜ) ≠ 0) := by
  rfl

@[simp, grind =]
lemma isNondegenerate_iff :
    F.IsNondegenerate ↔
      (interior F.domain).Nonempty ∧
        ∀ ⦃w : ℝ⦄, w ∈ F.indexSet → ∀ c : ℝ, F.baseMeasure w ({c}ᶜ) ≠ 0 := by
  rfl

/-- Under `F.IsNondegenerate`, `F.edfMeasure θ v φ` is never concentrated on a single point `c`. -/
lemma edfMeasure_compl_singleton_ne_zero (hnd : F.IsNondegenerate) {θ v φ : ℝ}
    (hw : v / φ ∈ F.indexSet) (c : ℝ) : F.edfMeasure θ v φ ({c}ᶜ) ≠ 0 := by
  intro h0
  rw [edfMeasure_def, withDensity_apply _ (measurableSet_singleton c).compl,
    lintegral_eq_zero_iff (F.measurable_edfDensityReal hw).ennreal_ofReal] at h0
  have hae : ∀ᵐ y ∂((F.baseMeasure (v / φ)).restrict ({c}ᶜ)), False := by
    filter_upwards [h0] with y hy
    exact (ENNReal.ofReal_pos.mpr (F.edfDensityReal_pos θ v φ y)).ne' hy
  rw [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hae
  exact hnd.2 hw c hae

/-- Under `F.IsNondegenerate`, the variance under `F.edfMeasure θ v φ` is strictly positive for
every `θ ∈ interior F.domain`. -/
theorem variance_id_edfMeasure_pos (hnd : F.IsNondegenerate) {θ v φ : ℝ}
    (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ interior F.domain) :
    0 < variance id (F.edfMeasure θ v φ) := by
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset hθ)
  refine (variance_nonneg id (F.edfMeasure θ v φ)).lt_of_ne' fun hvar0 ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero (F.memLp_id_edfMeasure hw hθ 2) hvar0
  set c := ∫ y, y ∂(F.edfMeasure θ v φ)
  have hc0 : F.edfMeasure θ v φ ({c}ᶜ) = 0 := by
    have hset : ({c}ᶜ : Set ℝ) = {y | ¬ y = c} := by ext; simp
    rw [hset, ← ae_iff]
    simpa [c] using hae
  exact F.edfMeasure_compl_singleton_ne_zero hnd hw c hc0

/-- Under `F.IsNondegenerate`, the second derivative of `F.cumulant` is strictly positive on
`interior F.domain`. -/
theorem iteratedDeriv_two_cumulant_pos (hnd : F.IsNondegenerate) :
    ∀ ⦃θ : ℝ⦄, θ ∈ interior F.domain → 0 < iteratedDeriv 2 F.cumulant θ := by
  intro θ hθ
  obtain ⟨w, hw⟩ := F.indexSet_nonempty
  have hw1 : w / 1 ∈ F.indexSet := by simpa using hw
  have hpos := F.variance_id_edfMeasure_pos hnd hw1 hθ
  rw [F.variance_id_edfMeasure hw1 hθ] at hpos
  exact pos_of_mul_pos_right hpos (div_pos zero_lt_one (F.indexSet_pos hw)).le

/-- Under `F.IsNondegenerate`, `F.cumulant` is strictly convex on `interior F.domain`. -/
theorem strictConvexOn_cumulant (hnd : F.IsNondegenerate) :
    StrictConvexOn ℝ (interior F.domain) F.cumulant := by
  refine strictConvexOn_of_deriv2_pos' F.convex_interior_domain
    F.analyticOnNhd_cumulant.continuousOn fun θ hθ ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  exact F.iteratedDeriv_two_cumulant_pos hnd hθ

/-- Under `F.IsNondegenerate`, `deriv F.cumulant` is strictly increasing on `interior F.domain`. -/
theorem strictMonoOn_deriv_cumulant (hnd : F.IsNondegenerate) :
    StrictMonoOn (deriv F.cumulant) (interior F.domain) := by
  refine strictMonoOn_of_deriv_pos F.convex_interior_domain F.continuousOn_deriv_cumulant
    fun θ hθ ↦ ?_
  rw [interior_interior] at hθ
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using F.iteratedDeriv_two_cumulant_pos hnd hθ

/-- The mean parameter space `κ'(interior Θ)` of an EDF. -/
noncomputable def meanSpace : Set ℝ :=
  deriv F.cumulant '' interior F.domain

lemma meanSpace_def : F.meanSpace = deriv F.cumulant '' interior F.domain := by
  rfl

@[grind =]
lemma mem_meanSpace_iff {μ : ℝ} :
    μ ∈ F.meanSpace ↔ ∃ θ ∈ interior F.domain, deriv F.cumulant θ = μ := by
  rfl

/-- Under `F.IsNondegenerate`, the mean parameter space `F.meanSpace` is nonempty. -/
lemma meanSpace_nonempty (hnd : F.IsNondegenerate) : F.meanSpace.Nonempty := by
  rw [meanSpace_def]
  exact hnd.1.image _

/-- The mean parameter space `F.meanSpace` is an interval (`OrdConnected`) in `ℝ`. -/
theorem ordConnected_meanSpace : F.meanSpace.OrdConnected := by
  rw [meanSpace_def]
  exact (F.convex_interior_domain.isPreconnected.image _ F.continuousOn_deriv_cumulant).ordConnected

/-- Under `F.IsNondegenerate`, the mean parameter space `F.meanSpace` is open in `ℝ`. -/
theorem isOpen_meanSpace (hnd : F.IsNondegenerate) : IsOpen F.meanSpace := by
  rw [isOpen_iff_mem_nhds]
  rintro μ hμ
  obtain ⟨θ, hθ, rfl⟩ := F.mem_meanSpace_iff.mp hμ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ hθ
  have hlo_mem : θ - ε / 2 ∈ interior F.domain := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show θ - ε / 2 - θ = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith
  have hhi_mem : θ + ε / 2 ∈ interior F.domain := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show θ + ε / 2 - θ = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith
  have hlt₁ : deriv F.cumulant (θ - ε / 2) < deriv F.cumulant θ :=
    F.strictMonoOn_deriv_cumulant hnd hlo_mem hθ (by linarith)
  have hlt₂ : deriv F.cumulant θ < deriv F.cumulant (θ + ε / 2) :=
    F.strictMonoOn_deriv_cumulant hnd hθ hhi_mem (by linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhds hlt₁ hlt₂) ?_
  refine Subset.trans Ioo_subset_Icc_self ?_
  exact F.ordConnected_meanSpace.out (F.mem_meanSpace_iff.mpr ⟨θ - ε / 2, hlo_mem, rfl⟩)
    (F.mem_meanSpace_iff.mpr ⟨θ + ε / 2, hhi_mem, rfl⟩)

/-- The canonical link function `h = (κ')⁻¹` mapping a mean parameter `μ ∈ F.meanSpace` to its
canonical parameter `θ ∈ interior F.domain`. -/
noncomputable def canonicalLink : ℝ → ℝ :=
  Function.invFunOn (deriv F.cumulant) (interior F.domain)

lemma canonicalLink_def :
    F.canonicalLink = Function.invFunOn (deriv F.cumulant) (interior F.domain) := by
  rfl

/-- Under `F.IsNondegenerate`, `deriv F.cumulant` is a bijection from `interior F.domain` onto
`F.meanSpace`. -/
theorem bijOn_deriv_cumulant (hnd : F.IsNondegenerate) :
    BijOn (deriv F.cumulant) (interior F.domain) F.meanSpace := by
  rw [meanSpace_def]
  exact ⟨mapsTo_image _ _, (F.strictMonoOn_deriv_cumulant hnd).injOn, surjOn_image _ _⟩

/-- For `μ ∈ F.meanSpace`, `F.canonicalLink μ` lies in `interior F.domain`. -/
theorem canonicalLink_mem_interior {μ : ℝ} (hμ : μ ∈ F.meanSpace) :
    F.canonicalLink μ ∈ interior F.domain := by
  rw [canonicalLink_def]
  exact Function.invFunOn_mem (F.mem_meanSpace_iff.mp hμ)

/-- Right-inverse identity `κ'(h(μ)) = μ` on `F.meanSpace`. -/
@[simp, grind =]
theorem deriv_cumulant_canonicalLink {μ : ℝ} (hμ : μ ∈ F.meanSpace) :
    deriv F.cumulant (F.canonicalLink μ) = μ := by
  rw [canonicalLink_def]
  exact Function.invFunOn_eq (F.mem_meanSpace_iff.mp hμ)

/-- Left-inverse identity `h(κ'(θ)) = θ` on `interior F.domain` under `F.IsNondegenerate`. -/
@[grind =]
theorem canonicalLink_deriv_cumulant (hnd : F.IsNondegenerate) {θ : ℝ}
    (hθ : θ ∈ interior F.domain) : F.canonicalLink (deriv F.cumulant θ) = θ := by
  rw [canonicalLink_def]
  exact (F.strictMonoOn_deriv_cumulant hnd).injOn.leftInvOn_invFunOn hθ

/-- Canonical link identity: `h(𝔼[Y]) = θ` for `Y ~ EDF(θ, v, φ, κ)` with `θ ∈ interior F.domain`
under `F.IsNondegenerate`. -/
theorem canonicalLink_integral_edfMeasure (hnd : F.IsNondegenerate) {θ v φ : ℝ}
    (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ interior F.domain) :
    F.canonicalLink (∫ y, y ∂(F.edfMeasure θ v φ)) = θ := by
  rw [F.integral_id_edfMeasure hw hθ, F.canonicalLink_deriv_cumulant hnd hθ]

/-- Under `F.IsNondegenerate`, `F.canonicalLink` is strictly increasing on `F.meanSpace`. -/
theorem strictMonoOn_canonicalLink (hnd : F.IsNondegenerate) :
    StrictMonoOn F.canonicalLink F.meanSpace := by
  intro μ₁ h₁ μ₂ h₂ hlt
  by_contra! hle
  have hmono := (F.strictMonoOn_deriv_cumulant hnd).monotoneOn
    (F.canonicalLink_mem_interior h₂) (F.canonicalLink_mem_interior h₁) hle
  rw [F.deriv_cumulant_canonicalLink h₂, F.deriv_cumulant_canonicalLink h₁] at hmono
  exact hlt.not_ge hmono

/-- Order-embedding equivalence for `F.canonicalLink` (`≤`) on `F.meanSpace`. -/
theorem canonicalLink_le_canonicalLink_iff (hnd : F.IsNondegenerate) {μ₁ μ₂ : ℝ}
    (h₁ : μ₁ ∈ F.meanSpace) (h₂ : μ₂ ∈ F.meanSpace) :
    F.canonicalLink μ₁ ≤ F.canonicalLink μ₂ ↔ μ₁ ≤ μ₂ :=
  (F.strictMonoOn_canonicalLink hnd).le_iff_le h₁ h₂

/-- Strict order-embedding equivalence for `F.canonicalLink` (`<`) on `F.meanSpace`. -/
theorem canonicalLink_lt_canonicalLink_iff (hnd : F.IsNondegenerate) {μ₁ μ₂ : ℝ}
    (h₁ : μ₁ ∈ F.meanSpace) (h₂ : μ₂ ∈ F.meanSpace) :
    F.canonicalLink μ₁ < F.canonicalLink μ₂ ↔ μ₁ < μ₂ :=
  (F.strictMonoOn_canonicalLink hnd).lt_iff_lt h₁ h₂

/-! #### Variance Function -/

/-- The variance function `V(μ) = κ''(h(μ))` of an EDF evaluated at mean parameter `μ`. -/
noncomputable def varianceFun (μ : ℝ) : ℝ :=
  iteratedDeriv 2 F.cumulant (F.canonicalLink μ)

lemma varianceFun_def (μ : ℝ) :
    F.varianceFun μ = iteratedDeriv 2 F.cumulant (F.canonicalLink μ) := by
  rfl

/-- For `μ ∈ F.meanSpace` and `v / φ ∈ F.indexSet`, the variance of `F.edfMeasure (h(μ)) v φ`
equals `(φ / v) * F.varianceFun μ`. -/
theorem variance_edfMeasure_eq_varianceFun {v φ μ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hμ : μ ∈ F.meanSpace) :
    variance id (F.edfMeasure (F.canonicalLink μ) v φ) = (φ / v) * F.varianceFun μ := by
  rw [varianceFun_def]
  exact F.variance_id_edfMeasure hw (F.canonicalLink_mem_interior hμ)

/-- Under `F.IsNondegenerate`, the variance function `F.varianceFun` is strictly positive on
`F.meanSpace`. -/
theorem varianceFun_pos (hnd : F.IsNondegenerate) {μ : ℝ} (hμ : μ ∈ F.meanSpace) :
    0 < F.varianceFun μ := by
  rw [varianceFun_def]
  exact F.iteratedDeriv_two_cumulant_pos hnd (F.canonicalLink_mem_interior hμ)

/-! ### Moment-Generating Function & Reproductive Convolution Formula -/

/-- Characterization of the exponential integrability set of `F.edfMeasure θ v φ`. -/
theorem mem_integrableExpSet_edfMeasure_iff {θ v φ t : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ F.domain) :
    t ∈ integrableExpSet id (F.edfMeasure θ v φ) ↔ θ + (φ / v) * t ∈ F.domain := by
  set w := v / φ
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  have hf : Integrable (fun y ↦ Real.exp (w * θ * y)) (F.weightedBaseMeasure w) := by
    refine (F.integrable_exp_weightedBaseMeasure_iff hw).mpr ?_
    rwa [mul_div_cancel_left₀ _ hw0]
  rw [integrableExpSet, mem_ofPred_eq, F.edfMeasure_eq_tilted hw hθ, integrable_tilted_iff hf]
  have heq : (fun x ↦ Real.exp (w * θ * x) • Real.exp (t * id x)) =
      fun y ↦ Real.exp ((w * θ + t) * y) := by
    ext y
    rw [id_eq, smul_eq_mul, ← Real.exp_add]
    ring_nf
  rw [heq, F.integrable_exp_weightedBaseMeasure_iff hw]
  have harg : (w * θ + t) / w = θ + (φ / v) * t := by
    rw [add_div, mul_div_cancel_left₀ _ hw0, div_eq_inv_mul, inv_div]
  rw [harg]

/-- When `θ ∈ interior F.domain` and `v / φ ∈ F.indexSet`, `0` lies in the interior of
`integrableExpSet id (F.edfMeasure θ v φ)`. -/
theorem zero_mem_interior_integrableExpSet_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    (0 : ℝ) ∈ interior (integrableExpSet id (F.edfMeasure θ v φ)) := by
  refine mem_interior.mpr ⟨(fun t ↦ θ + (φ / v) * t) ⁻¹' interior F.domain, ?_,
    isOpen_interior.preimage (by fun_prop), ?_⟩
  · intro t ht
    exact (F.mem_integrableExpSet_edfMeasure_iff hw (interior_subset hθ)).mpr (interior_subset ht)
  · simpa using hθ

/-- Moment-generating function of `F.edfMeasure θ v φ`: for `θ ∈ F.domain` and
`θ + (φ / v) * t ∈ F.domain`,
`mgf id (F.edfMeasure θ v φ) t = exp ((v / φ) * (κ(θ + (φ / v) * t) - κ(θ)))`. -/
theorem mgf_id_edfMeasure {θ v φ t : ℝ} (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ F.domain)
    (ht : θ + (φ / v) * t ∈ F.domain) :
    mgf id (F.edfMeasure θ v φ) t =
      Real.exp ((v / φ) * (F.cumulant (θ + (φ / v) * t) - F.cumulant θ)) := by
  set w := v / φ
  have hw0 : w ≠ 0 := (F.indexSet_pos hw).ne'
  rw [mgf, F.edfMeasure_eq_tilted hw hθ, integral_exp_tilted]
  have hnum : (∫ y, Real.exp (((fun y ↦ w * θ * y) + fun y ↦ t * id y) y)
      ∂(F.weightedBaseMeasure w)) = Real.exp (w * F.cumulant (θ + (φ / v) * t)) := by
    rw [← F.mgf_weightedBaseMeasure hw ht, mgf]
    congr 1 with y
    simp only [Pi.add_apply, id_eq]
    congr 1
    have hφv : w * (φ / v) = 1 := by
      rw [show φ / v = w⁻¹ from (inv_div v φ).symm, mul_inv_cancel₀ hw0]
    calc
      w * θ * y + t * y = (w * θ + w * (φ / v) * t) * y := by rw [hφv, one_mul]; ring
      _ = w * (θ + (φ / v) * t) * y := by ring
  have hden : (∫ y, Real.exp (w * θ * y) ∂(F.weightedBaseMeasure w)) =
      Real.exp (w * F.cumulant θ) := by
    simpa [mgf] using F.mgf_weightedBaseMeasure hw hθ
  rw [hnum, hden, ← Real.exp_sub, ← mul_sub]

private lemma mgf_div_mul_hasLaw_edfMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {θ v V φ t : ℝ} (hw : v / φ ∈ F.indexSet) (hθ : θ ∈ F.domain)
    (ht : θ + (φ / V) * t ∈ F.domain) (hX : HasLaw X (F.edfMeasure θ v φ) P) :
    mgf (fun ω ↦ (v / V) * X ω) P t =
      Real.exp ((v / φ) * (F.cumulant (θ + (φ / V) * t) - F.cumulant θ)) := by
  have hv0 : v ≠ 0 := fun hv ↦ (F.indexSet_pos hw).ne' (by simp [hv])
  have harg : θ + (φ / v) * ((v / V) * t) = θ + (φ / V) * t := by
    congr 1
    field_simp
  rw [mgf_const_mul, ← mgf_id_map hX.aemeasurable, hX.map_eq, ← harg,
    F.mgf_id_edfMeasure hw hθ (harg.symm ▸ ht)]

/-- Binary reproductive EDF convolution formula: if `Y₁` and `Y₂` are independent with laws
`EDF(θ, v₁, φ, κ)` and `EDF(θ, v₂, φ, κ)` for `θ ∈ interior F.domain`, then their volume-weighted
average `(1 / (v₁ + v₂)) * (v₁ * Y₁ + v₂ * Y₂)` has law `EDF(θ, v₁ + v₂, φ, κ)`. -/
theorem hasLaw_weightedAvg_two_edfMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → ℝ} {θ v₁ v₂ φ : ℝ} (hw₁ : v₁ / φ ∈ F.indexSet) (hw₂ : v₂ / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) (hindep : IndepFun Y₁ Y₂ P)
    (hlaw₁ : HasLaw Y₁ (F.edfMeasure θ v₁ φ) P) (hlaw₂ : HasLaw Y₂ (F.edfMeasure θ v₂ φ) P) :
    HasLaw (fun ω ↦ 1 / (v₁ + v₂) * (v₁ * Y₁ ω + v₂ * Y₂ ω))
      (F.edfMeasure θ (v₁ + v₂) φ) P := by
  set V := v₁ + v₂
  have hV : V / φ ∈ F.indexSet := by
    rw [add_div]
    exact F.add_mem_indexSet hw₁ hw₂
  have hθ_dom : θ ∈ F.domain := interior_subset hθ
  have := F.isProbabilityMeasure_edfMeasure hw₁ hθ_dom
  have := hlaw₁.isProbabilityMeasure
  set Z : Ω → ℝ := fun ω ↦ 1 / V * (v₁ * Y₁ ω + v₂ * Y₂ ω)
  have hZ_meas : AEMeasurable Z P := by
    have h₁ := hlaw₁.aemeasurable
    have h₂ := hlaw₂.aemeasurable
    fun_prop
  refine ⟨hZ_meas, (TauCeti.Measure.ext_of_mgf (μ := F.edfMeasure θ V φ) (ν := P.map Z)
    (F.zero_mem_interior_integrableExpSet_edfMeasure hV hθ) ?_).symm⟩
  have hnhds : (fun t ↦ θ + (φ / V) * t) ⁻¹' interior F.domain ∈ 𝓝 (0 : ℝ) :=
    (isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa using hθ)
  filter_upwards [hnhds] with t ht
  have ht_dom : θ + (φ / V) * t ∈ F.domain := interior_subset ht
  rw [mgf_id_map hZ_meas, F.mgf_id_edfMeasure hV hθ_dom ht_dom]
  have hZ_eq : Z = (fun ω ↦ (v₁ / V) * Y₁ ω) + fun ω ↦ (v₂ / V) * Y₂ ω := by
    ext ω; simp only [Z, Pi.add_apply]; ring
  have hindep' : IndepFun (fun ω ↦ (v₁ / V) * Y₁ ω) (fun ω ↦ (v₂ / V) * Y₂ ω) P :=
    hindep.comp (measurable_const_mul _) (measurable_const_mul _)
  rw [hZ_eq, hindep'.mgf_add'
      (hlaw₁.aemeasurable.const_mul _).aestronglyMeasurable
      (hlaw₂.aemeasurable.const_mul _).aestronglyMeasurable,
    F.mgf_div_mul_hasLaw_edfMeasure hw₁ hθ_dom ht_dom hlaw₁,
    F.mgf_div_mul_hasLaw_edfMeasure hw₂ hθ_dom ht_dom hlaw₂,
    ← Real.exp_add]
  congr 1
  simp only [V]
  ring

/-- Finite reproductive EDF convolution formula: for a nonempty `Finset` `s`, independent random
variables `Y : ι → Ω → ℝ` satisfying `HasLaw (Y i) (F.edfMeasure θ (v i) φ) P` for all `i ∈ s`
with `θ ∈ interior F.domain` and `v i / φ ∈ F.indexSet` have volume-weighted average
`ω ↦ (1 / ∑ i ∈ s, v i) * ∑ i ∈ s, v i * Y i ω` distributed as
`F.edfMeasure θ (∑ i ∈ s, v i) φ`. -/
theorem hasLaw_weightedAvg_edfMeasure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {v : ι → ℝ} {θ φ : ℝ}
    (hw : ∀ i ∈ s, v i / φ ∈ F.indexSet) (hθ : θ ∈ interior F.domain)
    (hindep : iIndepFun Y P) (hlaw : ∀ i ∈ s, HasLaw (Y i) (F.edfMeasure θ (v i) φ) P) :
    HasLaw (fun ω ↦ (1 / ∑ i ∈ s, v i) * ∑ i ∈ s, v i * Y i ω)
      (F.edfMeasure θ (∑ i ∈ s, v i) φ) P := by
  set V := ∑ i ∈ s, v i
  have hV : V / φ ∈ F.indexSet := F.sum_div_mem_indexSet hs hw
  have hθ_dom : θ ∈ F.domain := interior_subset hθ
  have := hindep.isProbabilityMeasure
  set Z : Ω → ℝ := fun ω ↦ (1 / V) * ∑ i ∈ s, v i * Y i ω
  have hZ_meas : AEMeasurable Z P :=
    (s.aemeasurable_fun_sum fun i hi ↦ (hlaw i hi).aemeasurable.const_mul (v i)).const_mul (1 / V)
  refine ⟨hZ_meas, (TauCeti.Measure.ext_of_mgf (μ := F.edfMeasure θ V φ) (ν := P.map Z)
    (F.zero_mem_interior_integrableExpSet_edfMeasure hV hθ) ?_).symm⟩
  have hnhds : (fun t ↦ θ + (φ / V) * t) ⁻¹' interior F.domain ∈ 𝓝 (0 : ℝ) :=
    (isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa using hθ)
  filter_upwards [hnhds] with t ht
  have ht_dom : θ + (φ / V) * t ∈ F.domain := interior_subset ht
  rw [mgf_id_map hZ_meas, F.mgf_id_edfMeasure hV hθ_dom ht_dom]
  let W : ↥s → Ω → ℝ := fun j ω ↦ (v j.1 / V) * Y j.1 ω
  have hindepW : iIndepFun W P :=
    (iIndepFun_iff_finset.mp hindep s).comp (fun j y ↦ (v j.1 / V) * y)
      fun j ↦ measurable_const_mul _
  have hmeasW : ∀ j : ↥s, AEMeasurable (W j) P :=
    fun j ↦ (hlaw j.1 j.2).aemeasurable.const_mul _
  have hZ_eq : Z = ∑ j : ↥s, W j := by
    ext ω
    rw [Finset.sum_apply, Finset.univ_eq_attach]
    dsimp only [W]
    rw [s.sum_attach (fun i ↦ (v i / V) * Y i ω)]
    simp only [Z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hZ_eq, hindepW.mgf_sum₀ hmeasW Finset.univ, Finset.univ_eq_attach]
  have hprod : (∏ j ∈ s.attach, mgf (W j) P t) =
      ∏ i ∈ s, Real.exp ((v i / φ) * (F.cumulant (θ + (φ / V) * t) - F.cumulant θ)) := by
    rw [← s.prod_attach (fun i ↦
      Real.exp ((v i / φ) * (F.cumulant (θ + (φ / V) * t) - F.cumulant θ)))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact F.mgf_div_mul_hasLaw_edfMeasure (hw j.1 j.2) hθ_dom ht_dom (hlaw j.1 j.2)
  rw [hprod, ← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_div]

/-- Quotient of two EDF densities at fixed `(v, φ)`: the normalizing term `a(y; v / φ)` cancels,
leaving `exp((y * (θ₂ - θ₁) - κ(θ₂) + κ(θ₁)) / (φ / v))`. -/
lemma edfDensityReal_div_edfDensityReal (θ₁ θ₂ v φ y : ℝ) :
    F.edfDensityReal θ₂ v φ y / F.edfDensityReal θ₁ v φ y =
      Real.exp ((y * (θ₂ - θ₁) - F.cumulant θ₂ + F.cumulant θ₁) / (φ / v)) := by
  rw [edfDensityReal_def, edfDensityReal_def, ← Real.exp_sub]
  congr 1
  ring

/-- Random-variable form of the canonical link identity `h(𝔼[Y]) = θ`. -/
theorem canonicalLink_integral_of_hasLaw_edfMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {θ v φ : ℝ} (hnd : F.IsNondegenerate)
    (hY : HasLaw Y (F.edfMeasure θ v φ) P) (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    F.canonicalLink (∫ ω, Y ω ∂P) = θ := by
  rw [hY.integral_eq, F.canonicalLink_integral_edfMeasure hnd hw hθ]

end Basic

end ExponentialDispersionFamily

end Papers.arxiv_2503_18896
