module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2510_22464.DropOneEstimator
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Canonical Spatial `L⁴` Bases and Finite-Sample Sharpness Counterexamples for Drop-One Estimation

Canonical `IsSpatialL4Basis` instances for the Walsh system and orthonormal shifted Legendre
polynomials on `unitIntervalVolume`, canonical independent i.i.d. location–Rademacher product
spaces, and two finite-sample witnesses at `n = d = 2`: a Walsh sharpness witness in the
generalized measurable `IsSpatialL4Basis` setting and a `C^∞` shifted Legendre counterexample
refuting literal unconditional finite-sample unbiasedness of `dropOneCandidateEst` without
first-moment integrability.

## Main declarations

* `Papers.arxiv_2510_22464.isSpatialL4Basis_walshFun`: `walshFun` forms an `IsSpatialL4Basis` on
  `unitIntervalVolume`.
* `Papers.arxiv_2510_22464.isSpatialL4Basis_shiftedLegendre`:
  `Polynomial.shiftedLegendreOrthonormal` forms an `IsSpatialL4Basis` on `unitIntervalVolume`.
* `Papers.arxiv_2510_22464.unitIntervalRademacherMeasure`,
  `Papers.arxiv_2510_22464.locCoord`, `Papers.arxiv_2510_22464.radNoiseCoord`,
  `Papers.arxiv_2510_22464.isIIDSample_locCoord_unitIntervalRademacherMeasure`,
  `Papers.arxiv_2510_22464.radNoiseCoord_properties`: canonical product probability measure for
  i.i.d. spatial coordinates and independent i.i.d. unit Rademacher errors.
* `Papers.arxiv_2510_22464.walshSingularityEvent`,
  `Papers.arxiv_2510_22464.walshNonsingularEvent`,
  `Papers.arxiv_2510_22464.walsh_dropOneCounterexample`: sharpness witness in the generalized
  measurable `IsSpatialL4Basis` setting using `walshFun 1` (discontinuous at `1 / 2`, outside §2's
  continuous-function hypothesis at `arxiv.tex:389`), showing that almost-sure Gram and
  residual-denominator nonsingularity cannot be omitted when discontinuous bases are permitted;
  `walshSingularityEvent` has probability `1 / 2`, on which `H_2ᵀ H_2` is singular and the
  drop-one denominator vanishes (algebraic ratio `0 / 0`, mathematically undefined), so
  `∫ ω, dropOneCandidateEst ... ∂P = β / 2` reflects Lean's `0⁻¹ = 0` totalization.
* `Papers.arxiv_2510_22464.shiftedLegendre_dropOneCounterexample`: genuine refutation of literal
  unconditional Theorem 3(c) at `n = d = 2` using `C^∞` polynomials
  (`Polynomial.shiftedLegendreOrthonormal`), satisfying all §2 continuity and Theorem 3(c) standing
  assumptions as well as almost-sure nonsingularity of `H_2ᵀ H_2`, `H_{-1,2}ᵀ H_{-1,2}`, and the
  residual denominator, yet failing unconditional Bochner integrability (`¬ Integrable ...`) along
  the `(S_0 - S_1)⁻¹` diagonal.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{sec:problem-setup}` (`arxiv.tex:389`), `\label{thm:drop-est-prop}` (c):
  `isSpatialL4Basis_walshFun`,
  `isSpatialL4Basis_shiftedLegendre`, `unitIntervalRademacherMeasure`,
  `walsh_dropOneCounterexample`, `shiftedLegendre_dropOneCounterexample`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`, `arxiv.tex` /
`arXiv:2510.22464v2`):
* `walsh_dropOneCounterexample` is a **sharpness witness** in the generalized measurable
  `IsSpatialL4Basis` setting using `walshFun 1` (which is discontinuous at `1 / 2`, outside §2's
  continuous-function hypothesis at `arxiv.tex:389`), showing that almost-sure Gram and
  residual-denominator nonsingularity cannot be omitted when discontinuous bases are permitted; its
  `∫ = β / 2` value reflects Lean's `0⁻¹ = 0` totalization on `walshSingularityEvent` (probability
  `1 / 2`), where `H_2ᵀ H_2` is singular and the drop-one denominator vanishes (so the algebraic
  ratio is `0 / 0`, mathematically undefined).
* By contrast, `shiftedLegendre_dropOneCounterexample` uses `C^∞` polynomials
  (`Polynomial.shiftedLegendreOrthonormal`), satisfies all §2 continuity and Theorem 3(c) standing
  assumptions as well as almost-sure nonsingularity of `H_2ᵀ H_2`, `H_{-1,2}ᵀ H_{-1,2}`, and the
  residual denominator, and genuinely refutes literal unconditional Theorem 3(c) via
  `¬ Integrable` along the `(S_0 - S_1)⁻¹` diagonal, motivating the integrability hypothesis in
  `integral_dropOneCandidateEst_of_integrable`.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

/-! ### 1. Canonical `IsSpatialL4Basis` Instances on `(0, 1)` -/

section SpatialBases

/-- The Walsh system `walshFun` is an `IsSpatialL4Basis` on `unitIntervalVolume`. -/
theorem isSpatialL4Basis_walshFun : IsSpatialL4Basis unitIntervalVolume walshFun where
  measurable := measurable_walshFun
  memLp_four k := by
    refine MemLp.of_bound (measurable_walshFun k).aestronglyMeasurable 1 ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_walshFun]
  integral_mul j l := by
    rw [← inner_walshL2 j l, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_walshL2 j, coeFn_walshL2 l] with t htj htl
    simp [htj, htl, mul_comm]
  exists_hilbertBasis :=
    ⟨walshHilbertBasis, fun k ↦ by simpa [coe_walshHilbertBasis] using coeFn_walshL2 k⟩

private lemma memLp_four_shiftedLegendre (k : ℕ) :
    MemLp (Polynomial.shiftedLegendreOrthonormal k) 4 unitIntervalVolume := by
  refine MemLp.of_bound
    (Polynomial.continuous_shiftedLegendreOrthonormal k).measurable.aestronglyMeasurable
    (Real.sqrt (2 * (k : ℝ) + 1)) ?_
  rw [unitIntervalVolume_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact Polynomial.abs_shiftedLegendreOrthonormal_le k (Set.Ioo_subset_Icc_self hx)

private lemma integral_mul_shiftedLegendre (j l : ℕ) :
    ∫ x, Polynomial.shiftedLegendreOrthonormal j x *
        Polynomial.shiftedLegendreOrthonormal l x ∂unitIntervalVolume =
      if j = l then 1 else 0 := by
  rw [← Polynomial.integral_shiftedLegendreOrthonormal_mul j l,
    intervalIntegral.integral_of_le zero_le_one, unitIntervalVolume_def,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private noncomputable def shiftedLegendreL2 (k : ℕ) : Lp ℝ 2 unitIntervalVolume :=
  ((memLp_four_shiftedLegendre k).mono_exponent (by norm_num)).toLp
    (Polynomial.shiftedLegendreOrthonormal k)

private lemma coeFn_shiftedLegendreL2 (k : ℕ) :
    (⇑(shiftedLegendreL2 k) : ℝ → ℝ) =ᵐ[unitIntervalVolume]
      Polynomial.shiftedLegendreOrthonormal k :=
  ((memLp_four_shiftedLegendre k).mono_exponent (by norm_num)).coeFn_toLp

private lemma orthonormal_shiftedLegendreL2 : Orthonormal ℝ shiftedLegendreL2 := by
  rw [orthonormal_iff_ite]
  intro j l
  rw [L2.inner_def, ← integral_mul_shiftedLegendre j l]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftedLegendreL2 j, coeFn_shiftedLegendreL2 l] with x hxj hxl
  simp [hxj, hxl, mul_comm]

private lemma orthogonal_span_shiftedLegendreL2_eq_bot :
    (Submodule.span ℝ (Set.range shiftedLegendreL2)).orthogonal = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth_basis : ∀ m : ℕ,
      ∫ x, Polynomial.shiftedLegendreOrthonormal m x * f x ∂unitIntervalVolume = 0 := fun m ↦ by
    have hmem : shiftedLegendreL2 m ∈ Submodule.span ℝ (Set.range shiftedLegendreL2) :=
      Submodule.subset_span ⟨m, rfl⟩
    have hinner : inner ℝ (shiftedLegendreL2 m) f = 0 := hf (shiftedLegendreL2 m) hmem
    rw [L2.inner_def] at hinner
    rw [← hinner]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_shiftedLegendreL2 m] with x hx
    simp [hx, mul_comm]
  have hint_basis : ∀ m : ℕ,
      Integrable (fun x ↦ Polynomial.shiftedLegendreOrthonormal m x * f x) unitIntervalVolume :=
    fun m ↦ by
      refine (L2.integrable_inner (𝕜 := ℝ) (shiftedLegendreL2 m) f).congr ?_
      filter_upwards [coeFn_shiftedLegendreL2 m] with x hx
      simp [hx, mul_comm]
  have hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) unitIntervalVolume := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hm : Measurable (fun x : ℝ ↦ Real.exp (1 * |x|)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable)
    refine (MemLp.of_bound hm.aestronglyMeasurable (Real.exp 1) ?_).integrable le_rfl
    rw [unitIntervalVolume_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, one_mul]
    exact Real.exp_le_exp.mpr (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)
  have hmom : ∀ n : ℕ, ∫ x : ℝ, (algebraMap ℝ ℝ x) ^ n * f x ∂unitIntervalVolume = 0 := fun n ↦ by
    have hdeg : (Polynomial.X ^ n : Polynomial ℝ).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal hdeg
    have hpt : (fun x : ℝ ↦ (algebraMap ℝ ℝ x) ^ n * f x) =
        fun x ↦ ∑ m ∈ Finset.range (n + 1),
          c m * (Polynomial.shiftedLegendreOrthonormal m x * f x) := by
      ext x
      have hx := hc x
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at hx
      change x ^ n * f x = _
      rw [hx, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hpt, integral_finsetSum _ fun m _ ↦ (hint_basis m).const_mul (c m)]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [integral_const_mul, horth_basis m, mul_zero]
  have hae : (f : ℝ → ℝ) =ᵐ[unitIntervalVolume] 0 :=
    TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp (Lp.memLp f) hmom
  rw [Lp.ext_iff]
  exact hae.trans (Lp.coeFn_zero ℝ 2 unitIntervalVolume).symm

/-- The $L^2([0, 1])$-orthonormal shifted Legendre polynomial family
`Polynomial.shiftedLegendreOrthonormal` is an `IsSpatialL4Basis` on `unitIntervalVolume`. -/
theorem isSpatialL4Basis_shiftedLegendre :
    IsSpatialL4Basis unitIntervalVolume Polynomial.shiftedLegendreOrthonormal where
  measurable k := (Polynomial.continuous_shiftedLegendreOrthonormal k).measurable
  memLp_four := memLp_four_shiftedLegendre
  integral_mul := integral_mul_shiftedLegendre
  exists_hilbertBasis :=
    ⟨HilbertBasis.mkOfOrthogonalEqBot orthonormal_shiftedLegendreL2
      orthogonal_span_shiftedLegendreL2_eq_bot, fun k ↦ by
      simpa [HilbertBasis.coe_mkOfOrthogonalEqBot] using coeFn_shiftedLegendreL2 k⟩

end SpatialBases

/-! ### 2. Canonical Independent Location–Rademacher Product Measure -/

section LocationRademacherSpace

private lemma isProb_infinitePi_const (ν : Measure ℝ) [hν : IsProbabilityMeasure ν] :
    IsProbabilityMeasure (Measure.infinitePi (Function.const ℕ ν)) := by
  have _ : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ ν i) := fun _ ↦ hν
  infer_instance

/-- Product measure `(Measure.infinitePi (const ℕ μ)).prod (Measure.infinitePi (const ℕ ν_rad))`
carrying an i.i.d. sequence of spatial locations of marginal law `μ` independent of an i.i.d.
sequence of unit Rademacher errors. -/
noncomputable def unitIntervalRademacherMeasure (μ : Measure ℝ) :
    Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (Measure.infinitePi (Function.const ℕ μ)).prod
    (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure))

/-- Unfolding identity for `unitIntervalRademacherMeasure`. -/
theorem unitIntervalRademacherMeasure_def (μ : Measure ℝ) :
    unitIntervalRademacherMeasure μ =
      (Measure.infinitePi (Function.const ℕ μ)).prod
        (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)) := by rfl

/-- `unitIntervalRademacherMeasure μ` is a probability measure whenever `μ` is. -/
scoped instance isProbabilityMeasure_unitIntervalRademacherMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (unitIntervalRademacherMeasure μ) := by
  have _ := isProb_infinitePi_const μ
  have _ := isProb_infinitePi_const TauCeti.Probability.rademacherMeasure
  rw [unitIntervalRademacherMeasure_def]
  infer_instance

/-- Canonical `i`-th sampled spatial coordinate `S_i(ω) = ω.1 i` on `(ℕ → ℝ) × (ℕ → ℝ)`. -/
def locCoord (i : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  ω.1 i

/-- Unfolding identity for `locCoord`. -/
theorem locCoord_def (i : ℕ) : locCoord i = fun ω : (ℕ → ℝ) × (ℕ → ℝ) ↦ ω.1 i := by rfl

@[simp, grind =]
theorem locCoord_apply (i : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : locCoord i ω = ω.1 i := by rfl

/-- Canonical `i`-th Rademacher noise coordinate `ε_i(ω) = ω.2 i` on `(ℕ → ℝ) × (ℕ → ℝ)`. -/
def radNoiseCoord (i : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  ω.2 i

/-- Unfolding identity for `radNoiseCoord`. -/
theorem radNoiseCoord_def (i : ℕ) : radNoiseCoord i = fun ω : (ℕ → ℝ) × (ℕ → ℝ) ↦ ω.2 i := by rfl

@[simp, grind =]
theorem radNoiseCoord_apply (i : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : radNoiseCoord i ω = ω.2 i := by rfl

private lemma isIIDSample_comp_measurePreserving {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {X : ℕ → Ω' → E} {ν : Measure E} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsIIDSample X ν Q) {f : Ω → Ω'} (hf : MeasurePreserving f P Q) :
    IsIIDSample (fun i ω ↦ X i (f ω)) ν P := by
  rw [isIIDSample_iff]
  have hmeas : ∀ i, Measurable (fun ω ↦ X i (f ω)) := fun i ↦ (hX.measurable i).comp hf.measurable
  have hmap : ∀ i, P.map (fun ω ↦ X i (f ω)) = ν := fun i ↦ by
    change P.map (X i ∘ f) = ν
    rw [← Measure.map_map (hX.measurable i) hf.measurable, hf.map_eq, hX.map_eq i]
  refine ⟨?_, hmeas, hmap⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  have htraj : (fun ω i ↦ X i (f ω)) = (fun ω' i ↦ X i ω') ∘ f := rfl
  rw [htraj, ← Measure.map_map (measurable_pi_iff.mpr hX.measurable) hf.measurable, hf.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hX.measurable).mp hX.iIndepFun]
  simp_rw [hX.map_eq, hmap]

/-- `locCoord` is an i.i.d. sample of marginal law `μ` under `unitIntervalRademacherMeasure μ`. -/
theorem isIIDSample_locCoord_unitIntervalRademacherMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsIIDSample locCoord μ (unitIntervalRademacherMeasure μ) := by
  have _ := isProb_infinitePi_const μ
  have _ := isProb_infinitePi_const TauCeti.Probability.rademacherMeasure
  have hmp : MeasurePreserving Prod.fst (unitIntervalRademacherMeasure μ)
      (Measure.infinitePi (Function.const ℕ μ)) := by
    rw [unitIntervalRademacherMeasure_def]
    exact measurePreserving_fst
  exact isIIDSample_comp_measurePreserving (ProbabilityTheory.isIIDSample_eval_infinitePi μ) hmp

/-- `radNoiseCoord` is an i.i.d. sample of law `rademacherMeasure` under
`unitIntervalRademacherMeasure μ`. -/
theorem isIIDSample_radNoiseCoord_unitIntervalRademacherMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsIIDSample radNoiseCoord TauCeti.Probability.rademacherMeasure
      (unitIntervalRademacherMeasure μ) := by
  have _ := isProb_infinitePi_const μ
  have _ := isProb_infinitePi_const TauCeti.Probability.rademacherMeasure
  have hmp : MeasurePreserving Prod.snd (unitIntervalRademacherMeasure μ)
      (Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure)) := by
    rw [unitIntervalRademacherMeasure_def]
    exact measurePreserving_snd
  exact isIIDSample_comp_measurePreserving
    ProbabilityTheory.isIIDSample_eval_rademacherMeasure hmp

/-- Full DGP error-sequence verification for `(locCoord, radNoiseCoord)` under
`unitIntervalRademacherMeasure μ`: mutual independence, measurability, identical distribution,
independence between `locCoord` and `radNoiseCoord`, integrability, zero mean, and unit
variance. -/
theorem radNoiseCoord_properties (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsIIDSample locCoord μ (unitIntervalRademacherMeasure μ) ∧
      iIndepFun radNoiseCoord (unitIntervalRademacherMeasure μ) ∧
      (∀ i, Measurable (radNoiseCoord i)) ∧
      (∀ i, IdentDistrib (radNoiseCoord i) (radNoiseCoord 0)
        (unitIntervalRademacherMeasure μ) (unitIntervalRademacherMeasure μ)) ∧
      IndepFun (fun ω i ↦ locCoord i ω) (fun ω i ↦ radNoiseCoord i ω)
        (unitIntervalRademacherMeasure μ) ∧
      Integrable (radNoiseCoord 0) (unitIntervalRademacherMeasure μ) ∧
      ∫ ω, radNoiseCoord 0 ω ∂unitIntervalRademacherMeasure μ = 0 ∧
      ∫ ω, (radNoiseCoord 0 ω) ^ 2 ∂unitIntervalRademacherMeasure μ = 1 := by
  have _ := isProb_infinitePi_const μ
  have _ := isProb_infinitePi_const TauCeti.Probability.rademacherMeasure
  set P := unitIntervalRademacherMeasure μ
  have hS := isIIDSample_locCoord_unitIntervalRademacherMeasure μ
  have hε := isIIDSample_radNoiseCoord_unitIntervalRademacherMeasure μ
  have hindep_Sε : IndepFun (fun ω i ↦ locCoord i ω) (fun ω i ↦ radNoiseCoord i ω) P := by
    change IndepFun Prod.fst Prod.snd P
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have h1 : P.map Prod.fst = Measure.infinitePi (Function.const ℕ μ) := by
      rw [show P = _ from unitIntervalRademacherMeasure_def μ]
      exact measurePreserving_fst.map_eq
    have h2 : P.map Prod.snd =
        Measure.infinitePi (Function.const ℕ TauCeti.Probability.rademacherMeasure) := by
      rw [show P = _ from unitIntervalRademacherMeasure_def μ]
      exact measurePreserving_snd.map_eq
    have hid : P.map (fun ω ↦ (ω.1, ω.2)) = P := Measure.map_id
    rw [h1, h2, hid, show P = _ from unitIntervalRademacherMeasure_def μ]
  have hmap0 : MeasurePreserving (radNoiseCoord 0) P TauCeti.Probability.rademacherMeasure :=
    ⟨hε.measurable 0, hε.map_eq 0⟩
  have hint0 : Integrable (radNoiseCoord 0) P :=
    hmap0.integrable_comp_of_integrable (TauCeti.Probability.integrable_rademacherMeasure id)
  have hmean0 : ∫ ω, radNoiseCoord 0 ω ∂P = 0 := by
    have hm := integral_map (hε.measurable 0).aemeasurable
      (aestronglyMeasurable_id (μ := P.map (radNoiseCoord 0)))
    rw [hε.map_eq 0] at hm
    simpa only [id_eq] using hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hvar0 : ∫ ω, (radNoiseCoord 0 ω) ^ 2 ∂P = 1 := by
    have hm := integral_map (hε.measurable 0).aemeasurable
      ((continuous_pow 2).measurable.aestronglyMeasurable (μ := P.map (radNoiseCoord 0)))
    rw [hε.map_eq 0] at hm
    rw [← hm, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp
  exact ⟨hS, hε.iIndepFun, hε.measurable, fun i ↦ hε.identDistrib i 0, hindep_Sε, hint0,
    hmean0, hvar0⟩

/-- Pushforward of `(locCoord 0, locCoord 1, radNoiseCoord 0, radNoiseCoord 1)` under
`unitIntervalRademacherMeasure μ` equals `(μ.prod μ).prod (rademacher.prod rademacher)`. -/
private lemma map_two_loc_radNoise_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (unitIntervalRademacherMeasure μ).map
        (fun ω ↦ ((locCoord 0 ω, locCoord 1 ω), (radNoiseCoord 0 ω, radNoiseCoord 1 ω))) =
      (μ.prod μ).prod
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
  rcases radNoiseCoord_properties μ with
    ⟨hS, hε_indep, hε_meas, hε_ident, hSε, _, _, _⟩
  let P := unitIntervalRademacherMeasure μ
  have hε0_map : P.map (radNoiseCoord 0) = TauCeti.Probability.rademacherMeasure :=
    (isIIDSample_radNoiseCoord_unitIntervalRademacherMeasure μ).map_eq 0
  have hfin := map_fin_loc_noise_eq_prod_pi hS hε_indep hε_meas hε_ident hSε 2
  rw [hε0_map] at hfin
  let eS := MeasurableEquiv.finTwoArrow (α := ℝ)
  let epair : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p ↦ (eS p.1, eS p.2)
  have hepair_mp : MeasurePreserving epair
      ((Measure.pi fun _ : Fin 2 ↦ μ).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure))
      ((μ.prod μ).prod
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure)) :=
    (measurePreserving_finTwoArrow μ).prod
      (measurePreserving_finTwoArrow TauCeti.Probability.rademacherMeasure)
  have hcomp : (fun ω ↦ ((locCoord 0 ω, locCoord 1 ω), (radNoiseCoord 0 ω, radNoiseCoord 1 ω))) =
      epair ∘ (fun ω ↦ (fun i : Fin 2 ↦ locCoord i ω, fun i : Fin 2 ↦ radNoiseCoord i ω)) := by
    ext ω <;> rfl
  have hbase_meas :
      Measurable (fun ω ↦ (fun i : Fin 2 ↦ locCoord i ω, fun i : Fin 2 ↦ radNoiseCoord i ω)) :=
    (measurable_pi_iff.mpr fun (i : Fin 2) ↦ hS.measurable i).prodMk
      (measurable_pi_iff.mpr fun (i : Fin 2) ↦ hε_meas i)
  rw [hcomp, ← Measure.map_map hepair_mp.measurable hbase_meas, hfin, hepair_mp.map_eq]

end LocationRademacherSpace

/-! ### 3. Two-Sample (`n = d = 2`) Matrix Algebra for `h 0 ≡ 1` -/

section TwoByTwoDropOneAlgebra

private lemma basisCoeff_self_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) (m : ℕ) :
    basisCoeff μ h (h m) m = 1 := by
  rw [basisCoeff_def, hb.integral_mul m m, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]

private lemma basisCoeff_ne_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {m k : ℕ} (hmk : m ≠ k) :
    basisCoeff μ h (h m) k = 0 := by
  rw [basisCoeff_def, hb.integral_mul m k, ite_eq_right_iff.mpr fun heq ↦ absurd heq hmk]

private lemma finiteSupportIndicator_basisZero_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) :
    finiteSupportIndicator μ h (h 0) 2 = 1 := by
  rw [finiteSupportIndicator_eq_one_iff]
  filter_upwards with s
  change basisTail μ h (h 0) 2 s = 0
  rw [basisTail_apply, basisTrunc_apply, Finset.sum_range_succ, Finset.sum_range_one,
    basisCoeff_self_eq_one hb 0, basisCoeff_ne_eq_zero hb (by decide : 0 ≠ 1)]
  ring

private lemma finOne_mem_unconfoundedIndices_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) :
    (⟨1, by decide⟩ : Fin 2) ∈ unconfoundedIndices μ h (h 1) (h 0) 2 := by
  rw [mem_unconfoundedIndices_iff]
  exact ⟨by rw [basisCoeff_self_eq_one hb 1]; exact one_ne_zero,
    basisCoeff_ne_eq_zero hb (by decide : 0 ≠ 1)⟩

/-- At `n = d = 2` with constant first basis function `h 0 = 1`, the `2 × 2` Gram determinant of
`H_2(ω)` equals `(h 1 (S 0 ω) - h 1 (S 1 ω)) ^ 2`. -/
private lemma gram_det_two_of_basisZero_one {α Ω : Type*} {h : ℕ → α → ℝ}
    (hh0 : ∀ s, h 0 s = 1) (S : ℕ → Ω → α) (ω : Ω) :
    ((basisEvalMatrix h S 2 2 ω)ᵀ * basisEvalMatrix h S 2 2 ω).det =
      (h 1 (S 0 ω) - h 1 (S 1 ω)) ^ 2 := by
  set G := (basisEvalMatrix h S 2 2 ω)ᵀ * basisEvalMatrix h S 2 2 ω
  rw [Matrix.det_fin_two G]
  have hG : ∀ u v : Fin 2, G u v =
      h u.1 (S 0 ω) * h v.1 (S 0 ω) + h u.1 (S 1 ω) * h v.1 (S 1 ω) := fun u v ↦ by
    simp [G, Matrix.mul_apply, Fin.sum_univ_two, basisEvalMatrix_apply]
  rw [hG 0 0, hG 1 1, hG 0 1, hG 1 0]
  simp only [Fin.val_zero, Fin.val_one, hh0]
  ring

/-- When `h 0 = 1` and `h 1 (S 0 ω) = h 1 (S 1 ω)`, the `2 × 2` Gram matrix `H_2ᵀ * H_2` is
singular, `P_2 = 0`, the drop-one denominator is `0`, and `dropOneCandidateEst` evaluates to
`0`. -/
private lemma dropOne_singular_two_of_eq {α Ω : Type*} (β : ℝ) {h : ℕ → α → ℝ}
    (hh0 : ∀ s, h 0 s = 1) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ) {ω : Ω}
    (heq : h 1 (S 0 ω) = h 1 (S 1 ω)) :
    ¬ IsUnit ((basisEvalMatrix h S 2 2 ω)ᵀ * basisEvalMatrix h S 2 2 ω) ∧
      dotProduct (projExposureVec (h 1) h S 2 2 ω)
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          dropOneProjMatrix h S 2 2 ⟨1, by decide⟩ ω).mulVec
          (projExposureVec (h 1) h S 2 2 ω)) = 0 ∧
      dropOneCandidateEst β (h 1) (h 0) h S ε 2 ⟨1, by decide⟩ 2 ω = 0 := by
  set j : Fin 2 := ⟨1, by decide⟩
  set Hd := basisEvalMatrix h S 2 2 ω
  set G := Hdᵀ * Hd
  have hdet0 : G.det = 0 := by
    rw [gram_det_two_of_basisZero_one hh0 S ω, heq, sub_self, zero_pow (by decide)]
  have hnotUnit_det : ¬ IsUnit G.det := by rw [hdet0]; exact not_isUnit_zero
  have hnotUnit_G : ¬ IsUnit G := fun hU ↦ hnotUnit_det (G.isUnit_iff_isUnit_det.mp hU)
  have hGinv : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit G hnotUnit_det
  have hPd0 : basisProjMatrix h S 2 2 ω = 0 := by
    rw [basisProjMatrix_def, colProjMatrix_def]
    change Hd * G⁻¹ * Hdᵀ = 0
    rw [hGinv, Matrix.mul_zero, Matrix.zero_mul]
  have hXnd0 : projExposureVec (h 1) h S 2 2 ω = 0 := by
    rw [projExposureVec_def, hPd0, Matrix.zero_mulVec]
  have hdenom0 : dotProduct (projExposureVec (h 1) h S 2 2 ω)
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) - dropOneProjMatrix h S 2 2 j ω).mulVec
        (projExposureVec (h 1) h S 2 2 ω)) = 0 := by
    rw [hXnd0, zero_dotProduct]
  have hest0 : dropOneCandidateEst β (h 1) (h 0) h S ε 2 j 2 ω = 0 := by
    rw [dropOneCandidateEst_def]
    dsimp only
    rw [hXnd0, zero_dotProduct, inv_zero, zero_mul]
  exact ⟨hnotUnit_G, hdenom0, hest0⟩

/-- Exact closed-form evaluation at `n = d = 2`, `X = h 1`, `U = h 0`, `j = 1` when `h 0 = 1` and
`h 1 (S 0 ω) ≠ h 1 (S 1 ω)`: both Gram matrices are invertible, `P_2 = 1`, the drop-one
denominator equals `(h 1 (S 0 ω) - h 1 (S 1 ω)) ^ 2 / 2 ≠ 0`, and
`dropOneCandidateEst = β + (ε 0 ω - ε 1 ω) / (h 1 (S 0 ω) - h 1 (S 1 ω))`. -/
private lemma dropOne_nonsingular_two_of_ne {α Ω : Type*} (β : ℝ) {h : ℕ → α → ℝ}
    (hh0 : ∀ s, h 0 s = 1) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ) {ω : Ω}
    (hne : h 1 (S 0 ω) ≠ h 1 (S 1 ω)) :
    IsUnit ((basisEvalMatrix h S 2 2 ω)ᵀ * basisEvalMatrix h S 2 2 ω) ∧
      IsUnit ((dropOneBasisMatrix h S 2 2 ⟨1, by decide⟩ ω)ᵀ *
        dropOneBasisMatrix h S 2 2 ⟨1, by decide⟩ ω) ∧
      dotProduct (projExposureVec (h 1) h S 2 2 ω)
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) - dropOneProjMatrix h S 2 2 ⟨1, by decide⟩ ω) *ᵥ
          projExposureVec (h 1) h S 2 2 ω) ≠ 0 ∧
      dropOneCandidateEst β (h 1) (h 0) h S ε 2 ⟨1, by decide⟩ 2 ω =
        β + (ε 0 ω - ε 1 ω) / (h 1 (S 0 ω) - h 1 (S 1 ω)) := by
  set j : Fin 2 := ⟨1, by decide⟩
  set a := h 1 (S 0 ω)
  set b := h 1 (S 1 ω)
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  set Hd := basisEvalMatrix h S 2 2 ω
  set G := Hdᵀ * Hd
  have hHd_det : Hd.det = b - a := by
    rw [Matrix.det_fin_two Hd]
    simp only [Hd, basisEvalMatrix_apply, Fin.val_zero, Fin.val_one, hh0, a, b]
    ring
  have hHd_unit : IsUnit Hd := by
    rw [Hd.isUnit_iff_isUnit_det, hHd_det, isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr hne.symm
  have hG_det : G.det = (a - b) ^ 2 := gram_det_two_of_basisZero_one hh0 S ω
  have hG_unit : IsUnit G := by
    rw [G.isUnit_iff_isUnit_det, hG_det, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 hab
  have hPd_one : basisProjMatrix h S 2 2 ω = 1 := by
    have hmul : basisProjMatrix h S 2 2 ω * Hd = 1 * Hd := by
      rw [basisProjMatrix_def, colProjMatrix_mul_eq_self hG_unit, Matrix.one_mul]
    obtain ⟨u, hu⟩ := hHd_unit
    have h1 := congrArg (· * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) hmul
    simpa only [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using h1
  let u₀ : {u : Fin 2 // u ≠ j} := ⟨0, by decide⟩
  have hu_uniq : ∀ u : {u : Fin 2 // u ≠ j}, u = u₀ := fun ⟨u, hu⟩ ↦ by
    apply Subtype.ext
    fin_cases u
    · rfl
    · exact absurd rfl hu
  have huniv : (Finset.univ : Finset {u : Fin 2 // u ≠ j}) = {u₀} := by
    ext u
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (hu_uniq u), fun _ ↦ Finset.mem_univ u⟩
  set Hmj := dropOneBasisMatrix h S 2 2 j ω
  set D := Hmjᵀ * Hmj
  have hHmj_entry : ∀ (i : Fin 2) (u : {u : Fin 2 // u ≠ j}), Hmj i u = 1 := fun i u ↦ by
    rw [hu_uniq u]
    simp [Hmj, u₀, dropOneBasisMatrix_apply, hh0]
  have hD_entry : ∀ u v : {u : Fin 2 // u ≠ j}, D u v = 2 := fun u v ↦ by
    simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hHmj_entry]
    norm_num
  have hmul_two : D * ((1 / 2 : ℝ) • (1 : Matrix _ _ ℝ)) = 1 := by
    ext x y
    rw [hu_uniq x, hu_uniq y, Matrix.mul_apply, huniv, Finset.sum_singleton, hD_entry]
    simp
  have htwo_mul : ((1 / 2 : ℝ) • (1 : Matrix _ _ ℝ)) * D = 1 := by
    ext x y
    rw [hu_uniq x, hu_uniq y, Matrix.mul_apply, huniv, Finset.sum_singleton, hD_entry]
    simp
  have hD_unit : IsUnit D :=
    ⟨⟨D, (1 / 2 : ℝ) • 1, hmul_two, htwo_mul⟩, rfl⟩
  have hD_inv_entry : ∀ u v : {u : Fin 2 // u ≠ j}, D⁻¹ u v = 1 / 2 := fun u v ↦ by
    have hinv : D⁻¹ = (1 / 2 : ℝ) • (1 : Matrix _ _ ℝ) := by
      have hdetD : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD_unit
      calc D⁻¹ = D⁻¹ * (D * ((1 / 2 : ℝ) • 1)) := by rw [hmul_two, Matrix.mul_one]
        _ = (D⁻¹ * D) * ((1 / 2 : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
        _ = (1 / 2 : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul _ hdetD, Matrix.one_mul]
    rw [hinv, hu_uniq u, hu_uniq v]
    simp
  have hPmj_entry : ∀ i₁ i₂ : Fin 2, dropOneProjMatrix h S 2 2 j ω i₁ i₂ = 1 / 2 :=
    fun i₁ i₂ ↦ by
      rw [dropOneProjMatrix_def, colProjMatrix_def]
      change (Hmj * D⁻¹ * Hmjᵀ) i₁ i₂ = 1 / 2
      rw [Matrix.mul_apply, huniv, Finset.sum_singleton, Matrix.mul_apply, huniv,
        Finset.sum_singleton, Matrix.transpose_apply, hHmj_entry, hD_inv_entry, hHmj_entry]
      ring
  set R := (1 : Matrix (Fin 2) (Fin 2) ℝ) - dropOneProjMatrix h S 2 2 j ω
  have hR_mulVec : ∀ v : Fin 2 → ℝ, R.mulVec v 0 = (v 0 - v 1) / 2 ∧
      R.mulVec v 1 = (v 1 - v 0) / 2 := fun v ↦ by
    constructor <;>
    · simp only [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, hPmj_entry, Fin.isValue]
      norm_num
      ring
  have hXnd : projExposureVec (h 1) h S 2 2 ω = exposureVec (h 1) S 2 ω := by
    rw [projExposureVec_def, hPd_one, Matrix.one_mulVec]
  have hYnd : projOutcomeVec β (h 1) (h 0) h S ε 2 2 ω = outcomeVec β (h 1) (h 0) S ε 2 ω := by
    rw [projOutcomeVec_def, hPd_one, Matrix.one_mulVec]
  have hdenom_val : dotProduct (projExposureVec (h 1) h S 2 2 ω)
      (R.mulVec (projExposureVec (h 1) h S 2 2 ω)) = (a - b) ^ 2 / 2 := by
    rw [hXnd]
    obtain ⟨hr0, hr1⟩ := hR_mulVec (exposureVec (h 1) S 2 ω)
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, hr0, hr1, exposureVec_apply,
      Fin.val_zero, Fin.val_one, a, b]
    ring
  have hdenom_ne : dotProduct (projExposureVec (h 1) h S 2 2 ω)
      (R.mulVec (projExposureVec (h 1) h S 2 2 ω)) ≠ 0 := by
    rw [hdenom_val]
    exact div_ne_zero (pow_ne_zero 2 hab) two_ne_zero
  have hnum_val : dotProduct (projExposureVec (h 1) h S 2 2 ω)
      (R.mulVec (projOutcomeVec β (h 1) (h 0) h S ε 2 2 ω)) =
      ((a - b) / 2) * (β * (a - b) + (ε 0 ω - ε 1 ω)) := by
    rw [hXnd, hYnd]
    obtain ⟨hr0, hr1⟩ := hR_mulVec (outcomeVec β (h 1) (h 0) S ε 2 ω)
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, hr0, hr1, exposureVec_apply,
      outcomeVec_apply, Fin.val_zero, Fin.val_one, hh0, a, b]
    ring
  have hest_val : dropOneCandidateEst β (h 1) (h 0) h S ε 2 j 2 ω =
      β + (ε 0 ω - ε 1 ω) / (a - b) := by
    rw [dropOneCandidateEst_def]
    dsimp only
    change (dotProduct (projExposureVec (h 1) h S 2 2 ω)
        (R.mulVec (projExposureVec (h 1) h S 2 2 ω)))⁻¹ *
      dotProduct (projExposureVec (h 1) h S 2 2 ω)
        (R.mulVec (projOutcomeVec β (h 1) (h 0) h S ε 2 2 ω)) = _
    rw [hdenom_val, hnum_val]
    field_simp [hab]
  exact ⟨hG_unit, hD_unit, hdenom_ne, hest_val⟩

end TwoByTwoDropOneAlgebra

/-! ### 4. Sharpness Witness: Positive-Probability Singularity for Walsh Basis (`n = d = 2`) -/

section WalshCounterexample

/-- Singularity event `E_sing` at `n = d = 2` on which both sampled locations `S 0 ω, S 1 ω` fall
into the same dyadic half `[0, 1/2)` or `[1/2, 1)`. -/
def walshSingularityEvent : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {ω | (locCoord 0 ω ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ locCoord 1 ω ∈ Set.Ico (0 : ℝ) (1 / 2)) ∨
    (locCoord 0 ω ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ locCoord 1 ω ∈ Set.Ico (1 / 2 : ℝ) 1)}

/-- Unfolding identity for `walshSingularityEvent`. -/
theorem walshSingularityEvent_def :
    walshSingularityEvent =
      {ω | (locCoord 0 ω ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ locCoord 1 ω ∈ Set.Ico (0 : ℝ) (1 / 2)) ∨
        (locCoord 0 ω ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ locCoord 1 ω ∈ Set.Ico (1 / 2 : ℝ) 1)} := by rfl

/-- Complementary nonsingular dyadic event on `[0, 1)²` where `S 0 ω` and `S 1 ω` fall into
opposite dyadic halves `[0, 1/2)` and `[1/2, 1)`. -/
def walshNonsingularEvent : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {ω | (locCoord 0 ω ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ locCoord 1 ω ∈ Set.Ico (1 / 2 : ℝ) 1) ∨
    (locCoord 0 ω ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ locCoord 1 ω ∈ Set.Ico (0 : ℝ) (1 / 2))}

/-- Unfolding identity for `walshNonsingularEvent`. -/
theorem walshNonsingularEvent_def :
    walshNonsingularEvent =
      {ω | (locCoord 0 ω ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ locCoord 1 ω ∈ Set.Ico (1 / 2 : ℝ) 1) ∨
        (locCoord 0 ω ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ locCoord 1 ω ∈ Set.Ico (0 : ℝ) (1 / 2))} := by rfl

private lemma walshFun_one_of_mem_left {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    walshFun 1 t = 1 := by
  have hw1 : walshFun 1 t = rademacherFun 1 t := walshFun_two_pow 0 t
  have hfl : ⌊(2 : ℝ) ^ 1 * t⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
  rw [hw1, rademacherFun_def, hfl, zpow_zero]

private lemma walshFun_one_of_mem_right {t : ℝ} (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    walshFun 1 t = -1 := by
  have hw1 : walshFun 1 t = rademacherFun 1 t := walshFun_two_pow 0 t
  have hfl : ⌊(2 : ℝ) ^ 1 * t⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
  rw [hw1, rademacherFun_def, hfl, zpow_one]

private lemma ennreal_ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  simp

private lemma ennreal_half_mul_half_add :
    (1 / 2 : ℝ≥0∞) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2 := by
  rw [← ennreal_ofReal_half, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  norm_num

private lemma unitIntervalVolume_Ico_left :
    unitIntervalVolume (Set.Ico (0 : ℝ) (1 / 2)) = 1 / 2 := by
  rw [unitIntervalVolume_def, Measure.restrict_apply measurableSet_Ico]
  have hinter : Set.Ico (0 : ℝ) (1 / 2) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
    exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1⟩, ⟨h0, by linarith⟩⟩⟩
  rw [hinter, Real.volume_Ioo, sub_zero, ennreal_ofReal_half]

private lemma unitIntervalVolume_Ico_right :
    unitIntervalVolume (Set.Ico (1 / 2 : ℝ) 1) = 1 / 2 := by
  rw [unitIntervalVolume_def, Measure.restrict_apply measurableSet_Ico]
  have hinter : Set.Ico (1 / 2 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (1 / 2 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1⟩, ⟨by linarith, h1⟩⟩⟩
  rw [hinter, Real.volume_Ico, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ennreal_ofReal_half]

/-- **Sharpness witness in the generalized measurable `IsSpatialL4Basis` setting (Walsh
positive-probability singularity at `n = d = 2`)**: for the Walsh `IsSpatialL4Basis` on
`unitIntervalVolume` with `X = walshFun 1`, `U = walshFun 0`, `d = 2`, `n = 2`, and `j = 1`,
`walshFun 1` is discontinuous at `1 / 2` (outside §2's continuous-function hypothesis at
`arxiv.tex:389`), so this witness demonstrates that almost-sure Gram and residual-denominator
nonsingularity cannot be omitted when discontinuous bases are permitted. While `λ_2 = 1` and
`1 ∈ O_X` hold, `walshSingularityEvent` has probability `1 / 2 > 0`, on which `H_2ᵀ H_2` is
singular and the drop-one denominator vanishes (so the algebraic ratio is `0 / 0`, mathematically
undefined); consequently `dropOneCandidateEst` evaluates to `0` on `walshSingularityEvent` via
Lean's `0⁻¹ = 0` totalization, making it integrable with `∫ ω, dropOneCandidateEst ... ∂P = β / 2`
(differing from `β` whenever `β ≠ 0`). Compare `shiftedLegendre_dropOneCounterexample`, which uses
`C^∞` polynomials satisfying all §2 continuity and Theorem 3(c) standing assumptions. -/
theorem walsh_dropOneCounterexample (β : ℝ) :
    IsSpatialL4Basis unitIntervalVolume walshFun ∧
      finiteSupportIndicator unitIntervalVolume walshFun (walshFun 0) 2 = 1 ∧
      (⟨1, by decide⟩ : Fin 2) ∈
        unconfoundedIndices unitIntervalVolume walshFun (walshFun 1) (walshFun 0) 2 ∧
      unitIntervalRademacherMeasure unitIntervalVolume walshSingularityEvent = 1 / 2 ∧
      0 < unitIntervalRademacherMeasure unitIntervalVolume walshSingularityEvent ∧
      (∀ ω ∈ walshSingularityEvent,
        ¬ IsUnit ((basisEvalMatrix walshFun locCoord 2 2 ω)ᵀ *
            basisEvalMatrix walshFun locCoord 2 2 ω) ∧
          dotProduct (projExposureVec (walshFun 1) walshFun locCoord 2 2 ω)
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
              dropOneProjMatrix walshFun locCoord 2 2 ⟨1, by decide⟩ ω).mulVec
              (projExposureVec (walshFun 1) walshFun locCoord 2 2 ω)) = 0 ∧
          dropOneCandidateEst β (walshFun 1) (walshFun 0) walshFun locCoord radNoiseCoord
            2 ⟨1, by decide⟩ 2 ω = 0) ∧
      (∀ ω ∈ walshNonsingularEvent,
        dropOneCandidateEst β (walshFun 1) (walshFun 0) walshFun locCoord radNoiseCoord
            2 ⟨1, by decide⟩ 2 ω =
          β + walshFun 1 (locCoord 0 ω) * (radNoiseCoord 0 ω - radNoiseCoord 1 ω) / 2) ∧
      Integrable
        (dropOneCandidateEst β (walshFun 1) (walshFun 0) walshFun locCoord radNoiseCoord
          2 ⟨1, by decide⟩ 2)
        (unitIntervalRademacherMeasure unitIntervalVolume) ∧
      ∫ ω, dropOneCandidateEst β (walshFun 1) (walshFun 0) walshFun locCoord radNoiseCoord
          2 ⟨1, by decide⟩ 2 ω ∂unitIntervalRademacherMeasure unitIntervalVolume = β / 2 ∧
      (β ≠ 0 →
        ∫ ω, dropOneCandidateEst β (walshFun 1) (walshFun 0) walshFun locCoord radNoiseCoord
          2 ⟨1, by decide⟩ 2 ω ∂unitIntervalRademacherMeasure unitIntervalVolume ≠ β) := by
  set μ := unitIntervalVolume
  set P := unitIntervalRademacherMeasure μ
  set j : Fin 2 := ⟨1, by decide⟩
  set est := dropOneCandidateEst β (walshFun 1) (walshFun 0) walshFun locCoord radNoiseCoord 2 j 2
  have hb := isSpatialL4Basis_walshFun
  have hlam := finiteSupportIndicator_basisZero_two hb
  have hj := finOne_mem_unconfoundedIndices_two hb
  rcases radNoiseCoord_properties μ with
    ⟨hS, _, hε_meas, _, hSε, hε0_int, hε0_mean, _⟩
  have hε_iid := isIIDSample_radNoiseCoord_unitIntervalRademacherMeasure μ
  have hε1_int : Integrable (radNoiseCoord 1) P :=
    (hε_iid.identDistrib 1 0).symm.integrable_snd hε0_int
  have hε1_mean : ∫ ω, radNoiseCoord 1 ω ∂P = 0 := by
    rw [(hε_iid.identDistrib 1 0).integral_eq, hε0_mean]
  let A_L : Set ℝ := Set.Ico (0 : ℝ) (1 / 2)
  let A_R : Set ℝ := Set.Ico (1 / 2 : ℝ) 1
  have hAL_meas : MeasurableSet A_L := measurableSet_Ico
  have hAR_meas : MeasurableSet A_R := measurableSet_Ico
  have hdisj_LR : Disjoint A_L A_R :=
    Set.disjoint_left.mpr fun x hxL hxR ↦ by linarith [hxL.2, hxR.1]
  have hS01_map : P.map (fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) = μ.prod μ := by
    have hcomp : (fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) =
        Prod.fst ∘ (fun ω ↦ ((locCoord 0 ω, locCoord 1 ω),
          (radNoiseCoord 0 ω, radNoiseCoord 1 ω))) := rfl
    have hm4 : Measurable (fun ω ↦ ((locCoord 0 ω, locCoord 1 ω),
        (radNoiseCoord 0 ω, radNoiseCoord 1 ω))) :=
      ((hS.measurable 0).prodMk (hS.measurable 1)).prodMk ((hε_meas 0).prodMk (hε_meas 1))
    rw [hcomp, ← Measure.map_map measurable_fst hm4, map_two_loc_radNoise_eq μ,
      (measurePreserving_fst (μ := μ.prod μ)
        (ν := TauCeti.Probability.rademacherMeasure.prod
          TauCeti.Probability.rademacherMeasure)).map_eq]
  have hS01_meas : Measurable (fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) :=
    (hS.measurable 0).prodMk (hS.measurable 1)
  let S_sing_2d : Set (ℝ × ℝ) := A_L ×ˢ A_L ∪ A_R ×ˢ A_R
  have hS_sing_meas : MeasurableSet S_sing_2d :=
    (hAL_meas.prod hAL_meas).union (hAR_meas.prod hAR_meas)
  have hEsing_pre :
      walshSingularityEvent = (fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) ⁻¹' S_sing_2d := rfl
  have hPEsing : P walshSingularityEvent = 1 / 2 := by
    rw [hEsing_pre, ← Measure.map_apply hS01_meas hS_sing_meas, hS01_map]
    have hdisj_prod : Disjoint (A_L ×ˢ A_L) (A_R ×ˢ A_R) :=
      Set.disjoint_left.mpr fun p hpL hpR ↦ Set.disjoint_left.mp hdisj_LR hpL.1 hpR.1
    rw [measure_union hdisj_prod (hAR_meas.prod hAR_meas), Measure.prod_prod, Measure.prod_prod,
      unitIntervalVolume_Ico_left, unitIntervalVolume_Ico_right, ennreal_half_mul_half_add]
  have hPEsing_pos : 0 < P walshSingularityEvent := by
    rw [hPEsing, ← ennreal_ofReal_half]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hsing_pt : ∀ ω ∈ walshSingularityEvent,
      ¬ IsUnit ((basisEvalMatrix walshFun locCoord 2 2 ω)ᵀ *
          basisEvalMatrix walshFun locCoord 2 2 ω) ∧
        dotProduct (projExposureVec (walshFun 1) walshFun locCoord 2 2 ω)
          (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            dropOneProjMatrix walshFun locCoord 2 2 j ω).mulVec
            (projExposureVec (walshFun 1) walshFun locCoord 2 2 ω)) = 0 ∧
        est ω = 0 := fun ω hω ↦ by
    apply dropOne_singular_two_of_eq β walshFun_zero locCoord radNoiseCoord
    rcases hω with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [walshFun_one_of_mem_left h0, walshFun_one_of_mem_left h1]
    · rw [walshFun_one_of_mem_right h0, walshFun_one_of_mem_right h1]
  have hnonsing_pt : ∀ ω ∈ walshNonsingularEvent,
      est ω = β + walshFun 1 (locCoord 0 ω) *
        (radNoiseCoord 0 ω - radNoiseCoord 1 ω) / 2 := fun ω hω ↦ by
    rcases hω with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hw0 := walshFun_one_of_mem_left h0
      have hw1 := walshFun_one_of_mem_right h1
      have hne : walshFun 1 (locCoord 0 ω) ≠ walshFun 1 (locCoord 1 ω) := by
        rw [hw0, hw1]; norm_num
      have hval :=
        (dropOne_nonsingular_two_of_ne β walshFun_zero locCoord radNoiseCoord hne).2.2.2
      change est ω = _ at hval
      rw [hval, hw0, hw1]
      ring
    · have hw0 := walshFun_one_of_mem_right h0
      have hw1 := walshFun_one_of_mem_left h1
      have hne : walshFun 1 (locCoord 0 ω) ≠ walshFun 1 (locCoord 1 ω) := by
        rw [hw0, hw1]; norm_num
      have hval :=
        (dropOne_nonsingular_two_of_ne β walshFun_zero locCoord radNoiseCoord hne).2.2.2
      change est ω = _ at hval
      rw [hval, hw0, hw1]
      ring
  let S_nonsing_2d : Set (ℝ × ℝ) := A_L ×ˢ A_R ∪ A_R ×ˢ A_L
  have hS_nonsing_meas : MeasurableSet S_nonsing_2d :=
    (hAL_meas.prod hAR_meas).union (hAR_meas.prod hAL_meas)
  have hEnonsing_meas : MeasurableSet walshNonsingularEvent :=
    hS01_meas hS_nonsing_meas
  have hPEnonsing : P walshNonsingularEvent = 1 / 2 := by
    change P ((fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) ⁻¹' S_nonsing_2d) = 1 / 2
    rw [← Measure.map_apply hS01_meas hS_nonsing_meas, hS01_map]
    have hdisj_prod : Disjoint (A_L ×ˢ A_R) (A_R ×ˢ A_L) :=
      Set.disjoint_left.mpr fun p hp1 hp2 ↦ Set.disjoint_left.mp hdisj_LR hp1.1 hp2.1
    rw [measure_union hdisj_prod (hAR_meas.prod hAL_meas), Measure.prod_prod, Measure.prod_prod,
      unitIntervalVolume_Ico_left, unitIntervalVolume_Ico_right, ennreal_half_mul_half_add]
  have hAE_Ioo : ∀ i : ℕ, ∀ᵐ ω ∂P, locCoord i ω ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hmp : MeasurePreserving (locCoord i) P μ := ⟨hS.measurable i, hS.map_eq i⟩
    have hae_μ : ∀ᵐ s ∂μ, s ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [show μ = _ from unitIntervalVolume_def]
      exact ae_restrict_mem measurableSet_Ioo
    exact hmp.quasiMeasurePreserving.ae hae_μ
  have hmem_union : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∈ A_L ∨ x ∈ A_R := fun x hx ↦ by
    rcases lt_or_ge x (1 / 2) with hlt | hge
    · exact Or.inl ⟨hx.1.le, hlt⟩
    · exact Or.inr ⟨hge, hx.2⟩
  let g_cand : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun ω ↦
    walshNonsingularEvent.indicator (fun _ ↦ β) ω +
      (walshNonsingularEvent.indicator (fun ω' ↦ walshFun 1 (locCoord 0 ω') / 2) ω) *
        (radNoiseCoord 0 ω - radNoiseCoord 1 ω)
  have hest_ae : est =ᵐ[P] g_cand := by
    filter_upwards [hAE_Ioo 0, hAE_Ioo 1] with ω h0 h1
    have hdisj_events : ¬ (ω ∈ walshSingularityEvent ∧ ω ∈ walshNonsingularEvent) := by
      rintro ⟨hs, hns⟩
      rcases hs with ⟨h0sL, h1sL⟩ | ⟨h0sR, h1sR⟩ <;>
        rcases hns with ⟨h0nL, h1nR⟩ | ⟨h0nR, h1nL⟩
      · exact Set.disjoint_left.mp hdisj_LR h1sL h1nR
      · exact Set.disjoint_left.mp hdisj_LR h0sL h0nR
      · exact Set.disjoint_left.mp hdisj_LR h0nL h0sR
      · exact Set.disjoint_left.mp hdisj_LR h1nL h1sR
    rcases hmem_union (locCoord 0 ω) h0 with h0L | h0R <;>
      rcases hmem_union (locCoord 1 ω) h1 with h1L | h1R
    · have hs : ω ∈ walshSingularityEvent := Or.inl ⟨h0L, h1L⟩
      have hns : ω ∉ walshNonsingularEvent := fun h ↦ hdisj_events ⟨hs, h⟩
      simp [g_cand, hns, (hsing_pt ω hs).2.2]
    · have hns : ω ∈ walshNonsingularEvent := Or.inl ⟨h0L, h1R⟩
      simp only [g_cand, Set.indicator_of_mem hns, hnonsing_pt ω hns]
      ring
    · have hns : ω ∈ walshNonsingularEvent := Or.inr ⟨h0R, h1L⟩
      simp only [g_cand, Set.indicator_of_mem hns, hnonsing_pt ω hns]
      ring
    · have hs : ω ∈ walshSingularityEvent := Or.inr ⟨h0R, h1R⟩
      have hns : ω ∉ walshNonsingularEvent := fun h ↦ hdisj_events ⟨hs, h⟩
      simp [g_cand, hns, (hsing_pt ω hs).2.2]
  let E_traj : Set (ℕ → ℝ) :=
    (fun s : ℕ → ℝ ↦ (s 0, s 1)) ⁻¹' S_nonsing_2d
  have hE_traj_meas : MeasurableSet E_traj :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hS_nonsing_meas
  let φ_S : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ :=
    walshNonsingularEvent.indicator (fun ω ↦ walshFun 1 (locCoord 0 ω) / 2)
  let ψ_ε : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun ω ↦ radNoiseCoord 0 ω - radNoiseCoord 1 ω
  have hφ_S_eq : φ_S = (E_traj.indicator (fun s : ℕ → ℝ ↦ walshFun 1 (s 0) / 2)) ∘
      (fun ω i ↦ locCoord i ω) := by
    ext ω
    by_cases h1 : ω ∈ walshNonsingularEvent
    · have h2 : (fun i ↦ locCoord i ω) ∈ E_traj := h1
      simp only [Function.comp_apply, φ_S, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h2 : (fun i ↦ locCoord i ω) ∉ E_traj := h1
      simp only [Function.comp_apply, φ_S, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hφ_meas_traj : Measurable (E_traj.indicator (fun s : ℕ → ℝ ↦ walshFun 1 (s 0) / 2)) :=
    (((measurable_walshFun 1).comp (measurable_pi_apply 0)).div_const 2).indicator hE_traj_meas
  have hψ_eq : ψ_ε = (fun e : ℕ → ℝ ↦ e 0 - e 1) ∘ (fun ω i ↦ radNoiseCoord i ω) := rfl
  have hψ_meas_traj : Measurable (fun e : ℕ → ℝ ↦ e 0 - e 1) :=
    (measurable_pi_apply 0).sub (measurable_pi_apply 1)
  have hindep_φψ : IndepFun φ_S ψ_ε P := by
    rw [hφ_S_eq, hψ_eq]
    exact hSε.comp hφ_meas_traj hψ_meas_traj
  have hφ_meas : Measurable φ_S :=
    (((measurable_walshFun 1).comp (hS.measurable 0)).div_const 2).indicator hEnonsing_meas
  have hφ_int : Integrable φ_S P := by
    refine (MemLp.of_bound hφ_meas.aestronglyMeasurable (1 / 2) ?_).integrable le_rfl
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ walshNonsingularEvent
    · simp only [φ_S, Set.indicator_of_mem hω, abs_div, abs_walshFun, Nat.abs_ofNat]
      norm_num
    · simp [φ_S, hω]
  have hψ_int : Integrable ψ_ε P := hε0_int.sub hε1_int
  have hψ_mean : ∫ ω, ψ_ε ω ∂P = 0 := by
    rw [integral_sub hε0_int hε1_int, hε0_mean, hε1_mean, sub_self]
  have hprod_int : Integrable (fun ω ↦ φ_S ω * ψ_ε ω) P :=
    hindep_φψ.integrable_mul hφ_int hψ_int
  have hprod_mean : ∫ ω, φ_S ω * ψ_ε ω ∂P = 0 := by
    rw [hindep_φψ.integral_fun_mul_eq_mul_integral hφ_meas.aestronglyMeasurable
      (hψ_meas_traj.comp (measurable_pi_iff.mpr hε_meas)).aestronglyMeasurable, hψ_mean, mul_zero]
  have hind_β_int : Integrable (walshNonsingularEvent.indicator (fun _ ↦ β)) P :=
    (integrable_const β).indicator hEnonsing_meas
  have hg_int : Integrable g_cand P := hind_β_int.add hprod_int
  have hest_int : Integrable est P :=
    (integrable_congr hest_ae.symm).mp hg_int
  have hest_mean : ∫ ω, est ω ∂P = β / 2 := by
    rw [integral_congr_ae hest_ae, integral_add hind_β_int hprod_int, hprod_mean, add_zero,
      integral_indicator hEnonsing_meas, setIntegral_const, smul_eq_mul, Measure.real,
      hPEnonsing]
    norm_num
    ring
  exact ⟨hb, hlam, hj, hPEsing, hPEsing_pos, hsing_pt, hnonsing_pt, hest_int, hest_mean,
    fun hβ h_eq ↦ hβ (by linarith [hest_mean, h_eq])⟩

end WalshCounterexample

/-! ### 5. Counterexample: Non-Integrability for Shifted Legendre Basis (`n = d = 2`) -/

section ShiftedLegendreCounterexample

private lemma shiftedLegendreOrthonormal_one_apply (x : ℝ) :
    Polynomial.shiftedLegendreOrthonormal 1 x = Real.sqrt 3 * (2 * x - 1) := by
  rw [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_one, Polynomial.eval_X]
  norm_num

private lemma shiftedLegendreOrthonormal_one_sub (x y : ℝ) :
    Polynomial.shiftedLegendreOrthonormal 1 x - Polynomial.shiftedLegendreOrthonormal 1 y =
      2 * Real.sqrt 3 * (x - y) := by
  rw [shiftedLegendreOrthonormal_one_apply, shiftedLegendreOrthonormal_one_apply]
  ring

private lemma prod_unitIntervalVolume_diagonal_eq_zero :
    (unitIntervalVolume.prod unitIntervalVolume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.measure_prod_null hdiag_meas]
  filter_upwards with x
  have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y; simp [eq_comm]
  rw [hpre, unitIntervalVolume_def, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

/-- **Counterexample to literal unconditional Theorem 3(c) (Shifted Legendre non-integrability at
`n = d = 2`)**: using `C^∞` polynomials (`Polynomial.shiftedLegendreOrthonormal`) as an
`IsSpatialL4Basis` on `unitIntervalVolume` with `X = shiftedLegendreOrthonormal 1`,
`U = shiftedLegendreOrthonormal 0`, `d = 2`, `n = 2`, and `j = 1`, all §2 continuity
(`arxiv.tex:389`) and Theorem 3(c) standing assumptions, `λ_2 = 1`, `1 ∈ O_X`, and **all
almost-sure nonsingularity conditions** for `H_2ᵀ H_2`, `H_{-1,2}ᵀ H_{-1,2}`, and the residual
denominator hold `P`-almost surely, with
`dropOneCandidateEst = β + (ε 0 ω - ε 1 ω) / (2 * √3 * (S 0 ω - S 1 ω))` almost surely.
Nonetheless `dropOneCandidateEst` fails to be Bochner integrable under `P` (`¬ Integrable ...`)
along the `(S_0 - S_1)⁻¹` diagonal, genuinely refuting literal unconditional Theorem 3(c) (and
having Lean Bochner integral `0 ≠ β` for all `β ≠ 0` by `integral_undef`). -/
theorem shiftedLegendre_dropOneCounterexample (β : ℝ) :
    IsSpatialL4Basis unitIntervalVolume Polynomial.shiftedLegendreOrthonormal ∧
      finiteSupportIndicator unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
        (Polynomial.shiftedLegendreOrthonormal 0) 2 = 1 ∧
      (⟨1, by decide⟩ : Fin 2) ∈
        unconfoundedIndices unitIntervalVolume Polynomial.shiftedLegendreOrthonormal
          (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) 2 ∧
      (∀ᵐ ω ∂unitIntervalRademacherMeasure unitIntervalVolume,
        IsUnit ((basisEvalMatrix Polynomial.shiftedLegendreOrthonormal locCoord 2 2 ω)ᵀ *
            basisEvalMatrix Polynomial.shiftedLegendreOrthonormal locCoord 2 2 ω) ∧
          IsUnit ((dropOneBasisMatrix Polynomial.shiftedLegendreOrthonormal locCoord 2 2
              ⟨1, by decide⟩ ω)ᵀ *
            dropOneBasisMatrix Polynomial.shiftedLegendreOrthonormal locCoord 2 2
              ⟨1, by decide⟩ ω) ∧
          dotProduct (projExposureVec (Polynomial.shiftedLegendreOrthonormal 1)
              Polynomial.shiftedLegendreOrthonormal locCoord 2 2 ω)
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) -
              dropOneProjMatrix Polynomial.shiftedLegendreOrthonormal locCoord 2 2
                ⟨1, by decide⟩ ω) *ᵥ
              projExposureVec (Polynomial.shiftedLegendreOrthonormal 1)
                Polynomial.shiftedLegendreOrthonormal locCoord 2 2 ω) ≠ 0 ∧
          dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
              (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
              locCoord radNoiseCoord 2 ⟨1, by decide⟩ 2 ω =
            β + (radNoiseCoord 0 ω - radNoiseCoord 1 ω) /
              (2 * Real.sqrt 3 * (locCoord 0 ω - locCoord 1 ω))) ∧
      ¬ Integrable
        (dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
          locCoord radNoiseCoord 2 ⟨1, by decide⟩ 2)
        (unitIntervalRademacherMeasure unitIntervalVolume) ∧
      ∫ ω, dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
          locCoord radNoiseCoord 2 ⟨1, by decide⟩ 2 ω
          ∂unitIntervalRademacherMeasure unitIntervalVolume = 0 ∧
      (β ≠ 0 →
        ∫ ω, dropOneCandidateEst β (Polynomial.shiftedLegendreOrthonormal 1)
          (Polynomial.shiftedLegendreOrthonormal 0) Polynomial.shiftedLegendreOrthonormal
          locCoord radNoiseCoord 2 ⟨1, by decide⟩ 2 ω
          ∂unitIntervalRademacherMeasure unitIntervalVolume ≠ β) := by
  set μ := unitIntervalVolume
  set P := unitIntervalRademacherMeasure μ
  set h := Polynomial.shiftedLegendreOrthonormal
  set j : Fin 2 := ⟨1, by decide⟩
  set est := dropOneCandidateEst β (h 1) (h 0) h locCoord radNoiseCoord 2 j 2
  have hb := isSpatialL4Basis_shiftedLegendre
  have hlam := finiteSupportIndicator_basisZero_two hb
  have hj := finOne_mem_unconfoundedIndices_two hb
  rcases radNoiseCoord_properties μ with ⟨hS, _, hε_meas, _, _, _, _, _⟩
  let ν := TauCeti.Probability.rademacherMeasure
  let Φ : ((ℕ → ℝ) × (ℕ → ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun ω ↦ ((locCoord 0 ω, locCoord 1 ω), (radNoiseCoord 0 ω, radNoiseCoord 1 ω))
  have hΦ_meas : Measurable Φ :=
    ((hS.measurable 0).prodMk (hS.measurable 1)).prodMk ((hε_meas 0).prodMk (hε_meas 1))
  have hΦ_map : P.map Φ = (μ.prod μ).prod (ν.prod ν) := map_two_loc_radNoise_eq μ
  have hS01_map : P.map (fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) = μ.prod μ := by
    have hcomp : (fun ω ↦ (locCoord 0 ω, locCoord 1 ω)) = Prod.fst ∘ Φ := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hΦ_meas, hΦ_map,
      (measurePreserving_fst (μ := μ.prod μ) (ν := ν.prod ν)).map_eq]
  have hne_ae : ∀ᵐ ω ∂P, locCoord 0 ω ≠ locCoord 1 ω := by
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hae_prod : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa only [Classical.not_not] using prod_unitIntervalVolume_diagonal_eq_zero
    rw [← hS01_map, ae_map_iff ((hS.measurable 0).prodMk (hS.measurable 1)).aemeasurable
      hdiag_meas] at hae_prod
    exact hae_prod
  have hsqrt3_ne : (2 : ℝ) * Real.sqrt 3 ≠ 0 := by positivity
  have hae_all : ∀ᵐ ω ∂P,
      IsUnit ((basisEvalMatrix h locCoord 2 2 ω)ᵀ * basisEvalMatrix h locCoord 2 2 ω) ∧
        IsUnit ((dropOneBasisMatrix h locCoord 2 2 j ω)ᵀ *
          dropOneBasisMatrix h locCoord 2 2 j ω) ∧
        dotProduct (projExposureVec (h 1) h locCoord 2 2 ω)
          (((1 : Matrix (Fin 2) (Fin 2) ℝ) - dropOneProjMatrix h locCoord 2 2 j ω) *ᵥ
            projExposureVec (h 1) h locCoord 2 2 ω) ≠ 0 ∧
        est ω = β + (radNoiseCoord 0 ω - radNoiseCoord 1 ω) /
          (2 * Real.sqrt 3 * (locCoord 0 ω - locCoord 1 ω)) := by
    filter_upwards [hne_ae] with ω hne_s
    have hne_h1 : h 1 (locCoord 0 ω) ≠ h 1 (locCoord 1 ω) := by
      intro heq
      have hsub : h 1 (locCoord 0 ω) - h 1 (locCoord 1 ω) = 0 := sub_eq_zero.mpr heq
      rw [shiftedLegendreOrthonormal_one_sub] at hsub
      exact hne_s (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hsqrt3_ne))
    obtain ⟨h1, h2, h3, h4⟩ :=
      dropOne_nonsingular_two_of_ne β Polynomial.shiftedLegendreOrthonormal_zero
        locCoord radNoiseCoord hne_h1
    rw [shiftedLegendreOrthonormal_one_sub] at h4
    exact ⟨h1, h2, h3, h4⟩
  have hnot_int : ¬ Integrable est P := by
    intro hint
    let S_4d : ℕ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
      fun i q ↦ if i = 0 then q.1.1 else q.1.2
    let ε_4d : ℕ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
      fun i q ↦ if i = 0 then q.2.1 else q.2.2
    let F : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := dropOneCandidateEst β (h 1) (h 0) h S_4d ε_4d 2 j 2
    have hS_4d_meas : ∀ i, Measurable (S_4d i) := fun i ↦ by
      by_cases hi : i = 0 <;> simp only [S_4d, hi, ↓reduceIte]
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
    have hε_4d_meas : ∀ i, Measurable (ε_4d i) := fun i ↦ by
      by_cases hi : i = 0 <;> simp only [ε_4d, hi, ↓reduceIte]
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    have hF_meas : Measurable F := measurable_dropOneCandidateEst (hb.measurable 1)
      (hb.measurable 0) hb.measurable hS_4d_meas hε_4d_meas β 2 j 2
    have hF_comp : F ∘ Φ = est := by
      ext ω
      have hS_eq : ∀ i : Fin 2, S_4d i (Φ ω) = locCoord i ω := fun i ↦ by
        fin_cases i <;> rfl
      have hε_eq : ∀ i : Fin 2, ε_4d i (Φ ω) = radNoiseCoord i ω := fun i ↦ by
        fin_cases i <;> rfl
      have hHd : basisEvalMatrix h S_4d 2 2 (Φ ω) = basisEvalMatrix h locCoord 2 2 ω := by
        ext i u; simp [hS_eq i]
      have hHmj : dropOneBasisMatrix h S_4d 2 2 j (Φ ω) =
          dropOneBasisMatrix h locCoord 2 2 j ω := by
        ext i u; simp [hS_eq i]
      have hX_vec : exposureVec (h 1) S_4d 2 (Φ ω) = exposureVec (h 1) locCoord 2 ω := by
        ext i; simp [hS_eq i]
      have hY_vec : outcomeVec β (h 1) (h 0) S_4d ε_4d 2 (Φ ω) =
          outcomeVec β (h 1) (h 0) locCoord radNoiseCoord 2 ω := by
        ext i; simp [hS_eq i, hε_eq i]
      simp only [Function.comp_def, F, est, dropOneCandidateEst_def, projExposureVec_def,
        projOutcomeVec_def, basisProjMatrix_def, dropOneProjMatrix_def, colProjMatrix_def,
        hHd, hHmj, hX_vec, hY_vec]
    have hF_int : Integrable F ((μ.prod μ).prod (ν.prod ν)) := by
      rw [← hΦ_map]
      exact (integrable_map_measure hF_meas.aestronglyMeasurable hΦ_meas.aemeasurable).mpr
        (by rwa [hF_comp])
    have hae_e : ∀ᵐ e ∂(ν.prod ν), Integrable (fun p : ℝ × ℝ ↦ F (p, e)) (μ.prod μ) :=
      hF_int.prod_left_ae
    let e₀ : ℝ × ℝ := (1, -1)
    have hpt_mass : (ν.prod ν) {e₀} ≠ 0 := by
      have hprod_sing : ({(1 : ℝ)} : Set ℝ) ×ˢ ({(-1 : ℝ)} : Set ℝ) = {e₀} :=
        Set.singleton_prod_singleton
      rw [← hprod_sing, Measure.prod_prod, TauCeti.Probability.rademacherMeasure_singleton 1,
        TauCeti.Probability.rademacherMeasure_singleton (-1)]
      norm_num
    have hint_e0 : Integrable (fun p : ℝ × ℝ ↦ F (p, e₀)) (μ.prod μ) := by
      by_contra hnot
      have hsub : {e₀} ⊆
          {e : ℝ × ℝ | ¬ Integrable (fun p : ℝ × ℝ ↦ F (p, e)) (μ.prod μ)} :=
        Set.singleton_subset_iff.mpr hnot
      exact hpt_mass (measure_mono_null hsub (ae_iff.mp hae_e))
    have hF_e0_ae : (fun p : ℝ × ℝ ↦ F (p, e₀)) =ᵐ[μ.prod μ]
        fun p : ℝ × ℝ ↦ β + (Real.sqrt 3 * (p.1 - p.2))⁻¹ := by
      have hae_ne : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
        rw [ae_iff]
        simpa only [Classical.not_not] using prod_unitIntervalVolume_diagonal_eq_zero
      filter_upwards [hae_ne] with p hp_ne
      have hne_h1 : h 1 (S_4d 0 (p, e₀)) ≠ h 1 (S_4d 1 (p, e₀)) := by
        simp only [S_4d, ↓reduceIte, Nat.one_ne_zero]
        intro heq
        have hsub : h 1 p.1 - h 1 p.2 = 0 := sub_eq_zero.mpr heq
        rw [shiftedLegendreOrthonormal_one_sub] at hsub
        exact hp_ne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hsqrt3_ne))
      have hval := (dropOne_nonsingular_two_of_ne β Polynomial.shiftedLegendreOrthonormal_zero
        S_4d ε_4d hne_h1).2.2.2
      change F (p, e₀) = _ at hval
      simp only [S_4d, ε_4d, e₀, ↓reduceIte, Nat.one_ne_zero] at hval
      rw [hval, shiftedLegendreOrthonormal_one_sub]
      have hsr : Real.sqrt 3 ≠ 0 := by positivity
      have hdiff : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp_ne
      field_simp [hsr, hdiff]
      ring
    have hint_kern : Integrable (fun p : ℝ × ℝ ↦ β + (Real.sqrt 3 * (p.1 - p.2))⁻¹) (μ.prod μ) :=
      (integrable_congr hF_e0_ae).mp hint_e0
    have hint_diff : Integrable (fun p : ℝ × ℝ ↦ (Real.sqrt 3 * (p.1 - p.2))⁻¹) (μ.prod μ) :=
      (hint_kern.sub (integrable_const β)).congr (ae_of_all _ fun p ↦ add_sub_cancel_left _ _)
    have hint_inv : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2)⁻¹) (μ.prod μ) := by
      have hsmul := hint_diff.const_mul (Real.sqrt 3)
      refine hsmul.congr (ae_of_all _ fun p ↦ ?_)
      have hsr : Real.sqrt 3 ≠ 0 := by positivity
      change Real.sqrt 3 * (Real.sqrt 3 * (p.1 - p.2))⁻¹ = (p.1 - p.2)⁻¹
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hsr, mul_one]
    have hae_s1 : ∀ᵐ s₁ ∂μ, Integrable (fun s₀ : ℝ ↦ (s₀ - s₁)⁻¹) μ := hint_inv.prod_left_ae
    have hae_Ioo : ∀ᵐ s₁ ∂μ, s₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [show μ = _ from unitIntervalVolume_def]
      exact ae_restrict_mem measurableSet_Ioo
    obtain ⟨s₁, hs₁_int, hs₁_mem⟩ := (hae_s1.and hae_Ioo).exists
    have hint_Ioo_01 : IntegrableOn (fun s₀ : ℝ ↦ (s₀ - s₁)⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
      simpa only [IntegrableOn, μ, unitIntervalVolume_def] using hs₁_int
    have hint_Ioo_s1 : IntegrableOn (fun s₀ : ℝ ↦ (s₀ - s₁)⁻¹) (Set.Ioo s₁ 1) volume :=
      hint_Ioo_01.mono_set fun x hx ↦ ⟨hs₁_mem.1.trans hx.1, hx.2⟩
    have hint_Ioc_s1 : IntegrableOn (fun s₀ : ℝ ↦ (s₀ - s₁)⁻¹) (Set.Ioc s₁ 1) volume :=
      hint_Ioo_s1.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hint_ivl_s1 : IntervalIntegrable (fun s₀ : ℝ ↦ (s₀ - s₁)⁻¹) volume s₁ 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁_mem.2.le).mpr hint_Ioc_s1
    rw [intervalIntegrable_sub_inv_iff] at hint_ivl_s1
    rcases hint_ivl_s1 with hs1_eq | hs1_notMem
    · linarith [hs₁_mem.2]
    · apply hs1_notMem
      rw [Set.uIcc_of_le hs₁_mem.2.le]
      exact ⟨le_rfl, hs₁_mem.2.le⟩
  have hint_zero : ∫ ω, est ω ∂P = 0 := integral_undef hnot_int
  exact ⟨hb, hlam, hj, hae_all, hnot_int, hint_zero,
    fun hβ h_eq ↦ hβ (by linarith [hint_zero, h_eq])⟩

end ShiftedLegendreCounterexample

end Papers.arxiv_2510_22464
