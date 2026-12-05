module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Preliminaries: `p`-Uniform Measures, Geometric Lemma, and Chernoff–Hoeffding Bounds

This module formalizes Section 2.2 of Agarwal and Kundu,
*Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`):

* **Definition 2.12**: `p`-uniform probability measures on `N`-dimensional pure quantum states.
* **Lemma 2.13** (Geometric Lemma, Aaronson–Kuperberg 2007):
  `E_{ψ ~ σ}[⟨ψ | ρ | ψ⟩] ≤ (1 + ln(1 / p)) / N` for any density matrix `ρ` and any `p`-uniform
  probability measure `σ` on `ℂ^N`.
* **Proposition 2.14** (Chernoff / Hoeffding Bound): additive upper and lower tail bounds
  `exp(-2 t² / n)` for sums of independent `[0, 1]`-valued random variables (in both finite-PMF
  and general probability-space forms).

## Main definitions

* `Papers.arxiv_2504_19470.ComplexSphere`: unit sphere of `N`-dimensional complex pure states.
* `Papers.arxiv_2504_19470.uniformPureStateMeasure`: Haar / uniform probability measure on
  `ComplexSphere N`.
* `Papers.arxiv_2504_19470.IsPUniformMeasure`: Definition 2.12 (`p`-uniform probability measure).
* `Papers.arxiv_2504_19470.IsDensityMatrix`: positive semidefinite complex matrix of trace `1`.

## Main results

* `Papers.arxiv_2504_19470.geometric_lemma`: Lemma 2.13 with exact constant `1`.
* `Papers.arxiv_2504_19470.chernoff_upper_pmf`, `chernoff_lower_pmf`,
  `chernoff_upper_measure`, `chernoff_lower_measure`: Proposition 2.14.
-/

public section

namespace Papers.arxiv_2504_19470

open MeasureTheory ProbabilityTheory Metric Set Finset Matrix TauCeti.Probability
open scoped ENNReal InnerProductSpace ProbabilityTheory ComplexOrder

/-! ### Complex Pure-State Sphere and Uniform Haar Measure -/

/-- The unit sphere of `N`-dimensional complex pure states. -/
noncomputable abbrev ComplexSphere (N : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1

/-- Real linear isometric equivalence identifying `ℂ^N` with `ℝ^{N × 2}` by splitting each
coordinate into its real and imaginary parts. -/
noncomputable def complexToRealIso (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Bool) where
  toFun ψ := WithLp.toLp 2 fun p => if p.2 then (ψ.ofLp p.1).im else (ψ.ofLp p.1).re
  invFun x := WithLp.toLp 2 fun i => ⟨x.ofLp (i, false), x.ofLp (i, true)⟩
  map_add' ψ φ := by
    ext ⟨i, b⟩; cases b <;> simp
  map_smul' r ψ := by
    ext ⟨i, b⟩; cases b <;> simp
  left_inv ψ := by
    ext i
    apply Complex.ext <;> simp
  right_inv x := by
    ext ⟨i, b⟩
    cases b <;> simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p : Fin N × Bool =>
        if p.2 then (ψ.ofLp p.1).im else (ψ.ofLp p.1).re :
        EuclideanSpace ℝ (Fin N × Bool))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, sq_abs]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Restriction of scalars of a complex linear isometric equivalence to `ℝ`. -/
noncomputable def restrictRealIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℝ] E :=
  { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
    norm_map' := U.norm_map }

/-- Restriction of a real linear isometric equivalence to the unit spheres. -/
noncomputable def sphereMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1 :=
  Subtype.map e fun x hx => by simpa using hx

theorem continuous_sphereMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) : Continuous (sphereMap e) :=
  Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _

theorem measurable_sphereMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) : Measurable (sphereMap e) :=
  (continuous_sphereMap e).measurable

/-- The uniform (Haar-induced) probability measure on `N`-dimensional complex pure states. -/
noncomputable def uniformPureStateMeasure (N : ℕ) : Measure (ComplexSphere N) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin N × Bool))).map
    (sphereMap (complexToRealIso N).symm)

theorem isProbabilityMeasure_uniformPureStateMeasure {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (uniformPureStateMeasure N) := by
  have : Nonempty (Fin N × Bool) := ⟨(⟨0, hN⟩, false)⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin N × Bool)) := by
    refine ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), 0, fun h => ?_⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) (⟨0, hN⟩, false)
    simp at h0
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sphereMap _).aemeasurable).mpr
    inferInstance

/-- Unitary invariance of `uniformPureStateMeasure N`. -/
theorem map_unitary_uniformPureStateMeasure {N : ℕ}
    (U : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    (uniformPureStateMeasure N).map (sphereMap (restrictRealIso U)) =
      uniformPureStateMeasure N := by
  let R : EuclideanSpace ℝ (Fin N × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Bool) :=
    (complexToRealIso N).symm.trans ((restrictRealIso U).trans (complexToRealIso N))
  have hcomp : sphereMap (restrictRealIso U) ∘ sphereMap (complexToRealIso N).symm =
      sphereMap (complexToRealIso N).symm ∘ sphereMap R := by
    funext x
    apply Subtype.ext
    simp [sphereMap, Subtype.map, R]
  unfold uniformPureStateMeasure
  rw [Measure.map_map (measurable_sphereMap _) (measurable_sphereMap _), hcomp,
    ← Measure.map_map (measurable_sphereMap _) (measurable_sphereMap _)]
  have hR := LinearIsometryEquiv.map_uniformSphereMeasure R
  simpa only [sphereMap] using congrArg (Measure.map (sphereMap (complexToRealIso N).symm)) hR

/-! ### Definition 2.12: `p`-Uniform Probability Measures -/

/-- **Definition 2.12**: A probability measure `σ` on `N`-dimensional pure states is `p`-uniform
if it is obtained by conditioning the uniform pure-state measure on a measurable event `S` of
measure at least `p`. -/
@[expose] def IsPUniformMeasure (N : ℕ) (p : ℝ) (σ : Measure (ComplexSphere N)) : Prop :=
  ∃ S : Set (ComplexSphere N), MeasurableSet S ∧
    ENNReal.ofReal p ≤ uniformPureStateMeasure N S ∧
    σ = (uniformPureStateMeasure N)[|S]

/-- A density matrix on `ℂ^N`: a positive semidefinite matrix of trace `1`. -/
@[expose] def IsDensityMatrix {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-! ### Lemma 2.13: Geometric Lemma [AK07] -/

/-- Under `uniformPureStateMeasure N` (for `N ≥ 2`), the squared magnitude `‖ψ k‖²` of any single
complex coordinate has law `Beta(1, N - 1)`. -/
private theorem map_coord_sq_uniformPureStateMeasure {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    (uniformPureStateMeasure N).map (fun ψ : ComplexSphere N => ‖ψ.1.ofLp k‖ ^ 2) =
      betaMeasure 1 ((N : ℝ) - 1) := by
  let s : Finset (Fin N × Bool) := {(k, false), (k, true)}
  have hs_card : s.card = 2 := by
    rw [Finset.card_pair]
    simp
  have hsc_ne : sᶜ.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ k := by
      by_cases hk : k.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have := congrArg Fin.val h; dsimp at this; omega
      · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨(j, false), ?_⟩
    simp [s, hj]
  have hsc_card : sᶜ.card = 2 * (N - 1) := by
    have hcard := Finset.card_compl s
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs_card] at hcard
    omega
  have hbeta := TauCeti.Probability.map_sum_sq_uniformSphereMeasure
    (ι := Fin N × Bool) (s := s) (by simp [s]) hsc_ne
  have h1 : ((s.card : ℝ) / 2) = 1 := by rw [hs_card]; norm_num
  have h2 : ((sᶜ.card : ℝ) / 2) = (N : ℝ) - 1 := by
    rw [hsc_card]
    have hN1 : (1 : ℕ) ≤ N := by omega
    push_cast [Nat.cast_sub hN1]
    ring
  rw [h1, h2] at hbeta
  unfold uniformPureStateMeasure
  rw [Measure.map_map (by fun_prop) (measurable_sphereMap _)]
  have hfn : (fun ψ : ComplexSphere N => ‖ψ.1.ofLp k‖ ^ 2) ∘
      sphereMap (complexToRealIso N).symm =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N × Bool)) 1 =>
        ∑ i ∈ s, (u.val i) ^ 2 := by
    funext u
    change ‖(⟨u.1.ofLp (k, false), u.1.ofLp (k, true)⟩ : ℂ)‖ ^ 2 = ∑ i ∈ s, (u.1.ofLp i) ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply,
      Finset.sum_pair (show (k, false) ≠ (k, true) by simp)]
    ring
  rw [hfn]
  exact hbeta

/-- Exact upper tail of `Beta(1, N - 1)`: for `t ∈ [0, 1]`, `Pr[X ≥ t] = (1 - t)^{N - 1}`. -/
private theorem betaMeasure_one_upper_tail {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    betaMeasure 1 ((N : ℝ) - 1) (Ici t) = ENNReal.ofReal ((1 - t) ^ (N - 1)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have : IsProbabilityMeasure (betaMeasure 1 ((N : ℝ) - 1)) :=
    isProbabilityMeasureBeta one_pos hN1
  have : IsProbabilityMeasure (betaMeasure ((N : ℝ) - 1) 1) :=
    isProbabilityMeasureBeta hN1 one_pos
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' Iic (1 - t) = Ici t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  have hmap : Measure.map (fun x : ℝ => 1 - x) (betaMeasure 1 ((N : ℝ) - 1)) =
      betaMeasure ((N : ℝ) - 1) 1 :=
    TauCeti.Probability.betaMeasure_map_one_sub 1 ((N : ℝ) - 1)
  have hmeas : betaMeasure 1 ((N : ℝ) - 1) (Ici t) =
      betaMeasure ((N : ℝ) - 1) 1 (Iic (1 - t)) := by
    rw [← hmap, Measure.map_apply (by fun_prop : Measurable fun x : ℝ => 1 - x) measurableSet_Iic,
      hpre]
  rw [hmeas]
  have hreal : (betaMeasure ((N : ℝ) - 1) 1).real (Iic (1 - t)) = (1 - t) ^ ((N : ℝ) - 1) := by
    rw [← cdf_eq_real]
    exact TauCeti.Probability.cdf_betaMeasure_one_right hN1 ⟨by linarith, by linarith⟩
  have hfin : betaMeasure ((N : ℝ) - 1) 1 (Iic (1 - t)) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal]
  congr 1
  have hsub : ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hsub, Real.rpow_natCast]

/-- Key analytic lemma: if a probability measure `σ` is dominated by `p⁻¹ • μ` (`0 < p ≤ 1`),
where `X : Ω → ℝ` lies in `[0, 1]` and has `μ`-law `Beta(1, N - 1)`, then
`E_σ[X] ≤ (1 + ln(1 / p)) / N`. -/
private theorem integral_le_of_beta_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ σ : Measure Ω} [IsProbabilityMeasure σ]
    {X : Ω → ℝ} (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdom : ∀ E, MeasurableSet E → σ E ≤ (ENNReal.ofReal p)⁻¹ * μ E)
    (hlaw : μ.map X = betaMeasure 1 ((N : ℝ) - 1)) :
    ∫ ω, X ω ∂σ ≤ (1 + Real.log (1 / p)) / N := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  -- Split threshold `t₀ = 1 - p^{1 / (N - 1)} ∈ [0, 1]`.
  let r : ℝ := p ^ (((N : ℝ) - 1)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hr_le : r ≤ 1 := Real.rpow_le_one hp0.le hp1 (inv_nonneg.mpr hN1_pos.le)
  let t₀ : ℝ := 1 - r
  have ht₀_0 : 0 ≤ t₀ := by dsimp only [t₀]; linarith
  have ht₀_1 : t₀ ≤ 1 := by dsimp only [t₀]; linarith
  -- Layer-cake identity for `X ∈ [0, 1]` under `σ`.
  have hXint : Integrable X σ :=
    Integrable.of_bound hXm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]; exact hX1 ω)
  have hlint := MeasureTheory.lintegral_eq_lintegral_meas_le σ (ae_of_all _ hX0) hXm.aemeasurable
  have hIoi_eq : ∫⁻ t in Ioi (0 : ℝ), σ {a | t ≤ X a} =
      ∫⁻ t in Ioc (0 : ℝ) 1, σ {a | t ≤ X a} := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, MeasureTheory.lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hzero : ∫⁻ t in Ioi (1 : ℝ), σ {a | t ≤ X a} = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi fun t ht => ?_
      have hemp : {a | t ≤ X a} = ∅ := by
        ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact (hX1 a).trans_lt ht
      rw [hemp, measure_empty]
      rfl
    rw [hzero, add_zero]
  -- Pointwise upper bound on `σ {a | t ≤ X a}` on `(0, 1]`.
  let g : ℝ → ℝ := fun t => if t ≤ t₀ then 1 else p⁻¹ * (1 - t) ^ (N - 1)
  have hg_nonneg (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ g t := by
    dsimp only [g]
    split_ifs
    · exact zero_le_one
    · have : 0 ≤ 1 - t := by linarith [ht.2]
      positivity
  have hpt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      σ {a | t ≤ X a} ≤ ENNReal.ofReal (g t) := by
    dsimp only [g]
    split_ifs with hle
    · rw [ENNReal.ofReal_one]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    · have hset : {a | t ≤ X a} = X ⁻¹' Ici t := rfl
      have hms : MeasurableSet {a | t ≤ X a} := hXm measurableSet_Ici
      calc σ {a | t ≤ X a}
          ≤ (ENNReal.ofReal p)⁻¹ * μ (X ⁻¹' Ici t) := hdom _ hms
        _ = (ENNReal.ofReal p)⁻¹ * (μ.map X) (Ici t) := by
            rw [Measure.map_apply hXm measurableSet_Ici]
        _ = (ENNReal.ofReal p)⁻¹ * betaMeasure 1 ((N : ℝ) - 1) (Ici t) := by rw [hlaw]
        _ = (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal ((1 - t) ^ (N - 1)) := by
            rw [betaMeasure_one_upper_tail hN ht.1.le ht.2]
        _ = ENNReal.ofReal (p⁻¹ * (1 - t) ^ (N - 1)) := by
            rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le)]
  -- Integrate the upper bound `g` on `[0, 1]`.
  have hg_int_eq : ∫ t in (0 : ℝ)..1, g t = 1 - ((N : ℝ) - 1) / N * r := by
    have h1 : IntervalIntegrable g volume 0 t₀ := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
      intro t ht
      rw [Set.uIoc_of_le ht₀_0] at ht
      simp [g, ht.2]
    have h2 : IntervalIntegrable g volume t₀ 1 := by
      have hcont : Continuous fun t : ℝ => p⁻¹ * (1 - t) ^ (N - 1) := by fun_prop
      refine (hcont.intervalIntegrable t₀ 1).congr ?_
      intro t ht
      rw [Set.uIoc_of_le ht₀_1] at ht
      simp [g, not_le.mpr ht.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hint1 : ∫ t in (0 : ℝ)..t₀, g t = t₀ := by
      have hcongr : ∫ t in (0 : ℝ)..t₀, g t = ∫ _t in (0 : ℝ)..t₀, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
        rw [Set.uIoc_of_le ht₀_0] at ht
        simp [g, ht.2]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hint2 : ∫ t in t₀..1, g t = p⁻¹ * (r ^ N / N) := by
      have hcongr : ∫ t in t₀..1, g t = ∫ t in t₀..1, p⁻¹ * (1 - t) ^ (N - 1) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
        rw [Set.uIoc_of_le ht₀_1] at ht
        simp [g, not_le.mpr ht.1]
      rw [hcongr, intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ x ∈ uIcc t₀ 1,
          HasDerivAt (fun x : ℝ => -((1 - x) ^ N) / N) ((1 - x) ^ (N - 1)) x := by
        intro x _
        have h1d : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ N)
            ((N : ℝ) * (1 - x) ^ (N - 1) * (-1)) x := by
          simpa using h1d.fun_pow N
        have hneg := hpow.fun_neg.div_const (N : ℝ)
        refine hneg.congr_deriv ?_
        field_simp [hN_pos.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ => (1 - x) ^ (N - 1)).intervalIntegrable t₀ 1)
      rw [hftc]
      have h1t₀ : 1 - t₀ = r := by dsimp only [t₀]; ring
      rw [sub_self, zero_pow (by omega : N ≠ 0), neg_zero, zero_div, zero_sub, h1t₀]
      ring
    rw [hint1, hint2]
    have hrpow : p⁻¹ * r ^ N = r := by
      have hNsub : (N : ℝ) = ((N : ℝ) - 1) + 1 := by ring
      have hrN : r ^ N = p * r := by
        rw [← Real.rpow_natCast r N, hNsub, Real.rpow_add hr_pos, Real.rpow_one]
        congr 1
        dsimp only [r]
        rw [← Real.rpow_mul hp0.le, inv_mul_cancel₀ hN1_pos.ne', Real.rpow_one]
      rw [hrN, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]
    calc t₀ + p⁻¹ * (r ^ N / N)
        = (1 - r) + (p⁻¹ * r ^ N) / N := by dsimp only [t₀]; ring
      _ = (1 - r) + r / N := by rw [hrpow]
      _ = 1 - ((N : ℝ) - 1) / N * r := by field_simp [hN_pos.ne']; ring
  -- Convert Bochner integral to lintegral and compare with `∫ g`.
  have hle_lint : ∫⁻ ω, ENNReal.ofReal (X ω) ∂σ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) := by
    rw [hlint, hIoi_eq]
    have hstep : ∫⁻ t in Ioc (0 : ℝ) 1, σ {a | t ≤ X a} ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t) :=
      setLIntegral_mono_ae (by
        have hm1 : Measurable (fun _t : ℝ => (1 : ℝ)) := measurable_const
        have hm2 : Measurable (fun t : ℝ => p⁻¹ * (1 - t) ^ (N - 1)) := by fun_prop
        exact (hm1.ite measurableSet_Iic hm2).ennreal_ofReal.aemeasurable)
        (ae_of_all _ hpt)
    refine hstep.trans_eq ?_
    have hg_int : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
      have h1 : IntervalIntegrable g volume 0 t₀ :=
        (intervalIntegrable_const (c := (1 : ℝ))).congr fun t ht => by
          rw [Set.uIoc_of_le ht₀_0] at ht; simp [g, ht.2]
      have h2 : IntervalIntegrable g volume t₀ 1 :=
        ((by fun_prop : Continuous fun t : ℝ => p⁻¹ * (1 - t) ^ (N - 1)).intervalIntegrable
          t₀ 1).congr fun t ht => by
          rw [Set.uIoc_of_le ht₀_1] at ht; simp [g, not_le.mpr ht.1]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h1.trans h2)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg),
      ← intervalIntegral.integral_of_le zero_le_one]
  have hint_le : ∫ ω, X ω ∂σ ≤ ∫ t in (0 : ℝ)..1, g t := by
    have hEq := ofReal_integral_eq_lintegral_ofReal hXint (ae_of_all _ hX0)
    rw [← hEq] at hle_lint
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, g t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht => hg_nonneg t ht
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle_lint
  -- Final elementary inequality: `r = exp(-u) ≥ 1 - u` for `u = log(1/p) / (N - 1)`.
  rw [hg_int_eq] at hint_le
  have hr_ge : 1 - Real.log (1 / p) / ((N : ℝ) - 1) ≤ r := by
    have hrexp : r = Real.exp (-(Real.log (1 / p) / ((N : ℝ) - 1))) := by
      dsimp only [r]
      rw [Real.rpow_def_of_pos hp0, one_div, Real.log_inv]
      congr 1; ring
    rw [hrexp]
    linarith [Real.add_one_le_exp (-(Real.log (1 / p) / ((N : ℝ) - 1)))]
  have hfinal : 1 - ((N : ℝ) - 1) / N * r ≤ (1 + Real.log (1 / p)) / N := by
    have hmul : ((N : ℝ) - 1) / N * (1 - Real.log (1 / p) / ((N : ℝ) - 1)) ≤
        ((N : ℝ) - 1) / N * r :=
      mul_le_mul_of_nonneg_left hr_ge (div_nonneg hN1_pos.le hN_pos.le)
    have hsimp : 1 - ((N : ℝ) - 1) / N * (1 - Real.log (1 / p) / ((N : ℝ) - 1)) =
        (1 + Real.log (1 / p)) / N := by
      field_simp [hN_pos.ne', hN1_pos.ne']
      ring
    linarith
  exact hint_le.trans hfinal

/-- **Geometric Lemma (general dominated-measure form)**: if `σ` is a probability measure on
`ComplexSphere N` (`N ≥ 1`) with `σ ≤ p⁻¹ • μ` (`0 < p ≤ 1`), then for any density matrix `ρ`,
`∫ ψ, Re ⟨ψ | ρ | ψ⟩ ∂σ ≤ (1 + ln(1 / p)) / N`. -/
theorem geometric_lemma_of_le_smul {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {σ : Measure (ComplexSphere N)} [IsProbabilityMeasure σ]
    (hdom : ∀ E, MeasurableSet E → σ E ≤ (ENNReal.ofReal p)⁻¹ * uniformPureStateMeasure N E)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : IsDensityMatrix ρ) :
    ∫ ψ : ComplexSphere N, (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re ∂σ ≤
      (1 + Real.log (1 / p)) / N := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hlam_nn (k : Fin N) : 0 ≤ lam k := hρ.1.eigenvalues_nonneg k
  have hlam_sum : ∑ k : Fin N, lam k = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  -- Spectral expansion: `Re ⟨ψ | ρ | ψ⟩ = ∑ k, lam k * ‖(b.repr ψ) k‖²`.
  have hquad (ψ : ComplexSphere N) :
      (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re = ∑ k : Fin N, lam k * ‖(b.repr ψ.1).ofLp k‖ ^ 2 := by
    have hdecomp : ψ.1 = ∑ k : Fin N, (b.repr ψ.1).ofLp k • b k := by
      simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' ψ.1).symm
    have hinner : ⟪ψ.1, ρ.toEuclideanLin ψ.1⟫_ℂ =
        ∑ k : Fin N, (lam k : ℂ) * (‖(b.repr ψ.1).ofLp k‖ : ℂ) ^ 2 := by
      conv_lhs => rw [hdecomp]
      exact hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun k => (b.repr ψ.1).ofLp k)
    have hdot : (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp) = ⟪ψ.1, ρ.toEuclideanLin ψ.1⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [hdot, hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    norm_cast
  simp_rw [hquad]
  have hint (k : Fin N) :
      Integrable (fun ψ : ComplexSphere N => lam k * ‖(b.repr ψ.1).ofLp k‖ ^ 2) σ := by
    have hcont : Continuous (fun ψ : ComplexSphere N => lam k * ‖(b.repr ψ.1).ofLp k‖ ^ 2) := by
      have h1 : Continuous (fun ψ : ComplexSphere N => b.repr ψ.1) :=
        b.repr.continuous.comp continuous_subtype_val
      have h2 : Continuous (fun ψ : ComplexSphere N => (b.repr ψ.1).ofLp k) :=
        (PiLp.continuous_apply 2 _ k).comp h1
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable (lam k) (ae_of_all _ fun ψ => ?_)
    have hle1 : ‖(b.repr ψ.1).ofLp k‖ ^ 2 ≤ 1 := by
      have hle_n : ‖(b.repr ψ.1).ofLp k‖ ≤ ‖b.repr ψ.1‖ := PiLp.norm_apply_le (b.repr ψ.1) k
      have hnorm : ‖b.repr ψ.1‖ = 1 := by
        rw [b.repr.norm_map]
        exact mem_sphere_zero_iff_norm.mp ψ.2
      rw [hnorm] at hle_n
      nlinarith [norm_nonneg ((b.repr ψ.1).ofLp k)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlam_nn k) (sq_nonneg _))]
    nlinarith [hlam_nn k]
  rw [MeasureTheory.integral_finsetSum _ fun k _ => hint k]
  -- Bound each eigenmode integral by `(1 + log(1/p)) / N`.
  have hmode (k : Fin N) :
      ∫ ψ : ComplexSphere N, ‖(b.repr ψ.1).ofLp k‖ ^ 2 ∂σ ≤ (1 + Real.log (1 / p)) / N := by
    by_cases hN1 : N = 1
    · subst hN1
      have hlog : 0 ≤ Real.log (1 / p) := Real.log_nonneg (one_le_one_div hp0 hp1)
      calc ∫ ψ : ComplexSphere 1, ‖(b.repr ψ.1).ofLp k‖ ^ 2 ∂σ
          ≤ ∫ _ψ : ComplexSphere 1, (1 : ℝ) ∂σ := by
            refine integral_mono ?_ (integrable_const 1) fun ψ => ?_
            · have hcont : Continuous (fun ψ : ComplexSphere 1 => ‖(b.repr ψ.1).ofLp k‖ ^ 2) := by
                have h1 : Continuous (fun ψ : ComplexSphere 1 => b.repr ψ.1) :=
                  b.repr.continuous.comp continuous_subtype_val
                have h2 : Continuous (fun ψ : ComplexSphere 1 => (b.repr ψ.1).ofLp k) :=
                  (PiLp.continuous_apply 2 _ k).comp h1
                fun_prop
              exact Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun ψ => by
                have hle_n : ‖(b.repr ψ.1).ofLp k‖ ≤ ‖b.repr ψ.1‖ :=
                  PiLp.norm_apply_le (b.repr ψ.1) k
                have hnorm : ‖b.repr ψ.1‖ = 1 := by
                  rw [b.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp ψ.2
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                nlinarith [norm_nonneg ((b.repr ψ.1).ofLp k)])
            · have hle_n : ‖(b.repr ψ.1).ofLp k‖ ≤ ‖b.repr ψ.1‖ :=
                PiLp.norm_apply_le (b.repr ψ.1) k
              have hnorm : ‖b.repr ψ.1‖ = 1 := by
                rw [b.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp ψ.2
              nlinarith [norm_nonneg ((b.repr ψ.1).ofLp k)]
        _ = 1 := by simp
        _ ≤ (1 + Real.log (1 / p)) / (1 : ℕ) := by rw [Nat.cast_one, div_one]; linarith
    · have hN2 : 2 ≤ N := by omega
      have hlaw : (uniformPureStateMeasure N).map
          (fun ψ : ComplexSphere N => ‖(b.repr ψ.1).ofLp k‖ ^ 2) =
          betaMeasure 1 ((N : ℝ) - 1) := by
        have hcomp : (fun ψ : ComplexSphere N => ‖(b.repr ψ.1).ofLp k‖ ^ 2) =
            (fun φ : ComplexSphere N => ‖φ.1.ofLp k‖ ^ 2) ∘
              sphereMap (restrictRealIso b.repr) := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_sphereMap _),
          map_unitary_uniformPureStateMeasure b.repr]
        exact map_coord_sq_uniformPureStateMeasure hN2 k
      refine integral_le_of_beta_tail ?_ (fun _ => sq_nonneg _) (fun ψ => ?_) hN2 hp0 hp1 hdom hlaw
      · have h1 : Continuous (fun ψ : ComplexSphere N => b.repr ψ.1) :=
          b.repr.continuous.comp continuous_subtype_val
        have h2 : Continuous (fun ψ : ComplexSphere N => (b.repr ψ.1).ofLp k) :=
          (PiLp.continuous_apply 2 _ k).comp h1
        exact (by fun_prop : Continuous fun ψ : ComplexSphere N =>
          ‖(b.repr ψ.1).ofLp k‖ ^ 2).measurable
      · have hle_n : ‖(b.repr ψ.1).ofLp k‖ ≤ ‖b.repr ψ.1‖ := PiLp.norm_apply_le (b.repr ψ.1) k
        have hnorm : ‖b.repr ψ.1‖ = 1 := by
          rw [b.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp ψ.2
        nlinarith [norm_nonneg ((b.repr ψ.1).ofLp k)]
  calc ∑ k : Fin N, ∫ ψ : ComplexSphere N, lam k * ‖(b.repr ψ.1).ofLp k‖ ^ 2 ∂σ
      = ∑ k : Fin N, lam k * ∫ ψ : ComplexSphere N, ‖(b.repr ψ.1).ofLp k‖ ^ 2 ∂σ := by
        refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∑ k : Fin N, lam k * ((1 + Real.log (1 / p)) / N) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmode k) (hlam_nn k)
    _ = (∑ k : Fin N, lam k) * ((1 + Real.log (1 / p)) / N) := (Finset.sum_mul ..).symm
    _ = (1 + Real.log (1 / p)) / N := by rw [hlam_sum, one_mul]

/-- **Lemma 2.13 (Geometric Lemma [AK07])**: For any `N ≥ 1`, `0 < p ≤ 1`, any `p`-uniform
probability measure `σ` on `N`-dimensional pure states, and any density matrix `ρ`,
`E_{ψ ~ σ}[⟨ψ | ρ | ψ⟩] ≤ (1 + ln(1 / p)) / N`. -/
theorem geometric_lemma {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {σ : Measure (ComplexSphere N)} (hσ : IsPUniformMeasure N p σ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : IsDensityMatrix ρ) :
    ∫ ψ : ComplexSphere N, (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re ∂σ ≤
      (1 + Real.log (1 / p)) / N := by
  obtain ⟨S, hSm, hSp, rfl⟩ := hσ
  have : IsProbabilityMeasure (uniformPureStateMeasure N) :=
    isProbabilityMeasure_uniformPureStateMeasure (by omega)
  have hSne0 : uniformPureStateMeasure N S ≠ 0 := by
    intro h0
    rw [h0, nonpos_iff_eq_zero] at hSp
    exact (ENNReal.ofReal_pos.mpr hp0).ne' hSp
  have : IsProbabilityMeasure ((uniformPureStateMeasure N)[|S]) :=
    cond_isProbabilityMeasure hSne0
  refine geometric_lemma_of_le_smul hN hp0 hp1 (fun E _ => ?_) hρ
  rw [ProbabilityTheory.cond_apply hSm]
  calc (uniformPureStateMeasure N S)⁻¹ * uniformPureStateMeasure N (S ∩ E)
      ≤ (ENNReal.ofReal p)⁻¹ * uniformPureStateMeasure N E := by
        refine mul_le_mul' (ENNReal.inv_le_inv.mpr hSp) (measure_mono inter_subset_right)

/-- Rank-1 pure-state corollary of Lemma 2.13: for any unit vector `v ∈ ℂ^N`,
`E_{ψ ~ σ}[|⟨v, ψ⟩|²] ≤ (1 + ln(1 / p)) / N`. -/
theorem geometric_lemma_unit_vec {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {σ : Measure (ComplexSphere N)} (hσ : IsPUniformMeasure N p σ)
    {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    ∫ ψ : ComplexSphere N, ‖⟪v, ψ.1⟫_ℂ‖ ^ 2 ∂σ ≤ (1 + Real.log (1 / p)) / N := by
  let ρ : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => v.ofLp i * star (v.ofLp j)
  have hρ_psd : ρ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j; simp [ρ, Matrix.conjTranspose_apply, mul_comm]
    · have hsum : star x ⬝ᵥ ρ *ᵥ x =
          star (∑ i : Fin N, star (v.ofLp i) * x i) *
            (∑ i : Fin N, star (v.ofLp i) * x i) := by
        simp only [dotProduct, Matrix.mulVec, ρ, Matrix.of_apply, Pi.star_apply, star_sum,
          star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      exact star_mul_self_nonneg _
  have hρ_tr : ρ.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, ρ, Matrix.of_apply]
    have hsq : ∑ i : Fin N, v.ofLp i * star (v.ofLp i) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
    rw [hsq, hv]; norm_num
  have hquad (ψ : ComplexSphere N) :
      (star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp).re = ‖⟪v, ψ.1⟫_ℂ‖ ^ 2 := by
    have h1 : star ψ.1.ofLp ⬝ᵥ ρ *ᵥ ψ.1.ofLp = ⟪v, ψ.1⟫_ℂ * star ⟪v, ψ.1⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Matrix.mulVec, ρ, Matrix.of_apply, Pi.star_apply, star_sum,
        star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Complex.star_def, Complex.mul_conj']
    norm_cast
  simpa only [hquad] using geometric_lemma hN hp0 hp1 hσ ⟨hρ_psd, hρ_tr⟩

/-! ### Proposition 2.14: Chernoff / Hoeffding Bound -/

/-- **Proposition 2.14 (Upper tail, finite PMF form)**: For independent random variables
`X_i ∈ [0, 1]` with `X = ∑_i X_i` and mean `μ = E[X]`, `Pr[X ≥ μ + t] ≤ exp(-2 t² / n)`. -/
theorem chernoff_upper_pmf {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | (∑ i, ∑ a, (p i a).toReal * X i a) + t ≤ ∑ i, X i (ω i)}).toReal ≤
        Real.exp (-2 * t ^ 2 / n) := by
  simpa using Cslib.Probability.PMF.pi_sum_ge_mean_add p X zero_le_one hX ht

/-- **Proposition 2.14 (Lower tail, finite PMF form)**: For independent random variables
`X_i ∈ [0, 1]` with `X = ∑_i X_i` and mean `μ = E[X]`, `Pr[X ≤ μ - t] ≤ exp(-2 t² / n)`. -/
theorem chernoff_lower_pmf {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, X i (ω i) ≤ (∑ i, ∑ a, (p i a).toReal * X i a) - t}).toReal ≤
        Real.exp (-2 * t ^ 2 / n) := by
  simpa using Cslib.Probability.PMF.pi_sum_le_mean_sub p X zero_le_one hX ht

/-- **Proposition 2.14 (Upper tail, general probability space form)**: For independent
`[0, 1]`-valued random variables `X_1, …, X_n` on a probability space `(Ω, P)`,
`P(∑ X_i ≥ E[∑ X_i] + t) ≤ exp(-2 t² / n)`. -/
theorem chernoff_upper_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc 0 1)
    (hind : iIndepFun X P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (∑ i, ∫ ω', X i ω' ∂P) + t ≤ ∑ i, X i ω} ≤ Real.exp (-2 * t ^ 2 / n) := by
  have hsg (i : Fin n) : HasSubgaussianMGF (fun ω => X i ω - ∫ ω', X i ω' ∂P)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P :=
    hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (ae_of_all _ (hX i))
  have hind' : iIndepFun (fun i ω => X i ω - ∫ ω', X i ω' ∂P) P :=
    hind.comp (fun i x => x - ∫ ω', X i ω' ∂P) (fun i => measurable_id.sub_const _)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := Finset.univ) (fun i _ => hsg i)
  have htail := hsum.measure_ge_le ht
  have hvar : ((∑ _i : Fin n, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ) = (n : ℝ) / 4 := by
    simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hset : {ω | (∑ i, ∫ ω', X i ω' ∂P) + t ≤ ∑ i, X i ω} =
      {ω | t ≤ ∑ i, (X i ω - ∫ ω', X i ω' ∂P)} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine htail.trans_eq ?_
  congr 1
  rw [hvar]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnR]
  ring

/-- **Proposition 2.14 (Lower tail, general probability space form)**: For independent
`[0, 1]`-valued random variables `X_1, …, X_n` on a probability space `(Ω, P)`,
`P(∑ X_i ≤ E[∑ X_i] - t) ≤ exp(-2 t² / n)`. -/
theorem chernoff_lower_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hX : ∀ i ω, X i ω ∈ Set.Icc 0 1)
    (hind : iIndepFun X P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i, X i ω ≤ (∑ i, ∫ ω', X i ω' ∂P) - t} ≤ Real.exp (-2 * t ^ 2 / n) := by
  let Y : Fin n → Ω → ℝ := fun i ω => 1 - X i ω
  have hYm (i : Fin n) : Measurable (Y i) := measurable_const.sub (hm i)
  have hY (i : Fin n) (ω : Ω) : Y i ω ∈ Set.Icc 0 1 :=
    ⟨by linarith [(hX i ω).2], by linarith [(hX i ω).1]⟩
  have hYind : iIndepFun Y P :=
    hind.comp (fun _ x => 1 - x) (fun _ => measurable_const.sub measurable_id)
  have hintX (i : Fin n) : Integrable (X i) P :=
    Integrable.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX i ω).1]; exact (hX i ω).2)
  have hmeanY (i : Fin n) : ∫ ω', Y i ω' ∂P = 1 - ∫ ω', X i ω' ∂P := by
    simpa [Y] using integral_sub (integrable_const (1 : ℝ)) (hintX i)
  have hset : {ω | ∑ i, X i ω ≤ (∑ i, ∫ ω', X i ω' ∂P) - t} =
      {ω | (∑ i, ∫ ω', Y i ω' ∂P) + t ≤ ∑ i, Y i ω} := by
    ext ω
    simp only [mem_ofPred_eq, hmeanY, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact chernoff_upper_measure hn hYm hY hYind ht

end Papers.arxiv_2504_19470
