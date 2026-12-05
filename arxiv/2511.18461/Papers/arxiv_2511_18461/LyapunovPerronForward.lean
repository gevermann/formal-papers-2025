module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.LyapunovPerron
public import Papers.arxiv_2511_18461.RandomDynamicalSystem

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability, Backward Invariance, and Forward Lyapunov–Perron Contraction

Extends `LyapunovPerron.lean` with three core components of Section 4 of Wu and Shu
(`arXiv:2511.18461v1`):
1. Joint Borel measurability of semigroup kernels, `lpFixedPointWeighted`, and `lpGraphMap` via
   Picard iterates, yielding `IsRandomSet` for the backward Lyapunov–Perron graph manifold.
2. Lemmas 4.1–4.2 (`isBackVariationOfConstants_iff_lpEquation`) and forward invariance of the
   graph manifold under mild-solution flows (`lpGraphMap_forward_invariant`).
3. Forward weighted space `FwdCurveSpace` ($\mathcal{C}_\beta^+$), forward operator `fwdOperator`
   `(3-4.5)`, fixed-point estimate `(3-4.6)`, and mild-solution reconstruction
   (`fwdFixedPoint_add_isMildSol`).

Two-sided contraction, asymptotic completeness, and the conjugated manifold are in
`LyapunovPerronTracking.lean`.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - `\label{lem:3-4.1}`, `\label{lem:3-4.2}` (lines 466–498, 800–811):
    `isBackVariationOfConstants_iff_lpEquation`.
  - Theorem 4.1 Step 2 measurability & invariance (lines 567–577): `measurable_lpGraphMap`,
    `isRandomSet_lpGraph`, `lpGraphMap_forward_invariant`.
  - Theorem 4.1 Step 3 forward contraction (`\label{3-4.5}`, `\label{3-4.6}`, lines 578–615):
    `FwdCurveSpace`, `fwdOperator`, `norm_fwdFixedPointWeighted_le`,
    `fwdFixedPoint_add_isMildSol`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Measurability of `lpWeight`, `lpFixedPointWeighted`, `lpGraphMap`, and `IsRandomSet` -/

section Measurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} {β : ℝ}

theorem measurable_intervalIntegral_zero {Ω : Type*} [MeasurableSpace Ω]
    {z : Ω → ℝ → ℝ} (hz_meas : Measurable (Function.uncurry z)) :
    Measurable (fun p : Ω × ℝ ↦ ∫ r in (0 : ℝ)..p.2, z p.1 r) := by
  have h1 : Measurable (fun p : Ω × ℝ ↦ ∫ r : ℝ, (if 0 < r ∧ r ≤ p.2 then z p.1 r else 0)) :=
    (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable
      (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
        (hz_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        measurable_const))).measurable
  have h2 : Measurable (fun p : Ω × ℝ ↦ ∫ r : ℝ, (if p.2 < r ∧ r ≤ 0 then z p.1 r else 0)) :=
    (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable
      (Measurable.ite ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
        (hz_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        measurable_const))).measurable
  have heq : (fun p : Ω × ℝ ↦ ∫ r in (0 : ℝ)..p.2, z p.1 r) =
      (fun p : Ω × ℝ ↦ (∫ r : ℝ, if 0 < r ∧ r ≤ p.2 then z p.1 r else 0) -
        (∫ r : ℝ, if p.2 < r ∧ r ≤ 0 then z p.1 r else 0)) := by
    funext ⟨ω, t⟩
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      show (fun r ↦ if 0 < r ∧ r ≤ t then z ω r else 0) = Set.indicator (Set.Ioc 0 t) (z ω) by
        ext r; simp [Set.indicator, Set.mem_Ioc],
      show (fun r ↦ if t < r ∧ r ≤ 0 then z ω r else 0) = Set.indicator (Set.Ioc t 0) (z ω) by
        ext r; simp [Set.indicator, Set.mem_Ioc],
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    by_cases ht : 0 ≤ t
    · simp [ht]
    · push Not at ht
      simp [Set.uIoc_of_ge ht.le, not_le.mpr ht, Set.Ioc_eq_empty (not_lt.mpr ht.le)]
  rw [heq]; exact h1.sub h2

theorem measurable_lpWeight {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    {z : Ω → ℝ → ℝ} (hz_meas : Measurable (Function.uncurry z)) :
    Measurable (fun p : Ω × ℝ ↦ lpWeight β (z p.1) p.2) := by
  have heq : (fun p : Ω × ℝ ↦ lpWeight β (z p.1) p.2) =
      fun p ↦ Real.exp (β * p.2 - ∫ r in (0 : ℝ)..p.2, z p.1 r) := by
    funext ⟨ω, t⟩; rw [lpWeight_def]
  rw [heq]
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.mul measurable_snd).sub (measurable_intervalIntegral_zero hz_meas))

/-- Separability of `H` induced by `FractionalPowerSpace A 0`. -/
theorem separableSpace_of_discretePositiveOperator (A : DiscretePositiveOperator H) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨s, hs_c, hs_d⟩ := TopologicalSpace.exists_countable_dense (FractionalPowerSpace A 0)
  exact ⟨fracPowerIso A 0 '' s, hs_c.image _,
    (fracPowerIso A 0).surjective.denseRange.dense_image (fracPowerIso A 0).continuous hs_d⟩

/-- Joint Borel measurability of `(r, y) ↦ expNegALowFromH A σ N r y`. -/
theorem measurable_expNegALowFromH_borel [MeasurableSpace H] [BorelSpace H]
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) :
    Measurable (fun p : ℝ × H ↦ expNegALowFromH A σ N p.1 p.2) := by
  have _ := separableSpace_of_discretePositiveOperator A
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  exact (continuous_expNegALowFromH_uncurry A hN hσ0).measurable

/-- Joint Borel measurability of `(r, y) ↦ if 0 < r then expNegAHighFromH A σ N r y else 0`. -/
theorem measurable_expNegAHighFromH_ite_borel [MeasurableSpace H] [BorelSpace H]
    (hσ0 : 0 ≤ σ) :
    Measurable (fun p : ℝ × H ↦ if 0 < p.1 then expNegAHighFromH A σ N p.1 p.2 else 0) := by
  have _ := separableSpace_of_discretePositiveOperator A
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  refine measurable_of_tendsto_metrizable (f := fun n (p : ℝ × H) ↦
    if 0 < p.1 then expNegAHighFromH A σ N (max p.1 (1 / ((n : ℝ) + 1))) p.2 else 0)
    (fun n ↦ Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (continuous_expNegAHighFromH_clamped A N hσ0 (by positivity)).measurable
      measurable_const)
    (tendsto_pi_nhds.mpr fun ⟨r, y⟩ ↦ ?_)
  by_cases hr : 0 < r
  · obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hr
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
    have hle : ((n : ℝ) + 1)⁻¹ ≤ r := by
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by positivity)
        (show (N₀ : ℝ) + 1 ≤ (n : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hn 1)).trans
        hN₀.le
    simp [hr, max_eq_left hle]
  · simp [hr]

/-- Joint measurability of `((ω, ξ), t) ↦ lpFixedPointWeighted ... (z ω) ξ.1 ⟨min t 0, _⟩`. -/
theorem measurable_lpFixedPointWeighted_eval {Ω : Type*} [MeasurableSpace Ω]
    {z : Ω → ℝ → ℝ} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1) :
    Measurable (fun p : (Ω × lowModeSubspace A σ N) × ℝ ↦
      lpFixedPointWeighted A hN hF (hz_loc p.1.1) hβ hcontr p.1.2.1
        ⟨min p.2 0, min_le_right p.2 0⟩) := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have hlow_m := measurable_expNegALowFromH_borel A hN hF.σ_nonneg
  have hhigh_m := measurable_expNegAHighFromH_ite_borel (N := N) A hF.σ_nonneg
  let iter : ℕ → Ω → lowModeSubspace A σ N → BackCurveSpace A σ := fun n ω ξ ↦
    (lpOperator A hN hF (hz_loc ω) hβ ξ.1)^[n] 0
  have hiter_m : ∀ n : ℕ, Measurable (fun p : (Ω × lowModeSubspace A σ N) × ℝ ↦
      iter n p.1.1 p.1.2 ⟨min p.2 0, min_le_right p.2 0⟩) := by
    intro n; induction n with
    | zero => simp [iter]
    | succ n ih =>
        have hstep : ∀ p : (Ω × lowModeSubspace A σ N) × ℝ,
            iter (n + 1) p.1.1 p.1.2 ⟨min p.2 0, min_le_right p.2 0⟩ =
              Real.exp (β * min p.2 0) • expNegALow A σ N (min p.2 0) p.1.2.1 +
              (-(∫ s : ℝ, if min p.2 0 < s ∧ s ≤ 0 then
                  Real.exp (β * (min p.2 0 - s)) • expNegALowFromH A σ N (min p.2 0 - s)
                    (backWeightedDrift β (z p.1.1) F (iter n p.1.1 p.1.2) s) else 0)) +
              (∫ s : ℝ, if s < min p.2 0 then
                  Real.exp (β * (min p.2 0 - s)) •
                    (if 0 < min p.2 0 - s then expNegAHighFromH A σ N (min p.2 0 - s)
                      (backWeightedDrift β (z p.1.1) F (iter n p.1.1 p.1.2) s) else 0) else 0) := by
          rintro ⟨⟨ω, ξ⟩, t⟩
          simp only [iter, Function.iterate_succ_apply', lpOperator_apply, lowModeBackIntegral_def,
            highModeIntegral_def]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
          · rw [intervalIntegral.integral_symm (min t 0) 0,
              intervalIntegral.integral_of_le (min_le_right t 0),
              ← integral_indicator measurableSet_Ioc]
            congr 1; exact integral_congr_ae (Eventually.of_forall fun s ↦ by
              simp [Set.indicator, Set.mem_Ioc])
          · rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
            refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
            by_cases hst : s < min t 0
            · simp [Set.indicator, Set.mem_Iio, hst, sub_pos.mpr hst]
            · simp [Set.indicator, Set.mem_Iio, hst]
        simp_rw [hstep]
        have hmin : Measurable (fun p : (Ω × lowModeSubspace A σ N) × ℝ ↦ min p.2 0) :=
          measurable_snd.min measurable_const
        have hdiff : Measurable (fun q : ((Ω × lowModeSubspace A σ N) × ℝ) × ℝ ↦
            min q.1.2 0 - q.2) := (hmin.comp measurable_fst).sub measurable_snd
        have hωs : Measurable (fun q : ((Ω × lowModeSubspace A σ N) × ℝ) × ℝ ↦ (q.1.1.1, q.2)) :=
          (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
        have hg_m : Measurable (fun q : ((Ω × lowModeSubspace A σ N) × ℝ) × ℝ ↦
            backWeightedDrift β (z q.1.1.1) F (iter n q.1.1.1 q.1.1.2) q.2) := by
          have hw := (measurable_lpWeight β hz_meas).comp hωs
          have hz_q := hz_meas.comp hωs
          have hψ_q : Measurable (fun q : ((Ω × lowModeSubspace A σ N) × ℝ) × ℝ ↦
              iter n q.1.1.1 q.1.1.2 ⟨min q.2 0, min_le_right q.2 0⟩) :=
            ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
          have hrew : (fun q : ((Ω × lowModeSubspace A σ N) × ℝ) × ℝ ↦
              backWeightedDrift β (z q.1.1.1) F (iter n q.1.1.1 q.1.1.2) q.2) =
              fun q ↦ lpWeight β (z q.1.1.1) q.2 • (Real.exp (-z q.1.1.1 q.2) •
                F (Real.exp (z q.1.1.1 q.2) • ((lpWeight β (z q.1.1.1) q.2)⁻¹ •
                  iter n q.1.1.1 q.1.1.2 ⟨min q.2 0, min_le_right q.2 0⟩))) := by
            funext q; simp [backWeightedDrift_def, weightedDrift_def, conjDrift_def]
          rw [hrew]
          exact hw.smul ((Real.continuous_exp.measurable.comp hz_q.neg).smul
            (hF.continuous.measurable.comp
              ((Real.continuous_exp.measurable.comp hz_q).smul (hw.inv.smul hψ_q))))
        have ht1 := (Real.continuous_exp.measurable.comp (hmin.const_mul β)).smul
          ((continuous_expNegALow_uncurry A σ hN).measurable.comp
            (hmin.prodMk (continuous_subtype_val.measurable.comp
              (measurable_snd.comp measurable_fst))))
        let g2 : ((Ω × lowModeSubspace A σ N) × ℝ) → ℝ → FractionalPowerSpace A σ := fun p s ↦
          if min p.2 0 < s ∧ s ≤ 0 then
            Real.exp (β * (min p.2 0 - s)) • expNegALowFromH A σ N (min p.2 0 - s)
              (backWeightedDrift β (z p.1.1) F (iter n p.1.1 p.1.2) s) else 0
        let g3 : ((Ω × lowModeSubspace A σ N) × ℝ) → ℝ → FractionalPowerSpace A σ := fun p s ↦
          if s < min p.2 0 then
            Real.exp (β * (min p.2 0 - s)) •
              (if 0 < min p.2 0 - s then expNegAHighFromH A σ N (min p.2 0 - s)
                (backWeightedDrift β (z p.1.1) F (iter n p.1.1 p.1.2) s) else 0) else 0
        have ht2 := (StronglyMeasurable.integral_prod_right (f := g2) (ν := (volume : Measure ℝ))
          (Measurable.ite ((measurableSet_lt (hmin.comp measurable_fst) measurable_snd).inter
              (measurableSet_le measurable_snd (measurable_const (a := (0 : ℝ)))))
            ((Real.continuous_exp.measurable.comp (hdiff.const_mul β)).smul
              (hlow_m.comp (hdiff.prodMk hg_m)))
            (measurable_const (a := (0 : FractionalPowerSpace A σ)))).stronglyMeasurable
          ).measurable.neg
        have ht3 := (StronglyMeasurable.integral_prod_right (f := g3) (ν := (volume : Measure ℝ))
          (Measurable.ite (measurableSet_lt measurable_snd (hmin.comp measurable_fst))
            ((Real.continuous_exp.measurable.comp (hdiff.const_mul β)).smul
              (hhigh_m.comp (hdiff.prodMk hg_m)))
            (measurable_const (a := (0 : FractionalPowerSpace A σ)))).stronglyMeasurable
          ).measurable
        exact (ht1.add ht2).add ht3
  refine measurable_of_tendsto_metrizable hiter_m (tendsto_pi_nhds.mpr fun ⟨⟨ω, ξ⟩, t⟩ ↦ ?_)
  have hev_cont : Continuous (fun f : BackCurveSpace A σ ↦ f ⟨min t 0, min_le_right t 0⟩) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa [dist_eq_norm] using (f - g).norm_coe_le_norm ⟨min t 0, min_le_right t 0⟩).continuous
  exact hev_cont.continuousAt.tendsto.comp
    (tendsto_iterate_lpFixedPointWeighted A hN hF (hz_loc ω) hβ hcontr ξ.1 0)

theorem measurable_lpGraphMap {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ℝ → ℝ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1) :
    Measurable (fun p : Ω × lowModeSubspace A σ N ↦
      lpGraphMap A hN hF (hz_loc p.1) hβ hcontr p.2) := by
  have hev0 : Measurable (fun p : Ω × lowModeSubspace A σ N ↦
      lpFixedPoint A hN hF (hz_loc p.1) hβ hcontr p.2.1 0) := by
    have h := (measurable_lpFixedPointWeighted_eval A hN hF hz_meas hz_loc hβ hcontr).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    have heq : (fun p : Ω × lowModeSubspace A σ N ↦
        lpFixedPoint A hN hF (hz_loc p.1) hβ hcontr p.2.1 0) =
        fun p : Ω × lowModeSubspace A σ N ↦
          lpFixedPointWeighted A hN hF (hz_loc p.1) hβ hcontr p.2.1
            ⟨min 0 0, min_le_right 0 0⟩ := funext fun p ↦ by simp [lpFixedPoint_def]
    rw [heq]; exact h
  have heq : (fun p : Ω × lowModeSubspace A σ N ↦
      lpGraphMap A hN hF (hz_loc p.1) hβ hcontr p.2) =
      fun p ↦ projQSub A σ N (lpFixedPoint A hN hF (hz_loc p.1) hβ hcontr p.2.1 0) := by
    funext p; rw [lpGraphMap_def]
  rw [heq]; exact (projQSub A σ N).continuous.measurable.comp hev0

theorem isRandomSet_lpGraph {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ℝ → ℝ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1) :
    IsRandomSet (randomGraphSet fun ω ξ ↦ lpGraphMap A hN hF (hz_loc ω) hβ hcontr ξ) := by
  have hm_cont : ∀ ω, Continuous (fun ξ ↦ lpGraphMap A hN hF (hz_loc ω) hβ hcontr ξ) :=
    fun ω ↦ (lipschitzWith_lpGraphMap A hN hF (hz_loc ω) hβ hcontr).continuous
  have hm_meas : ∀ ξ : lowModeSubspace A σ N,
      Measurable (fun ω ↦ (lpGraphMap A hN hF (hz_loc ω) hβ hcontr ξ : FractionalPowerSpace A σ)) :=
    fun ξ ↦ continuous_subtype_val.measurable.comp
      ((measurable_lpGraphMap A hN hF hz_meas hz_loc hβ hcontr).comp
        (measurable_id.prodMk measurable_const))
  exact
    { nonempty := nonempty_randomGraphSet _
      isClosed := fun ω ↦ isClosed_randomGraphSet (projPSub A σ N) (projPSub_coe_low A σ N)
        (projPSub_coe_high A σ N) hm_cont ω
      measurable_infDist := fun x ↦ measurable_infDist_randomGraphSet hm_cont hm_meas x }

end Measurability

/-! ### 2. Lemmas 4.1–4.2 and Forward Invariance of `lpGraphMap` -/

section BackwardCharacterizationAndInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} {β : ℝ} {z : ℝ → ℝ}

/-- Lemmas 4.1 & 4.2 (`\label{lem:3-4.1}`, `\label{lem:3-4.2}`): characterization of trajectories
in $\mathcal{C}_\beta^-(z)$ by the backward Lyapunov–Perron equation `(3-4.1)`. -/
theorem isBackVariationOfConstants_iff_lpEquation (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    {u : ℝ → FractionalPowerSpace A σ} (hu_cont : ContinuousOn u (Set.Iic 0))
    (hu_bdd : BddAbove ((fun t ↦ lpWeight β z t * ‖u t‖) '' Set.Iic (0 : ℝ))) :
    ((∀ t ≤ 0, projP A σ N (u t) =
        Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t (u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
          expNegALowFromH A σ N (t - s) (conjDrift z F s (u s))) ∧
      (∀ τ t, τ ≤ t → t ≤ 0 → projQ A σ N (u t) =
        Real.exp (∫ r in τ..t, z r) • expNegAHigh A σ N (t - τ) (u τ) +
        ∫ s in τ..t, Real.exp (∫ r in s..t, z r) •
          expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s)))) ↔
    (∀ t ≤ 0, u t =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t (projP A σ N (u 0)) +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegALowFromH A σ N (t - s) (conjDrift z F s (u s))) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z r) •
        expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s)))) := by
  set ψ := toWeightedBack β hz u hu_cont hu_bdd
  have hu_eq : ∀ {s : ℝ} (hs : s ≤ 0), u s = (lpWeight β z s)⁻¹ • ψ ⟨s, hs⟩ := fun {s} hs ↦
    (fromWeightedBack_toWeightedBack β hz u hu_cont hu_bdd hs).symm.trans
      (fromWeightedBack_of_nonpos β z ψ hs)
  have hg_m := aestronglyMeasurable_backWeightedDrift hF β hz ψ
  have hg_b := norm_backWeightedDrift_le hF β z ψ
  have hhigh_eq : ∀ {t : ℝ} (_ : t ≤ 0) {s : ℝ} (_ : s ≤ t),
      (lpWeight β z t)⁻¹ • (Real.exp (β * (t - s)) •
        expNegAHighFromH A σ N (t - s) (backWeightedDrift β z F ψ s)) =
      Real.exp (∫ r in s..t, z r) • expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s)) := by
    intro t ht s hs; have hs0 : s ≤ 0 := le_trans hs ht
    rw [backWeightedDrift_of_nonpos β z F ψ hs0, weightedDrift_def, ← hu_eq hs0, map_smul,
      smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz s t]
  have hhigh_int : ∀ {t : ℝ}, t ≤ 0 →
      IntegrableOn (fun s ↦ Real.exp (∫ r in s..t, z r) •
        expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s))) (Set.Iic t) volume := fun {t} ht ↦
    IntegrableOn.congr_fun
      ((integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg_m hg_b).smul
        (lpWeight β z t)⁻¹)
      (fun s hs ↦ hhigh_eq ht hs) measurableSet_Iic
  have hexpLowP : ∀ t : ℝ, expNegALow A σ N t (projP A σ N (u 0)) = expNegALow A σ N t (u 0) :=
    fun t ↦ by simpa [add_zero, expNegALow_zero] using
      (DFunLike.congr_fun (expNegALow_add A σ N t 0) (u 0)).symm
  constructor
  · rintro ⟨hP, hQ⟩ t ht
    have hterm1 : Tendsto (fun τ : ℝ ↦
        Real.exp (∫ r in τ..t, z r) • expNegAHigh A σ N (t - τ) (u τ)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun τ : ℝ ↦
          ((lpWeight β z t)⁻¹ * ‖ψ‖) * Real.exp ((β - A.eig N) * (t - τ))) atBot (𝓝 0) := by
        have h1 : Tendsto (fun τ : ℝ ↦ t - τ) atBot atTop := by
          simpa [sub_eq_add_neg] using
            Filter.tendsto_atTop_add_const_left atBot t Filter.tendsto_neg_atBot_atTop
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hβ.2) h1)).const_mul
            ((lpWeight β z t)⁻¹ * ‖ψ‖)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Iic_mem_atBot t] with τ (hτ : τ ≤ t)
      have hτ0 : τ ≤ 0 := le_trans hτ ht
      rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have huτ : ‖u τ‖ ≤ (lpWeight β z τ)⁻¹ * ‖ψ‖ := by
        rw [hu_eq hτ0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lpWeight_pos β z τ))]
        exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _)
          (inv_nonneg.mpr (lpWeight_nonneg _ _ _))
      calc Real.exp (∫ r in τ..t, z r) * ‖expNegAHigh A σ N (t - τ) (u τ)‖
          ≤ Real.exp (∫ r in τ..t, z r) * (‖expNegAHigh A σ N (t - τ)‖ * ‖u τ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
        _ ≤ Real.exp (∫ r in τ..t, z r) *
              (Real.exp (-A.eig N * (t - τ)) * ((lpWeight β z τ)⁻¹ * ‖ψ‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (norm_expNegAHigh_le A σ N (sub_nonneg.mpr hτ))
              huτ (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = ((lpWeight β z t)⁻¹ * ‖ψ‖) *
              ((lpWeight β z t * (lpWeight β z τ)⁻¹ * Real.exp (∫ r in τ..t, z r)) *
                Real.exp (-A.eig N * (t - τ))) := by
            have hwt := lpWeight_ne_zero β z t; field_simp [hwt]
        _ = ((lpWeight β z t)⁻¹ * ‖ψ‖) * Real.exp ((β - A.eig N) * (t - τ)) := by
            rw [lpWeight_mul_inv_mul_exp β hz τ t, ← Real.exp_add]; congr 2; ring
    have hsum := hterm1.add (intervalIntegral_tendsto_integral_Iic t (hhigh_int ht) tendsto_id)
    rw [zero_add] at hsum
    have hQ_lim : projQ A σ N (u t) = ∫ s in Set.Iic t, Real.exp (∫ r in s..t, z r) •
        expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s)) :=
      tendsto_nhds_unique (tendsto_const_nhds.congr'
        (by filter_upwards [Iic_mem_atBot t] with τ (hτ : τ ≤ t); exact hQ τ t hτ ht)) hsum
    rw [← projP_add_projQ A σ N (u t), hP t ht, hQ_lim, hexpLowP t]
  · intro hlp
    have hPQ : ∀ t ≤ 0,
        projP A σ N (u t) =
          Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t (u 0) +
          ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
            expNegALowFromH A σ N (t - s) (conjDrift z F s (u s)) ∧
        projQ A σ N (u t) =
          ∫ s in Set.Iic t, Real.exp (∫ r in s..t, z r) •
            expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s)) := by
      intro t ht
      have hlow_int : IntervalIntegrable (fun s ↦ Real.exp (∫ r in s..t, z r) •
          expNegALowFromH A σ N (t - s) (conjDrift z F s (u s))) volume 0 t := by
        refine ((intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β t hg_m hg_b 0 t).smul
          (lpWeight β z t)⁻¹).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        have hs0 : s ≤ 0 := by rcases Set.mem_uIoc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        dsimp only [Pi.smul_apply]
        rw [backWeightedDrift_of_nonpos β z F ψ hs0, weightedDrift_def, ← hu_eq hs0, map_smul,
          smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz s t]
      constructor
      · rw [hlp t ht, map_add, map_add, map_smul, projP_expNegALow, hexpLowP t,
          ← (projP A σ N).intervalIntegral_comp_comm hlow_int,
          ← (projP A σ N).integral_comp_comm (hhigh_int ht)]
        have h3 : (∫ s in Set.Iic t, projP A σ N (Real.exp (∫ r in s..t, z r) •
            expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s)))) = 0 := by simp
        rw [h3, add_zero]; congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by simp
      · rw [hlp t ht, map_add, map_add, map_smul, projQ_expNegALow, smul_zero, zero_add,
          ← (projQ A σ N).intervalIntegral_comp_comm hlow_int,
          ← (projQ A σ N).integral_comp_comm (hhigh_int ht)]
        have h2 : (∫ s in (0 : ℝ)..t, projQ A σ N (Real.exp (∫ r in s..t, z r) •
            expNegALowFromH A σ N (t - s) (conjDrift z F s (u s)))) = 0 := by simp
        rw [h2, zero_add]; exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp
    refine ⟨fun t ht ↦ (hPQ t ht).1, fun τ t hτt ht ↦ ?_⟩
    have hτ0 : τ ≤ 0 := le_trans hτt ht
    have hQτ : expNegAHigh A σ N (t - τ) (u τ) = expNegAHigh A σ N (t - τ) (projQ A σ N (u τ)) := by
      rw [← expNegAOnFrac_projQ, ← expNegAOnFrac_projQ, projQ_idem]
    rw [(hPQ t ht).2, hQτ, (hPQ τ hτ0).2, ← Set.Iic_union_Ioc_eq_Iic hτt,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        ((hhigh_int ht).mono_set (Set.Iic_subset_Iic.mpr hτt))
        ((hhigh_int ht).mono_set Set.Ioc_subset_Iic_self),
      ← intervalIntegral.integral_of_le hτt]
    congr 1
    rw [← (expNegAHigh A σ N (t - τ)).integral_comp_comm (hhigh_int hτ0), ← integral_smul]
    have hio : ∀ᵐ s ∂(volume.restrict (Set.Iic τ)), s < τ := by
      rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact ae_restrict_mem measurableSet_Iio
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp hio] with s hs hs_mem
    rw [map_smul, smul_smul, ← Real.exp_add,
      expNegAHigh_expNegAHighFromH A σ N (sub_nonneg.mpr hτt) (sub_pos.mpr (hs hs_mem))]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_locallyIntegrable hz s τ)
      (intervalIntegrable_of_locallyIntegrable hz τ t)
    rw [add_comm (∫ r in τ..t, z r), hadj, show t - τ + (τ - s) = t - s by ring]

/-- Translation preserves local integrability under Lebesgue volume measure. -/
theorem locallyIntegrable_comp_add_right {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (s : ℝ) :
    LocallyIntegrable (fun r ↦ z (r + s)) volume :=
  (locallyIntegrable_map_homeomorph (Homeomorph.addRight s)).mp
    (by simpa [map_add_right_eq_self volume s] using hz)

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- Forward invariance of the Lyapunov–Perron graph manifold (Step 2, lines 572–577):
if $x \in \mathrm{graph}(\psi(z, \cdot))$ and $v$ solves the projected variation-of-constants
equations on $[0, s]$ starting at $v(0) = x$, then $v(s)$ lies on the graph manifold for the
shifted path $r \mapsto z(r + s)$. -/
theorem lpGraphMap_forward_invariant (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) {s : ℝ} (hs : 0 ≤ s)
    {v : ℝ → FractionalPowerSpace A σ} (hv_cont : ContinuousOn v (Set.Icc 0 s))
    {ξ : lowModeSubspace A σ N}
    (hv0 : v 0 = (ξ : FractionalPowerSpace A σ) +
      (lpGraphMap A hN hF hz hβ hcontr ξ : FractionalPowerSpace A σ))
    (hvP : ∀ t ∈ Set.Icc 0 s, projP A σ N (v t) =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t (v 0) +
      ∫ r in (0 : ℝ)..t, Real.exp (∫ q in r..t, z q) •
        expNegALowFromH A σ N (t - r) (conjDrift z F r (v r)))
    (hvQ : ∀ τ t, 0 ≤ τ → τ ≤ t → t ≤ s → projQ A σ N (v t) =
      Real.exp (∫ r in τ..t, z r) • expNegAHigh A σ N (t - τ) (v τ) +
      ∫ r in τ..t, Real.exp (∫ q in r..t, z q) •
        expNegAHighFromH A σ N (t - r) (conjDrift z F r (v r))) :
    v s = (projPSub A σ N (v s) : FractionalPowerSpace A σ) +
      (lpGraphMap A hN hF (locallyIntegrable_comp_add_right hz s) hβ hcontr
        (projPSub A σ N (v s)) : FractionalPowerSpace A σ) := by
  let z_s : ℝ → ℝ := fun r ↦ z (r + s)
  have hz_s : LocallyIntegrable z_s volume := locallyIntegrable_comp_add_right hz s
  let u_bar := lpFixedPoint A hN hF hz hβ hcontr ξ.1
  have hu_eq : u_bar = fromWeightedBack β z (lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1) := by
    ext t; simp [u_bar, lpFixedPoint_def]
  have hu0 : u_bar 0 = v 0 := by
    rw [hv0]; exact lpFixedPoint_zero_eq A hN hF hz hβ hcontr ξ
  have hu_cont : ContinuousOn u_bar (Set.Iic 0) := by
    rw [hu_eq]; exact continuousOn_fromWeightedBack β hz _
  have hu_bdd : BddAbove ((fun t ↦ lpWeight β z t * ‖u_bar t‖) '' Set.Iic (0 : ℝ)) := by
    refine ⟨‖lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [hu_eq]
    exact (mul_le_mul_of_nonneg_left (norm_fromWeightedBack_le β z _ ht)
      (lpWeight_nonneg β z t)).trans_eq (by
        rw [← mul_assoc, mul_inv_cancel₀ (lpWeight_ne_zero β z t), one_mul])
  have hu_voc := (isBackVariationOfConstants_iff_lpEquation A hN hF hz hβ hu_cont hu_bdd).mpr
    (fun t ht ↦ by
      have hP0 := projP_lpFixedPoint_zero A hN hF hz hβ hcontr ξ.1
      rw [mem_lowModeSubspace_iff.mp ξ.2] at hP0
      simpa [u_bar, hP0] using lpFixedPoint_eq A hN hF hz hβ hcontr ξ.1 ht)
  let w : ℝ → FractionalPowerSpace A σ := fun τ ↦ if τ + s ≤ 0 then u_bar (τ + s) else v (τ + s)
  have hw_le : ∀ {τ : ℝ}, τ ≤ -s → w τ = u_bar (τ + s) :=
    fun hτ ↦ ite_eq_left (by linarith)
  have hw_ge : ∀ {τ : ℝ}, -s ≤ τ → w τ = v (τ + s) := fun {τ} hτ ↦ by
    by_cases h0 : τ + s ≤ 0
    · have hEq : τ + s = 0 := le_antisymm h0 (by linarith)
      simp [w, hEq, hu0]
    · simp [w, h0]
  have hw_cont : ContinuousOn w (Set.Iic 0) := by
    have h1 : ContinuousOn w (Set.Iic (-s)) :=
      (hu_cont.comp (continuous_id.add continuous_const).continuousOn
        (fun τ hτ ↦ show τ + s ≤ 0 by linarith [Set.mem_Iic.mp hτ])).congr
        (fun τ hτ ↦ hw_le hτ)
    have h2 : ContinuousOn w (Set.Icc (-s) 0) :=
      (hv_cont.comp (continuous_id.add continuous_const).continuousOn
        (fun τ hτ ↦ show τ + s ∈ Set.Icc 0 s from
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).congr
        (fun τ hτ ↦ hw_ge hτ.1)
    have hunion : Set.Iic (0 : ℝ) = Set.Iic (-s) ∪ Set.Icc (-s) 0 := by
      ext τ; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      constructor
      · intro h
        by_cases h1 : τ ≤ -s
        · exact Or.inl h1
        · exact Or.inr ⟨le_of_not_ge h1, h⟩
      · rintro (h | ⟨_, h⟩)
        · linarith
        · exact h
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have hw_bdd : BddAbove ((fun τ ↦ lpWeight β z_s τ * ‖w τ‖) '' Set.Iic (0 : ℝ)) := by
    obtain ⟨M₁, hM₁⟩ := hu_bdd
    have hcomp_cont : ContinuousOn (fun τ ↦ lpWeight β z_s τ * ‖w τ‖) (Set.Icc (-s) 0) :=
      (continuous_lpWeight β hz_s).continuousOn.mul
        ((hw_cont.mono Set.Icc_subset_Iic_self).norm)
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hcomp_cont).bddAbove
    refine ⟨max (Real.exp (-β * s + ∫ r in (0 : ℝ)..s, z r) * M₁) M₂, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases hτs : τ ≤ -s
    · refine le_trans ?_ (le_max_left _ _)
      dsimp only
      rw [hw_le hτs, lpWeight_shift β hz s τ, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hM₁ ⟨τ + s, show τ + s ≤ 0 by linarith, rfl⟩) (Real.exp_nonneg _)
    · exact le_trans (hM₂ ⟨τ, ⟨le_of_not_ge hτs, hτ⟩, rfl⟩) (le_max_right _ _)
  -- Verify projected variation-of-constants for `w` with `z_s` on `Iic 0`.
  have hshift_int : ∀ a b : ℝ, ∫ r in a..b, z_s r = ∫ r in (a + s)..(b + s), z r := fun a b ↦
    intervalIntegral.integral_comp_add_right z s
  have hw_vocP : ∀ t ≤ 0, projP A σ N (w t) =
      Real.exp (∫ r in (0 : ℝ)..t, z_s r) • expNegALow A σ N t (w 0) +
      ∫ r in (0 : ℝ)..t, Real.exp (∫ q in r..t, z_s q) •
        expNegALowFromH A σ N (t - r) (conjDrift z_s F r (w r)) := by
    intro t ht
    have hw_zero : w 0 = v s := by simpa [zero_add] using hw_ge (neg_nonpos.mpr hs)
    have hvs_P := hvP s ⟨hs, le_rfl⟩
    have hlow_int_v : ∀ a b, a ∈ Set.Icc 0 s → b ∈ Set.Icc 0 s →
        IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..s, z q) •
          expNegALowFromH A σ N (s - r) (conjDrift z F r (v r))) volume a b := by
      intro a b ha hb
      have hv_on : ContinuousOn (fun r ↦ v r) (Set.Icc 0 s) := hv_cont
      have hcont_zint : Continuous (fun r ↦ Real.exp (∫ q in r..s, z q)) :=
        ((intervalIntegral.continuous_primitive
          (fun c d ↦ intervalIntegrable_of_locallyIntegrable hz c d) s).neg.rexp).congr
          fun r ↦ by simp [intervalIntegral.integral_symm s r]
      have hmeas : AEStronglyMeasurable (fun r ↦ Real.exp (∫ q in r..s, z q) •
          expNegALowFromH A σ N (s - r) (conjDrift z F r (v r)))
          (volume.restrict (Set.uIoc a b)) := by
        have hsub : Set.uIoc a b ⊆ Set.Icc 0 s :=
          Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)
        have hv_m : AEStronglyMeasurable v (volume.restrict (Set.uIoc a b)) :=
          (hv_on.mono hsub).aestronglyMeasurable measurableSet_uIoc
        have hz_m : AEStronglyMeasurable z (volume.restrict (Set.uIoc a b)) :=
          hz.aestronglyMeasurable.mono_measure Measure.restrict_le_self
        have hg_m : AEStronglyMeasurable (fun r ↦ conjDrift z F r (v r))
            (volume.restrict (Set.uIoc a b)) := by
          have hrew : (fun r ↦ conjDrift z F r (v r)) =
              fun r ↦ Real.exp (-z r) • F (Real.exp (z r) • v r) := by
            ext r; simp [conjDrift_def]
          rw [hrew]
          exact (Real.continuous_exp.comp_aestronglyMeasurable hz_m.neg).smul
            (hF.continuous.comp_aestronglyMeasurable
              ((Real.continuous_exp.comp_aestronglyMeasurable hz_m).smul hv_m))
        exact hcont_zint.aestronglyMeasurable.smul
          ((continuous_expNegALowFromH_uncurry A hN hF.σ_nonneg).comp_aestronglyMeasurable
            (((continuous_const (y := s)).sub continuous_id).aestronglyMeasurable.prodMk hg_m))
      obtain ⟨Mv, hMv⟩ := (isCompact_Icc.image_of_continuousOn hv_on.norm).bddAbove
      have hsub : Set.uIoc a b ⊆ Set.Icc 0 s :=
        Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)
      let g_dom : ℝ → ℝ := fun r ↦ Real.exp (∫ q in r..s, z q) *
        ((A.eig (N - 1)) ^ σ * Real.exp (A.eig (N - 1) * |s - r|)) * (L * max Mv 0)
      have hg_dom_cont : Continuous g_dom :=
        (hcont_zint.mul (continuous_const.mul
          ((continuous_const.mul ((continuous_const.sub continuous_id).abs)).rexp))).mul
          continuous_const
      refine (hg_dom_cont.intervalIntegrable a b).mono_fun' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      have hrIcc : r ∈ Set.Icc 0 s := hsub hr
      have hvr : ‖v r‖ ≤ max Mv 0 := (hMv ⟨r, hrIcc, rfl⟩).trans (le_max_left _ _)
      have hgr : ‖conjDrift z F r (v r)‖ ≤ L * max Mv 0 := by
        have h1 := (hF.conjDrift z r).lipschitz (v r) 0
        rw [(hF.conjDrift z r).map_zero, sub_zero, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hvr hF.L_pos.le)
      have hpos := mul_nonneg (Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ)
        (Real.exp_nonneg (A.eig (N - 1) * |s - r|))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      dsimp only [g_dom]
      calc Real.exp (∫ q in r..s, z q) * ‖expNegALowFromH A σ N (s - r) (conjDrift z F r (v r))‖
          ≤ Real.exp (∫ q in r..s, z q) *
              (‖expNegALowFromH A σ N (s - r)‖ * ‖conjDrift z F r (v r)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
        _ ≤ Real.exp (∫ q in r..s, z q) *
              (((A.eig (N - 1)) ^ σ * Real.exp (A.eig (N - 1) * |s - r|)) * (L * max Mv 0)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (norm_expNegALowFromH_le A hN hF.σ_nonneg _) hgr (norm_nonneg _) hpos)
              (Real.exp_nonneg _)
        _ = _ := by ring
    -- Apply `exp(∫ s..(t+s) z) • expNegALow t` to `hvs_P`, splitting at `0` if `t + s < 0`.
    have hcomp_s : Real.exp (∫ q in s..(t + s), z q) • expNegALow A σ N t (v s) =
        Real.exp (∫ q in (0 : ℝ)..(t + s), z q) • expNegALow A σ N (t + s) (v 0) +
        ∫ r in (0 : ℝ)..s, Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (v r)) := by
      have h1 : expNegALow A σ N t (v s) = expNegALow A σ N t (projP A σ N (v s)) := by
        simpa [add_zero, expNegALow_zero] using DFunLike.congr_fun (expNegALow_add A σ N t 0) (v s)
      rw [h1, hvs_P, map_add, smul_add, map_smul, smul_smul, ← Real.exp_add,
        ← ContinuousLinearMap.comp_apply, ← expNegALow_add,
        ← (expNegALow A σ N t).intervalIntegral_comp_comm
          (hlow_int_v 0 s ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩),
        ← intervalIntegral.integral_smul]
      refine congrArg₂ (· + ·) ?_ ?_
      · have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locallyIntegrable hz 0 s)
          (intervalIntegrable_of_locallyIntegrable hz s (t + s))
        rw [add_comm (∫ q in s..(t + s), z q), hadj]
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locallyIntegrable hz r s)
          (intervalIntegrable_of_locallyIntegrable hz s (t + s))
        rw [add_comm (∫ q in s..(t + s), z q), hadj, show t + (s - r) = t + s - r by ring]
    have hshift_low : ∀ a b,
        ∫ r in a..b, Real.exp (∫ q in r..t, z_s q) •
          expNegALowFromH A σ N (t - r) (conjDrift z_s F r (w r)) =
        ∫ r in (a + s)..(b + s), Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s))) := fun a b ↦ by
      rw [← intervalIntegral.integral_comp_add_right
        (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) s]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [hshift_int, add_sub_cancel_right, show t + s - (r + s) = t - r by ring]
      rw [conjDrift_def, conjDrift_def]
    rw [hw_zero, hshift_int, zero_add, hshift_low, zero_add, hcomp_s]
    by_cases hts : 0 ≤ t + s
    · rw [hw_ge (by linarith), hvP (t + s) ⟨hts, by linarith⟩]
      have hcongr : ∫ r in s..(t + s), Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s))) =
          ∫ r in s..(t + s), Real.exp (∫ q in r..(t + s), z q) •
            expNegALowFromH A σ N (t + s - r) (conjDrift z F r (v r)) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          have hr0 : 0 ≤ r := by rcases Set.mem_uIcc.mp hr with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          rw [hw_ge (by linarith), sub_add_cancel]
      rw [hcongr, add_assoc]
      congr 1
      have hI1 : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (v r))) volume 0 s := by
        simpa [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH] using
          ((intervalIntegrable_clm_comp (expNegALow A σ N t)
            (hlow_int_v 0 s ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩)).smul
            (Real.exp (∫ q in s..(t + s), z q))).congr
            (fun r _ ↦ by
              dsimp only [Pi.smul_apply, Function.comp_apply]
              rw [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH]
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_of_locallyIntegrable hz r s)
                (intervalIntegrable_of_locallyIntegrable hz s (t + s))
              rw [add_comm (∫ q in s..(t + s), z q), hadj, show t + (s - r) = t + s - r by ring])
      have hI2 : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (v r))) volume s (t + s) := by
        simpa [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH] using
          ((intervalIntegrable_clm_comp (expNegALow A σ N t)
            (hlow_int_v s (t + s) ⟨hs, le_rfl⟩ ⟨hts, by linarith⟩)).smul
            (Real.exp (∫ q in s..(t + s), z q))).congr
            (fun r _ ↦ by
              dsimp only [Pi.smul_apply, Function.comp_apply]
              rw [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH]
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_of_locallyIntegrable hz r s)
                (intervalIntegrable_of_locallyIntegrable hz s (t + s))
              rw [add_comm (∫ q in s..(t + s), z q), hadj, show t + (s - r) = t + s - r by ring])
      exact (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
    · push Not at hts
      rw [hw_le (by linarith), hu_voc.1 (t + s) hts.le, hu0, add_assoc]
      congr 1
      have hI_v : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) volume s 0 := by
        have hI1 : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
            expNegALowFromH A σ N (t + s - r) (conjDrift z F r (v r))) volume 0 s :=
          ((intervalIntegrable_clm_comp (expNegALow A σ N t)
            (hlow_int_v 0 s ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩)).smul
            (Real.exp (∫ q in s..(t + s), z q))).congr
            (fun r _ ↦ by
              dsimp only [Pi.smul_apply, Function.comp_apply]
              rw [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH]
              have hadj := intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_of_locallyIntegrable hz r s)
                (intervalIntegrable_of_locallyIntegrable hz s (t + s))
              rw [add_comm (∫ q in s..(t + s), z q), hadj, show t + (s - r) = t + s - r by ring])
        exact hI1.symm.congr fun r hr ↦ by
          have hr0 : 0 ≤ r := by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          rw [hw_ge (by linarith), sub_add_cancel]
      have hI_u : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) volume 0 (t + s) := by
        set ψ₀ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1
        have hψ₀ : ∀ {r : ℝ} (hr0 : r ≤ 0),
            (lpWeight β z r)⁻¹ • ψ₀ ⟨r, hr0⟩ = u_bar r := fun hr0 ↦ by
          simpa [u_bar, lpFixedPoint_def] using (fromWeightedBack_of_nonpos β z ψ₀ hr0).symm
        have hu_int : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
            expNegALowFromH A σ N (t + s - r) (conjDrift z F r (u_bar r))) volume 0 (t + s) := by
          refine ((intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β (t + s)
            (aestronglyMeasurable_backWeightedDrift hF β hz ψ₀)
            (norm_backWeightedDrift_le hF β z ψ₀) 0 (t + s)).smul
            (lpWeight β z (t + s))⁻¹).congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
          have hr0 : r ≤ 0 := by rcases Set.mem_uIoc.mp hr with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
          dsimp only [Pi.smul_apply]
          rw [backWeightedDrift_of_nonpos β z F ψ₀ hr0, weightedDrift_def, hψ₀ hr0, map_smul,
            smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz r (t + s)]
        exact hu_int.congr fun r hr ↦ by
          have hr0 : r ≤ 0 := by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
          rw [hw_le (by linarith), sub_add_cancel]
      rw [← intervalIntegral.integral_add_adjacent_intervals hI_v hI_u]
      have hcongr_v : ∫ r in (0 : ℝ)..s, Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (v r)) =
          -(∫ r in s..(0 : ℝ), Real.exp (∫ q in r..(t + s), z q) •
            expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) := by
        rw [intervalIntegral.integral_symm 0 s, neg_neg]
        exact intervalIntegral.integral_congr fun r hr ↦ by
          have hr0 : 0 ≤ r := by rcases Set.mem_uIcc.mp hr with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          rw [hw_ge (by linarith), sub_add_cancel]
      have hcongr_u : ∫ r in (0 : ℝ)..(t + s), Real.exp (∫ q in r..(t + s), z q) •
          expNegALowFromH A σ N (t + s - r) (conjDrift z F r (u_bar r)) =
          ∫ r in (0 : ℝ)..(t + s), Real.exp (∫ q in r..(t + s), z q) •
            expNegALowFromH A σ N (t + s - r) (conjDrift z F r (w (r - s))) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          have hr0 : r ≤ 0 := by rcases Set.mem_uIcc.mp hr with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
          rw [hw_le (by linarith), sub_add_cancel]
      rw [hcongr_v, hcongr_u, neg_add_cancel_left]
  have hw_vocQ : ∀ τ t, τ ≤ t → t ≤ 0 → projQ A σ N (w t) =
      Real.exp (∫ r in τ..t, z_s r) • expNegAHigh A σ N (t - τ) (w τ) +
      ∫ r in τ..t, Real.exp (∫ q in r..t, z_s q) •
        expNegAHighFromH A σ N (t - r) (conjDrift z_s F r (w r)) := by
    intro τ t hτt ht
    have hshift_high : ∫ r in τ..t, Real.exp (∫ q in r..t, z_s q) •
          expNegAHighFromH A σ N (t - r) (conjDrift z_s F r (w r)) =
        ∫ r in (τ + s)..(t + s), Real.exp (∫ q in r..(t + s), z q) •
          expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (w (r - s))) := by
      rw [← intervalIntegral.integral_comp_add_right
        (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
          expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) s]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [hshift_int, add_sub_cancel_right, show t + s - (r + s) = t - r by ring]
      rw [conjDrift_def, conjDrift_def]
    rw [hshift_int, hshift_high, show t - τ = (t + s) - (τ + s) by ring]
    by_cases ht0 : t + s ≤ 0
    · rw [hw_le (by linarith), hw_le (by linarith), hu_voc.2 (τ + s) (t + s) (by linarith) ht0]
      congr 1; exact intervalIntegral.integral_congr fun r hr ↦ by
        have hr0 : r ≤ 0 := by rcases Set.mem_uIcc.mp hr with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        rw [hw_le (by linarith), sub_add_cancel]
    · push Not at ht0
      by_cases hτ0 : 0 ≤ τ + s
      · rw [hw_ge (by linarith), hw_ge (by linarith),
          hvQ (τ + s) (t + s) hτ0 (by linarith) (by linarith)]
        congr 1; exact intervalIntegral.integral_congr fun r hr ↦ by
          have hr0 : 0 ≤ r := by rcases Set.mem_uIcc.mp hr with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          rw [hw_ge (by linarith), sub_add_cancel]
      · push Not at hτ0
        -- Split across `0`: `τ + s < 0 < t + s ≤ s`.
        rw [hw_ge (by linarith), hw_le (by linarith),
          hvQ 0 (t + s) le_rfl ht0.le (by linarith),
          show expNegAHigh A σ N (t + s - 0) (v 0) =
            expNegAHigh A σ N (t + s) (projQ A σ N (u_bar 0)) by
              rw [sub_zero, ← hu0, ← expNegAOnFrac_projQ, ← expNegAOnFrac_projQ, projQ_idem],
          hu_voc.2 (τ + s) 0 hτ0.le le_rfl, map_add, smul_add, map_smul, smul_smul,
          ← Real.exp_add, ← ContinuousLinearMap.comp_apply,
          ← expNegAHigh_add A σ N ht0.le (by linarith)]
        have hI_u0 : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(0 : ℝ), z q) •
            expNegAHighFromH A σ N (0 - r) (conjDrift z F r (u_bar r))) volume (τ + s) 0 := by
          set ψ₀ := lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1
          have hψ₀ : ∀ {r : ℝ} (hr0 : r ≤ 0),
              (lpWeight β z r)⁻¹ • ψ₀ ⟨r, hr0⟩ = u_bar r := fun hr0 ↦ by
            simpa [u_bar, lpFixedPoint_def] using (fromWeightedBack_of_nonpos β z ψ₀ hr0).symm
          have hI := integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0
            (aestronglyMeasurable_backWeightedDrift hF β hz ψ₀)
            (norm_backWeightedDrift_le hF β z ψ₀)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0.le]
          refine IntegrableOn.congr_fun ((hI.mono_set Set.Ioc_subset_Iic_self).smul
            (lpWeight β z 0)⁻¹) (fun r hr ↦ ?_) measurableSet_Ioc
          have hr0 : r ≤ 0 := hr.2
          dsimp only [Pi.smul_apply]
          rw [backWeightedDrift_of_nonpos β z F ψ₀ hr0, weightedDrift_def, hψ₀ hr0, map_smul,
            smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz r 0]
        rw [← (expNegAHigh A σ N (t + s)).intervalIntegral_comp_comm hI_u0,
          ← intervalIntegral.integral_smul, add_assoc]
        have hadj0 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locallyIntegrable hz (τ + s) 0)
          (intervalIntegrable_of_locallyIntegrable hz 0 (t + s))
        rw [add_comm (∫ q in (0 : ℝ)..(t + s), z q), hadj0, show t + s + (0 - (τ + s)) =
          t + s - (τ + s) by ring]
        congr 1
        have hI_left : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
            expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) volume (τ + s) 0 := by
          have h1 := (intervalIntegrable_clm_comp (expNegAHigh A σ N (t + s)) hI_u0).smul
            (Real.exp (∫ q in (0 : ℝ)..(t + s), z q))
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0.le] at h1 ⊢
          refine h1.congr ?_
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          dsimp only [Pi.smul_apply, Function.comp_apply]
          rw [hw_le (by linarith [hr.2]), sub_add_cancel, map_smul, smul_smul, ← Real.exp_add,
            expNegAHigh_expNegAHighFromH A σ N ht0.le (by linarith [hr.2])]
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_locallyIntegrable hz r 0)
            (intervalIntegrable_of_locallyIntegrable hz 0 (t + s))
          rw [add_comm (∫ q in (0 : ℝ)..(t + s), z q), hadj,
            show t + s + (0 - r) = t + s - r by ring]
        have hI_right : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..(t + s), z q) •
            expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (w (r - s)))) volume 0 (t + s) := by
          set ψ_w := toWeightedBack β hz_s w hw_cont hw_bdd
          have hI := integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t
            (aestronglyMeasurable_backWeightedDrift hF β hz_s ψ_w)
            (norm_backWeightedDrift_le hF β z_s ψ_w)
          have hI_on : IntegrableOn (fun r ↦ Real.exp (∫ q in r..t, z_s q) •
              expNegAHighFromH A σ N (t - r) (conjDrift z_s F r (w r)))
              (Set.Ioc (-s) t) volume := by
            refine IntegrableOn.congr_fun
              ((hI.mono_set Set.Ioc_subset_Iic_self).smul (lpWeight β z_s t)⁻¹)
              (fun r hr ↦ ?_) measurableSet_Ioc
            have hr0 : r ≤ 0 := le_trans hr.2 ht
            dsimp only [Pi.smul_apply]
            rw [backWeightedDrift_of_nonpos β z_s F ψ_w hr0, weightedDrift_def,
              ← fromWeightedBack_of_nonpos β z_s ψ_w hr0,
              fromWeightedBack_toWeightedBack β hz_s w hw_cont hw_bdd hr0,
              map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz_s r t]
          have hII : IntervalIntegrable (fun r ↦ Real.exp (∫ q in r..t, z_s q) •
              expNegAHighFromH A σ N (t - r) (conjDrift z_s F r (w r))) volume (-s) t :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hI_on
          have hcomp := hII.comp_sub_right s
          rw [neg_add_cancel] at hcomp
          refine hcomp.congr fun r _ ↦ ?_
          simp only [sub_add_cancel, hshift_int]
          rw [show t - (r - s) = t + s - r by ring, conjDrift_def, conjDrift_def]
          dsimp only [z_s]; rw [sub_add_cancel]
        have hleft_eq : ∫ r in (τ + s)..(0 : ℝ), Real.exp (∫ q in (0 : ℝ)..(t + s), z q) •
            expNegAHigh A σ N (t + s) (Real.exp (∫ q in r..(0 : ℝ), z q) •
              expNegAHighFromH A σ N (0 - r) (conjDrift z F r (u_bar r))) =
            ∫ r in (τ + s)..(0 : ℝ), Real.exp (∫ q in r..(t + s), z q) •
              expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (w (r - s))) := by
          rw [intervalIntegral.integral_of_le hτ0.le, intervalIntegral.integral_of_le hτ0.le]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hio : ∀ᵐ r ∂volume, r ∈ Set.Ioc (τ + s) 0 → r < 0 := by
            rw [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ hr.2
          filter_upwards [hio] with r hr hr_mem
          rw [hw_le (by linarith [hr_mem.2]), sub_add_cancel, map_smul, smul_smul, ← Real.exp_add,
            expNegAHigh_expNegAHighFromH A σ N ht0.le (by linarith [hr hr_mem])]
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_locallyIntegrable hz r 0)
            (intervalIntegrable_of_locallyIntegrable hz 0 (t + s))
          rw [add_comm (∫ q in (0 : ℝ)..(t + s), z q), hadj,
            show t + s + (0 - r) = t + s - r by ring]
        have hright_eq : ∫ r in (0 : ℝ)..(t + s), Real.exp (∫ q in r..(t + s), z q) •
            expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (v r)) =
            ∫ r in (0 : ℝ)..(t + s), Real.exp (∫ q in r..(t + s), z q) •
              expNegAHighFromH A σ N (t + s - r) (conjDrift z F r (w (r - s))) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            have hr0 : 0 ≤ r := by rcases Set.mem_uIcc.mp hr with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
            rw [hw_ge (by linarith), sub_add_cancel]
        rw [hleft_eq, hright_eq, intervalIntegral.integral_add_adjacent_intervals hI_left hI_right]
  have hw_lp := (isBackVariationOfConstants_iff_lpEquation A hN hF hz_s hβ hw_cont hw_bdd).mp
    ⟨hw_vocP, hw_vocQ⟩
  set ψ_w := toWeightedBack β hz_s w hw_cont hw_bdd
  have hw_fp : lpOperator A hN hF hz_s hβ (projP A σ N (w 0)) ψ_w = ψ_w := by
    ext ⟨t, ht⟩ : 1
    have ht0 : t ≤ 0 := ht
    have hwt : w t = (lpWeight β z_s t)⁻¹ • ψ_w ⟨t, ht⟩ :=
      (fromWeightedBack_toWeightedBack β hz_s w hw_cont hw_bdd ht0).symm.trans
        (fromWeightedBack_of_nonpos β z_s ψ_w ht0)
    have hmul : lpWeight β z_s t • w t = ψ_w ⟨t, ht⟩ := by
      rw [hwt, smul_smul, mul_inv_cancel₀ (lpWeight_ne_zero β z_s t), one_smul]
    rw [← hmul, hw_lp t ht0, smul_add, smul_add, lpOperator_apply]; dsimp only
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [smul_smul, lpWeight_def, ← Real.exp_add]; congr 2; ring
    · rw [lowModeBackIntegral_def, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr0 : r ≤ 0 := by
        rcases Set.mem_uIcc.mp hr with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      rw [backWeightedDrift_of_nonpos β z_s F ψ_w hr0, weightedDrift_def,
        ← fromWeightedBack_of_nonpos β z_s ψ_w hr0,
        fromWeightedBack_toWeightedBack β hz_s w hw_cont hw_bdd hr0,
        map_smul, smul_smul, smul_smul, lpWeight_mul_exp β hz_s r t]
    · rw [highModeIntegral_def, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Iic fun r hr ↦ ?_
      have hr0 : r ≤ 0 := le_trans hr ht0
      rw [backWeightedDrift_of_nonpos β z_s F ψ_w hr0, weightedDrift_def,
        ← fromWeightedBack_of_nonpos β z_s ψ_w hr0,
        fromWeightedBack_toWeightedBack β hz_s w hw_cont hw_bdd hr0,
        map_smul, smul_smul, smul_smul, lpWeight_mul_exp β hz_s r t]
  have huniq := lpFixedPointWeighted_unique A hN hF hz_s hβ hcontr (projP A σ N (w 0)) hw_fp
  have hw0_eq : w 0 = v s := by simpa [zero_add] using hw_ge (neg_nonpos.mpr hs)
  have hfb := (fromWeightedBack_toWeightedBack β hz_s w hw_cont hw_bdd (le_rfl : (0 : ℝ) ≤ 0)).symm
  rw [fromWeightedBack_zero] at hfb
  have h0 : v s = lpFixedPoint A hN hF hz_s hβ hcontr (projPSub A σ N (v s)).1 0 := by
    rw [← hw0_eq, coe_projPSub, lpFixedPoint_def, fromWeightedBack_zero, ← huniq]; exact hfb
  conv_lhs => rw [h0]
  exact lpFixedPoint_zero_eq A hN hF hz_s hβ hcontr (projPSub A σ N (v s))

end BackwardCharacterizationAndInvariance

/-! ### 3. Forward Weighted Space $\mathcal{C}_\beta^+(z)$ and Operator $\mathcal{P}$
(`3-4.5`–`3-4.6`) -/

section ForwardLyapunovPerron

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward weighted curve Banach space $\mathcal{C}_\beta^+(z)$, represented as bounded continuous
curves on $[0, +\infty)$. -/
abbrev FwdCurveSpace (A : DiscretePositiveOperator H) (σ : ℝ) :=
  Set.Ici (0 : ℝ) →ᵇ FractionalPowerSpace A σ

/-- Unweighted forward curve $y(t) = w_{\beta, z}(t)^{-1} \varphi(t)$ ($t \ge 0$). -/
noncomputable def fromWeightedFwd {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : FwdCurveSpace A σ) (t : ℝ) : FractionalPowerSpace A σ :=
  (lpWeight β z t)⁻¹ • φ ⟨max t 0, le_max_right t 0⟩

lemma fromWeightedFwd_of_nonneg {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : FwdCurveSpace A σ) {t : ℝ} (ht : 0 ≤ t) :
    fromWeightedFwd β z φ t = (lpWeight β z t)⁻¹ • φ ⟨t, ht⟩ := by
  simp [fromWeightedFwd, max_eq_left ht]

@[simp] lemma fromWeightedFwd_zero {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : FwdCurveSpace A σ) :
    fromWeightedFwd β z φ 0 = φ ⟨0, le_rfl⟩ := by
  simp [fromWeightedFwd_of_nonneg β z φ le_rfl]

theorem continuousOn_fromWeightedFwd {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume) (φ : FwdCurveSpace A σ) :
    ContinuousOn (fromWeightedFwd β z φ) (Set.Ici 0) :=
  (((continuous_lpWeight β hz).inv₀ (lpWeight_ne_zero β z)).smul
    (φ.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))).continuousOn

theorem norm_fromWeightedFwd_le {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : FwdCurveSpace A σ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fromWeightedFwd β z φ t‖ ≤ (lpWeight β z t)⁻¹ * ‖φ‖ := by
  rw [fromWeightedFwd_of_nonneg β z φ ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (lpWeight_pos β z t))]
  exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (inv_nonneg.mpr (lpWeight_nonneg _ _ _))

/-- Paper's weighted forward norm $\sup_{t \ge 0} w_{\beta, z}(t) \|y(t)\|_\sigma$. -/
noncomputable def weightedFwdNorm {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (y : ℝ → FractionalPowerSpace A σ) : ℝ :=
  sSup ((fun t ↦ lpWeight β z t * ‖y t‖) '' Set.Ici (0 : ℝ))

lemma weightedFwdNorm_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (y : ℝ → FractionalPowerSpace A σ) :
    weightedFwdNorm β z y = sSup ((fun t ↦ lpWeight β z t * ‖y t‖) '' Set.Ici (0 : ℝ)) := by rfl

theorem weightedFwdNorm_fromWeightedFwd {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (φ : FwdCurveSpace A σ) :
    weightedFwdNorm β z (fromWeightedFwd β z φ) = ‖φ‖ := by
  have hval : ∀ {t : ℝ} (ht : 0 ≤ t),
      lpWeight β z t * ‖fromWeightedFwd β z φ t‖ = ‖φ ⟨t, ht⟩‖ := fun {t} ht ↦ by
    rw [fromWeightedFwd_of_nonneg β z φ ht, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lpWeight_pos β z t)), ← mul_assoc,
      mul_inv_cancel₀ (lpWeight_ne_zero β z t), one_mul]
  have hbdd : BddAbove ((fun t ↦ lpWeight β z t * ‖fromWeightedFwd β z φ t‖) '' Set.Ici (0 : ℝ)) :=
    ⟨‖φ‖, by rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hval ht]; exact φ.norm_coe_le_norm ⟨t, ht⟩⟩
  refine le_antisymm (csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hval ht]; exact φ.norm_coe_le_norm ⟨t, ht⟩
  · rw [weightedFwdNorm_def, BoundedContinuousFunction.norm_le (le_trans
      (mul_nonneg (lpWeight_nonneg β z 0) (norm_nonneg _)) (le_csSup hbdd ⟨0, le_rfl, rfl⟩))]
    intro ⟨t, ht⟩; rw [← hval ht]; exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Forward low-mode integral
$t \mapsto -\int_t^{+\infty} e^{\beta(t - s)} e^{-A(t - s)} P_N g(s)\,ds$. -/
noncomputable def lowModeFwdIntegral (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (β : ℝ)
    (g : ℝ → H) (t : ℝ) : FractionalPowerSpace A σ :=
  -∫ s in Set.Ici t, Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)

lemma lowModeFwdIntegral_def (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (β : ℝ)
    (g : ℝ → H) (t : ℝ) :
    lowModeFwdIntegral A σ N β g t =
      -∫ s in Set.Ici t, Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s) := by rfl

theorem integrableOn_lowIntegrand_Ici (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) {β : ℝ} (hβ : A.eig (N - 1) < β) (t : ℝ) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) :
    IntegrableOn (fun s ↦ Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s))
      (Set.Ici t) volume := by
  refine ((integrableOn_exp_mul_sub_Ici (sub_pos.mpr hβ) t).const_mul
    (M * (A.eig (N - 1)) ^ σ)).mono'
    (aestronglyMeasurable_lowIntegrand A hN hσ0 β t
      (hg_meas.mono_measure Measure.restrict_le_self)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact norm_lowIntegrand_le A hN hσ0 β (hg_bdd s) (sub_nonpos.mpr hs)

theorem norm_lowModeFwdIntegral_le (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) {β : ℝ} (hβ : A.eig (N - 1) < β) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) (t : ℝ) :
    ‖lowModeFwdIntegral A σ N β g t‖ ≤ M * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) := by
  rw [lowModeFwdIntegral_def, norm_neg]
  calc ‖∫ s in Set.Ici t, Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)‖
      ≤ ∫ s in Set.Ici t, ‖Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ici t, (M * (A.eig (N - 1)) ^ σ) *
          Real.exp ((β - A.eig (N - 1)) * (t - s)) := by
        refine setIntegral_mono_ae_restrict
          (integrableOn_lowIntegrand_Ici A hN hσ0 hβ t hg_meas hg_bdd).norm
          ((integrableOn_exp_mul_sub_Ici (sub_pos.mpr hβ) t).const_mul (M * (A.eig (N - 1)) ^ σ)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        exact norm_lowIntegrand_le A hN hσ0 β (hg_bdd s) (sub_nonpos.mpr hs)
    _ = (M * (A.eig (N - 1)) ^ σ) * ∫ s in Set.Ici t, Real.exp ((β - A.eig (N - 1)) * (t - s)) :=
        integral_const_mul _ _
    _ = M * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) := by
        rw [integral_exp_mul_sub_Ici (sub_pos.mpr hβ) t]; ring

/-- Key semigroup splitting identity for `lowModeFwdIntegral`, valid for all $t \in \mathbb{R}$. -/
theorem lowModeFwdIntegral_eq_shift (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) {β : ℝ} (hβ : A.eig (N - 1) < β) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) (t : ℝ) :
    lowModeFwdIntegral A σ N β g t =
      Real.exp (β * t) • expNegALow A σ N t (lowModeFwdIntegral A σ N β g 0) +
      lowModeBackIntegral A σ N β g t := by
  have h0_int := integrableOn_lowIntegrand_Ici A hN hσ0 hβ 0 hg_meas hg_bdd
  have ht_int := integrableOn_lowIntegrand_Ici A hN hσ0 hβ t hg_meas hg_bdd
  have hshift : Real.exp (β * t) • expNegALow A σ N t (lowModeFwdIntegral A σ N β g 0) =
      -∫ s in Set.Ici (0 : ℝ), Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s) := by
    rw [lowModeFwdIntegral_def, map_neg, smul_neg,
      ← (expNegALow A σ N t).integral_comp_comm h0_int, ← integral_smul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
    simp only [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH]
    rw [show β * t + β * (0 - s) = β * (t - s) by ring, show t + (0 - s) = t - s by ring]
  have h0_t_int : IntegrableOn
      (fun s ↦ Real.exp (β * (t - s)) • expNegALowFromH A σ N (t - s) (g s))
      (Set.Ici 0) volume := by
    refine (((expNegALow A σ N t).integrable_comp h0_int).smul (Real.exp (β * t))).congr
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.smul_apply, Function.comp_apply]
    rw [map_smul, smul_smul, ← Real.exp_add, expNegALow_expNegALowFromH,
      show β * t + β * (0 - s) = β * (t - s) by ring, show t + (0 - s) = t - s by ring]
  rw [lowModeFwdIntegral_def, lowModeBackIntegral_def, hshift]
  by_cases ht : 0 ≤ t
  · rw [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Ici_eq_integral_Ioi (x := 0),
      MeasureTheory.integral_Ici_eq_integral_Ioi (x := t)]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioi t) := Set.Ioc_disjoint_Ioi_same
    have hI0 := h0_t_int.mono_set Set.Ioi_subset_Ici_self
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hI0.mono_set (Set.Ioc_subset_Ioi_self)) (hI0.mono_set (Set.Ioi_subset_Ioi ht))]; abel
  · push Not at ht
    rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht.le,
      MeasureTheory.integral_Ici_eq_integral_Ioi (x := 0),
      MeasureTheory.integral_Ici_eq_integral_Ioi (x := t)]
    have hunion : Set.Ioi t = Set.Ioc t 0 ∪ Set.Ioi 0 := (Set.Ioc_union_Ioi_eq_Ioi ht.le).symm
    have hdisj : Disjoint (Set.Ioc t 0) (Set.Ioi 0) := Set.Ioc_disjoint_Ioi_same
    have hIt := ht_int.mono_set Set.Ioi_subset_Ici_self
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hIt.mono_set Set.Ioc_subset_Ioi_self) (hIt.mono_set (Set.Ioi_subset_Ioi ht.le))]; abel

theorem continuous_lowModeFwdIntegral (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) {β : ℝ} (hβ : A.eig (N - 1) < β) {g : ℝ → H} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ s, ‖g s‖ ≤ M) :
    Continuous (lowModeFwdIntegral A σ N β g) := by
  have heq : lowModeFwdIntegral A σ N β g =
      fun t ↦ Real.exp (β * t) • expNegALow A σ N t (lowModeFwdIntegral A σ N β g 0) +
        lowModeBackIntegral A σ N β g t :=
    funext fun t ↦ lowModeFwdIntegral_eq_shift A hN hσ0 hβ hg_meas hg_bdd t
  rw [heq]
  exact (((continuous_const.mul continuous_id).rexp).smul
    (continuous_expNegALow_apply A σ N _)).add
    (continuous_lowModeBackIntegral A hN hσ0 β hg_meas hg_bdd)

/-- Weighted increment
$\Delta G_w(s, w) = w_{\beta, z}(s)(G(s, w_{\beta, z}(s)^{-1} w + u_{\mathrm{ref}}(s)) -
G(s, u_{\mathrm{ref}}(s)))$. -/
noncomputable def weightedDeltaDrift {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (s : ℝ) (w : FractionalPowerSpace A σ) : H :=
  lpWeight β z s • (conjDrift z F s ((lpWeight β z s)⁻¹ • w + u_ref s) - conjDrift z F s (u_ref s))

lemma weightedDeltaDrift_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (s : ℝ) (w : FractionalPowerSpace A σ) :
    weightedDeltaDrift β z F u_ref s w =
      lpWeight β z s •
        (conjDrift z F s ((lpWeight β z s)⁻¹ • w + u_ref s) - conjDrift z F s (u_ref s)) := by rfl

@[simp] theorem weightedDeltaDrift_zero {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (s : ℝ) :
    weightedDeltaDrift β z F u_ref s 0 = 0 := by simp [weightedDeltaDrift_def]

theorem norm_weightedDeltaDrift_sub_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (u_ref : ℝ → FractionalPowerSpace A σ) (s : ℝ)
    (w₁ w₂ : FractionalPowerSpace A σ) :
    ‖weightedDeltaDrift β z F u_ref s w₁ - weightedDeltaDrift β z F u_ref s w₂‖ ≤
      L * ‖w₁ - w₂‖ := by
  rw [weightedDeltaDrift_def, weightedDeltaDrift_def, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (lpWeight_pos β z s)]
  calc lpWeight β z s * ‖conjDrift z F s ((lpWeight β z s)⁻¹ • w₁ + u_ref s) -
          conjDrift z F s ((lpWeight β z s)⁻¹ • w₂ + u_ref s)‖
      ≤ lpWeight β z s * (L * ‖((lpWeight β z s)⁻¹ • w₁ + u_ref s) -
          ((lpWeight β z s)⁻¹ • w₂ + u_ref s)‖) :=
        mul_le_mul_of_nonneg_left ((hF.conjDrift z s).lipschitz _ _) (lpWeight_nonneg β z s)
    _ = L * ‖w₁ - w₂‖ := by
        rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (lpWeight_pos β z s))]
        have hs := lpWeight_ne_zero β z s; field_simp [hs]

/-- Forward clamped increment drift supported on $(0, +\infty)$. -/
noncomputable def fwdWeightedDeltaDrift {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (φ : FwdCurveSpace A σ) (s : ℝ) : H :=
  if 0 < s then weightedDeltaDrift β z F u_ref s (φ ⟨max s 0, le_max_right s 0⟩) else 0

lemma fwdWeightedDeltaDrift_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (φ : FwdCurveSpace A σ) (s : ℝ) :
    fwdWeightedDeltaDrift β z F u_ref φ s =
      if 0 < s then weightedDeltaDrift β z F u_ref s (φ ⟨max s 0, le_max_right s 0⟩) else 0 := by
    rfl

lemma fwdWeightedDeltaDrift_of_pos {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (φ : FwdCurveSpace A σ) {s : ℝ} (hs : 0 < s) :
    fwdWeightedDeltaDrift β z F u_ref φ s = weightedDeltaDrift β z F u_ref s (φ ⟨s, hs.le⟩) := by
  simp [fwdWeightedDeltaDrift, hs, max_eq_left hs.le]

lemma fwdWeightedDeltaDrift_of_nonpos {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ) (φ : FwdCurveSpace A σ) {s : ℝ} (hs : s ≤ 0) :
    fwdWeightedDeltaDrift β z F u_ref φ s = 0 := by
  simp [fwdWeightedDeltaDrift, not_lt.mpr hs]

theorem aestronglyMeasurable_fwdWeightedDeltaDrift {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    {u_ref : ℝ → FractionalPowerSpace A σ} (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (φ : FwdCurveSpace A σ) :
    AEStronglyMeasurable (fwdWeightedDeltaDrift β z F u_ref φ) volume := by
  have heq : fwdWeightedDeltaDrift β z F u_ref φ = Set.indicator (Set.Ioi 0) fun s ↦
      lpWeight β z s • (Real.exp (-z s) • F (Real.exp (z s) •
        ((lpWeight β z s)⁻¹ • φ ⟨max s 0, le_max_right s 0⟩ + u_ref (max s 0))) -
        Real.exp (-z s) • F (Real.exp (z s) • u_ref (max s 0))) := by
    ext s; by_cases hs : 0 < s
    · simp [fwdWeightedDeltaDrift, weightedDeltaDrift_def, conjDrift_def, hs, max_eq_left hs.le]
    · simp [fwdWeightedDeltaDrift, hs]
  rw [heq]; refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
  have hφ_c : Continuous (fun s : ℝ ↦ φ ⟨max s 0, le_max_right s 0⟩) :=
    φ.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)
  have hu_c : Continuous (fun s : ℝ ↦ u_ref (max s 0)) :=
    hu_cont.comp_continuous (continuous_id.max continuous_const) (fun s ↦ le_max_right s 0)
  have hw_c := continuous_lpWeight β hz; have hz_m := hz.aestronglyMeasurable
  have hexp_p := Real.continuous_exp.comp_aestronglyMeasurable hz_m
  have hexp_n := Real.continuous_exp.comp_aestronglyMeasurable hz_m.neg
  have hterm := hF.continuous.comp_aestronglyMeasurable
    (hexp_p.smul (((hw_c.inv₀ (lpWeight_ne_zero β z)).smul hφ_c).add hu_c).aestronglyMeasurable)
  exact hw_c.aestronglyMeasurable.smul ((hexp_n.smul hterm).sub
    (hexp_n.smul (hF.continuous.comp_aestronglyMeasurable (hexp_p.smul hu_c.aestronglyMeasurable))))

theorem norm_fwdWeightedDeltaDrift_sub_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (u_ref : ℝ → FractionalPowerSpace A σ)
    (φ₁ φ₂ : FwdCurveSpace A σ) (s : ℝ) :
    ‖fwdWeightedDeltaDrift β z F u_ref φ₁ s - fwdWeightedDeltaDrift β z F u_ref φ₂ s‖ ≤
      L * ‖φ₁ - φ₂‖ := by
  by_cases hs : 0 < s
  · rw [fwdWeightedDeltaDrift_of_pos β z F u_ref φ₁ hs,
      fwdWeightedDeltaDrift_of_pos β z F u_ref φ₂ hs]
    exact (norm_weightedDeltaDrift_sub_le hF β z u_ref s _ _).trans
      (mul_le_mul_of_nonneg_left ((φ₁ - φ₂).norm_coe_le_norm _) hF.L_pos.le)
  · rw [fwdWeightedDeltaDrift_of_nonpos β z F u_ref φ₁ (le_of_not_gt hs),
      fwdWeightedDeltaDrift_of_nonpos β z F u_ref φ₂ (le_of_not_gt hs), sub_self, norm_zero]
    exact mul_nonneg hF.L_pos.le (norm_nonneg _)

theorem norm_fwdWeightedDeltaDrift_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (u_ref : ℝ → FractionalPowerSpace A σ)
    (φ : FwdCurveSpace A σ) (s : ℝ) : ‖fwdWeightedDeltaDrift β z F u_ref φ s‖ ≤ L * ‖φ‖ := by
  have h0 : fwdWeightedDeltaDrift β z F u_ref 0 s = 0 := by
    by_cases hs : 0 < s <;> simp [fwdWeightedDeltaDrift, hs]
  simpa [h0] using norm_fwdWeightedDeltaDrift_sub_le hF β z u_ref φ 0 s

theorem norm_exp_mul_expNegAHigh_le (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ)
    {β : ℝ} (hβ : β < A.eig N) {t : ℝ} (ht : 0 ≤ t) (p : FractionalPowerSpace A σ) :
    ‖Real.exp (β * t) • expNegAHigh A σ N t p‖ ≤ ‖p‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (β * t) * ‖expNegAHigh A σ N t p‖
      ≤ Real.exp (β * t) * (Real.exp (-A.eig N * t) * ‖p‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (norm_expNegAHigh_le A σ N ht) (norm_nonneg _))) (Real.exp_nonneg _)
    _ = Real.exp ((β - A.eig N) * t) * ‖p‖ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hβ).le ht))
        (norm_nonneg _)
    _ = ‖p‖ := one_mul _

section FwdFixedParams
variable (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} {β : ℝ} {z : ℝ → ℝ}
  {u_ref : ℝ → FractionalPowerSpace A σ}

/-- Forward Lyapunov–Perron operator $\mathcal{P}(\cdot, z, p)$ on `FwdCurveSpace A σ` (`3-4.5`). -/
noncomputable def fwdOperator (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (p : FractionalPowerSpace A σ) (φ : FwdCurveSpace A σ) : FwdCurveSpace A σ :=
  have hg_m := aestronglyMeasurable_fwdWeightedDeltaDrift hF β hz hu_cont φ
  have hg_b := norm_fwdWeightedDeltaDrift_le hF β z u_ref φ
  have c1 : Continuous fun t : Set.Ici (0 : ℝ) ↦ Real.exp (β * t.1) • expNegAHigh A σ N t.1 p :=
    ((((continuous_const (y := β)).mul continuous_subtype_val).rexp).smul
      ((continuous_expNegAHigh_apply A σ N p).comp
        (continuous_real_toNNReal.comp continuous_subtype_val))).congr fun ⟨t, ht⟩ ↦ by
      change Real.exp (β * t) • expNegAHigh A σ N (Real.toNNReal t : ℝ) p =
        Real.exp (β * t) • expNegAHigh A σ N t p
      rw [Real.coe_toNNReal t ht]
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Ici (0 : ℝ) ↦ Real.exp (β * t.1) • expNegAHigh A σ N t.1 p +
      lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t.1 +
      highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t.1)
    ((c1.add ((continuous_lowModeFwdIntegral A hN hF.σ_nonneg hβ.1 hg_m hg_b).comp
      continuous_subtype_val)).add ((continuous_highModeIntegral A N hF.σ_nonneg hF.σ_lt_one hβ.2
      hg_m hg_b).comp continuous_subtype_val))
    (‖p‖ + lpContractionConst A σ L N β * ‖φ‖)
    (fun ⟨t, ht⟩ ↦ by
      have h1 := norm_exp_mul_expNegAHigh_le A N hβ.2 ht p
      have h2 := norm_lowModeFwdIntegral_le A hN hF.σ_nonneg hβ.1 hg_m hg_b t
      have h3 := norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b t
      have hsum : (L * ‖φ‖) * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
          (L * ‖φ‖) * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
            (A.eig N) ^ σ / (A.eig N - β)) = lpContractionConst A σ L N β * ‖φ‖ := by
        rw [lpContractionConst_def]; ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by linarith)))

@[simp] theorem fwdOperator_apply (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (p : FractionalPowerSpace A σ) (φ : FwdCurveSpace A σ) (t : Set.Ici (0 : ℝ)) :
    fwdOperator A hN hF hz hu_cont hβ p φ t =
      Real.exp (β * t.1) • expNegAHigh A σ N t.1 p +
      lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t.1 +
      highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t.1 := by rfl

theorem dist_fwdOperator_le (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (p₁ p₂ : FractionalPowerSpace A σ) (φ₁ φ₂ : FwdCurveSpace A σ) :
    dist (fwdOperator A hN hF hz hu_cont hβ p₁ φ₁) (fwdOperator A hN hF hz hu_cont hβ p₂ φ₂) ≤
      ‖p₁ - p₂‖ + lpContractionConst A σ L N β * dist φ₁ φ₂ := by
  have hC_nn : 0 ≤ ‖p₁ - p₂‖ + lpContractionConst A σ L N β * dist φ₁ φ₂ :=
    add_nonneg (norm_nonneg _)
      (mul_nonneg (lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ) dist_nonneg)
  rw [dist_eq_norm, BoundedContinuousFunction.norm_le hC_nn]; intro ⟨t, ht⟩
  let dg : ℝ → H := fwdWeightedDeltaDrift β z F u_ref φ₁ - fwdWeightedDeltaDrift β z F u_ref φ₂
  have hm1 := aestronglyMeasurable_fwdWeightedDeltaDrift hF β hz hu_cont φ₁
  have hm2 := aestronglyMeasurable_fwdWeightedDeltaDrift hF β hz hu_cont φ₂
  have hb1 := norm_fwdWeightedDeltaDrift_le hF β z u_ref φ₁
  have hb2 := norm_fwdWeightedDeltaDrift_le hF β z u_ref φ₂
  have hdg_m := hm1.sub hm2
  have hdg_b : ∀ s, ‖dg s‖ ≤ L * ‖φ₁ - φ₂‖ := norm_fwdWeightedDeltaDrift_sub_le hF β z u_ref φ₁ φ₂
  have hlow_sub : lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ₁) t -
      lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ₂) t =
      lowModeFwdIntegral A σ N β dg t := by
    rw [lowModeFwdIntegral_def, lowModeFwdIntegral_def, lowModeFwdIntegral_def, neg_sub_neg,
      ← neg_sub, ← integral_sub (integrableOn_lowIntegrand_Ici A hN hF.σ_nonneg hβ.1 t hm1 hb1)
        (integrableOn_lowIntegrand_Ici A hN hF.σ_nonneg hβ.1 t hm2 hb2)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by simp [dg, smul_sub]
  have hhigh_sub : highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ₁) t -
      highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ₂) t =
      highModeIntegral A σ N β dg t := by
    rw [highModeIntegral_def, highModeIntegral_def, highModeIntegral_def, ← integral_sub
      (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hm1 hb1)
      (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hm2 hb2)]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [dg, smul_sub]
  have hdiff : (fwdOperator A hN hF hz hu_cont hβ p₁ φ₁ -
      fwdOperator A hN hF hz hu_cont hβ p₂ φ₂) ⟨t, ht⟩ =
      Real.exp (β * t) • expNegAHigh A σ N t (p₁ - p₂) +
      lowModeFwdIntegral A σ N β dg t + highModeIntegral A σ N β dg t := by
    simp only [sub_apply, fwdOperator_apply, ← hlow_sub, ← hhigh_sub, map_sub, smul_sub]; abel
  rw [hdiff, dist_eq_norm]
  have h1 := norm_exp_mul_expNegAHigh_le A N hβ.2 ht (p₁ - p₂)
  have h2 := norm_lowModeFwdIntegral_le A hN hF.σ_nonneg hβ.1 hdg_m hdg_b t
  have h3 := norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hdg_m hdg_b t
  have hsum : (L * ‖φ₁ - φ₂‖) * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
      (L * ‖φ₁ - φ₂‖) * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β)) = lpContractionConst A σ L N β * ‖φ₁ - φ₂‖ := by
    rw [lpContractionConst_def]; ring
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by linarith))

theorem contractingWith_fwdOperator (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (p : FractionalPowerSpace A σ) :
    ContractingWith ⟨lpContractionConst A σ L N β,
        lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ⟩
      (fwdOperator A hN hF hz hu_cont hβ p) :=
  ⟨by exact_mod_cast hcontr, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ by
    have h := dist_fwdOperator_le A hN hF hz hu_cont hβ p p φ₁ φ₂
    simp only [sub_self, norm_zero, zero_add] at h; exact h⟩

/-- Unique fixed point $\bar{y}(\cdot, p) \in \mathcal{C}_\beta^+$ of `fwdOperator`. -/
noncomputable def fwdFixedPointWeighted (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (p : FractionalPowerSpace A σ) : FwdCurveSpace A σ :=
  (contractingWith_fwdOperator A hN hF hz hu_cont hβ hcontr p).fixedPoint _

theorem fwdFixedPointWeighted_isFixedPt (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (p : FractionalPowerSpace A σ) :
    fwdOperator A hN hF hz hu_cont hβ p
      (fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p) =
    fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p :=
  (contractingWith_fwdOperator A hN hF hz hu_cont hβ hcontr p).fixedPoint_isFixedPt

theorem fwdFixedPointWeighted_unique (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (p : FractionalPowerSpace A σ) {φ : FwdCurveSpace A σ}
    (hφ : fwdOperator A hN hF hz hu_cont hβ p φ = φ) :
    φ = fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p :=
  (contractingWith_fwdOperator A hN hF hz hu_cont hβ hcontr p).fixedPoint_unique hφ

/-- Eq. `(3-4.6)`: norm bound `‖ȳ‖_{C_β^+} ≤ (1 - μ')⁻¹ ‖p‖_σ`. -/
theorem norm_fwdFixedPointWeighted_le {μ' : ℝ} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (hle : lpContractionConst A σ L N β ≤ μ') (hμ'1 : μ' < 1)
    (p : FractionalPowerSpace A σ) :
    ‖fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p‖ ≤ (1 - μ')⁻¹ * ‖p‖ := by
  set φ := fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p
  have hfp := fwdFixedPointWeighted_isFixedPt A hN hF hz hu_cont hβ hcontr p
  have h0 : fwdOperator A hN hF hz hu_cont hβ 0 0 = 0 := by
    ext ⟨t, _⟩ : 1
    have hdg0 : fwdWeightedDeltaDrift β z F u_ref 0 = 0 := by
      ext s; by_cases hs : 0 < s <;> simp [fwdWeightedDeltaDrift, hs]
    simp [fwdOperator_apply, hdg0, lowModeFwdIntegral_def, highModeIntegral_def]
  have hdist : ‖φ‖ ≤ ‖p‖ + lpContractionConst A σ L N β * ‖φ‖ := by
    have h := dist_fwdOperator_le A hN hF hz hu_cont hβ p 0 φ 0
    rw [hfp, h0, dist_zero_right, sub_zero] at h; exact h
  have h1 : (1 - μ') * ‖φ‖ ≤ ‖p‖ := by nlinarith [mul_le_mul_of_nonneg_right hle (norm_nonneg φ)]
  have hpos : 0 < 1 - μ' := sub_pos.mpr hμ'1
  calc ‖φ‖ = (1 - μ')⁻¹ * ((1 - μ') * ‖φ‖) := by field_simp [hpos.ne']
    _ ≤ (1 - μ')⁻¹ * ‖p‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)

/-- Mild-solution bridge: if $u_{\mathrm{ref}}$ is a forward mild solution on $[0, +\infty)$
starting at $x$ and $\varphi$ is a fixed point of `fwdOperator` at $p$, then
$t \mapsto \mathrm{fromWeightedFwd}\,\beta\,z\,\varphi\,t + u_{\mathrm{ref}}(t)$ satisfies the
forward mild integral equation on $[0, +\infty)$ starting at $\varphi(0) + x$. -/
theorem fwdFixedPoint_add_isMildSol (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (p : FractionalPowerSpace A σ)
    (hu_mild : ∀ t ≥ 0, u_ref t =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t (u_ref 0) +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s) (conjDrift z F s (u_ref s)))
    (hu_int : ∀ t ≥ 0, IntervalIntegrable
      (fun s ↦ Real.exp (∫ r in s..t, z r) • expNegAFromH A σ (t - s) (conjDrift z F s (u_ref s)))
      volume 0 t) :
    ∀ t ≥ 0,
      fromWeightedFwd β z (fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p) t + u_ref t =
        Real.exp (∫ r in (0 : ℝ)..t, z r) •
          expNegAOnFrac A σ t
            (fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p ⟨0, le_rfl⟩ + u_ref 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
          expNegAFromH A σ (t - s) (conjDrift z F s
            (fromWeightedFwd β z (fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p) s +
              u_ref s)) := by
  set φ := fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr p
  have hfp := fwdFixedPointWeighted_isFixedPt A hN hF hz hu_cont hβ hcontr p
  have hg_m := aestronglyMeasurable_fwdWeightedDeltaDrift hF β hz hu_cont φ
  have hg_b := norm_fwdWeightedDeltaDrift_le hF β z u_ref φ
  intro t ht
  have hφt := DFunLike.congr_fun hfp ⟨t, ht⟩
  have hφ0 := DFunLike.congr_fun hfp ⟨0, le_rfl⟩
  have hhigh0 : highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) 0 = 0 := by
    rw [highModeIntegral_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [fwdWeightedDeltaDrift_of_nonpos β z F u_ref φ hs, map_zero, smul_zero]
  have hφ0_eq : φ ⟨0, le_rfl⟩ = projQ A σ N p +
      lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) 0 := by
    rw [← hφ0, fwdOperator_apply, hhigh0]
    dsimp only [φ]
    simp
  have hφt_shift : φ ⟨t, ht⟩ = Real.exp (β * t) • expNegAOnFrac A σ t (φ ⟨0, le_rfl⟩) +
      lowModeBackIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t +
      highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t := by
    rw [← hφt, fwdOperator_apply,
      lowModeFwdIntegral_eq_shift A hN hF.σ_nonneg hβ.1 hg_m hg_b t,
      hφ0_eq, map_add, expNegAOnFrac_projQ, smul_add]
    have hlow0 : expNegAOnFrac A σ t (lowModeFwdIntegral A σ N β
        (fwdWeightedDeltaDrift β z F u_ref φ) 0) =
        expNegALow A σ N t (lowModeFwdIntegral A σ N β
          (fwdWeightedDeltaDrift β z F u_ref φ) 0) := by
      have hP0 : projP A σ N (lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) 0) =
          lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) 0 := by
        rw [lowModeFwdIntegral_def, map_neg,
          ← (projP A σ N).integral_comp_comm
            (integrableOn_lowIntegrand_Ici A hN hF.σ_nonneg hβ.1 0 hg_m hg_b)]
        congr 1; exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by simp
      conv_lhs => rw [← hP0]
      rw [expNegAOnFrac_projP A σ N ht]
    rw [hlow0]; abel
  have hy_eq : fromWeightedFwd β z φ t =
      Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegAOnFrac A σ t (φ ⟨0, le_rfl⟩) +
      ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
        expNegAFromH A σ (t - s)
          (conjDrift z F s (fromWeightedFwd β z φ s + u_ref s) - conjDrift z F s (u_ref s)) := by
    rw [fromWeightedFwd_of_nonneg β z φ ht, hφt_shift, smul_add, smul_add, add_assoc]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [smul_smul, lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring
    · have hlow_int := intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β t hg_m hg_b 0 t
      have hhigh_int :=
        (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg_m hg_b).mono_set
          (Set.Ioc_subset_Iic_self (a := (0 : ℝ)))
      have hhigh_eq : highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ) t =
          ∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) •
            expNegAHighFromH A σ N (t - s) (fwdWeightedDeltaDrift β z F u_ref φ s) := by
        rw [highModeIntegral_def, intervalIntegral.integral_of_le ht,
          ← Set.Iic_union_Ioc_eq_Iic ht,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            ((integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg_m hg_b).mono_set
              (Set.Iic_subset_Iic.mpr ht)) hhigh_int]
        have hzero : ∫ s in Set.Iic (0 : ℝ), Real.exp (β * (t - s)) •
            expNegAHighFromH A σ N (t - s) (fwdWeightedDeltaDrift β z F u_ref φ s) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            rw [fwdWeightedDeltaDrift_of_nonpos β z F u_ref φ hs, map_zero, smul_zero]
        rw [hzero, zero_add]
      rw [hhigh_eq, lowModeBackIntegral_def, ← smul_add,
        ← intervalIntegral.integral_add hlow_int
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hhigh_int),
        ← intervalIntegral.integral_smul, intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hio : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 t → s < t := by
        rw [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦ hs.2
      filter_upwards [hio] with s hs hs_mem
      have hs0 : 0 < s := hs_mem.1
      have hts : 0 < t - s := sub_pos.mpr (hs hs_mem)
      rw [← smul_add, ← expNegAFromH_eq_low_add_high A σ N hts,
        fwdWeightedDeltaDrift_of_pos β z F u_ref φ hs0, weightedDeltaDrift_def,
        map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz s t,
        fromWeightedFwd_of_nonneg β z φ hs0.le]
  have hdelta_int : IntervalIntegrable (fun s ↦ Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDrift z F s (fromWeightedFwd β z φ s + u_ref s) -
        conjDrift z F s (u_ref s))) volume 0 t := by
    have hlow_i := intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β t hg_m hg_b 0 t
    have hhigh_i := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg_m hg_b).mono_set
        Set.Ioc_subset_Iic_self)
    refine ((hlow_i.add hhigh_i).smul (lpWeight β z t)⁻¹).congr_ae ?_
    rw [Set.uIoc_of_le ht, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [Pi.smul_apply, Pi.add_apply]
    rw [← smul_add, ← expNegAFromH_eq_low_add_high A σ N (sub_pos.mpr hs.2),
      fwdWeightedDeltaDrift_of_pos β z F u_ref φ hs.1, weightedDeltaDrift_def,
      map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β hz s t,
      fromWeightedFwd_of_nonneg β z φ hs.1.le]
  rw [hy_eq, hu_mild t ht, map_add, smul_add, add_add_add_comm,
    ← intervalIntegral.integral_add hdelta_int (hu_int t ht)]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← smul_add, ← map_add, sub_add_cancel]

end FwdFixedParams

end ForwardLyapunovPerron

end Papers.arxiv_2511_18461
