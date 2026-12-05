module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BishopPhelps
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily
public import Papers.arxiv_2505_17851.StructuralResults

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Exponential-Family Zero-Probability Boundaries and Nonempty-Interior Realizations

This module formalizes Remarks 5 and 6 of Section III (`arXiv:2505.17851v1`) under standard Lean
axioms:

1. **Exponential-family zero-probability boundary condition** (Remark 5):
   - On any compact subset `Θ ⊆ expFamilyDomain μ h T`, the normalizing constant weighted
     exponential moment `z ↦ ∫ c(θ) exp(θ z) dπ⁺(θ) - c ∫ c(θ) exp(θ z) dπ⁻(θ)` is entire
     real-analytic (`AnalyticOnNhd`) and non-identically-zero whenever `π⁺ ⟂ₘ π⁻` are probability
     measures (`expFamily_genBayesBoundary_inter_pos_null`), using Weierstrass polynomial
     approximation, Tietze extension, and signed Riesz–Markov injectivity.
   - Consequently, if the sufficient statistic `T` is atomless under `μ`, every generalized Bayes
     boundary `genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c` has
     `obsMeasure`-measure zero (`expFamily_obsMeasure_genBayesBoundary_eq_zero`), and `μ`-measure
     zero whenever `0 < h y` `μ`-a.e. (`expFamily_genBayesBoundary_eq_zero`).
2. **Nonempty interior and finite parameter spaces** (Remark 6):
   - Every frontier point of a closed convex set `ℱ ⊆ C(Θ, ℝ)` with nonempty interior is a
     signed-measure support point (`isSupportPointSignedMeasure_frontier_of_nonempty_interior`).
   - Every frontier point of `powerSetContinuous μ f` is either `0` (`alwaysAcceptRule`) or
     realized by a generalized Bayes rule
     (`frontier_powerSetContinuous_realized_by_genBayesRule`), every interior point is a convex
     combination of two generalized Bayes rules
     (`interior_powerSetContinuous_realized_by_convexComb_two_genBayes`), and hence every point of
     `powerSetContinuous μ f` is either `0` or a convex combination of at most two generalized
     Bayes rules whenever `interior (powerSetContinuous μ f)` is nonempty
     (`realized_by_convexComb_two_genBayes_of_nonempty_interior`) or `Θ` is finite
     (`realized_by_convexComb_two_genBayes_of_finite`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{def:zero_prob}`, lines 260–262 (Remark 5) — `expFamily_genBayesBoundary_inter_pos_null`,
  `expFamily_obsMeasure_genBayesBoundary_eq_zero`, `expFamily_genBayesBoundary_eq_zero`
- lines 265–267 (Remark 6) — `isSupportPointSignedMeasure_frontier_of_nonempty_interior`,
  `frontier_powerSetContinuous_realized_by_genBayesRule`,
  `interior_powerSetContinuous_realized_by_convexComb_two_genBayes`,
  `realized_by_convexComb_two_genBayes_of_nonempty_interior`,
  `realized_by_convexComb_two_genBayes_of_finite`
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Polynomial

/-! ### 1. Exponential-Family Zero-Probability Boundary Condition -/

private lemma compact_weighted_measure_isFinite {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (π : Measure Θ) [IsFiniteMeasure π] :
    IsFiniteMeasure (π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)) := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  have hc_cont : Continuous (fun θ : Θ ↦ expFamilyNormConst μ h T θ) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_expFamilyNormConst hh_nonneg hh_pos hΘ_compact hΘ_sub)
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · refine ⟨?_⟩
    have : IsEmpty ({x : ℝ // x ∈ (∅ : Set ℝ)}) := ⟨fun x ↦ x.2⟩
    simp
  · obtain ⟨θmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn
      ⟨⟨hΘ_ne.some, hΘ_ne.some_mem⟩, mem_univ _⟩ hc_cont.continuousOn
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : (∫⁻ θ : Θ, ENNReal.ofReal (expFamilyNormConst μ h T θ) ∂π) ≤
        ∫⁻ _ : Θ, ENNReal.ofReal (expFamilyNormConst μ h T θmax) ∂π :=
      lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (hmax (mem_univ θ))
    have hrhs : (∫⁻ _ : Θ, ENNReal.ofReal (expFamilyNormConst μ h T θmax) ∂π) < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top π univ)
    exact hle.trans_lt hrhs

private lemma compact_weighted_mgf_eq {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (π : Measure Θ) (z : ℝ) :
    mgf (Subtype.val : Θ → ℝ)
        (π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)) z =
      ∫ θ : Θ, expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * z) ∂π := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  have hc_cont : Continuous (fun θ : Θ ↦ expFamilyNormConst μ h T θ) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_expFamilyNormConst hh_nonneg hh_pos hΘ_compact hΘ_sub)
  have hc_nn : ∀ θ : Θ, 0 ≤ expFamilyNormConst μ h T θ := fun θ ↦
    (expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub θ.2)).le
  rw [mgf, integral_withDensity_eq_integral_toReal_smul
    hc_cont.measurable.ennreal_ofReal (ae_of_all π fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hc_nn θ), smul_eq_mul, mul_comm z (θ : ℝ)]

private lemma compact_weighted_integrableExpSet_eq_univ {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (π : Measure Θ) [IsFiniteMeasure π] :
    integrableExpSet (Subtype.val : Θ → ℝ)
        (π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)) = univ := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  have : IsFiniteMeasure
      (π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)) :=
    compact_weighted_measure_isFinite hh_nonneg hh_pos hΘ_compact hΘ_sub π
  ext z
  simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
  have hcont : Continuous (fun θ : Θ ↦ Real.exp (z * (θ : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)

private lemma compact_weighted_moment_eq {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (π : Measure Θ) [IsFiniteMeasure π] (n : ℕ) :
    ∫ θ : Θ, (θ : ℝ) ^ n ∂(π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)) =
      iteratedDeriv n (mgf (Subtype.val : Θ → ℝ)
        (π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ))) 0 := by
  have hdom := compact_weighted_integrableExpSet_eq_univ hh_nonneg hh_pos hΘ_compact hΘ_sub π
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (Subtype.val : Θ → ℝ)
      (π.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ))) := by
    rw [hdom, interior_univ]; exact mem_univ 0
  rw [iteratedDeriv_mgf_zero h0 n]
  rfl

private lemma compact_weighted_integral_pos {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (π : Measure Θ) [IsProbabilityMeasure π] :
    0 < ∫ θ : Θ, expFamilyNormConst μ h T θ ∂π := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  have hc_cont : Continuous (fun θ : Θ ↦ expFamilyNormConst μ h T θ) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_expFamilyNormConst hh_nonneg hh_pos hΘ_compact hΘ_sub)
  have hc_int : Integrable (fun θ : Θ ↦ expFamilyNormConst μ h T θ) π :=
    integrableOn_univ.mp (hc_cont.continuousOn.integrableOn_compact isCompact_univ)
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun θ ↦
      (expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub θ.2)).le) hc_int]
  have hsupp : Function.support (fun θ : Θ ↦ expFamilyNormConst μ h T θ) = univ := by
    ext θ
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub θ.2)).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- On a compact parameter set `Θ ⊆ expFamilyDomain μ h T`, the set where a generalized Bayes
boundary `genBayesBoundary` intersects `{y | 0 < h y}` has `μ`-measure zero whenever the
sufficient statistic `T` is atomless and `πPos ⟂ₘ πNeg` are probability measures. -/
theorem expFamily_genBayesBoundary_inter_pos_null {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (hT_atomless : ∀ z : ℝ, μ {y | T y = z} = 0)
    (πPos πNeg : Measure Θ) [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
    (hsing : πPos ⟂ₘ πNeg) (c : ℝ) :
    μ (genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ∩
      {y | 0 < h y}) = 0 := by
  have : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_compact
  let νPos : Measure Θ := πPos.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)
  let νNeg : Measure Θ := πNeg.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ)
  have hνPos_fin : IsFiniteMeasure νPos :=
    compact_weighted_measure_isFinite hh_nonneg hh_pos hΘ_compact hΘ_sub πPos
  have hνNeg_fin : IsFiniteMeasure νNeg :=
    compact_weighted_measure_isFinite hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg
  let MPos : ℝ → ℝ := mgf (Subtype.val : Θ → ℝ) νPos
  let MNeg : ℝ → ℝ := mgf (Subtype.val : Θ → ℝ) νNeg
  let G : ℝ → ℝ := fun z ↦ MPos z - c * MNeg z
  have hdomPos : integrableExpSet (Subtype.val : Θ → ℝ) νPos = univ :=
    compact_weighted_integrableExpSet_eq_univ hh_nonneg hh_pos hΘ_compact hΘ_sub πPos
  have hdomNeg : integrableExpSet (Subtype.val : Θ → ℝ) νNeg = univ :=
    compact_weighted_integrableExpSet_eq_univ hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg
  have hMPos_an : AnalyticOnNhd ℝ MPos univ := by
    have h := analyticOnNhd_mgf (X := (Subtype.val : Θ → ℝ)) (μ := νPos)
    rwa [hdomPos, interior_univ] at h
  have hMNeg_an : AnalyticOnNhd ℝ MNeg univ := by
    have h := analyticOnNhd_mgf (X := (Subtype.val : Θ → ℝ)) (μ := νNeg)
    rwa [hdomNeg, interior_univ] at h
  have hG_an : AnalyticOnNhd ℝ G univ := hMPos_an.sub (analyticOnNhd_const.mul hMNeg_an)
  have hG_ne : ∃ z₀ : ℝ, z₀ ∈ (univ : Set ℝ) ∧ G z₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hG_eq0 : ∀ z : ℝ, G z = 0 := fun z ↦ hzero z (mem_univ z)
    have hM_eq : MPos = fun z ↦ c * MNeg z := by
      ext z; exact sub_eq_zero.mp (hG_eq0 z)
    have hc_pos : 0 < c := by
      have h0 : MPos 0 = c * MNeg 0 := congrFun hM_eq 0
      have hPos0 : 0 < MPos 0 := by
        dsimp only [MPos, νPos]
        rw [compact_weighted_mgf_eq hh_nonneg hh_pos hΘ_compact hΘ_sub πPos 0]
        simpa using compact_weighted_integral_pos hh_nonneg hh_pos hΘ_compact hΘ_sub πPos
      have hNeg0 : 0 < MNeg 0 := by
        dsimp only [MNeg, νNeg]
        rw [compact_weighted_mgf_eq hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg 0]
        simpa using compact_weighted_integral_pos hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg
      nlinarith
    have hmom_eq : ∀ n : ℕ, ∫ θ : Θ, (θ : ℝ) ^ n ∂νPos = c * ∫ θ : Θ, (θ : ℝ) ^ n ∂νNeg := by
      intro n
      rw [compact_weighted_moment_eq hh_nonneg hh_pos hΘ_compact hΘ_sub πPos n,
        compact_weighted_moment_eq hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg n]
      change iteratedDeriv n MPos 0 = c * iteratedDeriv n MNeg 0
      rw [hM_eq, iteratedDeriv_const_mul_field]
    have hpoly_eq : ∀ p : ℝ[X],
        ∫ θ : Θ, p.eval (θ : ℝ) ∂νPos = c * ∫ θ : Θ, p.eval (θ : ℝ) ∂νNeg := by
      intro p
      have heval : ∀ (ρ : Measure Θ) [IsFiniteMeasure ρ],
          ∫ θ : Θ, p.eval (θ : ℝ) ∂ρ =
            ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ θ : Θ, (θ : ℝ) ^ i ∂ρ := by
        intro ρ _
        have hfun : (fun θ : Θ ↦ p.eval (θ : ℝ)) =
            fun θ : Θ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (θ : ℝ) ^ i := by
          ext θ; rw [Polynomial.eval_eq_sum_range]
        rw [hfun, integral_finsetSum]
        · refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        · intro i _
          have hcont : Continuous (fun θ : Θ ↦ p.coeff i * (θ : ℝ) ^ i) :=
            continuous_const.mul (continuous_subtype_val.pow i)
          exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
      rw [heval νPos, heval νNeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmom_eq i]; ring
    have hcont_eq : ∀ g : C(Θ, ℝ), ∫ θ : Θ, g θ ∂νPos = c * ∫ θ : Θ, g θ ∂νNeg := by
      intro g
      obtain ⟨Gext, hGext⟩ := g.exists_restrict_eq hΘ_compact.isClosed
      have hΘ_ne : Θ.Nonempty := by
        have huniv : (univ : Set Θ).Nonempty := Measure.nonempty_of_neZero πPos |>.some |>
          fun x ↦ ⟨x, mem_univ x⟩
        exact ⟨huniv.some.1, huniv.some.2⟩
      set a : ℝ := sInf Θ
      set b : ℝ := sSup Θ
      have hΘ_sub_Icc : Θ ⊆ Icc a b := fun θ hθ ↦
        ⟨csInf_le hΘ_compact.bddBelow hθ, le_csSup hΘ_compact.bddAbove hθ⟩
      have hdiff_zero : |∫ θ : Θ, g θ ∂νPos - c * ∫ θ : Θ, g θ ∂νNeg| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
        rw [zero_add]
        set K : ℝ := νPos.real univ + c * νNeg.real univ + 1
        have hK_pos : 0 < K := by
          have : 0 ≤ νPos.real univ := measureReal_nonneg
          have : 0 ≤ νNeg.real univ := measureReal_nonneg
          nlinarith
        obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b Gext
          Gext.continuous.continuousOn (ε / K) (div_pos hε hK_pos)
        have hg_int_pos : Integrable (fun θ : Θ ↦ g θ) νPos :=
          integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ)
        have hg_int_neg : Integrable (fun θ : Θ ↦ g θ) νNeg :=
          integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ)
        have hp_int_pos : Integrable (fun θ : Θ ↦ p.eval (θ : ℝ)) νPos :=
          integrableOn_univ.mp
            (((p.continuous.comp continuous_subtype_val).continuousOn).integrableOn_compact
              isCompact_univ)
        have hp_int_neg : Integrable (fun θ : Θ ↦ p.eval (θ : ℝ)) νNeg :=
          integrableOn_univ.mp
            (((p.continuous.comp continuous_subtype_val).continuousOn).integrableOn_compact
              isCompact_univ)
        have hp_bd : ∀ θ : Θ, |g θ - p.eval (θ : ℝ)| ≤ ε / K := fun θ ↦ by
          have h1 := hp (θ : ℝ) (hΘ_sub_Icc θ.2)
          have h2 : Gext (θ : ℝ) = g θ := DFunLike.congr_fun hGext θ
          rw [h2, abs_sub_comm] at h1
          exact h1.le
        have hpos_bd : |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νPos| ≤ (ε / K) * νPos.real univ := by
          calc |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νPos|
            _ ≤ ∫ θ : Θ, |g θ - p.eval (θ : ℝ)| ∂νPos := abs_integral_le_integral_abs
            _ ≤ ∫ _ : Θ, (ε / K) ∂νPos :=
                integral_mono (hg_int_pos.sub hp_int_pos).abs (integrable_const _) hp_bd
            _ = (ε / K) * νPos.real univ := by
                rw [integral_const, smul_eq_mul, mul_comm]
        have hneg_bd : |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νNeg| ≤ (ε / K) * νNeg.real univ := by
          calc |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νNeg|
            _ ≤ ∫ θ : Θ, |g θ - p.eval (θ : ℝ)| ∂νNeg := abs_integral_le_integral_abs
            _ ≤ ∫ _ : Θ, (ε / K) ∂νNeg :=
                integral_mono (hg_int_neg.sub hp_int_neg).abs (integrable_const _) hp_bd
            _ = (ε / K) * νNeg.real univ := by
                rw [integral_const, smul_eq_mul, mul_comm]
        have hdiff_id : ∫ θ : Θ, g θ ∂νPos - c * ∫ θ : Θ, g θ ∂νNeg =
            (∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νPos) -
              c * ∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νNeg := by
          rw [integral_sub hg_int_pos hp_int_pos, integral_sub hg_int_neg hp_int_neg, hpoly_eq p]
          ring
        calc |∫ θ : Θ, g θ ∂νPos - c * ∫ θ : Θ, g θ ∂νNeg|
          _ ≤ |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νPos| +
                |c * ∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νNeg| := by
              rw [hdiff_id]; exact abs_sub _ _
          _ = |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νPos| +
                c * |∫ θ : Θ, (g θ - p.eval (θ : ℝ)) ∂νNeg| := by
              rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ (ε / K) * νPos.real univ + c * ((ε / K) * νNeg.real univ) :=
              add_le_add hpos_bd (mul_le_mul_of_nonneg_left hneg_bd hc_pos.le)
          _ = (ε / K) * (νPos.real univ + c * νNeg.real univ) := by ring
          _ ≤ (ε / K) * K := by
              refine mul_le_mul_of_nonneg_left (by linarith) (div_pos hε hK_pos).le
          _ = ε := div_mul_cancel₀ ε hK_pos.ne'
      exact sub_eq_zero.mp (abs_eq_zero.mp hdiff_zero)
    let νNeg' : Measure Θ := ENNReal.ofReal c • νNeg
    have hνNeg'_fin : IsFiniteMeasure νNeg' :=
      ⟨by rw [show νNeg' = ENNReal.ofReal c • νNeg from rfl, smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top νNeg univ)⟩
    let m₁ : RadonSignedMeasure Θ := RadonSignedMeasure.ofMeasure νPos
    let m₂ : RadonSignedMeasure Θ := RadonSignedMeasure.ofMeasure νNeg'
    have hm_dual : (signedRieszMarkovEquiv (K := Θ)).symm m₁ =
        (signedRieszMarkovEquiv (K := Θ)).symm m₂ := by
      ext g
      rw [signedRieszMarkovEquiv_symm_ofMeasure, signedRieszMarkovEquiv_symm_ofMeasure,
        hcont_eq g]
      simp [νNeg', integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
    have hm_eq : m₁ = m₂ := (signedRieszMarkovEquiv (K := Θ)).symm.injective hm_dual
    have hν_eq : νPos = νNeg' := by
      ext s hs
      have hreal : νPos.real s = νNeg'.real s := by
        have h1 := congrArg (fun m : RadonSignedMeasure Θ ↦ m s) hm_eq
        simpa [m₁, m₂, RadonSignedMeasure.ofMeasure_apply hs] using h1
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top νPos s) (measure_ne_top νNeg' s)] at hreal
    obtain ⟨S, hS_meas, hS_pos, hS_neg⟩ := hsing
    have hνPos_S : νPos S = 0 := withDensity_absolutelyContinuous πPos _ hS_pos
    have hνNeg'_S : νNeg' S = 0 := hν_eq ▸ hνPos_S
    have hc_ne : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_pos.mpr hc_pos |>.ne'
    have hνNeg_S : νNeg S = 0 := by
      have hmul : ENNReal.ofReal c * νNeg S = 0 := by
        simpa [νNeg', smul_apply, smul_eq_mul] using hνNeg'_S
      exact (mul_eq_zero.mp hmul).resolve_left hc_ne
    have hνNeg_Sc : νNeg Sᶜ = 0 := withDensity_absolutelyContinuous πNeg _ hS_neg
    have hνNeg_univ : νNeg univ = 0 := by
      rw [← union_compl_self S]
      exact measure_union_null hνNeg_S hνNeg_Sc
    have hNeg_int0 : ∫ θ : Θ, expFamilyNormConst μ h T θ ∂πNeg = 0 := by
      have h1 : ∫ _ : Θ, (1 : ℝ) ∂νNeg = 0 := by
        rw [integral_const, smul_eq_mul, measureReal_def, hνNeg_univ, ENNReal.toReal_zero,
          zero_mul]
      have hcont_c : Continuous (fun θ : Θ ↦ expFamilyNormConst μ h T θ) :=
        continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_expFamilyNormConst hh_nonneg hh_pos hΘ_compact hΘ_sub)
      have hc_nn : ∀ θ : Θ, 0 ≤ expFamilyNormConst μ h T θ := fun θ ↦
        (expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub θ.2)).le
      rw [show νNeg =
          πNeg.withDensity fun θ ↦ ENNReal.ofReal (expFamilyNormConst μ h T θ) from rfl,
        integral_withDensity_eq_integral_toReal_smul hcont_c.measurable.ennreal_ofReal
          (ae_of_all πNeg fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      have h2 : ∫ θ : Θ, (ENNReal.ofReal (expFamilyNormConst μ h T θ)).toReal • (1 : ℝ) ∂πNeg =
          ∫ θ : Θ, expFamilyNormConst μ h T θ ∂πNeg :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (hc_nn θ), smul_eq_mul, mul_one])
      exact h2.symm.trans h1
    linarith [compact_weighted_integral_pos hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg]
  have hctbl : {z : ℝ | G z = 0}.Countable := by
    have h := hG_an.countable_setOf_eq_zero isPreconnected_univ hG_ne
    simpa using h
  have hsub : genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ∩
      {y | 0 < h y} ⊆ ⋃ z ∈ {z : ℝ | G z = 0}, {y | T y = z} := by
    rintro y ⟨hy_bd, hy_h⟩
    rw [mem_genBayesBoundary_iff] at hy_bd
    have heq_pos : (∫ θ : Θ, expFamilyDensity μ h T θ y ∂πPos) =
        h y * ∫ θ : Θ, expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * T y) ∂πPos := by
      have hfun : (fun θ : Θ ↦ expFamilyDensity μ h T θ y) =
          fun θ : Θ ↦ h y * (expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * T y)) := by
        ext θ; rw [expFamilyDensity_apply]; ring
      rw [hfun, integral_const_mul]
    have heq_neg : (∫ θ : Θ, expFamilyDensity μ h T θ y ∂πNeg) =
        h y * ∫ θ : Θ, expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * T y) ∂πNeg := by
      have hfun : (fun θ : Θ ↦ expFamilyDensity μ h T θ y) =
          fun θ : Θ ↦ h y * (expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * T y)) := by
        ext θ; rw [expFamilyDensity_apply]; ring
      rw [hfun, integral_const_mul]
    rw [heq_pos, heq_neg] at hy_bd
    have hmul_eq : h y * MPos (T y) = h y * (c * MNeg (T y)) := by
      have hp : MPos (T y) =
          ∫ θ : Θ, expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * T y) ∂πPos :=
        compact_weighted_mgf_eq hh_nonneg hh_pos hΘ_compact hΘ_sub πPos (T y)
      have hn : MNeg (T y) =
          ∫ θ : Θ, expFamilyNormConst μ h T θ * Real.exp ((θ : ℝ) * T y) ∂πNeg :=
        compact_weighted_mgf_eq hh_nonneg hh_pos hΘ_compact hΘ_sub πNeg (T y)
      rw [hp, hn]
      linarith
    have hG0 : G (T y) = 0 := sub_eq_zero.mpr (mul_left_cancel₀ (ne_of_gt hy_h) hmul_eq)
    exact mem_biUnion hG0 rfl
  exact measure_mono_null hsub ((measure_biUnion_null_iff hctbl).mpr fun z _ ↦ hT_atomless z)

/-- Unconditional zero-probability boundary under the observation distribution `obsMeasure` for a
single-parameter exponential family with atomless sufficient statistic `T`. -/
theorem expFamily_obsMeasure_genBayesBoundary_eq_zero {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (hT_atomless : ∀ z : ℝ, μ {y | T y = z} = 0)
    (πPos πNeg : Measure Θ) [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
    (hsing : πPos ⟂ₘ πNeg) (c : ℝ) (θ₀ : Θ) :
    obsMeasure μ (fun θ : Θ ↦ expFamilyDensity μ h T θ) θ₀
      (genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c) = 0 := by
  let P₀ : Measure Y := obsMeasure μ (fun θ : Θ ↦ expFamilyDensity μ h T θ) θ₀
  have hP₀_ac : P₀ ≪ μ := by
    dsimp only [P₀]
    rw [obsMeasure_apply]
    exact withDensity_absolutelyContinuous μ _
  have hinter_null : P₀ (genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ∩
      {y | 0 < h y}) = 0 :=
    hP₀_ac (expFamily_genBayesBoundary_inter_pos_null hh_nonneg hh_pos hΘ_compact hΘ_sub
      hT_atomless πPos πNeg hsing c)
  let f₀ : Y → ℝ := fun y ↦ expFamilyDensity μ h T θ₀ y
  have hf₀_int : Integrable f₀ μ := by
    have heq : f₀ = fun y ↦ expFamilyNormConst μ h T θ₀ * (h y * Real.exp ((θ₀ : ℝ) * T y)) := by
      ext y; simp [f₀, expFamilyDensity_apply, mul_assoc]
    rw [heq]
    exact (mem_expFamilyDomain_iff.mp (hΘ_sub θ₀.2)).const_mul _
  let g : Y → ℝ := hf₀_int.aestronglyMeasurable.mk f₀
  have hg_meas : Measurable g := hf₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f₀ =ᵐ[μ] g := hf₀_int.aestronglyMeasurable.ae_eq_mk
  let Z : Set Y := {y | g y = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_eq_fun hg_meas measurable_const
  have hP₀_Z : P₀ Z = 0 := by
    dsimp only [P₀]
    rw [obsMeasure_apply, withDensity_apply _ hZ_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hZ_meas]
    filter_upwards [hf₀_ae] with y hy hyZ
    have hgy : g y = 0 := hyZ
    change ENNReal.ofReal (f₀ y) = 0
    rw [hy, hgy, ENNReal.ofReal_zero]
  let N : Set Y := toMeasurable μ {y | f₀ y ≠ g y}
  have hμ_N : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hf₀_ae
  have hP₀_N : P₀ N = 0 := hP₀_ac hμ_N
  have hzero_sub : {y | h y = 0} ⊆ Z ∪ N := by
    intro y hy
    by_cases hgy : g y = 0
    · exact Or.inl hgy
    · refine Or.inr (subset_toMeasurable μ {y | f₀ y ≠ g y} ?_)
      have hf₀_y : f₀ y = 0 := by
        simp [f₀, expFamilyDensity_apply, show h y = 0 from hy]
      intro heq
      exact hgy (heq ▸ hf₀_y)
  have hnull_zero : P₀ {y | h y = 0} = 0 :=
    measure_mono_null hzero_sub (measure_union_null hP₀_Z hP₀_N)
  have hcover : genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ⊆
      (genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ∩ {y | 0 < h y}) ∪
        {y | h y = 0} := by
    intro y hy
    rcases eq_or_lt_of_le (hh_nonneg y) with h0 | hpos
    · exact Or.inr h0.symm
    · exact Or.inl ⟨hy, hpos⟩
  exact measure_mono_null hcover (measure_union_null hinter_null hnull_zero)

/-- Full-measure zero-probability boundary under `μ` when `h y > 0` holds `μ`-almost everywhere
and the sufficient statistic `T` is atomless. -/
theorem expFamily_genBayesBoundary_eq_zero {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    (hh_ae_pos : ∀ᵐ y ∂μ, 0 < h y)
    {Θ : Set ℝ} (hΘ_compact : IsCompact Θ) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T)
    (hT_atomless : ∀ z : ℝ, μ {y | T y = z} = 0)
    (πPos πNeg : Measure Θ) [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
    (hsing : πPos ⟂ₘ πNeg) (c : ℝ) :
    μ (genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c) = 0 := by
  have hnull_nonpos : μ {y | ¬ 0 < h y} = 0 := ae_iff.mp hh_ae_pos
  have hcover : genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ⊆
      (genBayesBoundary (fun θ : Θ ↦ expFamilyDensity μ h T θ) πPos πNeg c ∩ {y | 0 < h y}) ∪
        {y | ¬ 0 < h y} := by
    intro y hy
    by_cases hpos : 0 < h y
    · exact Or.inl ⟨hy, hpos⟩
    · exact Or.inr hpos
  exact measure_mono_null hcover
    (measure_union_null
      (expFamily_genBayesBoundary_inter_pos_null hh_nonneg hh_pos hΘ_compact hΘ_sub hT_atomless
        πPos πNeg hsing c)
      hnull_nonpos)

/-! ### 2. Nonempty Interior & Finite Parameter Spaces -/

/-- Every frontier point of a closed convex subset `ℱ ⊆ C(Θ, ℝ)` with nonempty interior is a
signed-measure support point. -/
theorem isSupportPointSignedMeasure_frontier_of_nonempty_interior {Θ : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {ℱ : Set C(Θ, ℝ)} (hℱ_conv : Convex ℝ ℱ) (hℱ_closed : IsClosed ℱ)
    (hℱ_int : (interior ℱ).Nonempty) {p : C(Θ, ℝ)} (hp : p ∈ frontier ℱ) :
    IsSupportPointSignedMeasure ℱ p :=
  isSupportPointSignedMeasure_iff_isSupportPoint.mpr
    (hℱ_conv.isSupportPoint_of_nonempty_interior hℱ_int (hℱ_closed.closure_eq ▸ hp.1) hp.2)

/-- When `powerSetContinuous μ f` has nonempty interior on a nontrivial compact metric space `Θ`,
every frontier point is either `0` (`alwaysAcceptRule`) or realized by a generalized Bayes
rule. -/
theorem frontier_powerSetContinuous_realized_by_genBayesRule {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hint : (interior (powerSetContinuous μ f)).Nonempty)
    {p : C(Θ, ℝ)} (hp : p ∈ frontier (powerSetContinuous μ f)) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ),
        IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
          0 ≤ c ∧ IsRandomizedTest γ ∧
          (p : Θ → ℝ) = powerFun μ f (genBayesRule f πPos πNeg c γ) :=
  realized_by_genBayesRule_of_isSupportPointSignedMeasure hf hcont
    (isSupportPointSignedMeasure_frontier_of_nonempty_interior hf.convex_powerSetContinuous
      (hf.isClosed_powerSetContinuous hcont) hint hp)

private lemma pos_of_mem_interior_powerSetContinuous {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    {p : C(Θ, ℝ)} (hp : p ∈ interior (powerSetContinuous μ f)) (θ : Θ) :
    0 < p θ := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let q : C(Θ, ℝ) := p - (r / 2) • (1 : C(Θ, ℝ))
  have hdist : dist q p < r := by
    rw [dist_eq_norm]
    have hsub : q - p = -((r / 2) • (1 : C(Θ, ℝ))) := by simp [q]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le]
    have h1 : ‖(1 : C(Θ, ℝ))‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro _; simp
    nlinarith
  have hq_mem : q ∈ powerSetContinuous μ f := hr_ball hdist
  obtain ⟨δ, hδ, hq_eq⟩ := mem_powerSetContinuous_iff.mp hq_mem
  have hnn : 0 ≤ q θ := (congrFun hq_eq θ) ▸ hf.powerFun_nonneg hδ θ
  have hqθ : q θ = p θ - r / 2 := by simp [q]
  linarith

/-- When `powerSetContinuous μ f` has nonempty interior on a nontrivial compact metric space `Θ`,
every interior point is realized by a convex combination of two generalized Bayes rules. -/
theorem interior_powerSetContinuous_realized_by_convexComb_two_genBayes {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {p : C(Θ, ℝ)} (hp : p ∈ interior (powerSetContinuous μ f)) :
    ∃ (π₁Pos π₁Neg π₂Pos π₂Neg : Measure Θ) (c₁ c₂ : ℝ) (γ₁ γ₂ : Y → ℝ) (β : ℝ),
      IsProbabilityMeasure π₁Pos ∧ IsProbabilityMeasure π₁Neg ∧
      IsProbabilityMeasure π₂Pos ∧ IsProbabilityMeasure π₂Neg ∧
      π₁Pos ⟂ₘ π₁Neg ∧ π₂Pos ⟂ₘ π₂Neg ∧
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      IsRandomizedTest γ₁ ∧ IsRandomizedTest γ₂ ∧
      β ∈ Icc (0 : ℝ) 1 ∧
      (p : Θ → ℝ) = powerFun μ f (fun y ↦
        β * genBayesRule f π₁Pos π₁Neg c₁ γ₁ y +
          (1 - β) * genBayesRule f π₂Pos π₂Neg c₂ γ₂ y) := by
  have hint : (interior (powerSetContinuous μ f)).Nonempty := ⟨p, hp⟩
  obtain ⟨θ₁, θ₂, hne⟩ := exists_pair_ne Θ
  let v : C(Θ, ℝ) := ⟨fun θ ↦ dist θ θ₁, continuous_id.dist continuous_const⟩
  have hv1 : v θ₁ = 0 := dist_self θ₁
  have hv2 : 0 < v θ₂ := dist_pos.mpr hne.symm
  have hv_ne : v ≠ 0 := fun h0 ↦ hv2.ne' (by simp [h0])
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hline_ne_zero : ∀ t : ℝ, ((p + t • v : C(Θ, ℝ)) : Θ → ℝ) ≠ 0 := by
    intro t h0
    have hθ₁ : (p + t • v) θ₁ = 0 := congrFun h0 θ₁
    have hpθ₁ := pos_of_mem_interior_powerSetContinuous hf hp θ₁
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hv1, mul_zero,
      add_zero] at hθ₁
    linarith
  let φ : ℝ → C(Θ, ℝ) := fun t ↦ p + t • v
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := φ ⁻¹' powerSetContinuous μ f
  have hℱ_closed : IsClosed (powerSetContinuous μ f) := hf.isClosed_powerSetContinuous hcont
  have hℱ_compact : IsCompact (powerSetContinuous μ f) :=
    hf.isCompact_powerSetContinuous hcont
  have hS_closed : IsClosed S := hℱ_closed.preimage hφ_cont
  obtain ⟨M, hM⟩ := hℱ_compact.isBounded.subset_closedBall 0
  have hS_bdd : ∀ t ∈ S, |t| ≤ (M + ‖p‖) / ‖v‖ := fun t ht ↦ by
    have hq_norm : ‖φ t‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ht
    have htv : ‖t • v‖ ≤ M + ‖p‖ := by
      have h1 : t • v = φ t - p := by simp [φ]
      rw [h1]
      exact (norm_sub_le (φ t) p).trans (add_le_add hq_norm le_rfl)
    rw [norm_smul, Real.norm_eq_abs] at htv
    exact (le_div_iff₀ hv_norm_pos).mpr htv
  have hS_bddAbove : BddAbove S := ⟨(M + ‖p‖) / ‖v‖, fun t ht ↦ (abs_le.mp (hS_bdd t ht)).2⟩
  have hS_bddBelow : BddBelow S := ⟨-((M + ‖p‖) / ‖v‖), fun t ht ↦ (abs_le.mp (hS_bdd t ht)).1⟩
  have hS_nhds : S ∈ 𝓝 (0 : ℝ) := by
    have h1 : φ ⁻¹' interior (powerSetContinuous μ f) ∈ 𝓝 (0 : ℝ) :=
      hφ_cont.continuousAt.preimage_mem_nhds (by simpa [φ] using mem_interior_iff_mem_nhds.mp hp)
    exact Filter.mem_of_superset h1 (preimage_mono interior_subset)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hS_nhds
  have h_pos_mem : δ / 2 ∈ S := hδ_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ_pos).le]
    exact half_lt_self hδ_pos)
  have h_neg_mem : -(δ / 2) ∈ S := hδ_ball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (half_pos hδ_pos).le]
    exact half_lt_self hδ_pos)
  have hS_ne : S.Nonempty := ⟨0, by simpa [S, φ] using interior_subset hp⟩
  let tPos : ℝ := sSup S
  let tNeg : ℝ := sInf S
  have htPos_mem : tPos ∈ S := hS_closed.csSup_mem hS_ne hS_bddAbove
  have htNeg_mem : tNeg ∈ S := hS_closed.csInf_mem hS_ne hS_bddBelow
  have htPos_pos : 0 < tPos := (half_pos hδ_pos).trans_le (le_csSup hS_bddAbove h_pos_mem)
  have htNeg_neg : tNeg < 0 := (csInf_le hS_bddBelow h_neg_mem).trans_lt (by linarith)
  have htPos_not_int : φ tPos ∉ interior (powerSetContinuous μ f) := by
    intro hint_p
    have hnhds : φ ⁻¹' interior (powerSetContinuous μ f) ∈ 𝓝 tPos :=
      hφ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint_p)
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_int : φ (tPos + ε / 2) ∈ interior (powerSetContinuous μ f) :=
      hε_ball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
        exact half_lt_self hε_pos)
    have hmem_s : tPos + ε / 2 ∈ S :=
      show φ (tPos + ε / 2) ∈ powerSetContinuous μ f from interior_subset hmem_int
    linarith [le_csSup hS_bddAbove hmem_s]
  have htNeg_not_int : φ tNeg ∉ interior (powerSetContinuous μ f) := by
    intro hint_n
    have hnhds : φ ⁻¹' interior (powerSetContinuous μ f) ∈ 𝓝 tNeg :=
      hφ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint_n)
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_int : φ (tNeg - ε / 2) ∈ interior (powerSetContinuous μ f) :=
      hε_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε_pos)]
        exact half_lt_self hε_pos)
    have hmem_s : tNeg - ε / 2 ∈ S :=
      show φ (tNeg - ε / 2) ∈ powerSetContinuous μ f from interior_subset hmem_int
    linarith [csInf_le hS_bddBelow hmem_s]
  have hfront_pos : φ tPos ∈ frontier (powerSetContinuous μ f) :=
    ⟨subset_closure htPos_mem, htPos_not_int⟩
  have hfront_neg : φ tNeg ∈ frontier (powerSetContinuous μ f) :=
    ⟨subset_closure htNeg_mem, htNeg_not_int⟩
  obtain ⟨π₁Pos, π₁Neg, c₁, γ₁, hπ₁Pos, hπ₁Neg, hsing₁, hc₁, hγ₁, hreal₁⟩ :=
    (frontier_powerSetContinuous_realized_by_genBayesRule hf hcont hint hfront_pos).resolve_left
      (hline_ne_zero tPos)
  obtain ⟨π₂Pos, π₂Neg, c₂, γ₂, hπ₂Pos, hπ₂Neg, hsing₂, hc₂, hγ₂, hreal₂⟩ :=
    (frontier_powerSetContinuous_realized_by_genBayesRule hf hcont hint hfront_neg).resolve_left
      (hline_ne_zero tNeg)
  set β : ℝ := (-tNeg) / (tPos - tNeg)
  have hden : 0 < tPos - tNeg := sub_pos.mpr (htNeg_neg.trans htPos_pos)
  have hβ_mem : β ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (neg_nonneg.mpr htNeg_neg.le) hden.le, (div_le_one hden).mpr ?_⟩
    linarith
  have h1β : 1 - β = tPos / (tPos - tNeg) := by dsimp [β]; field_simp [hden.ne']; ring
  have hmix_t : β * tPos + (1 - β) * tNeg = 0 := by
    dsimp [β]; field_simp [hden.ne']; ring
  refine ⟨π₁Pos, π₁Neg, π₂Pos, π₂Neg, c₁, c₂, γ₁, γ₂, β, hπ₁Pos, hπ₁Neg, hπ₂Pos, hπ₂Neg,
    hsing₁, hsing₂, hc₁, hc₂, hγ₁, hγ₂, hβ_mem, ?_⟩
  have hδ₁ : IsRandomizedTest (genBayesRule f π₁Pos π₁Neg c₁ γ₁) :=
    hf.isRandomizedTest_genBayesRule π₁Pos π₁Neg c₁ hγ₁
  have hδ₂ : IsRandomizedTest (genBayesRule f π₂Pos π₂Neg c₂ γ₂) :=
    hf.isRandomizedTest_genBayesRule π₂Pos π₂Neg c₂ hγ₂
  ext θ
  rw [hf.powerFun_affine_comb β hδ₁ hδ₂ θ, ← congrFun hreal₁ θ, ← congrFun hreal₂ θ]
  dsimp only [φ, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  calc p θ
    _ = (β + (1 - β)) * p θ + (β * tPos + (1 - β) * tNeg) * v θ := by rw [hmix_t]; ring
    _ = β * (p θ + tPos * v θ) + (1 - β) * (p θ + tNeg * v θ) := by ring

/-- When `powerSetContinuous μ f` has nonempty interior on a nontrivial compact metric space `Θ`,
every power function `p ∈ powerSetContinuous μ f` is either `0` (`alwaysAcceptRule`) or realized
by a convex combination of at most two generalized Bayes rules. -/
theorem realized_by_convexComb_two_genBayes_of_nonempty_interior {Θ Y : Type*}
    [MetricSpace Θ] [CompactSpace Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    (hint : (interior (powerSetContinuous μ f)).Nonempty)
    {p : C(Θ, ℝ)} (hp : p ∈ powerSetContinuous μ f) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (π₁Pos π₁Neg π₂Pos π₂Neg : Measure Θ) (c₁ c₂ : ℝ) (γ₁ γ₂ : Y → ℝ) (β : ℝ),
        IsProbabilityMeasure π₁Pos ∧ IsProbabilityMeasure π₁Neg ∧
        IsProbabilityMeasure π₂Pos ∧ IsProbabilityMeasure π₂Neg ∧
        π₁Pos ⟂ₘ π₁Neg ∧ π₂Pos ⟂ₘ π₂Neg ∧
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        IsRandomizedTest γ₁ ∧ IsRandomizedTest γ₂ ∧
        β ∈ Icc (0 : ℝ) 1 ∧
        (p : Θ → ℝ) = powerFun μ f (fun y ↦
          β * genBayesRule f π₁Pos π₁Neg c₁ γ₁ y +
            (1 - β) * genBayesRule f π₂Pos π₂Neg c₂ γ₂ y) := by
  by_cases hp_int : p ∈ interior (powerSetContinuous μ f)
  · exact Or.inr (interior_powerSetContinuous_realized_by_convexComb_two_genBayes hf hcont hp_int)
  · have hp_front : p ∈ frontier (powerSetContinuous μ f) := ⟨subset_closure hp, hp_int⟩
    rcases frontier_powerSetContinuous_realized_by_genBayesRule hf hcont hint hp_front with
      h0 | ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, hc, hγ, hreal⟩
    · exact Or.inl h0
    · refine Or.inr ⟨πPos, πNeg, πPos, πNeg, c, c, γ, γ, 1,
        hπPos, hπNeg, hπPos, hπNeg, hsing, hsing, hc, hc, hγ, hγ, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have hfun : (fun y ↦ (1 : ℝ) * genBayesRule f πPos πNeg c γ y +
          (1 - 1) * genBayesRule f πPos πNeg c γ y) = genBayesRule f πPos πNeg c γ := by
        ext y; ring
      rw [hfun]; exact hreal

/-- On any finite nontrivial parameter space `Θ` (regardless of whether `powerSetContinuous μ f`
has empty or nonempty interior), every power function `p ∈ powerSetContinuous μ f` is either `0`
(`alwaysAcceptRule`) or realized by a convex combination of at most two generalized Bayes
rules. -/
theorem realized_by_convexComb_two_genBayes_of_finite {Θ Y : Type*}
    [MetricSpace Θ] [Finite Θ] [Nontrivial Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f)
    (hcont : HasTVContinuousMutuallyAbsCont μ f)
    {p : C(Θ, ℝ)} (hp : p ∈ powerSetContinuous μ f) :
    (p : Θ → ℝ) = 0 ∨
      ∃ (π₁Pos π₁Neg π₂Pos π₂Neg : Measure Θ) (c₁ c₂ : ℝ) (γ₁ γ₂ : Y → ℝ) (β : ℝ),
        IsProbabilityMeasure π₁Pos ∧ IsProbabilityMeasure π₁Neg ∧
        IsProbabilityMeasure π₂Pos ∧ IsProbabilityMeasure π₂Neg ∧
        π₁Pos ⟂ₘ π₁Neg ∧ π₂Pos ⟂ₘ π₂Neg ∧
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        IsRandomizedTest γ₁ ∧ IsRandomizedTest γ₂ ∧
        β ∈ Icc (0 : ℝ) 1 ∧
        (p : Θ → ℝ) = powerFun μ f (fun y ↦
          β * genBayesRule f π₁Pos π₁Neg c₁ γ₁ y +
            (1 - β) * genBayesRule f π₂Pos π₂Neg c₂ γ₂ y) := by
  by_cases hint : interior (powerSetContinuous μ f) = ∅
  · rcases realized_by_genBayesRule_of_finite hf hcont hint hp with
      h0 | ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, hc, hγ, hreal⟩
    · exact Or.inl h0
    · refine Or.inr ⟨πPos, πNeg, πPos, πNeg, c, c, γ, γ, 1,
        hπPos, hπNeg, hπPos, hπNeg, hsing, hsing, hc, hc, hγ, hγ, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have hfun : (fun y ↦ (1 : ℝ) * genBayesRule f πPos πNeg c γ y +
          (1 - 1) * genBayesRule f πPos πNeg c γ y) = genBayesRule f πPos πNeg c γ := by
        ext y; ring
      rw [hfun]; exact hreal
  · exact realized_by_convexComb_two_genBayes_of_nonempty_interior hf hcont
      (Set.nonempty_iff_ne_empty.mpr hint) hp

end Papers.arxiv_2505_17851
