module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.WassersteinConvergence

/-!
# Global Divergence Counterexamples at `h = 1` (`arXiv:2508.16485v1`)

This module constructs compiling counterexamples demonstrating that `thm:global_error_bound`
(line 357), `thm:global_error_bound_app` (line 1993), and `thm:W2_convergence` (line 142) fail
when the small-step constraint `h <= quicsortMaxStep γ u m M₁` is weakened to `0 < h <= 1`:
at `h = 1`, `d = 2`, `f = quadraticPotential 144` (`m = M₁ = 144`, `M₂ = M₃ = 0`), `u = 1`, and
`γ = 24 = 2 √(u M₁)`, every standing hypothesis holds while `E[(X_n)_0] >= 2^n` and both the
`L_2` global error and `W_2(Law(X_n), π)` diverge geometrically, all under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### 1. Divergence at `h = 1` without `h ≤ quicsortMaxStep` (`L142, L357, L1993`) -/

section GlobalDivergenceCounterexample

private def qMat11 (c γ u h : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h * c -
    (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h * c * (1 - phiFn γ h 1 (1 / 3 : ℝ) * u * h * c)

private def qMat12 (c γ u h : ℝ) : ℝ :=
  phiFn γ h 1 1 - (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h * c * phiFn γ h 1 lambdaMinus -
    (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h * c *
      (phiFn γ h 1 lambdaPlus - phiFn γ h 1 (1 / 3 : ℝ) * u * h * c * phiFn γ h 1 lambdaMinus)

private def qMat21 (c γ u h : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h * c) -
    ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h * c) *
      (1 - phiFn γ h 1 (1 / 3 : ℝ) * u * h * c)

private def qMat22 (c γ u h : ℝ) : ℝ :=
  phiFn γ h 0 1 - (1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h * c * phiFn γ h 1 lambdaMinus -
    (1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h * c *
      (phiFn γ h 1 lambdaPlus - phiFn γ h 1 (1 / 3 : ℝ) * u * h * c * phiFn γ h 1 lambdaMinus)

private def qXC (c γ u h : ℝ) : ℝ :=
  phiFn γ h 2 1 / h -
    (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h * c * (phiFn γ h 2 lambdaMinus / h) -
    (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h * c *
      (phiFn γ h 2 lambdaPlus / h -
        phiFn γ h 1 (1 / 3 : ℝ) * u * h * c * (phiFn γ h 2 lambdaMinus / h))

private def qVC (c γ u h : ℝ) : ℝ :=
  phiFn γ h 1 1 / h -
    (1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h * c * (phiFn γ h 2 lambdaMinus / h) -
    (1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h * c *
      (phiFn γ h 2 lambdaPlus / h -
        phiFn γ h 1 (1 / 3 : ℝ) * u * h * c * (phiFn γ h 2 lambdaMinus / h))

private lemma quicsortNext_quadraticPotential {d : ℕ} (c γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortXNext (quadraticPotential c) γ u h X V W H K =
        qMat11 c γ u h • X +
          qMat12 c γ u h • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
          qXC c γ u h • quicsortC γ u W K ∧
      quicsortVNext (quadraticPotential c) γ u h X V W H K =
        qMat21 c γ u h • X +
          qMat22 c γ u h • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
          qVC c γ u h • quicsortC γ u W K - uldSigma γ u • (H - (6 : ℝ) • K) := by
  constructor <;>
  · ext i
    simp only [quicsortXNext_def, quicsortVNext_def, quicsortV2_def, quicsortX2_def, quicsortX1_def,
      quicsortV1_def, gradient_quadraticPotential, qMat11, qMat12, qMat21, qMat22, qXC, qVC,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma exp_neg_le_div_sum_five {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  have hs : ∑ k ∈ Finset.range 5, x ^ k / (Nat.factorial k : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at hsum
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hpos hsum

private lemma qMat_instability_bounds :
    2 ≤ qMat11 144 24 1 1 ∧ 0 ≤ qMat12 144 24 1 1 ∧
      0 ≤ qMat21 144 24 1 1 ∧ 0 ≤ qMat22 144 24 1 1 := by
  have hsqrt3_gt : (1.73 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlm_gt : (5 : ℝ) ≤ lambdaMinus * 24 := by rw [lambdaMinus_def]; linarith
  have hlp_gt : (13 : ℝ) ≤ (lambdaPlus - lambdaMinus) * 24 := by
    rw [lambdaPlus_def, lambdaMinus_def]; linarith
  have hl1m_gt : (13 : ℝ) ≤ (1 - lambdaMinus) * 24 := by rw [lambdaMinus_def]; linarith
  have he_m : Real.exp (-(lambdaMinus * 24)) ≤ 1 / 60 := by
    refine (exp_neg_le_div_sum_five (by linarith)).trans ?_
    have hpoly : (60 : ℝ) ≤ 1 + lambdaMinus * 24 + (lambdaMinus * 24) ^ 2 / 2 +
        (lambdaMinus * 24) ^ 3 / 6 + (lambdaMinus * 24) ^ 4 / 24 := by
      have h1 : (5 : ℝ) ^ 2 ≤ (lambdaMinus * 24) ^ 2 := by nlinarith
      have h2 : (5 : ℝ) ^ 3 ≤ (lambdaMinus * 24) ^ 3 := by nlinarith
      have h3 : (5 : ℝ) ^ 4 ≤ (lambdaMinus * 24) ^ 4 := by nlinarith
      linarith
    exact one_div_le_one_div_of_le (by norm_num) hpoly
  have he_3 : Real.exp (-(8 : ℝ)) ≤ 1 / 200 := by
    refine (exp_neg_le_div_sum_five (by norm_num)).trans ?_
    norm_num
  have he_diff1 : Real.exp (-((lambdaPlus - lambdaMinus) * 24)) ≤ 1 / 1600 := by
    refine (exp_neg_le_div_sum_five (by linarith)).trans ?_
    have h1 : (13 : ℝ) ^ 2 ≤ ((lambdaPlus - lambdaMinus) * 24) ^ 2 := by nlinarith
    have h2 : (13 : ℝ) ^ 3 ≤ ((lambdaPlus - lambdaMinus) * 24) ^ 3 := by nlinarith
    have h3 : (13 : ℝ) ^ 4 ≤ ((lambdaPlus - lambdaMinus) * 24) ^ 4 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he_diff2 : Real.exp (-((1 - lambdaMinus) * 24)) ≤ 1 / 1600 := by
    refine (exp_neg_le_div_sum_five (by linarith)).trans ?_
    have h1 : (13 : ℝ) ^ 2 ≤ ((1 - lambdaMinus) * 24) ^ 2 := by nlinarith
    have h2 : (13 : ℝ) ^ 3 ≤ ((1 - lambdaMinus) * 24) ^ 3 := by nlinarith
    have h3 : (13 : ℝ) ^ 4 ≤ ((1 - lambdaMinus) * 24) ^ 4 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he_p : Real.exp (-(lambdaPlus * 24)) ≤ Real.exp (-(lambdaMinus * 24)) / 1600 := by
    have hfac : Real.exp (-(lambdaPlus * 24)) =
        Real.exp (-((lambdaPlus - lambdaMinus) * 24)) * Real.exp (-(lambdaMinus * 24)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac]
    calc Real.exp (-((lambdaPlus - lambdaMinus) * 24)) * Real.exp (-(lambdaMinus * 24))
        ≤ (1 / 1600 : ℝ) * Real.exp (-(lambdaMinus * 24)) :=
          mul_le_mul_of_nonneg_right he_diff1 (Real.exp_pos _).le
      _ = _ := by ring
  have he_p200 : Real.exp (-(lambdaPlus * 24)) ≤ 1 / 200 := by
    calc Real.exp (-(lambdaPlus * 24)) ≤ Real.exp (-(lambdaMinus * 24)) / 1600 := he_p
      _ ≤ (1 / 60 : ℝ) / 1600 := by linarith
      _ ≤ 1 / 200 := by norm_num
  have he_1_200 : Real.exp (-(24 : ℝ)) ≤ 1 / 200 := by
    have hfac : Real.exp (-(24 : ℝ)) =
        Real.exp (-((1 - lambdaMinus) * 24)) * Real.exp (-(lambdaMinus * 24)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac]
    calc Real.exp (-((1 - lambdaMinus) * 24)) * Real.exp (-(lambdaMinus * 24))
        ≤ (1 / 1600 : ℝ) * (1 / 60) :=
          mul_le_mul he_diff2 he_m (Real.exp_pos _).le (by norm_num)
      _ ≤ 1 / 200 := by norm_num
  have hp_m_lo : (59 / 1440 : ℝ) ≤ phiFn 24 1 1 lambdaMinus := by
    rw [phiFn_one]; norm_num at *
    linarith [show -lambdaMinus * 24 * 1 = -(lambdaMinus * 24) by ring]
  have hp_m_hi : phiFn 24 1 1 lambdaMinus ≤ 1 / 24 := by
    rw [phiFn_one]; have := Real.exp_pos (-lambdaMinus * 24 * 1); linarith
  have hp_3_lo : (199 / 4800 : ℝ) ≤ phiFn 24 1 1 (1 / 3 : ℝ) := by
    rw [phiFn_one]
    have harg : -(1 / 3 : ℝ) * 24 * 1 = -(8 : ℝ) := by norm_num
    rw [harg]; linarith
  have hp_3_hi : phiFn 24 1 1 (1 / 3 : ℝ) ≤ 1 / 24 := by
    rw [phiFn_one]; have := Real.exp_pos (-(1 / 3 : ℝ) * 24 * 1); linarith
  have hp_p_lo : (199 / 4800 : ℝ) ≤ phiFn 24 1 1 lambdaPlus := by
    rw [phiFn_one]
    have harg : -lambdaPlus * 24 * 1 = -(lambdaPlus * 24) := by ring
    rw [harg]; linarith
  have hp_p_hi : phiFn 24 1 1 lambdaPlus ≤ 1 / 24 := by
    rw [phiFn_one]; have := Real.exp_pos (-lambdaPlus * 24 * 1); linarith
  have hp_1_lo : (199 / 4800 : ℝ) ≤ phiFn 24 1 1 1 := by
    rw [phiFn_one]
    have harg : -(1 : ℝ) * 24 * 1 = -(24 : ℝ) := by norm_num
    rw [harg]; linarith
  have hp_1_hi : phiFn 24 1 1 1 ≤ 1 / 24 := by
    rw [phiFn_one]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (by norm_num)
  have h0_m : 0 < phiFn 24 1 0 lambdaMinus := by rw [phiFn_zero]; positivity
  have h0_1 : 0 < phiFn 24 1 0 1 := by rw [phiFn_zero]; positivity
  have h0_p_eq : phiFn 24 1 0 lambdaPlus = Real.exp (-(lambdaPlus * 24)) := by
    rw [phiFn_zero]; congr 1; ring
  have h0_m_eq : phiFn 24 1 0 lambdaMinus = Real.exp (-(lambdaMinus * 24)) := by
    rw [phiFn_zero]; congr 1; ring
  have h11 : 2 ≤ qMat11 144 24 1 1 := by
    rw [qMat11]
    have hsub1 : (1 - phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144) ≤ -4.97 := by linarith
    have hprod : 2.95 * 4.97 ≤ (1 / 2 : ℝ) * 144 * phiFn 24 1 1 lambdaMinus *
        -(1 - phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144) := by
      have hA : (2.95 : ℝ) ≤ (1 / 2 : ℝ) * 144 * phiFn 24 1 1 lambdaMinus := by linarith
      nlinarith
    nlinarith
  have h12 : 0 ≤ qMat12 144 24 1 1 := by
    rw [qMat12]
    have hdiff : phiFn 24 1 1 lambdaPlus -
        phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144 * phiFn 24 1 1 lambdaMinus ≤
        1 / 24 - (199 / 4800 * 144) * (59 / 1440) := by
      have hm1 : 199 / 4800 * 144 * (59 / 1440) ≤
          phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144 * phiFn 24 1 1 lambdaMinus := by
        nlinarith
      linarith
    have htail : (1 / 2 : ℝ) * phiFn 24 1 1 lambdaPlus * 1 * 1 * 144 *
        phiFn 24 1 1 lambdaMinus ≤ 1 / 8 := by nlinarith
    nlinarith
  have h21 : 0 ≤ qMat21 144 24 1 1 := by
    rw [qMat21]
    have hcoef : (4 : ℝ) ≤ -(1 - phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144) := by linarith
    have hep : phiFn 24 1 0 lambdaPlus ≤ phiFn 24 1 0 lambdaMinus / 1600 := by
      rw [h0_p_eq, h0_m_eq]; exact he_p
    nlinarith
  have h22 : 0 ≤ qMat22 144 24 1 1 := by
    rw [qMat22]
    have hdiff : (0.19 : ℝ) ≤
        phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144 * phiFn 24 1 1 lambdaMinus -
          phiFn 24 1 1 lambdaPlus := by
      have hm1 : (199 / 4800 : ℝ) * 144 * (59 / 1440) ≤
          phiFn 24 1 1 (1 / 3 : ℝ) * 1 * 1 * 144 * phiFn 24 1 1 lambdaMinus := by
        nlinarith
      linarith
    have hep : phiFn 24 1 0 lambdaPlus * phiFn 24 1 1 lambdaMinus ≤
        phiFn 24 1 0 lambdaMinus * (1 / (1600 * 24)) := by
      have hep' : phiFn 24 1 0 lambdaPlus ≤ phiFn 24 1 0 lambdaMinus / 1600 := by
        rw [h0_p_eq, h0_m_eq]; exact he_p
      calc phiFn 24 1 0 lambdaPlus * phiFn 24 1 1 lambdaMinus
          ≤ (phiFn 24 1 0 lambdaMinus / 1600) * (1 / 24) :=
            mul_le_mul hep' hp_m_hi (by linarith) (by positivity)
        _ = _ := by ring
    nlinarith
  exact ⟨h11, h12, h21, h22⟩

private lemma isStandardBrownianVec_comp_snd_local {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {d : ℕ} :
    IsStandardBrownianVec
      (fun t (ω : Ω₀ × canonicalBrownianSpace d) ↦ canonicalBrownianProcess d t ω.2)
      (μ₀.prod (canonicalBrownianMeasure d)) := by
  let W₀ := canonicalBrownianProcess d
  let P₀ := canonicalBrownianMeasure d
  have hW₀ := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure P₀ := hW₀.isProbabilityMeasure
  have hmp : MeasurePreserving (Prod.snd : Ω₀ × canonicalBrownianSpace d → _)
      (μ₀.prod P₀) P₀ := MeasureTheory.measurePreserving_snd
  refine ⟨fun ω ↦ hW₀.init_zero ω.2, fun ω ↦ hW₀.continuous_path ω.2,
    fun t ↦ (hW₀.measurable_eval t).comp measurable_snd,
    fun i ↦ ⟨fun I ↦ ((hW₀.coord_preBrownian i).hasLaw I).comp hmp.hasLaw⟩, ?_⟩
  have hmeas : ∀ i : Fin d, Measurable (fun (η : canonicalBrownianSpace d) (t : ℝ≥0) ↦ W₀ t η i) :=
    fun i ↦ .of_eval fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₀.measurable_eval t)
  change iIndepFun (fun i ↦ (fun η (t : ℝ≥0) ↦ W₀ t η i) ∘ Prod.snd) (μ₀.prod P₀)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hmeas i).comp measurable_snd).aemeasurable]
  have hlhs : (μ₀.prod P₀).map (fun ω (i : Fin d) (t : ℝ≥0) ↦ W₀ t ω.2 i) =
      P₀.map (fun η (i : Fin d) (t : ℝ≥0) ↦ W₀ t η i) := by
    change (μ₀.prod P₀).map ((fun η (i : Fin d) (t : ℝ≥0) ↦ W₀ t η i) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hmeas) measurable_snd, hmp.map_eq]
  change (μ₀.prod P₀).map (fun ω (i : Fin d) (t : ℝ≥0) ↦ W₀ t ω.2 i) = _
  rw [hlhs, hW₀.coord_indep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
  congr 1; funext i
  rw [← Measure.map_map (hmeas i) measurable_snd, hmp.map_eq]

/-- Construct a product probability space supporting a standard Brownian motion `W` and an
independent stationary Gibbs initial state `(x₀, v₀) ~ gibbsMeasure f u` with `x₀ ⟂ v₀`. -/
theorem stationaryProductSpace_exists {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ}
    (ha1 : HasPotentialA1 m f) (u : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)),
      IsStandardBrownianVec W P ∧
      Measurable x₀ ∧ Measurable v₀ ∧
      HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P ∧
      HasLaw x₀ (targetGibbsMeasure f) P ∧
      HasLaw v₀ (gaussianVec u) P ∧
      IndepFun x₀ v₀ P ∧
      IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
  have : IsProbabilityMeasure (gibbsMeasure f u) := ha1.isProbabilityMeasure_gibbsMeasure u
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  let Ω := EuclideanSpace ℝ (Fin (d + d)) × canonicalBrownianSpace d
  let P : Measure Ω := (gibbsMeasure f u).prod (canonicalBrownianMeasure d)
  let x₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ phaseFst d ω.1
  let v₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ phaseSnd d ω.1
  let W : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ canonicalBrownianProcess d s ω.2
  have hm_x₀ : Measurable x₀ := (phaseFst d).continuous.measurable.comp measurable_fst
  have hm_v₀ : Measurable v₀ := (phaseSnd d).continuous.measurable.comp measurable_fst
  have hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P := by
    have hcomp : (fun ω : Ω ↦ phasePack d (x₀ ω, v₀ ω)) = Prod.fst := by
      ext ω : 1; exact phasePack_phaseFst_phaseSnd ω.1
    rw [hcomp]
    exact ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hx₀ : HasLaw x₀ (targetGibbsMeasure f) P := by
    have hx_law : HasLaw (phaseFst d) (targetGibbsMeasure f) (gibbsMeasure f u) :=
      ⟨(phaseFst d).continuous.measurable.aemeasurable, map_phaseFst_gibbsMeasure f u⟩
    exact hx_law.comp ⟨measurable_fst.aemeasurable, by
      rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hv₀ : HasLaw v₀ (gaussianVec u) P := by
    have hv_law : HasLaw (phaseSnd d) (gaussianVec u) (gibbsMeasure f u) :=
      ⟨(phaseSnd d).continuous.measurable.aemeasurable, ha1.map_phaseSnd_gibbsMeasure u⟩
    exact hv_law.comp ⟨measurable_fst.aemeasurable, by
      rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hind_xv : IndepFun x₀ v₀ P := by
    have hpair :
        P.map (fun ω : Ω ↦ (x₀ ω, v₀ ω)) = (targetGibbsMeasure f).prod (gaussianVec u) := by
      have h1 : (fun ω : Ω ↦ (x₀ ω, v₀ ω)) = phaseUnpack d ∘ Prod.fst :=
        funext fun ω ↦ by simp [x₀, v₀]
      rw [h1, ← Measure.map_map (phaseUnpack d).continuous.measurable measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, gibbsMeasure_def,
        Measure.map_map (phaseUnpack d).continuous.measurable (phasePack d).continuous.measurable]
      have hid : phaseUnpack d ∘ phasePack d = id := funext fun ⟨x, v⟩ ↦ by
        change phaseUnpack d (phasePack d (x, v)) = (x, v)
        rw [phaseUnpack_apply, phaseFst_phasePack, phaseSnd_phasePack]
      rw [hid, Measure.map_id]
    exact (indepFun_iff_map_prod_eq_prod_map_map hm_x₀.aemeasurable hm_v₀.aemeasurable).mpr
      (by rw [hpair, hx₀.map_eq, hv₀.map_eq])
  have hind_W : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
    have hfs : IndepFun (Prod.fst : Ω → _) Prod.snd P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
        measure_univ, measure_univ, one_smul, one_smul]
      exact Measure.map_id
    have hL : (fun ω : Ω ↦ (x₀ ω, v₀ ω)) = phaseUnpack d ∘ Prod.fst :=
      funext fun ω ↦ by simp [x₀, v₀]
    have hR : (fun ω : Ω ↦ fun (s : ℝ≥0) ↦ W (s : ℝ) ω) =
        (fun η (s : ℝ≥0) ↦ canonicalBrownianProcess d s η) ∘ Prod.snd := rfl
    rw [hL, hR]
    exact hfs.comp (phaseUnpack d).continuous.measurable
      (measurable_pi_iff.mpr fun s ↦ (isStandardBrownianVec_canonical d).measurable_eval s)
  exact ⟨Ω, inferInstance, P, W, x₀, v₀, isStandardBrownianVec_comp_snd_local,
    hm_x₀, hm_v₀, hz₀, hx₀, hv₀, hind_xv, hind_W⟩

private lemma memLp_coord0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (i : Fin d) :
    MemLp (fun ω ↦ X ω i) 2 P :=
  hX.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
    hX.aestronglyMeasurable)
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) i)

private lemma integral_lincomb_bm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q1 q2 h k w : Ω → ℝ} (hq1 : Integrable q1 P) (hq2 : Integrable q2 P)
    (hh : Integrable h P) (hk : Integrable k P) (hw : Integrable w P)
    (hh0 : ∫ ω, h ω ∂P = 0) (hk0 : ∫ ω, k ω ∂P = 0) (hw0 : ∫ ω, w ω ∂P = 0)
    (a b ch ck cw : ℝ) :
    ∫ ω, a * q1 ω + (b * q2 ω + (ch * h ω + ck * k ω + cw * w ω)) ∂P =
      a * ∫ ω, q1 ω ∂P + b * ∫ ω, q2 ω ∂P := by
  have i1 := integral_add (hq1.const_mul a)
    ((hq2.const_mul b).add (((hh.const_mul ch).add (hk.const_mul ck)).add (hw.const_mul cw)))
  have i2 := integral_add (hq2.const_mul b)
    (((hh.const_mul ch).add (hk.const_mul ck)).add (hw.const_mul cw))
  have i3 := integral_add ((hh.const_mul ch).add (hk.const_mul ck)) (hw.const_mul cw)
  have i4 := integral_add (hh.const_mul ch) (hk.const_mul ck)
  dsimp only [Pi.add_apply] at i1 i2 i3 i4
  rw [i1, i2, i3, i4]
  simp [integral_const_mul, hh0, hk0, hw0]

private lemma divergence_counterexample_core :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 144
    let γ : ℝ := 24
    let u : ℝ := 1
    let h : ℝ := 1
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (EuclideanSpace.single 0 1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      HasPotentialA1 144 f ∧ HasPotentialA2 144 f ∧
      HasPotentialA3 0 f ∧ HasPotentialA4 0 f ∧
      0 < γ ∧ 0 < u ∧ 2 * Real.sqrt (u * 144) ≤ γ ∧ 0 < h ∧ h ≤ 1 ∧
      IsProbabilityMeasure μ₀ ∧ MemLp id 2 μ₀ ∧
      IsStandardBrownianVec W P ∧
      HasLaw (fun ω ↦ phasePack 2 (x₀ ω, v₀ ω)) (gibbsMeasure f u) P ∧
      MemLp X₀ 2 P ∧ HasLaw X₀ μ₀ P ∧ HasLaw v₀ (gaussianVec u) P ∧
      IndepFun X₀ v₀ P ∧
      IndepFun (fun ω ↦ (X₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      ∀ n : ℕ,
        let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
        let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
        MemLp (fun ω ↦ (Q ω).1) 2 P ∧
        (2 : ℝ) ^ n - lpNorm x₀ 2 P ≤ lpNorm (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
        (2 : ℝ) ^ n - lpNorm x₀ 2 P ≤
          (wassersteinEDist 2 (P.map (fun ω ↦ (Q ω).1)) (targetGibbsMeasure f)).toReal := by
  intro f γ u h μ₀
  have ha1 : HasPotentialA1 144 f := hasPotentialA1_quadraticPotential (by norm_num)
  have ha2 : HasPotentialA2 144 f := hasPotentialA2_quadraticPotential (by norm_num)
  have ha3 : HasPotentialA3 0 f := hasPotentialA3_quadraticPotential 144
  have ha4 : HasPotentialA4 0 f := hasPotentialA4_quadraticPotential 144
  have hγ : 0 < γ := by norm_num [γ]
  have hu : 0 < u := one_pos
  have hgam : 2 * Real.sqrt (u * 144) ≤ γ := by
    have hs : Real.sqrt (1 * 144 : ℝ) = 12 := by
      rw [show (1 * 144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [u, γ]; rw [hs]; norm_num
  have hh0 : 0 < h := one_pos
  obtain ⟨Ω, mΩ, P, W, x₀, v₀, hW, hm_x₀, hm_v₀, hz₀, hx₀, hv₀, _hind_xv, hind_W_xv⟩ :=
    stationaryProductSpace_exists ha1 u
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : IsProbabilityMeasure μ₀ := Measure.dirac.isProbabilityMeasure
  let X₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  have hX₀_mem : MemLp X₀ 2 P := memLp_const _
  have hX₀_law : HasLaw X₀ μ₀ P := ⟨aemeasurable_const, by simp [X₀, μ₀]⟩
  have hind_XV : IndepFun X₀ v₀ P := indepFun_const_left (EuclideanSpace.single 0 (1 : ℝ)) v₀
  have hind_W2 : IndepFun (fun ω ↦ (X₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
    have hproj : IndepFun (fun ω ↦ v₀ ω) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
      hind_W_xv.comp measurable_snd measurable_id
    exact hproj.comp (measurable_const.prodMk measurable_id) measurable_id
  have hind_W3 : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
    hind_W_xv.comp (measurable_const.prodMk measurable_id) measurable_id
  have hμ₀_mem : MemLp id 2 μ₀ :=
    memLp_dirac (by simp : ‖id (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ₑ < ∞)
  have hmem_v₀ : MemLp v₀ 2 P :=
    (memLp_id_gaussianVec zero_le_one ENNReal.ofNat_ne_top).comp_measurePreserving
      ⟨hm_v₀, hv₀.map_eq⟩
  have hmem_x₀ : MemLp x₀ 2 P :=
    (ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top).comp_measurePreserving
      ⟨hm_x₀, hx₀.map_eq⟩
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hQ_mem : ∀ n : ℕ,
      MemLp (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1) 2 P ∧
      MemLp (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).2) 2 P := by
    intro n
    induction n with
    | zero =>
        rw [show (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) 0 ω).1) = X₀ from
            funext fun ω ↦ congrArg Prod.fst (quicsortProcess_zero ..),
          show (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) 0 ω).2) = v₀ from
            funext fun ω ↦ congrArg Prod.snd (quicsortProcess_zero ..)]
        exact ⟨hX₀_mem, hmem_v₀⟩
    | succ k ih =>
        let tₙ : ℝ≥0 := ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh0.le⟩
        have hlt : (tₙ : ℝ) < t (k + 1) := by
          change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
        have hsub : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
        have hmW : MemLp (bmW W tₙ (t (k + 1))) 2 P := memLp_bmW hW tₙ hlt 2
        have hmH : MemLp (bmH W tₙ (t (k + 1))) 2 P := memLp_bmH hW tₙ hlt 2
        have hmK : MemLp (bmK W tₙ (t (k + 1))) 2 P := memLp_bmK hW tₙ hlt 2
        have hS : MemLp (fun ω ↦ uldSigma γ u • (bmH W tₙ (t (k + 1)) ω +
            (6 : ℝ) • bmK W tₙ (t (k + 1)) ω)) 2 P :=
          (hmH.add (hmK.const_smul (6 : ℝ))).const_smul (uldSigma γ u)
        have hC : MemLp (fun ω ↦ quicsortC γ u (bmW W tₙ (t (k + 1)) ω)
            (bmK W tₙ (t (k + 1)) ω)) 2 P := by
          simp_rw [quicsortC_def]
          exact (hmW.sub (hmK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)
        have hD : MemLp (fun ω ↦ uldSigma γ u • (bmH W tₙ (t (k + 1)) ω -
            (6 : ℝ) • bmK W tₙ (t (k + 1)) ω)) 2 P :=
          (hmH.sub (hmK.const_smul (6 : ℝ))).const_smul (uldSigma γ u)
        have h1_eq : (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) (k + 1) ω).1) =
            fun ω ↦ qMat11 144 γ u h • (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 +
              qMat12 144 γ u h • ((quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 +
                uldSigma γ u • (bmH W tₙ (t (k + 1)) ω + (6 : ℝ) • bmK W tₙ (t (k + 1)) ω)) +
              qXC 144 γ u h • quicsortC γ u (bmW W tₙ (t (k + 1)) ω)
                (bmK W tₙ (t (k + 1)) ω) := funext fun ω ↦ by
          rw [quicsortProcess_succ, hsub, quicsortNext_fst]
          exact (quicsortNext_quadraticPotential 144 γ u h _ _ _ _ _).1
        have h2_eq : (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) (k + 1) ω).2) =
            fun ω ↦ qMat21 144 γ u h • (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 +
              qMat22 144 γ u h • ((quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 +
                uldSigma γ u • (bmH W tₙ (t (k + 1)) ω + (6 : ℝ) • bmK W tₙ (t (k + 1)) ω)) +
              qVC 144 γ u h • quicsortC γ u (bmW W tₙ (t (k + 1)) ω)
                (bmK W tₙ (t (k + 1)) ω) -
              uldSigma γ u • (bmH W tₙ (t (k + 1)) ω - (6 : ℝ) • bmK W tₙ (t (k + 1)) ω) :=
          funext fun ω ↦ by
            rw [quicsortProcess_succ, hsub, quicsortNext_snd]
            exact (quicsortNext_quadraticPotential 144 γ u h _ _ _ _ _).2
        rw [h1_eq, h2_eq]
        exact ⟨((ih.1.const_smul (qMat11 144 γ u h)).add
            ((ih.2.add hS).const_smul (qMat12 144 γ u h))).add (hC.const_smul (qXC 144 γ u h)),
          (((ih.1.const_smul (qMat21 144 γ u h)).add
            ((ih.2.add hS).const_smul (qMat22 144 γ u h))).add
            (hC.const_smul (qVC 144 γ u h))).sub hD⟩
  obtain ⟨h11, h12, h21, h22⟩ := qMat_instability_bounds
  have hint_Q : ∀ n : ℕ,
      (2 : ℝ) ^ n ≤ ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 0 ∂P ∧
      0 ≤ ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).2 0 ∂P := by
    intro n
    induction n with
    | zero =>
        have hx0_int : ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) 0 ω).1 0 ∂P = 1 := by
          simp [quicsortProcess_zero, X₀]
        have hv0_int : ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) 0 ω).2 0 ∂P = 0 := by
          simp_rw [quicsortProcess_zero]
          have hlaw0 : HasLaw (fun ω ↦ v₀ ω 0) (gaussianReal 0 u.toNNReal) P :=
            (hasLaw_coord_gaussianVec zero_le_one 0).comp hv₀
          rw [hlaw0.integral_eq, integral_id_gaussianReal]
        rw [hx0_int, hv0_int]; norm_num
    | succ k ih =>
        let tₙ : ℝ≥0 := ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh0.le⟩
        have hlt : (tₙ : ℝ) < t (k + 1) := by
          change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
        have hsub : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
        let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hint_zero_bm : ∀ j : Fin 4, ∫ ω, bmVec j W tₙ (t (k + 1)) ω 0 ∂P = 0 := fun j ↦ by
          have hi := (memLp_bmVec hW tₙ hlt j 2).integrable one_le_two
          change ∫ ω, e0 (bmVec j W tₙ (t (k + 1)) ω) ∂P = 0
          rw [e0.integral_comp_comm hi, integral_bmVec_eq_zero hW tₙ hlt j, map_zero]
        have hiW : Integrable (fun ω ↦ bmW W tₙ (t (k + 1)) ω 0) P :=
          (memLp_coord0 (memLp_bmW hW tₙ hlt 2) 0).integrable one_le_two
        have hiH : Integrable (fun ω ↦ bmH W tₙ (t (k + 1)) ω 0) P :=
          (memLp_coord0 (memLp_bmH hW tₙ hlt 2) 0).integrable one_le_two
        have hiK : Integrable (fun ω ↦ bmK W tₙ (t (k + 1)) ω 0) P :=
          (memLp_coord0 (memLp_bmK hW tₙ hlt 2) 0).integrable one_le_two
        have hiQ1 : Integrable
            (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 0) P :=
          (memLp_coord0 (hQ_mem k).1 0).integrable one_le_two
        have hiQ2 : Integrable
            (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 0) P :=
          (memLp_coord0 (hQ_mem k).2 0).integrable one_le_two
        have hW0 : ∫ ω, bmW W tₙ (t (k + 1)) ω 0 ∂P = 0 := by
          simpa only [bmVec_zero] using hint_zero_bm 0
        have hH0 : ∫ ω, bmH W tₙ (t (k + 1)) ω 0 ∂P = 0 := by
          simpa only [bmVec_one] using hint_zero_bm 1
        have hK0 : ∫ ω, bmK W tₙ (t (k + 1)) ω 0 ∂P = 0 := by
          simpa only [bmVec_two] using hint_zero_bm 2
        have htₙ : (tₙ : ℝ) = t k := rfl
        have h1_int :
            ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) (k + 1) ω).1 0 ∂P =
              qMat11 144 γ u h *
                  (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 0 ∂P) +
                qMat12 144 γ u h *
                  (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 0 ∂P) := by
          have hfn : (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) (k + 1) ω).1 0) =
              fun ω ↦ qMat11 144 γ u h *
                  (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 0 +
                (qMat12 144 γ u h *
                    (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 0 +
                  ((qMat12 144 γ u h * uldSigma γ u) * bmH W tₙ (t (k + 1)) ω 0 +
                    (6 * qMat12 144 γ u h * uldSigma γ u -
                        12 * qXC 144 γ u h * uldSigma γ u) * bmK W tₙ (t (k + 1)) ω 0 +
                    (qXC 144 γ u h * uldSigma γ u) * bmW W tₙ (t (k + 1)) ω 0)) := funext fun ω ↦ by
            rw [quicsortProcess_succ, hsub, quicsortNext_fst,
              (quicsortNext_quadraticPotential 144 γ u h _ _ _ _ _).1, htₙ]
            simp only [quicsortC_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hfn]
          exact integral_lincomb_bm_eq hiQ1 hiQ2 hiH hiK hiW hH0 hK0 hW0 _ _ _ _ _
        have h2_int :
            ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) (k + 1) ω).2 0 ∂P =
              qMat21 144 γ u h *
                  (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 0 ∂P) +
                qMat22 144 γ u h *
                  (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 0 ∂P) := by
          have hfn : (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) (k + 1) ω).2 0) =
              fun ω ↦ qMat21 144 γ u h *
                  (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 0 +
                (qMat22 144 γ u h *
                    (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 0 +
                  ((qMat22 144 γ u h * uldSigma γ u - uldSigma γ u) *
                      bmH W tₙ (t (k + 1)) ω 0 +
                    (6 * qMat22 144 γ u h * uldSigma γ u + 6 * uldSigma γ u -
                        12 * qVC 144 γ u h * uldSigma γ u) * bmK W tₙ (t (k + 1)) ω 0 +
                    (qVC 144 γ u h * uldSigma γ u) * bmW W tₙ (t (k + 1)) ω 0)) := funext fun ω ↦ by
            rw [quicsortProcess_succ, hsub, quicsortNext_snd,
              (quicsortNext_quadraticPotential 144 γ u h _ _ _ _ _).2, htₙ]
            simp only [quicsortC_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hfn]
          exact integral_lincomb_bm_eq hiQ1 hiQ2 hiH hiK hiW hH0 hK0 hW0 _ _ _ _ _
        rw [h1_int, h2_int]
        have hx_pos : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
        refine ⟨?_, add_nonneg (mul_nonneg h21 (hx_pos.trans ih.1)) (mul_nonneg h22 ih.2)⟩
        calc (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          _ ≤ qMat11 144 24 1 1 *
                (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).1 0 ∂P) +
              qMat12 144 24 1 1 *
                (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) k ω).2 0 ∂P) := by
              nlinarith [ih.1, ih.2]
  have hQ_norm_ge : ∀ n : ℕ,
      (2 : ℝ) ^ n ≤ lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1) 2 P :=
    fun n ↦ by
      have hm := (hQ_mem n).1
      have hcoord : (2 : ℝ) ^ n ≤
          ‖∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P‖ := by
        have hid : (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 0 ∂P) =
            (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P) 0 := by
          let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
          change (∫ ω, e0 (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P) =
            e0 (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P)
          exact e0.integral_comp_comm (hm.integrable one_le_two)
        calc (2 : ℝ) ^ n ≤
              ∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 0 ∂P :=
            (hint_Q n).1
          _ = (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P) 0 := hid
          _ ≤ |(∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P) 0| :=
            le_abs_self _
          _ ≤ ‖∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P‖ :=
            PiLp.norm_apply_le
              (∫ ω, (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 ∂P) 0
      exact hcoord.trans (norm_integral_le_lpNorm_two hm)
  refine ⟨Ω, mΩ, P, W, X₀, x₀, v₀, ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, le_rfl,
    Measure.dirac.isProbabilityMeasure, hμ₀_mem, hW, hz₀, hX₀_mem, hX₀_law, hv₀, hind_XV,
    hind_W2, hind_W3, fun n ↦ ?_⟩
  have hmem_qn := (hQ_mem n).1
  have htn_nn : 0 ≤ t n := mul_nonneg (Nat.cast_nonneg n) hh0.le
  have hind_uld : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
    hind_W_xv
  have huld_law : HasLaw (uldPos f γ u W x₀ v₀ (t n)) (targetGibbsMeasure f) P :=
    hasLaw_uldPos_targetGibbsMeasure ha1 ha2 hγ.le hu hW hz₀ hind_uld htn_nn
  have hmem_uld : MemLp (uldPos f γ u W x₀ v₀ (t n)) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id huld_law.aemeasurable).mp
      (huld_law.map_eq.symm ▸ ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top)
  have hlp_uld : lpNorm (uldPos f γ u W x₀ v₀ (t n)) 2 P = lpNorm x₀ 2 P := by
    simp only [lpNorm]
    have h1 := eLpNorm_map_measure (p := 2) aestronglyMeasurable_id huld_law.aemeasurable
    have h2 := eLpNorm_map_measure (p := 2) aestronglyMeasurable_id hx₀.aemeasurable
    rw [huld_law.map_eq] at h1
    rw [hx₀.map_eq] at h2
    simp only [Function.id_comp] at h1 h2
    rw [← h1, ← h2]
  have htri : lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1) 2 P ≤
      lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
        uldPos f γ u W x₀ v₀ (t n) ω) 2 P + lpNorm (uldPos f γ u W x₀ v₀ (t n)) 2 P := by
    have heq : (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1) =
        (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
          uldPos f γ u W x₀ v₀ (t n) ω) + uldPos f γ u W x₀ v₀ (t n) := by
      ext ω; simp
    rw [heq]
    exact lpNorm_add_le (hmem_qn.sub hmem_uld) one_le_two
  have hL2_lb : (2 : ℝ) ^ n - lpNorm x₀ 2 P ≤
      lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1 -
        uldPos f γ u W x₀ v₀ (t n) ω) 2 P := by
    linarith [hQ_norm_ge n, hlp_uld]
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have : IsProbabilityMeasure (P.map (fun ω ↦
      (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1)) :=
    (Measure.isProbabilityMeasure_map_iff hmem_qn.aemeasurable).mpr inferInstance
  obtain ⟨πₙ, hπₙ_coup, hπₙ_opt⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := (2 : ℝ≥0∞)) two_ne_zero ENNReal.ofNat_ne_top
    (P.map (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1))
    (targetGibbsMeasure f)
    ⟨_, TauCeti.isCoupling_prod _ _⟩
  have : IsProbabilityMeasure πₙ := hπₙ_coup.isProbabilityMeasure
  have hmem_fst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      2 πₙ := by
    refine memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable |>.mp ?_
    change MemLp id 2 πₙ.fst
    rw [hπₙ_coup.fst_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmem_qn.aemeasurable).mpr hmem_qn
  have hmem_snd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      2 πₙ := by
    refine memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable |>.mp ?_
    change MemLp id 2 πₙ.snd
    rw [hπₙ_coup.snd_eq]
    exact ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top
  have hlp_fst : lpNorm (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _) 2 πₙ =
      lpNorm (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1) 2 P := by
    simp only [lpNorm]
    have h1 := eLpNorm_map_measure (p := 2) aestronglyMeasurable_id
      (measurable_fst : Measurable (Prod.fst :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)).aemeasurable (μ := πₙ)
    have h2 := eLpNorm_map_measure (p := 2) aestronglyMeasurable_id hmem_qn.aemeasurable
    change eLpNorm id 2 πₙ.fst = _ at h1
    rw [hπₙ_coup.fst_eq] at h1
    simp only [Function.id_comp] at h1 h2
    rw [← h1, ← h2]
  have hlp_snd : lpNorm (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _) 2 πₙ =
      lpNorm x₀ 2 P := by
    simp only [lpNorm]
    have h1 := eLpNorm_map_measure (p := 2) aestronglyMeasurable_id
      (measurable_snd : Measurable (Prod.snd :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)).aemeasurable (μ := πₙ)
    have h2 := eLpNorm_map_measure (p := 2) aestronglyMeasurable_id hx₀.aemeasurable
    change eLpNorm id 2 πₙ.snd = _ at h1
    rw [hπₙ_coup.snd_eq] at h1
    rw [hx₀.map_eq] at h2
    simp only [Function.id_comp] at h1 h2
    rw [← h1, ← h2]
  have hW2_eq : (wassersteinEDist 2 (P.map (fun ω ↦
      (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1)) (targetGibbsMeasure f)).toReal =
      lpNorm (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 - z.2) 2 πₙ := by
    rw [← hπₙ_opt, lpNorm]
    congr 1
    exact eLpNorm_congr_eNorm_ae measurable_edist.aestronglyMeasurable
      (hmem_fst.sub hmem_snd).aestronglyMeasurable
      (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
  have htri_coup :
      lpNorm (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _) 2 πₙ ≤
        lpNorm (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 - z.2) 2 πₙ +
        lpNorm (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _) 2 πₙ := by
    have htri := lpNorm_add_le
      (f := fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 - z.2)
      (g := Prod.snd) (hmem_fst.sub hmem_snd) one_le_two
    have heq :
        ((fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 - z.2) + Prod.snd) =
          Prod.fst := by ext z; simp
    rwa [heq] at htri
  have hW2_lb : (2 : ℝ) ^ n - lpNorm x₀ 2 P ≤
      (wassersteinEDist 2 (P.map (fun ω ↦
        (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n ω).1))
        (targetGibbsMeasure f)).toReal := by
    linarith [hQ_norm_ge n, hlp_fst, hlp_snd, hW2_eq, htri_coup]
  exact ⟨hmem_qn, hL2_lb, hW2_lb⟩

/-- Counterexample to `thm:global_error_bound` (line 357) and `thm:global_error_bound_app`
(line 1993) when `h <= quicsortMaxStep γ u m M₁` is weakened to `0 < h <= 1`: at `h = 1`, `d = 2`,
`f = quadraticPotential 144` (`m = M₁ = 144`, `M₂ = M₃ = 0`), `u = 1`, and `γ = 24 = 2 √(u M₁)`,
every standing hypothesis holds while the QUICSORT iterates diverge geometrically, refuting all
three orders of exponential global `L_2` convergence. -/
theorem erratum_global_error_bound_omits_small_step :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 144
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      HasPotentialA1 144 f ∧ HasPotentialA2 144 f ∧
      HasPotentialA3 0 f ∧ HasPotentialA4 0 f ∧
      0 < (24 : ℝ) ∧ 0 < (1 : ℝ) ∧ 2 * Real.sqrt (1 * 144) ≤ (24 : ℝ) ∧
      0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      IsStandardBrownianVec W P ∧
      HasLaw (fun ω ↦ phasePack 2 (x₀ ω, v₀ ω)) (gibbsMeasure f 1) P ∧
      MemLp X₀ 2 P ∧
      IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      ¬ ∃ (α c C : ℝ), 0 < α ∧ ∀ n : ℕ,
        let Q := quicsortProcess f 24 1 (fun k ↦ (k : ℝ) * 1) W (fun ω ↦ (X₀ ω, v₀ ω)) n
        lpNorm (fun ω ↦ (Q ω).1 - uldPos f 24 1 W x₀ v₀ ((n : ℝ) * 1) ω) 2 P ≤
          c * Real.exp (-((n : ℝ) * α * 1)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P + C := by
  obtain ⟨Ω, mΩ, P, W, X₀, x₀, v₀, ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, hh1,
    _, _, hW, hz₀, hX₀_mem, _, _, _, _, hind3, hdiv⟩ := divergence_counterexample_core
  refine ⟨Ω, mΩ, P, W, X₀, x₀, v₀, ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, hh1,
    hW, hz₀, hX₀_mem, hind3, ?_⟩
  rintro ⟨α, c, C, hα, hbd⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (lpNorm x₀ 2 P + |c| * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P + C + 1) one_lt_two
  have hexp_le : Real.exp (-((n : ℝ) * α * 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hα.le)
      one_pos.le))
  have hcmul : c * Real.exp (-((n : ℝ) * α * 1)) ≤ |c| := by
    calc c * Real.exp (-((n : ℝ) * α * 1))
        ≤ |c * Real.exp (-((n : ℝ) * α * 1))| := le_abs_self _
      _ = |c| * Real.exp (-((n : ℝ) * α * 1)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg c)
      _ = |c| := mul_one _
  have h1 := (hdiv n).2.1
  have h2 := hbd n
  have h3 : c * Real.exp (-((n : ℝ) * α * 1)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P ≤
      |c| * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P :=
    mul_le_mul_of_nonneg_right hcmul lpNorm_nonneg
  linarith

/-- Counterexample to `thm:W2_convergence` (line 142) without `h <= quicsortMaxStep γ u m M₁`:
at `h = 1`, `d = 2`, `f = quadraticPotential 144`, `u = 1`, and `γ = 24 = 2 √(u M₁)`, all
hypotheses stated in `thm:W2_convergence` hold while `W_2(Law(X_n), π)` grows as `2^n`,
contradicting the claimed `O(h^3)` exponential convergence bound for any constants `β > 0, c, C`. -/
theorem erratum_W2_convergence_omits_small_step :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 144
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (EuclideanSpace.single 0 1)
    HasPotentialA1 144 f ∧ HasPotentialA2 144 f ∧
    HasPotentialA3 0 f ∧ HasPotentialA4 0 f ∧
    0 < (24 : ℝ) ∧ 0 < (1 : ℝ) ∧ 2 * Real.sqrt (1 * 144) ≤ (24 : ℝ) ∧
    0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
    IsProbabilityMeasure μ₀ ∧ MemLp id 2 μ₀ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (X₀ V₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      IsStandardBrownianVec W P ∧ HasLaw X₀ μ₀ P ∧ HasLaw V₀ (gaussianVec 1) P ∧
      IndepFun X₀ V₀ P ∧
      IndepFun (fun ω ↦ (X₀ ω, V₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      ¬ ∃ (β c C : ℝ), 0 < β ∧ ∀ n : ℕ,
        let μₙ := P.map (fun ω ↦
          (quicsortProcess f 24 1 (fun k ↦ (k : ℝ) * 1) W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).1)
        (wassersteinEDist 2 μₙ (targetGibbsMeasure f)).toReal ≤
          c * Real.exp (-((n : ℝ) * β * 1)) *
              (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal +
            C * ((2 : ℕ) : ℝ) ^ (1.5 : ℝ) * (1 : ℝ) ^ 3 := by
  obtain ⟨Ω, mΩ, P, W, X₀, x₀, v₀, ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, hh1,
    hμ₀_prob, hμ₀_mem, hW, _, _, hX₀_law, hv₀_law, hind_XV, hind_W2, _, hdiv⟩ :=
    divergence_counterexample_core
  refine ⟨ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, hh1, hμ₀_prob, hμ₀_mem,
    Ω, mΩ, P, W, X₀, v₀, hW, hX₀_law, hv₀_law, hind_XV, hind_W2, ?_⟩
  rintro ⟨β, c, C, hβ, hbd⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (lpNorm x₀ 2 P + |c| * (wassersteinEDist 2 (Measure.dirac (EuclideanSpace.single 0 1))
      (targetGibbsMeasure (quadraticPotential (d := 2) 144))).toReal +
      C * ((2 : ℕ) : ℝ) ^ (1.5 : ℝ) * (1 : ℝ) ^ 3 + 1) one_lt_two
  have hexp_le : Real.exp (-((n : ℝ) * β * 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hβ.le)
      one_pos.le))
  have hcmul : c * Real.exp (-((n : ℝ) * β * 1)) ≤ |c| := by
    calc c * Real.exp (-((n : ℝ) * β * 1))
        ≤ |c * Real.exp (-((n : ℝ) * β * 1))| := le_abs_self _
      _ = |c| * Real.exp (-((n : ℝ) * β * 1)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg c)
      _ = |c| := mul_one _
  have h1 := (hdiv n).2.2
  have h2 := hbd n
  have h3 : c * Real.exp (-((n : ℝ) * β * 1)) *
      (wassersteinEDist 2 (Measure.dirac (EuclideanSpace.single 0 1))
        (targetGibbsMeasure (quadraticPotential (d := 2) 144))).toReal ≤
      |c| * (wassersteinEDist 2 (Measure.dirac (EuclideanSpace.single 0 1))
        (targetGibbsMeasure (quadraticPotential (d := 2) 144))).toReal :=
    mul_le_mul_of_nonneg_right hcmul ENNReal.toReal_nonneg
  linarith

end GlobalDivergenceCounterexample

end Papers.arxiv_2508_16485

end
