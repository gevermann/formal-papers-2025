module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.FullyKnown
public import Papers.arxiv_2508_01032.IntegratedRobust

/-!
# Compiled-Source Discrepancy Counterexamples for `arXiv:2508.01032`

Formalizes compiling counterexamples on genuine canonical carriers satisfying all standing
assumptions of "Service Time Window Design in Last-Mile Delivery" (`arXiv:2508.01032`),
documenting four compiled-source discrepancies:

1. **Proposition 2 equality case** (`prop2_equality_counterexample`,
   `FullyKnown.tex:55-64`): at `a_w / a_ℓ + a_w / a_u = 1`, the joint-confidence RHS vanishes, so
   the joint-confidence sets collapse to `Set.univ` (or `Set.Ici 0` when restricted to `ℝ≥0`) and
   fail to pick out the unique optimal window `(ℓ̄, ū) = (3/2, 3/2)`.
2. **Proposition 4 non-unit denominator** (`prop4_nonunit_counterexample`,
   `PartiallyKnown.tex:48-57`): replacing `√(a_P² - (a_P - 2a_w)²)` by `√(1 - (a_P - 2a_w)²)`
   produces a strictly suboptimal window when `a_P < 1`.
3. **Proposition 6 mean-ambiguity drop and nonnegativity condition**
   (`prop6_alpha1_counterexample`, `prop6_order_violation_counterexample`,
   `Integrated.tex:155-175`, `AppendixF.tex:21-29`): with positive uncertainty radii
   `0 < α₁` and `0 < α₂`, omitting `2 a_w^k √(α₁ (y^k)ᵀ Ĉ y^k)` yields
   `sInf RM_paper < sInf OM_DRO`, and omitting nonnegativity allows
   `droAmbiguityOptLower < 0` with `sInf RM_exact < sInf OM_DRO`.
4. **Outer-approximation subgradient diagonal entry** (`paperOA_cut_invalid_fin3`,
   `Integrated.tex:220`): using `σ_{ij}²` instead of `σ_{ij}² + α₂` (with `0 < α₁, α₂`) yields a
   false supporting cut strictly separating a feasible strictly lower-variance route in `MP(RM)`.

All results are proved under standard Lean axioms. See `README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Papers.arxiv_2508_01032

section Prop2Counterexample

private lemma continuous_uniformEmbed :
    Continuous (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)

/-- **Erratum 1 counterexample (`FullyKnown.tex:55-64`)**: on `EuclideanSpace ℝ (Fin 1)` with
`τ = arrivalTime ![1]` distributed uniformly on `(1, 2)` and weights `(a_w, a_ℓ, a_u) = (1/2, 1, 1)`
(`ratioSum = 1`, allowed by `a_w/a_ℓ + a_w/a_u ≤ 1`), the joint-confidence RHS equals `0`. Thus
the unrestricted and `≥ 0` lower confidence sets have no greatest element, the unrestricted upper
confidence set has no least element, and the least nonnegative element `0` differs from the
unique optimal upper bound `ū = 3/2`. -/
theorem prop2_equality_counterexample :
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (TauCeti.Probability.uniformMeasure (1 : ℝ) 2).map emb
    let τ : EuclideanSpace ℝ (Fin 1) → ℝ := arrivalTime (![1] : Fin 1 → ℝ)
    let w : TimeWindowWeights :=
      { aW := 1 / 2, aL := 1, aU := 1
        aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
        aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
    let l_bar := stochOptLower (P.map τ) w
    let u_bar := stochOptUpper (P.map τ) w
    IsProbabilityMeasure P ∧ Integrable τ P ∧ (∀ᵐ t ∂P, ∀ a, 0 ≤ t.ofLp a) ∧
    NullSingletonClass (P.map τ) ∧ w.ratioSum = 1 ∧ 1 - w.aW / w.aL - w.aW / w.aU = 0 ∧
    l_bar = 3 / 2 ∧ u_bar = 3 / 2 ∧ IsWindowFeasible l_bar u_bar ∧
    (∀ l' u', stochWindowCost P τ w l_bar u_bar ≤ stochWindowCost P τ w l' u') ∧
    (¬ ∃ m : ℝ, IsGreatest {l : ℝ | P.real {t | l ≤ τ t ∧ τ t ≤ u_bar} ≥
      1 - w.aW / w.aL - w.aW / w.aU} m) ∧
    (¬ ∃ m : ℝ, IsGreatest {l : ℝ | 0 ≤ l ∧ P.real {t | l ≤ τ t ∧ τ t ≤ u_bar} ≥
      1 - w.aW / w.aL - w.aW / w.aU} m) ∧
    (¬ ∃ m : ℝ, IsLeast {u : ℝ | P.real {t | l_bar ≤ τ t ∧ τ t ≤ u} ≥
      1 - w.aW / w.aL - w.aW / w.aU} m) ∧
    (IsLeast {u : ℝ | 0 ≤ u ∧ P.real {t | l_bar ≤ τ t ∧ τ t ≤ u} ≥
      1 - w.aW / w.aL - w.aW / w.aU} 0 ∧ u_bar ≠ 0) := by
  intro emb P τ w l_bar u_bar
  have h12 : (1 : ℝ) < 2 := by norm_num
  let U := TauCeti.Probability.uniformMeasure (1 : ℝ) 2
  have hU_prob : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h12
  have hemb_meas : Measurable emb := continuous_uniformEmbed.measurable
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hemb_meas.aemeasurable).mpr hU_prob
  have hcomp : τ ∘ emb = id := funext fun x ↦ by
    simp [τ, emb]
  have hmap : P.map τ = U := by
    rw [show P = U.map emb from rfl,
      Measure.map_map (measurable_arrivalTime (![1] : Fin 1 → ℝ)) hemb_meas, hcomp, Measure.map_id]
  have hU_null : NullSingletonClass U := nullSingletonClass_uniformMeasure 1 2
  have hnull : NullSingletonClass (P.map τ) := hmap ▸ hU_null
  have hint_U : Integrable id U := integrable_id_uniformMeasure 1 2
  have hint_τ : Integrable τ P := by
    rw [show P = U.map emb from rfl]
    refine (integrable_map_measure (continuous_arrivalTime _).aestronglyMeasurable
      hemb_meas.aemeasurable).mpr ?_
    change Integrable (τ ∘ emb) U
    rwa [hcomp]
  have hae_nonneg : ∀ᵐ t ∂P, ∀ a, 0 ≤ t.ofLp a := by
    have hmeas : MeasurableSet {t : EuclideanSpace ℝ (Fin 1) | ∀ a, 0 ≤ t.ofLp a} := by
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun a ↦ measurableSet_le measurable_const
        ((continuous_apply a).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).continuous).measurable
    rw [show P = U.map emb from rfl, ae_map_iff hemb_meas.aemeasurable hmeas]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx a ↦ by
      fin_cases a; exact (by linarith [hx.1] : (0 : ℝ) ≤ x)
  have hratio : w.ratioSum = 1 := by
    rw [TimeWindowWeights.ratioSum_def]; norm_num [w]
  have hrhs0 : 1 - w.aW / w.aL - w.aW / w.aU = 0 := by norm_num [w]
  have hstrict : StrictMonoOn (cdf U) (cdf U ⁻¹' Set.Ioo 0 1) := by
    intro x hx y hy hxy
    simp only [U, Set.mem_preimage, Set.mem_Ioo, TauCeti.Probability.cdf_uniformMeasure h12]
      at hx hy ⊢
    split_ifs at hx hy ⊢ <;> linarith
  have hl_eq : l_bar = 3 / 2 := by
    dsimp only [l_bar]; rw [hmap, stochOptLower_def]
    refine Measure.upperQuantile_eq_of_cdf_eq U hstrict ?_ ?_
    · simp only [U, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
    · norm_num [w]
  have hu_eq : u_bar = 3 / 2 := by
    dsimp only [u_bar]; rw [hmap, stochOptUpper_def]
    refine Measure.quantile_eq_of_cdf_eq U hstrict ?_ ?_
    · simp only [U, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
    · norm_num [w]
  have hcdfL : cdf (P.map τ) l_bar = w.aW / w.aL := by
    rw [hmap, hl_eq]; simp only [U, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
  have hcdfU : cdf (P.map τ) u_bar = 1 - w.aW / w.aU := by
    rw [hmap, hu_eq]; simp only [U, TauCeti.Probability.cdf_uniformMeasure h12]; norm_num [w]
  have hmin := isMin_stochWindowCost_of_cdf_eq hint_τ hcdfL hcdfU
  have hsetL_univ :
      {l : ℝ | P.real {t | l ≤ τ t ∧ τ t ≤ u_bar} ≥ 1 - w.aW / w.aL - w.aW / w.aU} =
        Set.univ := by
    ext l; simp only [hrhs0, ge_iff_le, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ENNReal.toReal_nonneg
  have hsetL_nonneg :
      {l : ℝ | 0 ≤ l ∧ P.real {t | l ≤ τ t ∧ τ t ≤ u_bar} ≥ 1 - w.aW / w.aL - w.aW / w.aU} =
        Set.Ici 0 := by
    ext l; simp only [hrhs0, ge_iff_le, Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro _; exact ENNReal.toReal_nonneg
  have hsetU_univ :
      {u : ℝ | P.real {t | l_bar ≤ τ t ∧ τ t ≤ u} ≥ 1 - w.aW / w.aL - w.aW / w.aU} =
        Set.univ := by
    ext u; simp only [hrhs0, ge_iff_le, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ENNReal.toReal_nonneg
  have hsetU_nonneg :
      {u : ℝ | 0 ≤ u ∧ P.real {t | l_bar ≤ τ t ∧ τ t ≤ u} ≥ 1 - w.aW / w.aL - w.aW / w.aU} =
        Set.Ici 0 := by
    ext u; simp only [hrhs0, ge_iff_le, Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro _; exact ENNReal.toReal_nonneg
  refine ⟨hP_prob, hint_τ, hae_nonneg, hnull, hratio, hrhs0, hl_eq, hu_eq,
    ⟨by rw [hl_eq]; norm_num, by rw [hl_eq, hu_eq]⟩, hmin, ?_, ?_, ?_, ?_⟩
  · rw [hsetL_univ]; rintro ⟨m, _, hm⟩
    have := hm (Set.mem_univ (m + 1)); linarith
  · rw [hsetL_nonneg]; rintro ⟨m, _, hm⟩
    have := hm (show max m 0 + 1 ∈ Set.Ici (0 : ℝ) from by
      dsimp [Set.Ici]; linarith [le_max_right m 0])
    linarith [le_max_left m 0]
  · rw [hsetU_univ]; rintro ⟨m, _, hm⟩
    have := hm (Set.mem_univ (m - 1)); linarith
  · rw [hsetU_nonneg]
    exact ⟨⟨by simp, fun u hu ↦ hu⟩, by rw [hu_eq]; norm_num⟩

end Prop2Counterexample

section Prop4Counterexample

/-- Paper's stated Proposition 4 lower bound formula (`eq:lbar_robust`,
`PartiallyKnown.tex:54`). -/
@[expose] noncomputable def paperProp4Lower {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ μ.ofLp - ((w.aL - 2 * w.aW) / √(1 - (w.aL - 2 * w.aW) ^ 2)) * √(arrivalVar C y)

/-- Definitional unfolding of `paperProp4Lower`. -/
lemma paperProp4Lower_def {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    paperProp4Lower w μ C y =
      y ⬝ᵥ μ.ofLp -
        ((w.aL - 2 * w.aW) / √(1 - (w.aL - 2 * w.aW) ^ 2)) * √(arrivalVar C y) := rfl

/-- Paper's stated Proposition 4 upper bound formula (`eq:ubar_robust`,
`PartiallyKnown.tex:56`). -/
@[expose] noncomputable def paperProp4Upper {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ μ.ofLp + ((w.aU - 2 * w.aW) / √(1 - (w.aU - 2 * w.aW) ^ 2)) * √(arrivalVar C y)

/-- Definitional unfolding of `paperProp4Upper`. -/
lemma paperProp4Upper_def {A : Type*} [Fintype A]
    (w : TimeWindowWeights) (μ : EuclideanSpace ℝ A) (C : Matrix A A ℝ) (y : A → ℝ) :
    paperProp4Upper w μ C y =
      y ⬝ᵥ μ.ofLp +
        ((w.aU - 2 * w.aW) / √(1 - (w.aU - 2 * w.aW) ^ 2)) * √(arrivalVar C y) := rfl

/-- **Erratum 2 counterexample (`PartiallyKnown.tex:48-57`)**: on `Fin 2` with correlated
positive-definite covariance `[[2, 1/2], [1/2, 1]]`, `μ = (10, 10)`, `y = (1, 1)`, and weights
`(a_w, a_ℓ, a_u) = (1/10, 1/2, 1/2)` (`a_w / a_ℓ = a_w / a_u = 1/5 < 1/2`), the paper's formula
`(paperProp4Lower, paperProp4Upper)` produces a strictly suboptimal worst-case cost
`41 / (5 √91) > 4 / 5` over `FixedMomentFamily μ C`. -/
theorem prop4_nonunit_counterexample :
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 1 / 2
    let y : Fin 2 → ℝ := ![1, 1]
    let w : TimeWindowWeights :=
      { aW := 1 / 10, aL := 1 / 2, aU := 1 / 2
        aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
        aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
    C.PosDef ∧ (FixedMomentFamily μ C).Nonempty ∧
    w.aW / w.aL < 1 / 2 ∧ w.aW / w.aU < 1 / 2 ∧ w.ratioSum < 1 ∧
    IsWindowFeasible (droOptLower w μ C y) (droOptUpper w μ C y) ∧
    IsWindowFeasible (paperProp4Lower w μ C y) (paperProp4Upper w μ C y) ∧
    fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) <
      fixedMomentCost w μ C y (paperProp4Lower w μ C y) (paperProp4Upper w μ C y) ∧
    windowCost w.aW w.aL w.aU
        (fun l' ↦ sSup ((fun P ↦ ∫ t, earliness (arrivalTime y t) l' ∂P) ''
          FixedMomentFamily μ C))
        (fun u' ↦ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime y t) u' ∂P) ''
          FixedMomentFamily μ C))
        (droOptLower w μ C y) (droOptUpper w μ C y) <
      windowCost w.aW w.aL w.aU
        (fun l' ↦ sSup ((fun P ↦ ∫ t, earliness (arrivalTime y t) l' ∂P) ''
          FixedMomentFamily μ C))
        (fun u' ↦ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime y t) u' ∂P) ''
          FixedMomentFamily μ C))
        (paperProp4Lower w μ C y) (paperProp4Upper w μ C y) := by
  intro μ C y w
  have hC_pos : C.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · have hq : star z ⬝ᵥ (C *ᵥ z) =
          (z 0 + z 1 / 2) ^ 2 + z 0 ^ 2 + (3 / 4 : ℝ) * z 1 ^ 2 := by
        simp [C, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hnz : 0 < z 0 ^ 2 + (3 / 4 : ℝ) * z 1 ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        exact hz (funext fun i ↦ by fin_cases i <;> assumption)
      linarith [sq_nonneg (z 0 + z 1 / 2)]
  have hPSD := hC_pos.posSemidef
  have hmean : y ⬝ᵥ μ.ofLp = 20 := by
    simp [y, μ, dotProduct, Fin.sum_univ_two]; norm_num
  have hvar : arrivalVar C y = 4 := by
    simp [arrivalVar_def, C, y, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hsqrt4 : (√(arrivalVar C y) : ℝ) = 2 := by
    rw [hvar, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcoeff : droWingCoeff w.aW w.aL = 3 / 4 := by
    rw [droWingCoeff_def, show w.aW * (w.aL - w.aW) = (2 / 10) ^ 2 by norm_num [w],
      Real.sqrt_sq (by norm_num)]
    norm_num [w]
  have hoptL : droOptLower w μ C y = 37 / 2 := by
    rw [droOptLower_def, hmean, hcoeff, hsqrt4]; norm_num
  have hoptU : droOptUpper w μ C y = 43 / 2 := by
    have hcoeffU : droWingCoeff w.aW w.aU = 3 / 4 := hcoeff
    rw [droOptUpper_def, hmean, hcoeffU, hsqrt4]; norm_num
  have hpcoeff : (w.aL - 2 * w.aW) / √(1 - (w.aL - 2 * w.aW) ^ 2) = 3 / √91 := by
    have h1 : (1 - (w.aL - 2 * w.aW) ^ 2 : ℝ) = 91 / 100 := by norm_num [w]
    rw [h1, Real.sqrt_div (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show w.aL - 2 * w.aW = 3 / 10 by norm_num [w]]
    ring
  have h91 : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
  have h91_gt : (6 : ℝ) < √91 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hpL : paperProp4Lower w μ C y = 20 - 6 / √91 := by
    rw [paperProp4Lower_def, hmean, hpcoeff, hsqrt4]; ring
  have hpU : paperProp4Upper w μ C y = 20 + 6 / √91 := by
    have h2 : (w.aU - 2 * w.aW) / √(1 - (w.aU - 2 * w.aW) ^ 2) = 3 / √91 := hpcoeff
    rw [paperProp4Upper_def, hmean, h2, hsqrt4]; ring
  have hfeas_p : IsWindowFeasible (paperProp4Lower w μ C y) (paperProp4Upper w μ C y) := by
    rw [isWindowFeasible_iff, hpL, hpU]
    have hpos : (0 : ℝ) < 6 / √91 := div_pos (by norm_num) h91
    have hfrac : (6 / √91 : ℝ) < 1 := (div_lt_one h91).mpr h91_gt
    exact ⟨by linarith, by linarith⟩
  have hcost_opt : fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) = 4 / 5 := by
    rw [fixedMomentCost_droOpt_eq (by norm_num [w]) (by norm_num [w]) μ hPSD y, hsqrt4,
      show w.aW * (w.aL - w.aW) = (1 / 5) ^ 2 by norm_num [w], Real.sqrt_sq (by norm_num)]
    norm_num [w]
  have hscarf_p : scarfBound (-(6 / √91)) 4 = 7 / √91 := by
    rw [scarfBound_def]
    have hsq : 4 + (-(6 / √91)) ^ 2 = (20 / √91) ^ 2 := by
      rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; field_simp; norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]; ring
  have hcost_p :
      fixedMomentCost w μ C y (paperProp4Lower w μ C y) (paperProp4Upper w μ C y) =
        41 / (5 * √91) := by
    rw [fixedMomentCost_def, hpL, hpU, hmean, hvar]
    have hm1 : 20 - 6 / √91 - 20 = -(6 / √91) := by ring
    have hm2 : 20 - (20 + 6 / √91) = -(6 / √91) := by ring
    rw [hm1, hm2, hscarf_p]
    norm_num [w]; ring
  have hlt :
      fixedMomentCost w μ C y (droOptLower w μ C y) (droOptUpper w μ C y) <
        fixedMomentCost w μ C y (paperProp4Lower w μ C y) (paperProp4Upper w μ C y) := by
    rw [hcost_opt, hcost_p, lt_div_iff₀ (by positivity)]
    have hlt91 : 4 * (5 * √91) / 5 = 4 * √91 := by ring
    have hbound : 4 * √91 < 41 := by
      rw [show (4 : ℝ) * √91 = √(16 * 91) by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hlt_sSup := hlt
  rw [fixedMomentCost_eq_sSup w μ hPSD y (droOptLower w μ C y) (droOptUpper w μ C y),
    fixedMomentCost_eq_sSup w μ hPSD y (paperProp4Lower w μ C y) (paperProp4Upper w μ C y)]
    at hlt_sSup
  exact ⟨hC_pos, nonempty_fixedMomentFamily_of_posSemidef μ hPSD, by norm_num [w], by norm_num [w],
    by rw [TimeWindowWeights.ratioSum_def]; norm_num [w],
    ⟨by rw [hoptL]; norm_num, by rw [hoptL, hoptU]; norm_num⟩,
    hfeas_p, hlt, hlt_sSup⟩

end Prop4Counterexample

section CompleteDigraphErrata

/-- Decidable adjacency instance for `Digraph.completeDigraph` in counterexample proofs. -/
local instance instDecidableRelCD3Err (V : Type*) :
    DecidableRel (Digraph.completeDigraph V).Adj :=
  Digraph.Top.adjDecidable V

section Prop6Counterexample

private def cd3ArcEquivErr : NetworkArc (Digraph.completeDigraph (Fin 3)) ≃ Fin 3 × Fin 3 where
  toFun a := a.1
  invFun p := ⟨p, by simp [Digraph.completeDigraph]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_cd3_err (g : NetworkArc (Digraph.completeDigraph (Fin 3)) → ℝ) :
    (∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)), g a) =
      g ⟨(0, 0), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(0, 1), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(0, 2), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(1, 0), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(1, 1), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(1, 2), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(2, 0), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(2, 1), by simp [Digraph.completeDigraph]⟩ +
      g ⟨(2, 2), by simp [Digraph.completeDigraph]⟩ := by
  rw [Fintype.sum_equiv cd3ArcEquivErr g (fun p ↦ g (cd3ArcEquivErr.symm p)) (fun _ ↦ rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, cd3ArcEquivErr, add_assoc]

private def custFin3Equiv : Customer (0 : Fin 3) ≃ Fin 2 where
  toFun k := if k.1 = 1 then 0 else 1
  invFun := ![⟨1, by decide⟩, ⟨2, by decide⟩]
  left_inv k := by
    rcases k with ⟨⟨i, hi_lt⟩, hi⟩
    interval_cases i
    · exact False.elim (hi rfl)
    · exact Subtype.ext rfl
    · exact Subtype.ext rfl
  right_inv i := by fin_cases i <;> rfl

private lemma sum_customer_fin3 (g : Customer (0 : Fin 3) → ℝ) :
    (∑ k : Customer (0 : Fin 3), g k) = g ⟨1, by decide⟩ + g ⟨2, by decide⟩ := by
  rw [Fintype.sum_equiv custFin3Equiv g (fun i ↦ g (custFin3Equiv.symm i))
    (fun k ↦ by simp)]
  simp [Fin.sum_univ_two, custFin3Equiv]

private lemma y_dot_self_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {depot : V}
    {x : NetworkArc D → ℝ} {y : Customer depot → NetworkArc D → ℝ}
    (hRF : IsRouteFlow D depot x y) (k : Customer depot) : 1 ≤ y k ⬝ᵥ y k := by
  have hfc := hRF.flow_conservation k depot
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hfc
  have hin : 0 ≤ ∑ a : NetworkArc D with a.1.2 = depot, y k a :=
    sum_nonneg fun a _ ↦ hRF.y_nonneg k a
  have hout : 1 ≤ ∑ a : NetworkArc D with a.1.1 = depot, y k a := by linarith
  have hsum_le : (∑ a : NetworkArc D with a.1.1 = depot, y k a) ≤ ∑ a : NetworkArc D, y k a :=
    sum_le_univ_sum_of_nonneg fun a ↦ hRF.y_nonneg k a
  have hsq : y k ⬝ᵥ y k = ∑ a : NetworkArc D, y k a := by
    rw [dotProduct]; refine sum_congr rfl fun a _ ↦ ?_
    rcases hRF.y_mem_zero_one k a with h0 | h0 <;> simp [h0]
  linarith

private lemma routeX_012_eval :
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(0, 0), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(0, 1), trivial⟩ = 1 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(0, 2), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(1, 0), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(1, 1), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(1, 2), trivial⟩ = 1 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(2, 0), trivial⟩ = 1 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(2, 1), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 1, 2] ⟨(2, 2), trivial⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [routeX_of_cycle_def]; norm_num

private lemma routeX_021_eval :
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(0, 0), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(0, 1), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(0, 2), trivial⟩ = 1 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(1, 0), trivial⟩ = 1 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(1, 1), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(1, 2), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(2, 0), trivial⟩ = 0 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(2, 1), trivial⟩ = 1 ∧
    routeX_of_cycle (D := Digraph.completeDigraph (Fin 3)) [0, 2, 1] ⟨(2, 2), trivial⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [routeX_of_cycle_def]; norm_num

private lemma routeY_012_k1_eval :
    let y := routeY_of_cycle (D := Digraph.completeDigraph (Fin 3)) (depot := (0 : Fin 3)) [0, 1, 2]
    let k₁ : Customer (0 : Fin 3) := ⟨1, by decide⟩
    y k₁ ⟨(0, 0), trivial⟩ = 0 ∧ y k₁ ⟨(0, 1), trivial⟩ = 1 ∧ y k₁ ⟨(0, 2), trivial⟩ = 0 ∧
    y k₁ ⟨(1, 0), trivial⟩ = 0 ∧ y k₁ ⟨(1, 1), trivial⟩ = 0 ∧ y k₁ ⟨(1, 2), trivial⟩ = 0 ∧
    y k₁ ⟨(2, 0), trivial⟩ = 0 ∧ y k₁ ⟨(2, 1), trivial⟩ = 0 ∧ y k₁ ⟨(2, 2), trivial⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [routeY_of_cycle_def]; norm_num

private lemma routeY_012_k2_eval :
    let y := routeY_of_cycle (D := Digraph.completeDigraph (Fin 3)) (depot := (0 : Fin 3)) [0, 1, 2]
    let k₂ : Customer (0 : Fin 3) := ⟨2, by decide⟩
    y k₂ ⟨(0, 0), trivial⟩ = 0 ∧ y k₂ ⟨(0, 1), trivial⟩ = 1 ∧ y k₂ ⟨(0, 2), trivial⟩ = 0 ∧
    y k₂ ⟨(1, 0), trivial⟩ = 0 ∧ y k₂ ⟨(1, 1), trivial⟩ = 0 ∧ y k₂ ⟨(1, 2), trivial⟩ = 1 ∧
    y k₂ ⟨(2, 0), trivial⟩ = 0 ∧ y k₂ ⟨(2, 1), trivial⟩ = 0 ∧ y k₂ ⟨(2, 2), trivial⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [routeY_of_cycle_def]; norm_num

private lemma isDirectedCycle_012 :
    (Digraph.completeDigraph (Fin 3)).IsDirectedCycle [0, 1, 2] := by
  refine ⟨List.cons_ne_nil _ _, by decide, ?_, trivial⟩
  simp [Digraph.completeDigraph, List.isChain_cons_cons]

private lemma isDirectedCycle_021 :
    (Digraph.completeDigraph (Fin 3)).IsDirectedCycle [0, 2, 1] := by
  refine ⟨List.cons_ne_nil _ _, by decide, ?_, trivial⟩
  simp [Digraph.completeDigraph, List.isChain_cons_cons]

private lemma dot_self_eq_nat_of_zero_one {α : Type*} [Fintype α] {v : α → ℝ}
    (hv : ∀ a, v a = 0 ∨ v a = 1) : ∃ n : ℕ, v ⬝ᵥ v = (n : ℝ) := by
  refine ⟨∑ a : α, if v a = 1 then 1 else 0, ?_⟩
  simp only [dotProduct, Nat.cast_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases hv a with h | h <;> simp [h]

private lemma sum_eq_dot_self_of_zero_one {α : Type*} [Fintype α] {v : α → ℝ}
    (hv : ∀ a, v a = 0 ∨ v a = 1) : (∑ a : α, v a) = v ⬝ᵥ v := by
  rw [dotProduct]; refine sum_congr rfl fun a _ ↦ ?_
  rcases hv a with h | h <;> simp [h]

private def otherCustomer (k : Customer (0 : Fin 3)) : Customer (0 : Fin 3) :=
  if k.1 = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩

private lemma sum_customer_fin3_pair (k₀ : Customer (0 : Fin 3)) (g : Customer (0 : Fin 3) → ℝ) :
    (∑ k : Customer (0 : Fin 3), g k) = g k₀ + g (otherCustomer k₀) := by
  rw [sum_customer_fin3]
  rcases k₀ with ⟨⟨k, hk_lt⟩, hk⟩
  interval_cases k
  · exact False.elim (hk rfl)
  · simp [otherCustomer]
  · simp [otherCustomer, add_comm]

private lemma cycle_dot_self_ge_two_of_isRouteFlow
    {x : NetworkArc (Digraph.completeDigraph (Fin 3)) → ℝ}
    {y : Customer (0 : Fin 3) → NetworkArc (Digraph.completeDigraph (Fin 3)) → ℝ}
    (hRF : IsRouteFlow (Digraph.completeDigraph (Fin 3)) 0 x y) :
    ∃ k : Customer (0 : Fin 3), 2 ≤ y k ⬝ᵥ y k := by
  obtain ⟨j, ⟨_, hxj⟩, _⟩ := hRF.exists_succ 0
  let a₀ : NetworkArc (Digraph.completeDigraph (Fin 3)) := ⟨(0, j), trivial⟩
  have hx_zero : ∀ a : NetworkArc (Digraph.completeDigraph (Fin 3)),
      a.1.1 = 0 → a ≠ a₀ → x a = 0 := by
    intro a ha0 hne
    have ha_mem : a ∈ (univ.filter fun b : NetworkArc (Digraph.completeDigraph (Fin 3)) ↦
        b.1.1 = 0).erase a₀ := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, ha0⟩⟩
    have ha₀_mem : a₀ ∈ univ.filter fun b : NetworkArc (Digraph.completeDigraph (Fin 3)) ↦
        b.1.1 = 0 := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hsum := hRF.out_sum_x 0
    rw [← insert_erase ha₀_mem, sum_insert (notMem_erase _ _), show x a₀ = 1 from hxj] at hsum
    have hzero : ∑ b ∈ (univ.filter fun b : NetworkArc (Digraph.completeDigraph (Fin 3)) ↦
        b.1.1 = 0).erase a₀, x b = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun b _ ↦ (hRF.x_mem_zero_one b).elim
      (fun h ↦ h.ge) (fun h ↦ by linarith)).mp hzero a ha_mem
  have hj0 : j ≠ 0 := by
    intro hj
    subst hj
    have hfc := hRF.flow_conservation ⟨1, by decide⟩ 0
    simp only [ite_true] at hfc
    have hout : (∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.1 = 0,
        y ⟨1, by decide⟩ a) = y ⟨1, by decide⟩ a₀ := by
      refine sum_eq_single a₀ (fun a ha hne ↦ ?_) (fun h ↦ False.elim (h (mem_filter.mpr
        ⟨mem_univ _, rfl⟩)))
      have hy0 : 0 ≤ y ⟨1, by decide⟩ a := hRF.y_nonneg _ a
      have hle : y ⟨1, by decide⟩ a ≤ x a := hRF.y_le_x _ a
      linarith [hx_zero a (mem_filter.mp ha).2 hne]
    have hin : y ⟨1, by decide⟩ a₀ ≤
        ∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.2 = 0, y ⟨1, by decide⟩ a :=
      single_le_sum (fun a _ ↦ hRF.y_nonneg _ a) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    linarith
  let k : Customer (0 : Fin 3) := if j = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
  have hkj : k.1 ≠ j := by fin_cases j <;> simp_all [k]
  have hy_a₀ : y k a₀ = 1 := by
    have hfc := hRF.flow_conservation k 0
    simp only [ite_true] at hfc
    have hout : (∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.1 = 0, y k a) =
        y k a₀ := by
      refine sum_eq_single a₀ (fun a ha hne ↦ ?_) (fun h ↦ False.elim (h (mem_filter.mpr
        ⟨mem_univ _, rfl⟩)))
      have hy0 := hRF.y_nonneg k a
      have hle := hRF.y_le_x k a
      linarith [hx_zero a (mem_filter.mp ha).2 hne]
    have hin : 0 ≤ ∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.2 = 0, y k a :=
      sum_nonneg fun a _ ↦ hRF.y_nonneg k a
    rcases hRF.y_mem_zero_one k a₀ with h0 | h1
    · linarith
    · exact h1
  have hout_j : 1 ≤ ∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.1 = j, y k a := by
    have hfc := hRF.flow_conservation k j
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkj.symm] at hfc
    have hin : y k a₀ ≤ ∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.2 = j,
        y k a :=
      single_le_sum (fun a _ ↦ hRF.y_nonneg k a) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    linarith
  have hnot_mem : a₀ ∉ univ.filter fun a : NetworkArc (Digraph.completeDigraph (Fin 3)) ↦
      a.1.1 = j := by
    simp [a₀, hj0.symm]
  have hle_sum : y k a₀ +
      ∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)) with a.1.1 = j, y k a ≤
      ∑ a : NetworkArc (Digraph.completeDigraph (Fin 3)), y k a := by
    rw [← sum_insert hnot_mem]
    exact sum_le_univ_sum_of_nonneg fun a ↦ hRF.y_nonneg k a
  refine ⟨k, ?_⟩
  rw [← sum_eq_dot_self_of_zero_one (hRF.y_mem_zero_one k)]
  linarith

private lemma droAmbiguityCost_m1_ge_of_feasible
    {D : Digraph (Fin 3)} [DecidableRel D.Adj]
    (w₀ : TimeWindowWeights) (hwW : w₀.aW = 1 / 10) (hwL : w₀.aL = 1 / 2) (hwU : w₀.aU = 1 / 2)
    {y : NetworkArc D → ℝ} (hy01 : ∀ a, y a = 0 ∨ y a = 1) (hy1 : y ⬝ᵥ y = 1)
    {l u : ℝ} (hl : 0 ≤ l) :
    let μHat : EuclideanSpace ℝ (NetworkArc D) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ := 1
    11 / 10 ≤ droAmbiguityCost w₀ μHat CHat 1 3 y l u := by
  intro μHat CHat
  have hmean : y ⬝ᵥ μHat.ofLp = 1 := by
    rw [dotProduct]; simp only [μHat, mul_one, sum_eq_dot_self_of_zero_one hy01, hy1]
  have hvar : arrivalVar CHat y = 1 := by
    rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec, hy1]
  have hrc : arrivalVar (robustCov CHat 3) y = 4 := by
    rw [arrivalVar_robustCov, hvar, hy1]; norm_num
  rw [droAmbiguityCost_def, hmean, hvar, hrc, one_mul, Real.sqrt_one, scarfBound_def,
    scarfBound_def, hwW, hwL, hwU, sub_self, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num]
  have hs1 : (2 : ℝ) ≤ √(4 + l ^ 2) := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg l])
  have hs2 : 8 + 3 * (u - 2) ≤ 5 * √(4 + (2 - u) ^ 2) := by
    by_cases hpos : 0 ≤ 8 + 3 * (u - 2)
    · have hsq : (8 + 3 * (u - 2)) ^ 2 ≤ 25 * (4 + (2 - u) ^ 2) := by
        linarith [sq_nonneg (4 * (u - 2) - 6)]
      have hrt : 8 + 3 * (u - 2) ≤ √(25 * (4 + (2 - u) ^ 2)) :=
        Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at hrt
    · exact (by linarith : 8 + 3 * (u - 2) ≤ 0).trans (by positivity)
  linarith

/-- **Erratum 3(a) counterexample (`Integrated.tex:155-175`, `AppendixF.tex:21-29`)**: on
`Digraph.completeDigraph (Fin 3)` with `CHat = I` (`PosDef`), `μHat = 100`, `a_w = 1/4`,
`a_ℓ = a_u = 1` (`a_w/a_ℓ = a_w/a_u = 1/4 < 1/2`), `α₁ = 1 > 0`, `α₂ = 3 > 0`, and `TB = 500`, the
paper's `rmPaperObj` omits `2 a_w √(α₁ (y^k)ᵀ Ĉ y^k)` so `sInf RM_paper < sInf OM_DRO`. -/
theorem prop6_alpha1_counterexample :
    let D := Digraph.completeDigraph (Fin 3)
    let μHat : EuclideanSpace ℝ (NetworkArc D) := WithLp.toLp 2 (fun _ ↦ (100 : ℝ))
    let CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ := 1
    let α₁ : ℝ := 1
    let α₂ : ℝ := 3
    let w : Customer (0 : Fin 3) → TimeWindowWeights := fun _ ↦
      { aW := 1 / 4, aL := 1, aU := 1
        aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
        aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
    0 < α₁ ∧ 0 < α₂ ∧ CHat.PosDef ∧ (MomentAmbiguitySet μHat CHat α₁ α₂).Nonempty ∧
    (∀ k, (w k).aW / (w k).aL < 1 / 2 ∧ (w k).aW / (w k).aU < 1 / 2) ∧
    (∃ x y, IsRMFeasible D 0 μHat CHat α₁ 500 x y ∧
      ∀ k, 0 ≤ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y k)) ∧
    sInf {z | ∃ x y, IsRMFeasible D 0 μHat CHat α₁ 500 x y ∧ z = rmPaperObj D 0 w CHat α₂ y} <
      sInf {z | ∃ x y l u, IsOMDROFeasible D 0 μHat CHat α₁ α₂ 500 x y l u ∧
        z = omDROObj D 0 w μHat CHat α₁ α₂ y l u} := by
  intro D μHat CHat α₁ α₂ w
  have hCHat : CHat.PosDef := Matrix.PosDef.one
  obtain ⟨P₀, hP₀⟩ := nonempty_fixedMomentFamily_of_posSemidef μHat hCHat.posSemidef
  have hMA_ne : (MomentAmbiguitySet μHat CHat α₁ α₂).Nonempty :=
    ⟨P₀, fixedMomentFamily_subset_momentAmbiguitySet (by norm_num) (by norm_num) hP₀⟩
  let C₁ : List (Fin 3) := [0, 1, 2]
  let x₁ := routeX_of_cycle (D := D) C₁
  let y₁ := routeY_of_cycle (D := D) (depot := (0 : Fin 3)) C₁
  have hRF₁ : IsRouteFlow D 0 x₁ y₁ :=
    isRouteFlow_of_isDirectedCycle isDirectedCycle_012 (by decide) rfl
  let k₁ : Customer (0 : Fin 3) := ⟨1, by decide⟩
  let k₂ : Customer (0 : Fin 3) := ⟨2, by decide⟩
  have hx1_eval := routeX_012_eval
  have hy1_1_eval := routeY_012_k1_eval
  have hy1_2_eval := routeY_012_k2_eval
  dsimp only at hy1_1_eval hy1_2_eval
  have hx1_var : arrivalVar CHat x₁ = 3 := by
    rw [arrivalVar_def]; dsimp only [CHat, x₁, C₁]; rw [Matrix.one_mulVec, dotProduct, sum_cd3_err]
    norm_num [hx1_eval]
  have hx1_mean : x₁ ⬝ᵥ μHat.ofLp = 300 := by
    dsimp only [x₁, C₁]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hx1_eval]
  have htb₁ : x₁ ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x₁) ≤ 500 := by
    dsimp only [α₁]; rw [hx1_mean, hx1_var, one_mul]
    linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (3 : ℝ) ≤ 2 ^ 2)⟩]
  have hRM₁ : IsRMFeasible D 0 μHat CHat α₁ 500 x₁ y₁ := ⟨hRF₁, htb₁⟩
  have hy1_1_sq : y₁ k₁ ⬝ᵥ y₁ k₁ = 1 := by
    dsimp only [y₁, k₁, C₁]; rw [dotProduct, sum_cd3_err]; norm_num [hy1_1_eval]
  have hy1_2_sq : y₁ k₂ ⬝ᵥ y₁ k₂ = 2 := by
    dsimp only [y₁, k₂, C₁]; rw [dotProduct, sum_cd3_err]; norm_num [hy1_2_eval]
  have hy1_1_var : arrivalVar CHat (y₁ k₁) = 1 := by
    rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec]; exact hy1_1_sq
  have hy1_2_var : arrivalVar CHat (y₁ k₂) = 2 := by
    rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec]; exact hy1_2_sq
  have hy1_1_mean : y₁ k₁ ⬝ᵥ μHat.ofLp = 100 := by
    dsimp only [y₁, k₁, C₁]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hy1_1_eval]
  have hy1_2_mean : y₁ k₂ ⬝ᵥ μHat.ofLp = 200 := by
    dsimp only [y₁, k₂, C₁]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hy1_2_eval]
  have hw_sum : ∀ k, (w k).ratioSum ≤ 1 := fun _ ↦ by
    rw [TimeWindowWeights.ratioSum_def]; norm_num [w]
  have hwing : ∀ k, droWingCoeff (w k).aW (w k).aL ≤ 1 := fun _ ↦ by
    rw [droWingCoeff_def]
    change (1 - 2 * (1 / 4 : ℝ)) / (2 * √((1 / 4 : ℝ) * (1 - 1 / 4))) ≤ 1
    rw [show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hle : (1 / 2 : ℝ) ≤ 2 * (√3 / 4) := by
      linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hl1_nonneg : ∀ k, 0 ≤ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y₁ k) := by
    rintro ⟨⟨k, hk_lt⟩, hk⟩
    interval_cases k
    · exact False.elim (hk rfl)
    · have hk1 : (⟨⟨1, hk_lt⟩, hk⟩ : Customer (0 : Fin 3)) = k₁ := Subtype.ext rfl
      dsimp only [α₁, α₂]
      rw [hk1, droAmbiguityOptLower_def, arrivalVar_robustCov, hy1_1_mean, hy1_1_var, hy1_1_sq,
        one_mul, Real.sqrt_one, show (1 : ℝ) + 3 * 1 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      linarith [hwing k₁]
    · have hk2 : (⟨⟨2, hk_lt⟩, hk⟩ : Customer (0 : Fin 3)) = k₂ := Subtype.ext rfl
      dsimp only [α₁, α₂]
      rw [hk2, droAmbiguityOptLower_def, arrivalVar_robustCov, hy1_2_mean, hy1_2_var, hy1_2_sq,
        one_mul, show (2 : ℝ) + 3 * 2 = 8 by norm_num]
      have hs2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hs8 : √(8 : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hml : droWingCoeff (w k₂).aW (w k₂).aL * √(8 : ℝ) ≤ 1 * 3 :=
        mul_le_mul (hwing k₂) hs8 (Real.sqrt_nonneg _) (by norm_num)
      linarith
  let g : ℝ := √(3 / 16 : ℝ)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (by norm_num)
  have h2g_lt1 : 2 * g < 1 := by
    change 2 * √(3 / 16 : ℝ) < 1
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
  have hg_eq : paperGamma (1 / 4) 1 = g := by
    rw [paperGamma_one (by norm_num) (by norm_num), show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 by
      norm_num]
  have hgammaL : ∀ k, paperGamma (w k).aW (w k).aL = g := fun _ ↦ hg_eq
  have hcoeff : ∀ k, rmExactCoeff (w k) = 2 * g := fun _ ↦ by
    rw [rmExactCoeff_def]
    have haW : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 := by norm_num
    change √((1 / 4 : ℝ) * (1 - 1 / 4)) + √((1 / 4 : ℝ) * (1 - 1 / 4)) = 2 * g
    rw [haW]; ring
  let S_p := {z | ∃ x y, IsRMFeasible D 0 μHat CHat α₁ 500 x y ∧ z = rmPaperObj D 0 w CHat α₂ y}
  let S_o := {z | ∃ x y l u, IsOMDROFeasible D 0 μHat CHat α₁ α₂ 500 x y l u ∧
    z = omDROObj D 0 w μHat CHat α₁ α₂ y l u}
  have hbdd_p : BddBelow S_p := ⟨0, by
    rintro _ ⟨_, y, _, rfl⟩
    rw [rmPaperObj_def]
    exact sum_nonneg fun k _ ↦ mul_nonneg (by rw [hgammaL k]; positivity)
      (Real.sqrt_nonneg _)⟩
  have hrm_p_lt : rmPaperObj D 0 w CHat α₂ y₁ < 10 * g := by
    dsimp only [α₂]
    rw [rmPaperObj_def, sum_customer_fin3, arrivalVar_robustCov, hy1_1_var, hy1_1_sq,
      arrivalVar_robustCov, hy1_2_var, hy1_2_sq,
      show (1 : ℝ) + 3 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (2 : ℝ) + 3 * 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), hgammaL k₁]
    have hs2 : √(2 : ℝ) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [hg_pos]
  have hp_lt : sInf S_p < 10 * g :=
    (csInf_le hbdd_p ⟨x₁, y₁, hRM₁, rfl⟩).trans_lt hrm_p_lt
  let l₁ : Customer (0 : Fin 3) → ℝ := fun k ↦ droAmbiguityOptLower (w k) μHat CHat α₁ α₂ (y₁ k)
  let u₁ : Customer (0 : Fin 3) → ℝ := fun k ↦ droAmbiguityOptUpper (w k) μHat CHat α₁ α₂ (y₁ k)
  have ho_ne : S_o.Nonempty := ⟨omDROObj D 0 w μHat CHat α₁ α₂ y₁ l₁ u₁, x₁, y₁, l₁, u₁,
    (isOMDROFeasible_iff D 0 hCHat (by norm_num) (by norm_num)).mpr ⟨hRF₁, fun k ↦
      (isMin_droAmbiguityCost_droAmbiguityOpt_feasible (hw_sum k) μHat hCHat.posSemidef
        (by norm_num) (y₁ k) (hl1_nonneg k)).1, htb₁⟩, rfl⟩
  have ho_lb : 1 + 8 * g ≤ sInf S_o := by
    refine le_csInf ho_ne ?_
    rintro _ ⟨x, y, l, u, hf, rfl⟩
    have hle := rmExactObj_le_omDROObj (α₁ := α₁) (α₂ := α₂) D 0 hw_sum μHat hCHat (by norm_num)
      (by norm_num) y l u
    have hrf := ((isOMDROFeasible_iff D 0 hCHat (by norm_num) (by norm_num)).mp hf).1
    have hterm : ∀ k, 1 / 2 + 4 * g ≤ 2 * (w k).aW * √(α₁ * arrivalVar CHat (y k)) +
        rmExactCoeff (w k) * √(arrivalVar (robustCov CHat α₂) (y k)) := fun k ↦ by
      have hy_ge : 1 ≤ y k ⬝ᵥ y k := y_dot_self_ge_one hrf k
      have hy_var : arrivalVar CHat (y k) = y k ⬝ᵥ y k := by
        rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec]
      have hy_rc : arrivalVar (robustCov CHat α₂) (y k) = 4 * (y k ⬝ᵥ y k) := by
        dsimp only [α₂]; rw [arrivalVar_robustCov, hy_var]; ring
      have hs_ge : 1 ≤ √(y k ⬝ᵥ y k) := Real.one_le_sqrt.mpr hy_ge
      have hrc_ge : 2 ≤ √(arrivalVar (robustCov CHat α₂) (y k)) := by
        rw [hy_rc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
        linarith
      dsimp only [α₁]
      rw [hy_var, one_mul, hcoeff k]
      change 1 / 2 + 4 * g ≤ 2 * (1 / 4 : ℝ) * √(y k ⬝ᵥ y k) +
        (2 * g) * √(arrivalVar (robustCov CHat α₂) (y k))
      nlinarith [hg_pos]
    have hsum : (∑ _ : Customer (0 : Fin 3), (1 / 2 + 4 * g)) ≤
        rmExactObj D 0 w CHat α₁ α₂ y := by
      rw [rmExactObj_def]
      exact sum_le_sum fun k _ ↦ hterm k
    rw [sum_customer_fin3] at hsum
    linarith
  refine ⟨by norm_num, by norm_num, hCHat, hMA_ne, fun _ ↦ ⟨by norm_num [w], by norm_num [w]⟩,
    ⟨x₁, y₁, hRM₁, hl1_nonneg⟩, ?_⟩
  change sInf S_p < sInf S_o
  linarith

/-- **Erratum 3(b) counterexample (`Integrated.tex:155-175`, `AppendixF.tex:21-29`)**: with
positive uncertainty radii `α₁ = 1 > 0` and `α₂ = 3 > 0`, omitting `0 ≤ droAmbiguityOptLower`
allows a feasible route with `a_w/a_ℓ < 1/2` and `a_w/a_u < 1/2` to yield
`droAmbiguityOptLower = -(3/2) < 0` (`¬ IsWindowFeasible`) and strictly smaller unconstrained
reformulation value `sInf RM_exact < sInf OM_DRO` (`1 + √2 < 1 + √2 + 1/10`). -/
theorem prop6_order_violation_counterexample :
    let D := Digraph.completeDigraph (Fin 3)
    let μHat : EuclideanSpace ℝ (NetworkArc D) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ := 1
    let α₁ : ℝ := 1
    let α₂ : ℝ := 3
    let w : Customer (0 : Fin 3) → TimeWindowWeights := fun _ ↦
      { aW := 1 / 10, aL := 1 / 2, aU := 1 / 2
        aW_pos := by norm_num, aL_pos := by norm_num, aU_pos := by norm_num
        aW_le_one := by norm_num, aL_le_one := by norm_num, aU_le_one := by norm_num }
    let C₁ : List (Fin 3) := [0, 1, 2]
    let x₁ := routeX_of_cycle (D := D) C₁
    let y₁ := routeY_of_cycle (D := D) (depot := (0 : Fin 3)) C₁
    let k₁ : Customer (0 : Fin 3) := ⟨1, by decide⟩
    0 < α₁ ∧ 0 < α₂ ∧ CHat.PosDef ∧ (MomentAmbiguitySet μHat CHat α₁ α₂).Nonempty ∧
    (∀ k, (w k).aW / (w k).aL < 1 / 2 ∧ (w k).aW / (w k).aU < 1 / 2) ∧
    (∀ k, (w k).ratioSum < 1) ∧ IsRMFeasible D 0 μHat CHat α₁ 10 x₁ y₁ ∧
    droAmbiguityOptLower (w k₁) μHat CHat α₁ α₂ (y₁ k₁) = -(3 / 2) ∧
    ¬ IsWindowFeasible (droAmbiguityOptLower (w k₁) μHat CHat α₁ α₂ (y₁ k₁))
      (droAmbiguityOptUpper (w k₁) μHat CHat α₁ α₂ (y₁ k₁)) ∧
    sInf {z | ∃ x y, IsRMFeasible D 0 μHat CHat α₁ 10 x y ∧
        z = rmExactObj D 0 w CHat α₁ α₂ y} <
      sInf {z | ∃ x y l u, IsOMDROFeasible D 0 μHat CHat α₁ α₂ 10 x y l u ∧
        z = omDROObj D 0 w μHat CHat α₁ α₂ y l u} := by
  intro D μHat CHat α₁ α₂ w C₁ x₁ y₁ k₁
  have hCHat : CHat.PosDef := Matrix.PosDef.one
  obtain ⟨P₀, hP₀⟩ := nonempty_fixedMomentFamily_of_posSemidef μHat hCHat.posSemidef
  have hMA_ne : (MomentAmbiguitySet μHat CHat α₁ α₂).Nonempty :=
    ⟨P₀, fixedMomentFamily_subset_momentAmbiguitySet (by norm_num) (by norm_num) hP₀⟩
  have hRF₁ : IsRouteFlow D 0 x₁ y₁ :=
    isRouteFlow_of_isDirectedCycle isDirectedCycle_012 (by decide) rfl
  let k₂ : Customer (0 : Fin 3) := ⟨2, by decide⟩
  have hx1_eval := routeX_012_eval
  have hy1_1_eval := routeY_012_k1_eval
  have hy1_2_eval := routeY_012_k2_eval
  dsimp only at hy1_1_eval hy1_2_eval
  have hx1_var : arrivalVar CHat x₁ = 3 := by
    rw [arrivalVar_def]; dsimp only [CHat, x₁, C₁]; rw [Matrix.one_mulVec, dotProduct, sum_cd3_err]
    norm_num [hx1_eval]
  have hx1_mean : x₁ ⬝ᵥ μHat.ofLp = 3 := by
    dsimp only [x₁, C₁]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hx1_eval]
  have htb : x₁ ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x₁) ≤ 10 := by
    dsimp only [α₁]; rw [hx1_mean, hx1_var, one_mul]
    linarith [Real.sqrt_le_iff.mpr ⟨by norm_num, (by norm_num : (3 : ℝ) ≤ 2 ^ 2)⟩]
  have hRM₁ : IsRMFeasible D 0 μHat CHat α₁ 10 x₁ y₁ := ⟨hRF₁, htb⟩
  have hy1_1_sq : y₁ k₁ ⬝ᵥ y₁ k₁ = 1 := by
    dsimp only [y₁, k₁, C₁]; rw [dotProduct, sum_cd3_err]; norm_num [hy1_1_eval]
  have hy1_2_sq : y₁ k₂ ⬝ᵥ y₁ k₂ = 2 := by
    dsimp only [y₁, k₂, C₁]; rw [dotProduct, sum_cd3_err]; norm_num [hy1_2_eval]
  have hy1_var : arrivalVar CHat (y₁ k₁) = 1 := by
    rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec]; exact hy1_1_sq
  have hy2_var : arrivalVar CHat (y₁ k₂) = 2 := by
    rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec]; exact hy1_2_sq
  have hy1_mean : y₁ k₁ ⬝ᵥ μHat.ofLp = 1 := by
    dsimp only [y₁, k₁, C₁]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hy1_1_eval]
  have hcoeff_wing : droWingCoeff (w k₁).aW (w k₁).aL = 3 / 4 := by
    rw [droWingCoeff_def]
    change (1 / 2 - 2 * (1 / 10)) / (2 * √(1 / 10 * (1 / 2 - 1 / 10))) = 3 / 4
    rw [show (1 / 10 : ℝ) * (1 / 2 - 1 / 10) = (2 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hcoeff_exact : ∀ k, rmExactCoeff (w k) = 2 / 5 := fun _ ↦ by
    rw [rmExactCoeff_def]
    change √(1 / 10 * (1 / 2 - 1 / 10)) + √(1 / 10 * (1 / 2 - 1 / 10)) = 2 / 5
    rw [show (1 / 10 : ℝ) * (1 / 2 - 1 / 10) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hl_eq : droAmbiguityOptLower (w k₁) μHat CHat α₁ α₂ (y₁ k₁) = -(3 / 2) := by
    dsimp only [α₁, α₂]
    rw [droAmbiguityOptLower_def, arrivalVar_robustCov, hy1_mean, hy1_var, hy1_1_sq, one_mul,
      Real.sqrt_one, show (1 : ℝ) + 3 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      hcoeff_wing]
    norm_num
  have hnot_feas : ¬ IsWindowFeasible (droAmbiguityOptLower (w k₁) μHat CHat α₁ α₂ (y₁ k₁))
      (droAmbiguityOptUpper (w k₁) μHat CHat α₁ α₂ (y₁ k₁)) := by
    intro hf
    have h0 := hf.1
    rw [hl_eq] at h0
    norm_num at h0
  let S_rm := {z | ∃ x y, IsRMFeasible D 0 μHat CHat α₁ 10 x y ∧
    z = rmExactObj D 0 w CHat α₁ α₂ y}
  let S_o := {z | ∃ x y l u, IsOMDROFeasible D 0 μHat CHat α₁ α₂ 10 x y l u ∧
    z = omDROObj D 0 w μHat CHat α₁ α₂ y l u}
  have hbdd_rm : BddBelow S_rm := ⟨0, by
    rintro _ ⟨_, y, _, rfl⟩; exact rmExactObj_nonneg D 0 w CHat α₁ α₂ y⟩
  have hrm_val : rmExactObj D 0 w CHat α₁ α₂ y₁ = 1 + √2 := by
    dsimp only [α₁, α₂]
    rw [rmExactObj_def, sum_customer_fin3, arrivalVar_robustCov, arrivalVar_robustCov,
      hy1_var, hy2_var, hy1_1_sq, hy1_2_sq, hcoeff_exact k₁]
    simp only [one_mul, Real.sqrt_one]
    rw [show (1 : ℝ) + 3 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (2 : ℝ) + 3 * 2 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    change 2 * (1 / 10 : ℝ) * 1 + (2 / 5) * 2 +
      (2 * (1 / 10) * √2 + (2 / 5) * (2 * √2)) = 1 + √2
    ring
  have hs_rm : sInf S_rm ≤ 1 + √2 :=
    (csInf_le hbdd_rm ⟨x₁, y₁, hRM₁, rfl⟩).trans_eq hrm_val
  have ho_ne : S_o.Nonempty := ⟨omDROObj D 0 w μHat CHat α₁ α₂ y₁ (fun _ ↦ 0) (fun _ ↦ 10),
    x₁, y₁, (fun _ ↦ 0), (fun _ ↦ 10), (isOMDROFeasible_iff D 0 hCHat (by norm_num)
      (by norm_num)).mpr ⟨hRF₁, fun _ ↦ ⟨by norm_num, by norm_num⟩, htb⟩, rfl⟩
  have hcost_ge_sqrt2 : ∀ (v : NetworkArc D → ℝ) (l u : ℝ), 2 ≤ v ⬝ᵥ v →
      √2 ≤ droAmbiguityCost (w k₁) μHat CHat α₁ α₂ v l u := fun v l u hv ↦ by
    have hmin := isMin_droAmbiguityCost_droAmbiguityOpt (w := w k₁) (α₁ := α₁) (α₂ := α₂)
      (by norm_num [w]) (by norm_num [w]) μHat hCHat.posSemidef (by norm_num) v l u
    rw [droAmbiguityCost_droAmbiguityOpt_eq (w := w k₁) (α₁ := α₁) (α₂ := α₂) (by norm_num [w])
      (by norm_num [w]) μHat hCHat.posSemidef (by norm_num) v, ← rmExactCoeff_def,
      hcoeff_exact k₁] at hmin
    have hvar : 2 ≤ arrivalVar CHat v := by
      rw [arrivalVar_def]; dsimp only [CHat]; rw [Matrix.one_mulVec]; exact hv
    have hrc : arrivalVar (robustCov CHat α₂) v = 4 * arrivalVar CHat v := by
      dsimp only [α₂]; rw [arrivalVar_robustCov, arrivalVar_def]; dsimp only [CHat]
      rw [Matrix.one_mulVec]; ring
    have hs1 : √2 ≤ √(α₁ * arrivalVar CHat v) := by
      dsimp only [α₁]; rw [one_mul]; exact Real.sqrt_le_sqrt hvar
    have hs2 : 2 * √2 ≤ √(arrivalVar (robustCov CHat α₂) v) := by
      rw [hrc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      linarith [Real.sqrt_le_sqrt hvar]
    change 2 * (1 / 10 : ℝ) * √(α₁ * arrivalVar CHat v) +
      (2 / 5) * √(arrivalVar (robustCov CHat α₂) v) ≤ _ at hmin
    linarith
  have ho_lb : 1 + √2 + 1 / 10 ≤ sInf S_o := by
    refine le_csInf ho_ne ?_
    rintro _ ⟨x, y, l, u, hf, rfl⟩
    have hmp := (isOMDROFeasible_iff D 0 hCHat (by norm_num) (by norm_num)).mp hf
    have hrf := hmp.1
    have hfeas := hmp.2.1
    obtain ⟨k₀, hk₀⟩ := cycle_dot_self_ge_two_of_isRouteFlow hrf
    let k' := otherCustomer k₀
    have hk_other : 11 / 10 ≤ droAmbiguityCost (w k') μHat CHat α₁ α₂ (y k') (l k') (u k') := by
      have hge1 : 1 ≤ y k' ⬝ᵥ y k' := y_dot_self_ge_one hrf k'
      obtain ⟨n, hn⟩ := dot_self_eq_nat_of_zero_one (hrf.y_mem_zero_one k')
      have hn1 : 1 ≤ n := by exact_mod_cast hn ▸ hge1
      rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
      · rw [Nat.cast_one] at hn
        exact droAmbiguityCost_m1_ge_of_feasible (w k') (by norm_num [w]) (by norm_num [w])
          (by norm_num [w]) (hrf.y_mem_zero_one k') hn (hfeas k').1
      · have h2 : (2 : ℝ) ≤ y k' ⬝ᵥ y k' := by rw [hn]; exact_mod_cast hn2
        have hlt : (11 / 10 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        have hwk : w k' = w k₁ := rfl
        rw [hwk]
        exact hlt.le.trans (hcost_ge_sqrt2 (y k') (l k') (u k') h2)
    have hk₀_le : √2 ≤ droAmbiguityCost (w k₀) μHat CHat α₁ α₂ (y k₀) (l k₀) (u k₀) := by
      have hwk : w k₀ = w k₁ := rfl
      rw [hwk]; exact hcost_ge_sqrt2 (y k₀) (l k₀) (u k₀) hk₀
    rw [omDROObj_eq_sum_droAmbiguityCost D 0 w μHat hCHat (by norm_num) (by norm_num),
      sum_customer_fin3_pair k₀]
    linarith
  refine ⟨by norm_num, by norm_num, hCHat, hMA_ne, fun _ ↦ ⟨by norm_num [w], by norm_num [w]⟩,
    fun _ ↦ by rw [TimeWindowWeights.ratioSum_def]; norm_num [w], hRM₁, hl_eq, hnot_feas, ?_⟩
  change sInf S_rm < sInf S_o
  linarith

end Prop6Counterexample

section OACutCounterexample

/-- Paper's stated outer-approximation gradient formula (`Integrated.tex:220`) using diagonal
entry `CHat a a` instead of `Q a a = (CHat + α₂ I) a a`. -/
@[expose] noncomputable def paperOAGrad {A : Type*} [Fintype A] [DecidableEq A]
    (CHat Q : Matrix A A ℝ) (y_hat : A → ℝ) (a : A) : ℝ :=
  if 0 < arrivalVar Q y_hat then
    (CHat a a * y_hat a + ∑ b ∈ Finset.univ.erase a, Q a b * y_hat b) / robStdDev Q y_hat
  else 0

/-- Definitional unfolding of `paperOAGrad`. -/
lemma paperOAGrad_def {A : Type*} [Fintype A] [DecidableEq A]
    (CHat Q : Matrix A A ℝ) (y_hat : A → ℝ) (a : A) :
    paperOAGrad CHat Q y_hat a = if 0 < arrivalVar Q y_hat then
      (CHat a a * y_hat a + ∑ b ∈ Finset.univ.erase a, Q a b * y_hat b) / robStdDev Q y_hat
    else 0 := rfl

/-- **Erratum 4 counterexample (`Integrated.tex:220`)**: on `Digraph.completeDigraph (Fin 3)` with
`CHat = I`, `μHat = 10`, `α₁ = 1 > 0`, `α₂ = 10 > 0`, `TB = 50`, and `Q = robustCov CHat 10 = 11 I`,
evaluating `paperOAGrad` at cycle `C₁ = [0, 1, 2]` and customer `k₂ = 2` gives a linear cut
`√22 + (20 / √22 - √22) = 20 / √22 > √11` that strictly cuts off the feasible and strictly
lower-variance reverse cycle `C₂ = [0, 2, 1]`. -/
theorem paperOA_cut_invalid_fin3 :
    let D := Digraph.completeDigraph (Fin 3)
    let μHat : EuclideanSpace ℝ (NetworkArc D) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
    let CHat : Matrix (NetworkArc D) (NetworkArc D) ℝ := 1
    let α₁ : ℝ := 1
    let α₂ : ℝ := 10
    let Q := robustCov CHat α₂
    let C₁ : List (Fin 3) := [0, 1, 2]
    let C₂ : List (Fin 3) := [0, 2, 1]
    let x₁ := routeX_of_cycle (D := D) C₁
    let y₁ := routeY_of_cycle (D := D) (depot := (0 : Fin 3)) C₁
    let x₂ := routeX_of_cycle (D := D) C₂
    let y₂ := routeY_of_cycle (D := D) (depot := (0 : Fin 3)) C₂
    let ω₁ : Customer (0 : Fin 3) → ℝ := fun k ↦ robStdDev Q (y₁ k)
    let ω₂ : Customer (0 : Fin 3) → ℝ := fun k ↦ robStdDev Q (y₂ k)
    let k₂ : Customer (0 : Fin 3) := ⟨2, by decide⟩
    0 < α₁ ∧ 0 < α₂ ∧ CHat.PosDef ∧
    IsMPRMFeasible D 0 μHat CHat α₁ α₂ 50 x₁ y₁ ω₁ ∧
    IsMPRMFeasible D 0 μHat CHat α₁ α₂ 50 x₂ y₂ ω₂ ∧
    ω₂ k₂ < ω₁ k₂ ∧
    ω₂ k₂ < robStdDev Q (y₁ k₂) + paperOAGrad CHat Q (y₁ k₂) ⬝ᵥ (y₂ k₂ - y₁ k₂) := by
  intro D μHat CHat α₁ α₂ Q C₁ C₂ x₁ y₁ x₂ y₂ ω₁ ω₂ k₂
  have hRF₁ : IsRouteFlow D 0 x₁ y₁ :=
    isRouteFlow_of_isDirectedCycle isDirectedCycle_012 (by decide) rfl
  have hRF₂ : IsRouteFlow D 0 x₂ y₂ :=
    isRouteFlow_of_isDirectedCycle isDirectedCycle_021 (by decide) rfl
  have hx1_eval := routeX_012_eval
  have hx2_eval := routeX_021_eval
  have hy1_2_eval := routeY_012_k2_eval
  dsimp only at hy1_2_eval
  have hy2_2_eval :
      y₂ k₂ ⟨(0, 0), trivial⟩ = 0 ∧ y₂ k₂ ⟨(0, 1), trivial⟩ = 0 ∧ y₂ k₂ ⟨(0, 2), trivial⟩ = 1 ∧
      y₂ k₂ ⟨(1, 0), trivial⟩ = 0 ∧ y₂ k₂ ⟨(1, 1), trivial⟩ = 0 ∧ y₂ k₂ ⟨(1, 2), trivial⟩ = 0 ∧
      y₂ k₂ ⟨(2, 0), trivial⟩ = 0 ∧ y₂ k₂ ⟨(2, 1), trivial⟩ = 0 ∧ y₂ k₂ ⟨(2, 2), trivial⟩ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [y₂, k₂, C₂]; rw [routeY_of_cycle_def]; norm_num
  have hx1_var : arrivalVar CHat x₁ = 3 := by
    rw [arrivalVar_def]; dsimp only [CHat, x₁, C₁]; rw [Matrix.one_mulVec, dotProduct, sum_cd3_err]
    norm_num [hx1_eval]
  have hx2_var : arrivalVar CHat x₂ = 3 := by
    rw [arrivalVar_def]; dsimp only [CHat, x₂, C₂]; rw [Matrix.one_mulVec, dotProduct, sum_cd3_err]
    norm_num [hx2_eval]
  have hx1_mean : x₁ ⬝ᵥ μHat.ofLp = 30 := by
    dsimp only [x₁, C₁]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hx1_eval]
  have hx2_mean : x₂ ⬝ᵥ μHat.ofLp = 30 := by
    dsimp only [x₂, C₂]; rw [dotProduct, sum_cd3_err]; simp only [μHat]; norm_num [hx2_eval]
  have hs3 : √(3 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hRM₁ : IsRMFeasible D 0 μHat CHat α₁ 50 x₁ y₁ :=
    ⟨hRF₁, by dsimp only [α₁]; rw [hx1_mean, hx1_var, one_mul]; linarith⟩
  have hRM₂ : IsRMFeasible D 0 μHat CHat α₁ 50 x₂ y₂ :=
    ⟨hRF₂, by dsimp only [α₁]; rw [hx2_mean, hx2_var, one_mul]; linarith⟩
  have hQ_var : ∀ v : NetworkArc D → ℝ, arrivalVar Q v = 11 * (v ⬝ᵥ v) := fun v ↦ by
    dsimp only [Q, CHat, α₂]; rw [arrivalVar_robustCov, arrivalVar_def, Matrix.one_mulVec]; ring
  have hy1_sq : y₁ k₂ ⬝ᵥ y₁ k₂ = 2 := by
    dsimp only [y₁, k₂, C₁]; rw [dotProduct, sum_cd3_err]; norm_num [hy1_2_eval]
  have hy2_sq : y₂ k₂ ⬝ᵥ y₂ k₂ = 1 := by
    rw [dotProduct, sum_cd3_err]; norm_num [hy2_2_eval]
  have hy_disj : y₁ k₂ ⬝ᵥ y₂ k₂ = 0 := by
    have hy2_2 := hy2_2_eval
    dsimp only [k₂] at hy2_2
    dsimp only [y₁, k₂, C₁]; rw [dotProduct, sum_cd3_err]; simp [hy1_2_eval, hy2_2]
  have hQ_y1 : arrivalVar Q (y₁ k₂) = 22 := by rw [hQ_var, hy1_sq]; norm_num
  have hQ_y2 : arrivalVar Q (y₂ k₂) = 11 := by rw [hQ_var, hy2_sq]; norm_num
  have hQ_y1_pos : 0 < arrivalVar Q (y₁ k₂) := by rw [hQ_y1]; norm_num
  have hQ_off : ∀ a : NetworkArc D, ∑ b ∈ Finset.univ.erase a, Q a b * y₁ k₂ b = 0 := fun a ↦
    Finset.sum_eq_zero fun b hb ↦ by
      have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hQab : Q a b = 0 := by
        dsimp only [Q, CHat, α₂]
        rw [robustCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
          smul_eq_mul, mul_zero, zero_add]
      rw [hQab, zero_mul]
  have hgrad_eq : ∀ a : NetworkArc D, paperOAGrad CHat Q (y₁ k₂) a = y₁ k₂ a / √22 := fun a ↦ by
    rw [paperOAGrad_def, ite_eq_left_iff.mpr (fun h ↦ absurd hQ_y1_pos h), hQ_off a, add_zero,
      robStdDev_def, hQ_y1]
    have hCaa : CHat a a = 1 := Matrix.one_apply_eq a
    rw [hCaa, one_mul]
  have hdot₂ : paperOAGrad CHat Q (y₁ k₂) ⬝ᵥ y₂ k₂ = 0 := by
    simp_rw [dotProduct, hgrad_eq, div_mul_eq_mul_div, ← sum_div]
    rw [show (∑ i, y₁ k₂ i * y₂ k₂ i) = y₁ k₂ ⬝ᵥ y₂ k₂ from rfl, hy_disj, zero_div]
  have hdot₁ : paperOAGrad CHat Q (y₁ k₂) ⬝ᵥ y₁ k₂ = 2 / √22 := by
    simp_rw [dotProduct, hgrad_eq, div_mul_eq_mul_div, ← sum_div]
    rw [show (∑ i, y₁ k₂ i * y₁ k₂ i) = y₁ k₂ ⬝ᵥ y₁ k₂ from rfl, hy1_sq]
  have hrhs_eq : robStdDev Q (y₁ k₂) + paperOAGrad CHat Q (y₁ k₂) ⬝ᵥ (y₂ k₂ - y₁ k₂) =
      20 / √22 := by
    rw [dotProduct_sub, hdot₂, hdot₁, zero_sub, robStdDev_def, hQ_y1]
    have h22 : (0 : ℝ) < √22 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h22.ne']
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlt_std : ω₂ k₂ < ω₁ k₂ := by
    dsimp only [ω₁, ω₂]; rw [robStdDev_def, robStdDev_def, hQ_y2, hQ_y1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_cut : ω₂ k₂ < robStdDev Q (y₁ k₂) +
      paperOAGrad CHat Q (y₁ k₂) ⬝ᵥ (y₂ k₂ - y₁ k₂) := by
    rw [hrhs_eq]; dsimp only [ω₂]; rw [robStdDev_def, hQ_y2]
    have h22 : (0 : ℝ) < √22 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ h22, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by norm_num, by norm_num, Matrix.PosDef.one,
    ⟨hRM₁, fun _ ↦ ⟨le_rfl, robStdDev_nonneg _ _⟩⟩,
    ⟨hRM₂, fun _ ↦ ⟨le_rfl, robStdDev_nonneg _ _⟩⟩, hlt_std, hlt_cut⟩

end OACutCounterexample

end CompleteDigraphErrata

end Papers.arxiv_2508_01032
