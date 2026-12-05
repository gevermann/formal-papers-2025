module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.DiscreteAlgorithm
public import Papers.arxiv_2508_10888.GammaConvergence
public import Papers.arxiv_2508_10888.HypernetworkComparison

import Mathlib.Tactic.FinCases

/-!
# Domain Non-Vacuity Witnesses and Compiled-Source Discrepancy Counterexamples

Provides (1) joint non-vacuity witnesses on non-degenerate `MeasureNetwork` (including a genuine
non-compact Polish instance on `ℝ`), `MeasureHypernetwork`, `ConicNetworkQuot`,
`ConicHypernetworkQuot`, and positive-semidefinite discrete `2 × 1` instances, and (2) formal
counterexamples on genuine canonical carriers for every mathematical discrepancy documented in
`## Formalization Notes` of `Papers/arxiv_2508_10888/README.md`
(`CGW_arXiv_revised.tex`, `arXiv:2508.10888v2`), under standard
Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - **Non-vacuity witnesses**: `twoPtNet`, `onePtNet`, `isProbability_twoPtNet`,
    `isProbability_onePtNet`, `gwDist_twoPtNet_onePtNet`, `conicNetworkQuot_twoPt_pos`,
    `conicHypernetworkQuot_twoPt_pos`, `gammaConvergence_joint_witness`,
    `discretePSD_joint_witness`, `nonCompactPolishNet`, `isProbability_nonCompactPolishNet`,
    `nonCompactPolish_joint_witness`.
  - **Section 4.2 (lines 921, 1032–1037)**:
    `erratum2_functionalU_ratio_counterexample`, `erratum3_cor49_limit_counterexample`.
  - **Sections 5.2 & 5.4 (lines 1354–1356, 1493, 1507)**:
    `erratum5_thm_ccot_weakIso_counterexample`,
    `erratum5_thm_ccot_cgw_unsquared_counterexample`.
  - **Section 5.5 (lines 1643–1658, 1663, 1810–1815)**:
    `erratum6_lemma_tupleConstraints_inconsistent`,
    `erratum6_lemma_tupleConstraints_strict_gt_false`,
    `erratum6_boundary_nonunique_maximizer`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Topology

/-! ### 1. Canonical Non-Degenerate Domain Objects & Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Uniform two-point probability metric measure network on `Fin 2` with unit off-diagonal
distance `1`. -/
@[expose] def twoPtNet : MeasureNetwork.{0} where
  Carrier := Fin 2
  μ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  finiteMeasure := ⟨by simp [add_apply, smul_apply]⟩
  ω p := if p.1 = p.2 then 0 else 1
  measurable_ω := measurable_of_finite _
  nonneg_ω p := by split_ifs <;> norm_num
  bdd_ω := ⟨1, fun p ↦ by split_ifs <;> norm_num⟩

/-- One-point probability measure network on `PUnit` with zero kernel weight. -/
@[expose] def onePtNet : MeasureNetwork.{0} where
  Carrier := PUnit
  μ := Measure.dirac PUnit.unit
  finiteMeasure := ⟨by simp⟩
  ω _ := 0
  measurable_ω := measurable_const
  nonneg_ω _ := le_rfl
  bdd_ω := ⟨0, fun _ ↦ le_rfl⟩

theorem isProbability_twoPtNet : twoPtNet.IsProbability := by
  rw [MeasureNetwork.isProbability_iff]
  refine ⟨?_⟩
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 : Measure (Fin 2)) univ = 1
  simp [add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

theorem isProbability_onePtNet : onePtNet.IsProbability := by
  rw [MeasureNetwork.isProbability_iff]
  refine ⟨?_⟩
  change (Measure.dirac PUnit.unit) univ = 1
  simp

/-- Non-compact Polish probability measure network on `ℝ` with two-point Dirac measure
`(1 / 2) • δ_0 + (1 / 2) • δ_1` and bounded Lipschitz relational kernel `min |x - y| 1`. -/
@[expose] def nonCompactPolishNet : MeasureNetwork.{0} where
  Carrier := ℝ
  μ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  finiteMeasure := ⟨by simp [add_apply, smul_apply]⟩
  ω p := min |p.1 - p.2| 1
  measurable_ω := (((continuous_fst.sub continuous_snd).abs).min continuous_const).measurable
  nonneg_ω p := le_min (abs_nonneg _) zero_le_one
  bdd_ω := ⟨1, fun p ↦ min_le_right _ _⟩

theorem isProbability_nonCompactPolishNet : nonCompactPolishNet.IsProbability := by
  rw [MeasureNetwork.isProbability_iff]
  refine ⟨?_⟩
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 : Measure ℝ) univ = 1
  simp [add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

/-- Joint non-vacuity witness on the non-compact Polish `MeasureNetwork` `nonCompactPolishNet`
(`Carrier = ℝ`), instantiating Corollary 4.10 (`tendsto_cgwDist_atTop_gwDist`) and Proposition 4.5
(`cgwDist_scaleMeasure_sq`). -/
theorem nonCompactPolish_joint_witness :
    ¬ CompactSpace nonCompactPolishNet.Carrier ∧
      nonCompactPolishNet.IsProbability ∧
      Tendsto (fun δ : ℝ ↦ cgwDist δ truncCosKernel nonCompactPolishNet onePtNet) atTop
        (𝓝 (2 * Real.sqrt (2 * (1 / 2)) * gwDist 2 nonCompactPolishNet onePtNet)) ∧
      cgwDist 1 truncCosKernel (nonCompactPolishNet.scaleMeasure 2)
          (onePtNet.scaleMeasure 3) ^ 2 =
        2 * 3 * cgwDist 1 truncCosKernel nonCompactPolishNet onePtNet ^ 2 +
          4 * 1 ^ 2 * ((2 ^ 2 - 2 * 3) * nonCompactPolishNet.μ.real Set.univ ^ 2 +
            (3 ^ 2 - 2 * 3) * onePtNet.μ.real Set.univ ^ 2) := by
  refine ⟨fun h ↦ NoncompactSpace.noncompact_univ (X := ℝ) h.isCompact_univ,
    isProbability_nonCompactPolishNet, ?_, ?_⟩
  · exact tendsto_cgwDist_atTop_gwDist isConeKernel_truncCos continuousOn_truncCosKernel
      hasQuadraticLowerBound_truncCosKernel hasQuarticUpperBound_truncCosKernel_pi_div_two
      nonCompactPolishNet onePtNet isProbability_nonCompactPolishNet isProbability_onePtNet
  · simpa using cgwDist_scaleMeasure_sq zero_lt_one isConeKernel_truncCos
      nonCompactPolishNet onePtNet 2 3

private lemma twoPtNet_μ_prod_singleton_ne_zero :
    (twoPtNet.μ.prod twoPtNet.μ) {((0 : Fin 2), (1 : Fin 2))} ≠ 0 := by
  let μ₂ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  change (μ₂.prod μ₂) {((0 : Fin 2), (1 : Fin 2))} ≠ 0
  rw [← singleton_prod_singleton, Measure.prod_prod]
  simp [μ₂]

private lemma eLpNorm_twoPtNet_onePtNet :
    TauCeti.gromovWassersteinEDist 2 twoPtNet.μ twoPtNet.ω onePtNet.μ onePtNet.ω =
      ENNReal.ofReal (1 / Real.sqrt 2) := by
  let μ₂ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  change TauCeti.gromovWassersteinEDist 2 μ₂ twoPtNet.ω
    (Measure.dirac PUnit.unit : Measure PUnit) onePtNet.ω = ENNReal.ofReal (1 / Real.sqrt 2)
  have _ : IsProbabilityMeasure μ₂ := ⟨by
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1 : Measure (Fin 2)) univ = 1
    simp [add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  rw [TauCeti.gromovWassersteinEDist_dirac_right (μ := μ₂) (ωX := twoPtNet.ω)
    PUnit.unit onePtNet.ω 2]
  let g : Fin 2 × Fin 2 → ℝ≥0∞ :=
    fun q ↦ edist (twoPtNet.ω q) (onePtNet.ω (PUnit.unit, PUnit.unit))
  have hg_m : Measurable g := measurable_of_finite g
  have hrpow := TauCeti.eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞))
    (μ := μ₂.prod μ₂) (f := g) two_ne_zero ENNReal.ofNat_ne_top hg_m.aemeasurable
  simp only [ENNReal.toReal_ofNat] at hrpow
  have hlint : ∀ φ : Fin 2 → ℝ≥0∞,
      ∫⁻ x, φ x ∂μ₂ = (1 / 2 : ℝ≥0∞) * φ 0 + (1 / 2 : ℝ≥0∞) * φ 1 := fun φ ↦ by
    dsimp only [μ₂]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, smul_eq_mul, smul_eq_mul]
  have hgq : ∀ q : Fin 2 × Fin 2, g q ^ (2 : ℝ) = if q.1 = q.2 then 0 else 1 := fun q ↦ by
    dsimp only [g, twoPtNet, onePtNet]
    split_ifs <;> simp [edist_dist]
  have hsq : eLpNorm g 2 (μ₂.prod μ₂) ^ (2 : ℝ) =
      ENNReal.ofReal ((1 / Real.sqrt 2) ^ 2) := by
    rw [hrpow, lintegral_prod _ (measurable_of_finite _).aemeasurable]
    simp_rw [hgq, hlint]
    have h01 : ((0 : Fin 2) = 1) = False := eq_false (by decide)
    have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
    simp only [h01, h10, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  have hsq' : (eLpNorm g 2 (μ₂.prod μ₂)) ^ (2 : ℝ) =
      ENNReal.ofReal (1 / Real.sqrt 2) ^ (2 : ℝ) := by
    rw [hsq, ENNReal.ofReal_pow (by positivity) 2, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have hrp := congrArg (· ^ (1 / 2 : ℝ)) hsq'
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at hrp
  dsimp only [g] at hrp
  exact hrp

/-- Exact Gromov–Wasserstein distance `gwDist 2 twoPtNet onePtNet = 1 / (2 * √2) > 0`. -/
theorem gwDist_twoPtNet_onePtNet :
    gwDist 2 twoPtNet onePtNet = 1 / (2 * Real.sqrt 2) ∧ 0 < gwDist 2 twoPtNet onePtNet := by
  have heq : gwDist 2 twoPtNet onePtNet = 1 / (2 * Real.sqrt 2) := by
    rw [gwDist_def, eLpNorm_twoPtNet_onePtNet, ENNReal.toReal_ofReal (by positivity)]
    ring
  refine ⟨heq, heq ▸ by positivity⟩

/-- Joint non-vacuity of `ConicNetworkQuot.{0} 1 truncCosKernel`: distinct classes at positive
metric distance. -/
theorem conicNetworkQuot_twoPt_pos :
    let _ : Fact (IsMetricConeKernel 1 truncCosKernel) := ⟨isMetricConeKernel_truncCos zero_lt_one⟩
    let _ : Fact (ContinuousOn truncCosKernel (Set.Ici 0)) := ⟨continuousOn_truncCosKernel⟩
    let q₁ : ConicNetworkQuot.{0} 1 truncCosKernel := Quotient.mk measureNetworkSetoid.{0} twoPtNet
    let q₂ : ConicNetworkQuot.{0} 1 truncCosKernel := Quotient.mk measureNetworkSetoid.{0} onePtNet
    0 < dist q₁ q₂ := by
  intro _ _ q₁ q₂
  refine dist_pos.2 fun hq ↦ ?_
  have hw := MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 (Quotient.exact hq)
  obtain ⟨π, hπ, hae⟩ := hw.exists_isCoupling
  let μ₂ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let π' : Measure (Fin 2 × PUnit) := π
  have hfst : π'.map Prod.fst = μ₂ := hπ.fst_eq
  have hae' : (fun q : (Fin 2 × PUnit) × (Fin 2 × PUnit) ↦ twoPtNet.ω (q.1.1, q.2.1))
      =ᵐ[π'.prod π'] fun q ↦ onePtNet.ω (q.1.2, q.2.2) := hae
  have hmap : (π'.prod π').map (Prod.map Prod.fst Prod.fst) = μ₂.prod μ₂ := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, hfst]
  have hsub : (Prod.map Prod.fst Prod.fst) ⁻¹' {((0 : Fin 2), (1 : Fin 2))} ⊆
      {q : (Fin 2 × PUnit) × (Fin 2 × PUnit) |
        twoPtNet.ω (q.1.1, q.2.1) ≠ onePtNet.ω (q.1.2, q.2.2)} := by
    intro q hq h0
    rw [mem_preimage, mem_singleton_iff, Prod.map_apply, Prod.ext_iff] at hq
    have hq1 : q.1.1 = 0 := hq.1
    have hq2 : q.2.1 = 1 := hq.2
    change (if q.1.1 = q.2.1 then (0 : ℝ) else 1) = (0 : ℝ) at h0
    rw [hq1, hq2] at h0
    exact absurd h0 (by norm_num)
  have hnull :
      (π'.prod π') ((Prod.map Prod.fst Prod.fst) ⁻¹' {((0 : Fin 2), (1 : Fin 2))}) = 0 :=
    measure_mono_null hsub (ae_iff.1 hae')
  rw [← Measure.map_apply (measurable_fst.prodMap measurable_fst) (measurableSet_singleton _),
    hmap] at hnull
  exact twoPtNet_μ_prod_singleton_ne_zero hnull

/-- Joint non-vacuity of `ConicHypernetworkQuot.{0} 1 truncCosKernel`: distinct projective classes
at positive metric distance. -/
theorem conicHypernetworkQuot_twoPt_pos :
    let _ : Fact (IsMetricConeKernel 1 truncCosKernel) := ⟨isMetricConeKernel_truncCos zero_lt_one⟩
    let _ : Fact (ContinuousOn truncCosKernel (Set.Ici 0)) := ⟨continuousOn_truncCosKernel⟩
    let q₁ : ConicHypernetworkQuot.{0} 1 truncCosKernel :=
      Quotient.mk measureHypernetworkProjSetoid.{0, 0} twoPtNet.toHypernetwork
    let q₂ : ConicHypernetworkQuot.{0} 1 truncCosKernel :=
      Quotient.mk measureHypernetworkProjSetoid.{0, 0} onePtNet.toHypernetwork
    0 < dist q₁ q₂ := by
  intro _ _ q₁ q₂
  refine dist_pos.2 fun hq ↦ ?_
  have hex : twoPtNet.toHypernetwork.ProjectiveWeaklyIsomorphic onePtNet.toHypernetwork :=
    Quotient.exact hq
  rw [MeasureHypernetwork.projectiveWeaklyIsomorphic_def] at hex
  rcases hex with ⟨h0, _⟩ | ⟨c, hc, hiso⟩
  · change twoPtNet.μ.real univ * twoPtNet.μ.real univ = 0 at h0
    rw [isProbability_twoPtNet.real_univ, one_mul] at h0
    exact one_ne_zero h0
  · obtain ⟨π, π', hπ, hπ', hae⟩ :=
      (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).1 hiso
    let μ₂ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let π₀ : Measure (Fin 2 × PUnit) := π
    let π₁ : Measure (Fin 2 × PUnit) := π'
    have hfst₀ : π₀.map Prod.fst = (c : ℝ≥0∞) • μ₂ := hπ.fst_eq
    have hfst₁ : π₁.map Prod.fst = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • μ₂ := hπ'.fst_eq
    have hae' : (fun q : (Fin 2 × PUnit) × (Fin 2 × PUnit) ↦
        (twoPtNet.toHypernetwork.scaleMeasures c c⁻¹).ω (q.1.1, q.2.1))
        =ᵐ[π₀.prod π₁] fun q ↦ onePtNet.toHypernetwork.ω (q.1.2, q.2.2) := hae
    have hprod : (π₀.prod π₁).map (Prod.map Prod.fst Prod.fst) = μ₂.prod μ₂ := by
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, hfst₀, hfst₁,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        show (c : ℝ≥0∞) * ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 by
          rw [ENNReal.coe_inv hc.ne', ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hc.ne')
            ENNReal.coe_ne_top], one_smul]
    have hsub : (Prod.map Prod.fst Prod.fst) ⁻¹' {((0 : Fin 2), (1 : Fin 2))} ⊆
        {q : (Fin 2 × PUnit) × (Fin 2 × PUnit) |
          (twoPtNet.toHypernetwork.scaleMeasures c c⁻¹).ω (q.1.1, q.2.1) ≠
            onePtNet.toHypernetwork.ω (q.1.2, q.2.2)} := by
      intro q hq h0
      rw [mem_preimage, mem_singleton_iff, Prod.map_apply, Prod.ext_iff] at hq
      have hq1 : q.1.1 = 0 := hq.1
      have hq2 : q.2.1 = 1 := hq.2
      change (if q.1.1 = q.2.1 then (0 : ℝ) else 1) = (0 : ℝ) at h0
      rw [hq1, hq2] at h0
      exact absurd h0 (by norm_num)
    have hnull :
        (π₀.prod π₁) ((Prod.map Prod.fst Prod.fst) ⁻¹' {((0 : Fin 2), (1 : Fin 2))}) = 0 :=
      measure_mono_null hsub (ae_iff.1 hae')
    rw [← Measure.map_apply (measurable_fst.prodMap measurable_fst) (measurableSet_singleton _),
      hprod] at hnull
    exact twoPtNet_μ_prod_singleton_ne_zero hnull

/-- Joint non-vacuity of `tendsto_cgwDist_atTop_gwDist` for `truncCosKernel` (`limit = 1 / √2`)
and `gaussianConeKernel` (`limit = 1`) on `(twoPtNet, onePtNet)`. -/
theorem gammaConvergence_joint_witness :
    Tendsto (fun δ : ℝ ↦ cgwDist δ truncCosKernel twoPtNet onePtNet) atTop
      (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun δ : ℝ ↦ cgwDist δ gaussianConeKernel twoPtNet onePtNet) atTop (𝓝 1) := by
  have h1 := tendsto_cgwDist_atTop_gwDist isConeKernel_truncCos continuousOn_truncCosKernel
    hasQuadraticLowerBound_truncCosKernel hasQuarticUpperBound_truncCosKernel_pi_div_two
    twoPtNet onePtNet isProbability_twoPtNet isProbability_onePtNet
  have h2 := tendsto_cgwDist_atTop_gwDist isConeKernel_gaussianConeKernel
    continuousOn_gaussianConeKernel hasQuadraticLowerBound_gaussianConeKernel
    (hasQuarticUpperBound_gaussianConeKernel zero_lt_one)
    twoPtNet onePtNet isProbability_twoPtNet isProbability_onePtNet
  rw [gwDist_twoPtNet_onePtNet.1] at h1 h2
  have hc1 : 2 * Real.sqrt (2 * (1 / 2)) * (1 / (2 * Real.sqrt 2)) = 1 / Real.sqrt 2 := by
    norm_num; ring
  have hc2 : 2 * Real.sqrt (2 * 1) * (1 / (2 * Real.sqrt 2)) = 1 := by
    rw [mul_one, show 2 * Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) =
      (2 * Real.sqrt 2) / (2 * Real.sqrt 2) by ring, div_self (by positivity)]
  exact ⟨hc1 ▸ h1, hc2 ▸ h2⟩

private lemma twoPt_onePt_posSemidef_gaussian :
    (discreteCGWKernelMatrix 1 gaussianConeKernel twoPtNet onePtNet id
      (fun _ : Fin 1 ↦ PUnit.unit)).PosSemidef := by
  set K := discreteCGWKernelMatrix 1 gaussianConeKernel twoPtNet onePtNet id
    (fun _ : Fin 1 ↦ PUnit.unit)
  have hsym : K.IsHermitian := by
    ext p q; simp only [Matrix.conjTranspose_apply, star_trivial, K, discreteCGWKernelMatrix_apply,
      twoPtNet, onePtNet, id_eq]; split_ifs with h1 h2 <;> simp_all
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun u ↦ ?_⟩
  let c : ℝ := Real.exp (-(1 / 4 : ℝ))
  have hc_pos : 0 ≤ c := (Real.exp_pos _).le
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hK : ∀ p q : Fin 2 × Fin 1, K p q = if p.1 = q.1 then 1 else c := fun p q ↦ by
    simp only [K, discreteCGWKernelMatrix_apply, twoPtNet, onePtNet, id_eq, sub_zero,
      gaussianConeKernel_def]
    split_ifs with h
    · simp
    · norm_num [c]
  have hquad : star u ⬝ᵥ K.mulVec u =
      (1 - c) * (u (0, 0) ^ 2 + u (1, 0) ^ 2) + c * (u (0, 0) + u (1, 0)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, hK]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
    ring
  rw [hquad]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hc_le) (by positivity))
    (mul_nonneg hc_pos (sq_nonneg _))

/-- Joint non-vacuity of `exists_isRelInteriorConstrainedTuple`,
`ccotBCASeq_converges_to_coordMaximizer`, `ccotBCASeq_isCoordMaximizer_of_pos_tensor`, and
`cgwDist_sq_eq_ccotDist_sq_of_posSemidef_discrete` on the `2 × 1` `gaussianConeKernel` instance
`(twoPtNet, onePtNet)` at `δ = 1`. -/
theorem discretePSD_joint_witness :
    let x : Fin 2 → Fin 2 := id
    let y : Fin 1 → PUnit := fun _ ↦ PUnit.unit
    let Ωd := discreteCostTensor 1 gaussianConeKernel
      twoPtNet.toHypernetwork onePtNet.toHypernetwork x y x y
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b : Fin 1 → ℝ := ![1]
    ccotDist 1 gaussianConeKernel twoPtNet.toHypernetwork onePtNet.toHypernetwork =
        cgwDist 1 gaussianConeKernel twoPtNet onePtNet ∧
      ∃ z₀ ∈ ccotRelInteriorSet Ωd a b a b,
        ∀ zStar, MapClusterPt zStar atTop (ccotBCASeq Ωd a b a b z₀) →
          Optimization.IsCoordMaximizer (ccotBlockObjective Ωd)
            (ccotBlockConstraint Ωd a b a b) zStar := by
  intro x y Ωd a b
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ k, 0 ≤ b k := fun k ↦ by fin_cases k; norm_num [b]
  have hap : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hbp : ∀ k, 0 < b k := fun k ↦ by fin_cases k; norm_num [b]
  have hμX : twoPtNet.μ = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i) := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, a, x, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rfl
  have hμY : onePtNet.μ = ∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k) := by
    rw [Fin.sum_univ_one]
    simp only [b, y, Matrix.cons_val_zero, ENNReal.ofReal_one, one_smul]
    rfl
  have hPSD := twoPt_onePt_posSemidef_gaussian
  have heq := cgwDist_sq_eq_ccotDist_sq_of_posSemidef_discrete zero_lt_one
    isConeKernel_gaussianConeKernel twoPtNet onePtNet Function.injective_id
    (fun _ _ _ ↦ Subsingleton.elim _ _) ha hb hμX hμY hPSD
  have hΩd_pos : ∀ i j k l, 0 < Ωd i j k l := fun i j k l ↦ by
    have h : Ωd i j k l = gaussianConeKernel (|(twoPtNet.toHypernetwork.ω (x i, x j) -
        onePtNet.toHypernetwork.ω (y k, y l))| / (2 * 1)) :=
      discreteCostTensor_apply 1 gaussianConeKernel twoPtNet.toHypernetwork
        onePtNet.toHypernetwork x y x y i j k l
    rw [h, gaussianConeKernel_def]
    exact Real.exp_pos _
  obtain ⟨A, B, A', B', hrel⟩ := exists_isRelInteriorConstrainedTuple
    (fun i j k l ↦ (hΩd_pos i j k l).le) ha hb ha hb
  have hrel' : mkCCOTBlocks A B A' B' ∈ ccotRelInteriorSet Ωd a b a b := by simpa using hrel
  refine ⟨heq.1, mkCCOTBlocks A B A' B', hrel', fun zStar hzCl ↦ ?_⟩
  exact ccotBCASeq_isCoordMaximizer_of_pos_tensor zero_lt_two zero_lt_one zero_lt_two zero_lt_one
    hΩd_pos hap hbp hap hbp hrel' zStar hzCl

end NonVacuity

/-! ### 2. Compiled-Source Discrepancy Counterexamples (`arXiv:2508.10888v2`) -/

section GammaDiscrepancies

/-- **Discrepancy (`CGW_arXiv_revised.tex:921`, Lemma 4.8)**:
Lemma 4.8 states `U = 0` iff `γ₀ = (μ_Y(Y) / μ_X(X)) • γ₁` (ratio inverted relative to the proof's
`γ₁ = (μ_Y(Y) / μ_X(X)) • γ₀`); for `μ_X = δ`, `μ_Y = 2 • δ` on `PUnit`, `γ₀ = δ`, `γ₁ = 2 • δ`
satisfies `U = 0` while `γ₀ ≠ 2 • γ₁`. -/
theorem erratum2_functionalU_ratio_counterexample :
    let NX := onePtNet
    let NY := onePtNet.scaleMeasure 2
    let γ₀ : Measure (NX.Carrier × NY.Carrier) := Measure.dirac ((), ())
    let γ₁ : Measure (NX.Carrier × NY.Carrier) := (2 : ℝ≥0∞) • Measure.dirac ((), ())
    IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
      cgwFunctionalU NX NY γ₀ γ₁ = 0 ∧
      γ₀ ≠ 0 ∧ γ₁ ≠ 0 ∧
      γ₀ ≠ ENNReal.ofReal (NY.μ.real univ / NX.μ.real univ) • γ₁ := by
  intro NX NY γ₀ γ₁
  have hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ := by
    constructor
    · change (Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.fst =
        Measure.dirac PUnit.unit
      rw [Measure.map_dirac]
    · change ((2 : ℝ≥0∞) • Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.snd =
        (2 : ℝ≥0∞) • Measure.dirac PUnit.unit
      rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac]
  have hU : cgwFunctionalU NX NY γ₀ γ₁ = 0 := by
    rw [cgwFunctionalU_eq_zero_iff_cases hγ]
    refine Or.inr (Or.inr ⟨by simp [NX, isProbability_onePtNet.real_univ], ?_⟩)
    rw [MeasureNetwork.scaleMeasure_real_univ, isProbability_onePtNet.real_univ, mul_one, div_one,
      NNReal.coe_ofNat, ENNReal.ofReal_ofNat]
    rfl
  have hne0 : γ₀ ≠ 0 := fun h0 ↦ by
    have hm : (Measure.dirac (((), ()) : PUnit.{1} × PUnit.{1})) univ =
        (0 : Measure (PUnit.{1} × PUnit.{1})) univ := congrArg (· univ) h0
    simp at hm
  have hne1 : γ₁ ≠ 0 := fun h0 ↦ by
    have hm : ((2 : ℝ≥0∞) • Measure.dirac (((), ()) : PUnit.{1} × PUnit.{1})) univ =
        (0 : Measure (PUnit.{1} × PUnit.{1})) univ := congrArg (· univ) h0
    simp [smul_apply] at hm
  have hne_ratio : γ₀ ≠ ENNReal.ofReal (NY.μ.real univ / NX.μ.real univ) • γ₁ := by
    intro heq
    have hmass : ((Measure.dirac (((), ()) : PUnit.{1} × PUnit.{1})) univ).toReal =
        (((2 : ℝ≥0∞) • ((2 : ℝ≥0∞) • Measure.dirac (((), ()) : PUnit.{1} × PUnit.{1})))
          univ).toReal := by
      have hm := congrArg (fun m : Measure (NX.Carrier × NY.Carrier) ↦ (m univ).toReal) heq
      rw [MeasureNetwork.scaleMeasure_real_univ, isProbability_onePtNet.real_univ,
        NNReal.coe_ofNat, mul_one, div_one, ENNReal.ofReal_ofNat] at hm
      exact hm
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hmass
    norm_num at hmass
  exact ⟨hγ, hU, hne0, hne1, hne_ratio⟩

/-- **Discrepancy (`CGW_arXiv_revised.tex:1032-1037`, Corollary 4.10)**:
Corollary 4.10's stated limit `√(2 * C) * GW_2` omits the factor `2` (arising from the `1 / 2`
normalization in `GW_2`) for both `truncCosKernel` (`C = 1 / 2`) and `gaussianConeKernel`
(`C = 1`). -/
theorem erratum3_cor49_limit_counterexample :
    ¬ Tendsto (fun δ : ℝ ↦ cgwDist δ truncCosKernel twoPtNet onePtNet) atTop
        (𝓝 (Real.sqrt (2 * (1 / 2)) * gwDist 2 twoPtNet onePtNet)) ∧
      ¬ Tendsto (fun δ : ℝ ↦ cgwDist δ gaussianConeKernel twoPtNet onePtNet) atTop
        (𝓝 (Real.sqrt (2 * 1) * gwDist 2 twoPtNet onePtNet)) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have heq := tendsto_nhds_unique gammaConvergence_joint_witness.1 ht
    rw [gwDist_twoPtNet_onePtNet.1, show Real.sqrt (2 * (1 / 2)) = 1 by norm_num, one_mul] at heq
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have : 1 / (2 * Real.sqrt 2) < 1 / Real.sqrt 2 :=
      one_div_lt_one_div_of_lt h2 (by linarith)
    linarith
  · have heq := tendsto_nhds_unique gammaConvergence_joint_witness.2 ht
    rw [gwDist_twoPtNet_onePtNet.1, mul_one] at heq
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have : Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) = 1 / 2 := by field_simp [h2.ne']
    linarith

end GammaDiscrepancies

section HypernetworkDiscrepancies

private lemma prodHellingerPairing_const_smul_dirac {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (z : Z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    prodHellingerPairing (fun _ : (Z × Z) × (Z × Z) ↦ (1 : ℝ))
      (ENNReal.ofReal a • Measure.dirac (z, z)) (ENNReal.ofReal b • Measure.dirac (z, z))
      (ENNReal.ofReal a • Measure.dirac (z, z)) (ENNReal.ofReal b • Measure.dirac (z, z)) =
      a * b := by
  set δz : Measure (Z × Z) := Measure.dirac (z, z)
  have _ : IsFiniteMeasure (ENNReal.ofReal a • δz) :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal b • δz) :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  rw [prodHellingerPairing_eq_of_ac measurable_const (fun _ ↦ zero_le_one)
    Measure.smul_absolutelyContinuous Measure.smul_absolutelyContinuous
    Measure.smul_absolutelyContinuous Measure.smul_absolutelyContinuous,
    Measure.dirac_prod_dirac, integral_dirac]
  have hdir_rn : ∀ c : ℝ, 0 ≤ c →
      ((ENNReal.ofReal c • δz).rnDeriv δz (z, z)).toReal = c := fun c hc ↦ by
    have hsub := congrArg (· {(z, z)}) (Measure.withDensity_rnDeriv_eq
      (ENNReal.ofReal c • δz) δz Measure.smul_absolutelyContinuous)
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton] at hsub
    have h1 : δz {(z, z)} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
    rw [smul_apply, smul_eq_mul, h1, mul_one, mul_one] at hsub
    rw [hsub, ENNReal.toReal_ofReal hc]
  rw [hdir_rn a ha, hdir_rn b hb, one_mul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

/-- **Discrepancy (`CGW_arXiv_revised.tex:1354-1356`, Theorem 5.7)**:
Characterizes `CCOT_δ = 0` by weak isomorphism rather than projective weak isomorphism;
`(2 • δ, (1 / 2) • δ)` vs `(δ, δ)` has `CCOT_1 = 0` yet is not weakly isomorphic. -/
theorem erratum5_thm_ccot_weakIso_counterexample :
    let HX := onePtNet.toHypernetwork.scaleMeasures 2 (1 / 2)
    let HY := onePtNet.toHypernetwork
    ccotDist 1 truncCosKernel HX HY = 0 ∧ ¬ HX.WeaklyIsomorphic HY := by
  intro HX HY
  have hproj : HX.ProjectiveWeaklyIsomorphic HY := by
    rw [MeasureHypernetwork.projectiveWeaklyIsomorphic_def]
    refine Or.inr ⟨1 / 2, by norm_num,
      (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).2
        ⟨(Measure.dirac ((), ()) : Measure (PUnit × PUnit)),
          (Measure.dirac ((), ()) : Measure (PUnit × PUnit)), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩
    · change (Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.fst =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • ((2 : ℝ≥0∞) • Measure.dirac PUnit.unit)
      rw [Measure.map_dirac, smul_smul, ENNReal.coe_div two_ne_zero, ENNReal.coe_one,
        ENNReal.coe_ofNat, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
    · change (Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.snd =
        Measure.dirac PUnit.unit
      rw [Measure.map_dirac]
    · change (Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.fst =
        (((1 / 2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
          (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac PUnit.unit)
      rw [Measure.map_dirac, smul_smul, ← ENNReal.coe_mul, inv_mul_cancel₀ (by norm_num),
        ENNReal.coe_one, one_smul]
    · change (Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.snd =
        Measure.dirac PUnit.unit
      rw [Measure.map_dirac]
    · exact Eventually.of_forall fun _ ↦ by simp [HX, HY, onePtNet]
  refine ⟨(ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos
    continuousOn_truncCosKernel HX HY).2 hproj, fun hiso ↦ ?_⟩
  obtain ⟨π, _, hπ, _, _⟩ := (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).1 hiso
  have h12 : (((2 : ℝ≥0∞) • Measure.dirac PUnit.unit : Measure PUnit) univ).toReal =
      ((Measure.dirac PUnit.unit : Measure PUnit) univ).toReal :=
    congrArg ENNReal.toReal hπ.measure_univ_eq
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_one] at h12
  norm_num at h12

/-- **Discrepancy (`CGW_arXiv_revised.tex:1493, 1507`, Theorem 5.12)**:
Lines 1493 and 1507 write the unsquared optimality hypothesis
`CCOT_δ(H_X, H_Y) = L_δ(γ₀, γ₁, γ₀', γ₁')` (whereas lines 1495 and 1499 correctly use the squared
relations `CCOT_δ^2 = L_δ` and `CGW^2 = H_δ`); for `NX = (PUnit, δ, 0)`,
`NY = (PUnit, 2 • δ, 0)`, `δ = 1`, `L_1 = H_1 = 4 = CCOT_1^2 ≠ 2 = CCOT_1 = CGW_1`. -/
theorem erratum5_thm_ccot_cgw_unsquared_counterexample :
    let NX := onePtNet
    let NY := onePtNet.scaleMeasure 2
    let γ₀ : Measure (NX.Carrier × NY.Carrier) := Measure.dirac ((), ())
    let γ₁ : Measure (NX.Carrier × NY.Carrier) := (2 : ℝ≥0∞) • Measure.dirac ((), ())
    ccotLoss 1 truncCosKernel NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ =
        ccotDist 1 truncCosKernel NX.toHypernetwork NY.toHypernetwork ^ 2 ∧
      cgwLoss 1 truncCosKernel NX NY γ₀ γ₁ = 4 ∧
      ccotDist 1 truncCosKernel NX.toHypernetwork NY.toHypernetwork = 2 ∧
      cgwLoss 1 truncCosKernel NX NY γ₀ γ₁ ≠
        cgwDist 1 truncCosKernel NX NY := by
  intro NX NY γ₀ γ₁
  have _ : IsFiniteMeasure γ₁ := ⟨by
    change ((2 : ℝ≥0∞) • Measure.dirac (((), ()) : PUnit.{1} × PUnit.{1})) univ < ⊤
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofNat_lt_top⟩
  have hdist : cgwDist 1 truncCosKernel NX NY = 2 := by
    have hsq := cgwDist_scaleMeasure_sq zero_lt_one isConeKernel_truncCos onePtNet onePtNet 1 2
    rw [MeasureNetwork.scaleMeasure_one, cgwDist_self zero_lt_one isConeKernel_truncCos,
      isProbability_onePtNet.real_univ] at hsq
    norm_num at hsq
    have hnn := cgwDist_nonneg 1 truncCosKernel NX NY
    nlinarith
  have hpsd : Matrix.PosSemidef
      (fun z w : PUnit.{1} × PUnit.{1} ↦
        truncCosKernel (|NX.ω (z.1, w.1) - NY.ω (z.2, w.2)| / (2 * 1))) := by
    have hker : (fun z w : PUnit.{1} × PUnit.{1} ↦
        truncCosKernel (|NX.ω (z.1, w.1) - NY.ω (z.2, w.2)| / (2 * 1))) =
        Matrix.of fun _ _ ↦ (1 : ℝ) := by
      ext z w
      simp [NX, NY, onePtNet, isConeKernel_truncCos.apply_zero, Matrix.of_apply]
    rw [hker, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext z w; rfl, fun u ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, one_mul, ← Finset.sum_mul]
    exact mul_self_nonneg _
  have heq := ccotDist_toHypernetwork_eq_cgwDist_of_posSemidef zero_lt_one isConeKernel_truncCos
    NX NY hpsd
  have hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ := by
    constructor
    · change (Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.fst =
        Measure.dirac PUnit.unit
      rw [Measure.map_dirac]
    · change ((2 : ℝ≥0∞) • Measure.dirac ((), ()) : Measure (PUnit × PUnit)).map Prod.snd =
        (2 : ℝ≥0∞) • Measure.dirac PUnit.unit
      rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac]
  have hloss : cgwLoss 1 truncCosKernel NX NY γ₀ γ₁ = 4 := by
    rw [cgwLoss_eq_prodHellingerPairing 1 isConeKernel_truncCos hγ]
    have hK : cgwDistortionKernel 1 truncCosKernel NX NY = fun _ ↦ 1 := by
      ext q
      rw [cgwDistortionKernel_apply]
      simp [NX, NY, onePtNet, isConeKernel_truncCos.apply_zero]
    have hpair : prodHellingerPairing
        (fun _ : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦ (1 : ℝ))
        γ₀ γ₁ γ₀ γ₁ = 2 := by
      change prodHellingerPairing (fun _ : (PUnit × PUnit) × (PUnit × PUnit) ↦ (1 : ℝ))
        (Measure.dirac ((), ())) ((2 : ℝ≥0∞) • Measure.dirac ((), ()))
        (Measure.dirac ((), ())) ((2 : ℝ≥0∞) • Measure.dirac ((), ())) = 2
      calc prodHellingerPairing (fun _ : (PUnit × PUnit) × (PUnit × PUnit) ↦ (1 : ℝ))
            (Measure.dirac ((), ())) ((2 : ℝ≥0∞) • Measure.dirac ((), ()))
            (Measure.dirac ((), ())) ((2 : ℝ≥0∞) • Measure.dirac ((), ()))
          = prodHellingerPairing (fun _ : (PUnit × PUnit) × (PUnit × PUnit) ↦ (1 : ℝ))
              (ENNReal.ofReal 1 • Measure.dirac ((), ()))
              (ENNReal.ofReal 2 • Measure.dirac ((), ()))
              (ENNReal.ofReal 1 • Measure.dirac ((), ()))
              (ENNReal.ofReal 2 • Measure.dirac ((), ())) := by
            simp only [ENNReal.ofReal_one, one_smul, ENNReal.ofReal_ofNat]
        _ = 1 * 2 :=
            prodHellingerPairing_const_smul_dirac (Z := PUnit) PUnit.unit zero_le_one zero_le_two
        _ = 2 := by norm_num
    rw [hK, hpair, isProbability_onePtNet.real_univ, MeasureNetwork.scaleMeasure_real_univ,
      isProbability_onePtNet.real_univ, NNReal.coe_ofNat]
    norm_num
  have hccot_loss : ccotLoss 1 truncCosKernel NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ =
      4 := by
    simpa only [ccotLoss_toHypernetwork_diag] using hloss
  refine ⟨by rw [heq, hdist, hccot_loss]; norm_num, hloss, by rw [heq, hdist],
    by rw [hloss, hdist]; norm_num⟩

end HypernetworkDiscrepancies

section DiscreteDiscrepancies

/-- **Discrepancy (`CGW_arXiv_revised.tex:1643-1658`, Lemma 5.17,
items 3–6)**: Items 3–6 sum over the wrong index triples; with `n = 2, m = n' = m' = 1`,
`Ωd 0 0 0 0 = 1`, `Ωd 1 0 0 0 = 0`, `IsConstrainedDiscreteTuple` forces `∑ k, A 1 k = 0` while
literal item 3 requires `1`. -/
theorem erratum6_lemma_tupleConstraints_inconsistent :
    let Ωd : Fin 2 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun i _ _ _ ↦ if i = 0 then 1 else 0
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 1 → ℝ := ![1]
    let a' : Fin 1 → ℝ := ![1]
    let b' : Fin 1 → ℝ := ![1]
    (∃ A B : Matrix (Fin 2) (Fin 1) ℝ, ∃ A' B' : Matrix (Fin 1) (Fin 1) ℝ,
      IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B') ∧
    ¬ ∃ A B : Matrix (Fin 2) (Fin 1) ℝ, ∃ A' B' : Matrix (Fin 1) (Fin 1) ℝ,
      IsDiscreteSemiCoupling a b A B ∧ IsDiscreteSemiCoupling a' b' A' B' ∧
      (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → A i k = 0 ∧ B i k = 0) ∧
      (∀ i, ∑ k, A i k = if ∑ i', ∑ j, ∑ l, Ωd i' j 0 l = 0 then 0 else a i) := by
  intro Ωd a b a' b'
  have hΩd : ∀ i j k l, 0 ≤ Ωd i j k l := fun i _ _ _ ↦ by dsimp [Ωd]; split_ifs <;> norm_num
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ k, 0 ≤ b k := fun _ ↦ by norm_num [b]
  obtain ⟨A, B, A', B', hrel⟩ := exists_isRelInteriorConstrainedTuple hΩd ha hb hb hb
  refine ⟨⟨A, B, A', B', hrel.1⟩, ?_⟩
  rintro ⟨A, B, A', B', _, _, h0, h3⟩
  have hA1 : A 1 0 = 0 := (h0 1 0 (by simp [Ωd])).1
  have hrow1 := h3 1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Ωd, Fin.isValue, ↓reduceIte, one_ne_zero,
    add_zero, hA1] at hrow1
  norm_num [a] at hrow1

/-- **Discrepancy (`CGW_arXiv_revised.tex:1663`, Lemma 5.17 proof)**:
The proof opening writes strict inequality `F(Â, B̂, Â', B̂') > F(A, B, A', B')` (whereas the end
of the proof uses `≥`), which fails at the global maximum on `1 × 1` `Ωd ≡ 1`. -/
theorem erratum6_lemma_tupleConstraints_strict_gt_false :
    let Ωd : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
    let a : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![1]
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    IsConstrainedDiscreteTuple Ωd a b a b A A A A ∧
      ¬ ∃ Ah Bh Ah' Bh' : Matrix (Fin 1) (Fin 1) ℝ,
        IsDiscreteSemiCoupling a b Ah Bh ∧ IsDiscreteSemiCoupling a b Ah' Bh' ∧
        discreteCCOTObjective Ωd A A A A < discreteCCOTObjective Ωd Ah Bh Ah' Bh' := by
  intro Ωd a b A
  have hmem : IsConstrainedDiscreteTuple Ωd a b a b A A A A := by
    refine ⟨⟨fun _ _ ↦ ⟨zero_le_one, zero_le_one⟩, fun _ ↦ by simp [A, a],
        fun _ ↦ by simp [A, b]⟩,
      ⟨fun _ _ ↦ ⟨zero_le_one, zero_le_one⟩, fun _ ↦ by simp [A, a],
        fun _ ↦ by simp [A, b]⟩,
      fun _ _ h ↦ by simp [Ωd] at h, fun _ _ h ↦ by simp [Ωd] at h,
      fun _ ↦ by simp [Ωd, A, a], fun _ ↦ by simp [Ωd, A, b],
      fun _ ↦ by simp [Ωd, A, a], fun _ ↦ by simp [Ωd, A, b]⟩
  refine ⟨hmem, ?_⟩
  rintro ⟨Ah, Bh, Ah', Bh', hAB, hAB', hlt⟩
  have h1 : Ah 0 0 ≤ 1 := by simpa [a] using hAB.row_sum_le 0
  have h2 : Bh 0 0 ≤ 1 := by simpa [b] using hAB.col_sum_le 0
  have h3 : Ah' 0 0 ≤ 1 := by simpa [a] using hAB'.row_sum_le 0
  have h4 : Bh' 0 0 ≤ 1 := by simpa [b] using hAB'.col_sum_le 0
  have hprod12 : Ah 0 0 * Bh 0 0 ≤ 1 := by
    simpa only [mul_one] using mul_le_mul h1 h2 (hAB.nonneg_right 0 0) zero_le_one
  have hprod34 : Ah' 0 0 * Bh' 0 0 ≤ 1 := by
    simpa only [mul_one] using mul_le_mul h3 h4 (hAB'.nonneg_right 0 0) zero_le_one
  have hprod : Ah 0 0 * Bh 0 0 * (Ah' 0 0 * Bh' 0 0) ≤ 1 := by
    simpa only [mul_one] using mul_le_mul hprod12 hprod34
      (mul_nonneg (hAB'.nonneg_left 0 0) (hAB'.nonneg_right 0 0)) zero_le_one
  have hle : discreteCCOTObjective Ωd Ah Bh Ah' Bh' ≤ 1 := by
    simp only [discreteCCOTObjective_def, Fin.sum_univ_one, Ωd, one_mul]
    exact Real.sqrt_le_one.2 hprod
  have hAeq : discreteCCOTObjective Ωd A A A A = 1 := by
    simp [discreteCCOTObjective_def, Ωd, A]
  linarith

/-- **Discrepancy (`CGW_arXiv_revised.tex:1810-1815`, Corollary 5.19 proof)**:
Block uniqueness fails on the boundary of `Γ̄_d` even when `Ωd ≡ 1 > 0` and all marginals are
positive; for `n = m = 2, n' = m' = 1` with `B = [1, 1; 0, 0]`, two distinct matrices `A₁ ≠ A₂`
in `blockSetA` simultaneously maximize the first block. -/
theorem erratum6_boundary_nonunique_maximizer :
    let Ωd : Fin 2 → Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 1]
    let a' : Fin 1 → ℝ := ![2]
    let b' : Fin 1 → ℝ := ![2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let B' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i k ↦ if i = 0 then 1 / 2 else if k = 0 then 1 else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i k ↦ if i = 0 then 1 / 2 else if k = 1 then 1 else 0
    IsConstrainedDiscreteTuple Ωd a b a' b' A₁ B A' B' ∧
      IsConstrainedDiscreteTuple Ωd a b a' b' A₂ B A' B' ∧
      A₁ ≠ A₂ ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd C B A' B' ≤ discreteCCOTObjective Ωd A₁ B A' B') ∧
      (∀ C ∈ blockSetA Ωd a,
        discreteCCOTObjective Ωd C B A' B' ≤ discreteCCOTObjective Ωd A₂ B A' B') := by
  intro Ωd a b a' b' B A' B' A₁ A₂
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ k, 0 ≤ b k := fun k ↦ by fin_cases k <;> norm_num [b]
  have ha' : ∀ j, 0 ≤ a' j := fun _ ↦ by norm_num [a']
  have hB : B ∈ blockSetB Ωd b := by
    refine ⟨fun i k ↦ by dsimp [B]; split_ifs <;> norm_num,
      fun i k h ↦ by simp [Ωd] at h, fun k ↦ ?_⟩
    fin_cases k <;> simp [Ωd, B, b]
  have hA' : A' ∈ blockSetA' Ωd a' :=
    ⟨fun _ _ ↦ by norm_num [A'], fun _ _ h ↦ by simp [Ωd] at h, fun _ ↦ by simp [Ωd, A', a']⟩
  have hB' : B' ∈ blockSetB' Ωd b' :=
    ⟨fun _ _ ↦ by norm_num [B'], fun _ _ h ↦ by simp [Ωd] at h, fun _ ↦ by simp [Ωd, B', b']⟩
  have hA1 : A₁ ∈ blockSetA Ωd a := by
    refine ⟨fun i k ↦ by dsimp [A₁]; split_ifs <;> norm_num,
      fun i k h ↦ by simp [Ωd] at h, fun i ↦ ?_⟩
    fin_cases i <;> simp [Ωd, A₁, a]
  have hA2 : A₂ ∈ blockSetA Ωd a := by
    refine ⟨fun i k ↦ by dsimp [A₂]; split_ifs <;> norm_num,
      fun i k h ↦ by simp [Ωd] at h, fun i ↦ ?_⟩
    fin_cases i <;> simp [Ωd, A₂, a]
  have hne : A₁ ≠ A₂ := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
    simp [A₁, A₂] at h0
  have hval : ∀ C ∈ blockSetA Ωd a,
      discreteCCOTObjective Ωd C B A' B' =
        2 * (Real.sqrt (C 0 0) + Real.sqrt (C 0 1)) := fun C hC ↦ by
    have h00 : 0 ≤ C 0 0 := hC.1 0 0
    have h01 : 0 ≤ C 0 1 := hC.1 0 1
    simp only [discreteCCOTObjective_def, Fin.sum_univ_two, Fin.sum_univ_one, Ωd, B, A', B',
      Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_mul,
      Real.sqrt_zero, add_zero]
    rw [show C 0 0 * (2 * 2) = C 0 0 * 4 by ring, show C 0 1 * (2 * 2) = C 0 1 * 4 by ring,
      Real.sqrt_mul h00, Real.sqrt_mul h01,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have hle_bd : ∀ C ∈ blockSetA Ωd a, discreteCCOTObjective Ωd C B A' B' ≤ 2 * Real.sqrt 2 := by
    intro C hC
    rw [hval C hC]
    have hsum := hC.2.2 0
    simp only [Ωd, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, a,
      Matrix.cons_val_zero] at hsum
    norm_num at hsum
    have hsq : (Real.sqrt (C 0 0) + Real.sqrt (C 0 1)) ^ 2 ≤ 2 := by
      have := sq_nonneg (Real.sqrt (C 0 0) - Real.sqrt (C 0 1))
      rw [add_sq, Real.sq_sqrt (hC.1 0 0), Real.sq_sqrt (hC.1 0 1)]
      nlinarith [Real.sq_sqrt (hC.1 0 0), Real.sq_sqrt (hC.1 0 1)]
    have hrt : Real.sqrt (C 0 0) + Real.sqrt (C 0 1) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (C 0 0) + Real.sqrt (C 0 1))]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hval1 : discreteCCOTObjective Ωd A₁ B A' B' = 2 * Real.sqrt 2 := by
    rw [hval A₁ hA1]
    simp only [A₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    field_simp [h2]; rw [Real.sq_sqrt zero_le_two]; ring
  have hval2 : discreteCCOTObjective Ωd A₂ B A' B' = 2 * Real.sqrt 2 := by
    rw [hval A₂ hA2]
    simp only [A₂, Matrix.of_apply, Fin.isValue, ↓reduceIte, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    field_simp [h2]; rw [Real.sq_sqrt zero_le_two]; ring
  refine ⟨(isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' ha').2 ⟨hA1, hB, hA', hB'⟩,
    (isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' ha').2 ⟨hA2, hB, hA', hB'⟩,
    hne, fun C hC ↦ (hle_bd C hC).trans_eq hval1.symm,
    fun C hC ↦ (hle_bd C hC).trans_eq hval2.symm⟩

end DiscreteDiscrepancies

end Papers.arxiv_2508_10888
