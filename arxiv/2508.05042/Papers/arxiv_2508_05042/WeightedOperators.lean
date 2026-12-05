module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, M. S. Al Ghafri, "Composition
   operators on some semi-Hilbert spaces", arXiv:2508.05042 (v1),
   https://arxiv.org/abs/2508.05042v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Papers.arxiv_2508_05042.Preliminaries

/-!
# Weighted Composition Calculus and `M_u`-Self-Adjoint Composition Operators

This module develops the Radon–Nikodym calculus for weighted pushforward densities and weighted
composition operators `W_{u, φ} = M_u ∘L C_φ` on `L²(μ)`, establishes the pointwise `M_u`-adjoint
of `C_φ` (both in full generality without closed range of `M_u` and via the bounded Moore–Penrose
inverse under closed range), and proves the characterizations of `M_u`-self-adjointness of `C_φ`
and Hilbert-space self-adjointness of `W_{u, φ}` from Y. Estaremi and M. S. Al Ghafri,
*Composition operators on some semi-Hilbert spaces* (`arXiv:2508.05042v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2508_05042.memLp_weightedJacobian_top`,
  `Papers.arxiv_2508_05042.setIntegral_weightedJacobian`,
  `Papers.arxiv_2508_05042.weightedJacobian_ae_eq_rnDensity_mul_condExpQuotL2`,
  `Papers.arxiv_2508_05042.adjoint_compOp_comp_realMulOp_comp_compOp`:
  Radon–Nikodym and operator calculus for `weightedJacobian` and `C_φ^* M_u C_φ`.
* `Papers.arxiv_2508_05042.weightedJacobianReal`,
  `Papers.arxiv_2508_05042.weightedJacobianComplex`,
  `Papers.arxiv_2508_05042.compOp_comp_realMulOp_comp_adjoint_compOp`:
  signed and complex weighted Radon–Nikodym Jacobians and the co-Gram identity for `C_φ M_u C_φ^*`.
* `Papers.arxiv_2508_05042.coeFn_semiAdjoint_realMulOp_compOp`,
  `Papers.arxiv_2508_05042.coeFn_semiAdjoint_realMulOp_compOp_compOp`,
  `Papers.arxiv_2508_05042.coeFn_moorePenrose_realMulOp`:
  pointwise formulas for the reduced `M_u`-adjoint `C_φ^{\sharp_{M_u}}` and for `M_u^\dagger`.
* `Papers.arxiv_2508_05042.weightedWeightNormSq`,
  `Papers.arxiv_2508_05042.adjoint_weightedCompOp_comp_weightedCompOp`,
  `Papers.arxiv_2508_05042.coeFn_weightedCompOp_comp_adjoint_weightedCompOp`,
  `Papers.arxiv_2508_05042.modulus_weightedCompOp`:
  Gram, co-Gram, and operator modulus formulas for `W_{u, φ}`.
* `Papers.arxiv_2508_05042.isSemiSelfAdjoint_realMulOp_compOp_tfae`,
  `Papers.arxiv_2508_05042.isSelfAdjoint_weightedCompOp_real_iff`,
  `Papers.arxiv_2508_05042.isSelfAdjoint_weightedCompOp_real_iff_countablySeparated`,
  `Papers.arxiv_2508_05042.isSelfAdjoint_weightedCompOp_iff_complex`,
  `Papers.arxiv_2508_05042.isSemiSelfAdjoint_realMulOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiSelfAdjoint_realMulOp_compOp_iff_countablySeparated`:
  characterizations of `M_u`-self-adjointness of `C_φ` and Campbell–Jamison self-adjointness of
  `W_{u, φ}`.

## Source correspondence

* Section 1 (`e.a.tex`, lines 193–216, 219–227): weighted composition operator Gram, co-Gram, and
  modulus formulas and Moore–Penrose formula for reduced `A`-adjoints.
* Section 2 (`e.a.tex`, lines 251–285): Theorem 2.1, Theorem 2.2 (Campbell–Jamison), and
  Corollary 2.3 characterizing `M_u`-self-adjointness of `C_φ` and self-adjointness of `W_{u, φ}`.

## Formalization Notes

* Lines 202, 206, 210, and 214 write `u` and `u^2` without complex conjugation (`\overline{u}` and
  `|u|^2`) for complex-valued `u : X → ℂ`; refuted on `Fin 2` with counting measure and constant
  weight `u ≡ i` (`exists_weightedCompOp_complex_unconjugated_formulas_false`).
* Lines 273–279 (Theorem 2.2) state `J = h_φ · E(u) ∘ φ⁻¹ = u` without conjugating `u` for complex
  weights (`exists_selfAdjoint_weightedCompOp_complex_ne_jacobian` on `Fin 2` with counting
  measure, `φ = swap 0 1`, `u = ![i, -i]`) and state pointwise period-two `φ(φ(x)) = x` on `S_J`
  without countably separated measurability
  (`exists_selfAdjoint_weightedCompOp_indiscrete_not_period_two` on `Fin 2` with the indiscrete
  σ-algebra `⊥`, `φ ≡ 0`, `u ≡ 1`). Both general σ-algebra and `CountablySeparated` forms are
  proved.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace InnerProduct InnerProductSpace ProbabilityTheory
  ComplexOrder ComplexConjugate

namespace Papers.arxiv_2508_05042

/-! ### Part A: Weighted Radon–Nikodym Calculus and Pointwise `M_u`-Adjoint of `C_φ` -/

section WeightedCalculus

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

private theorem integrableOn_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : MemLp f p μ) {s : Set X} (hμs : μ s ≠ ⊤) :
    IntegrableOn f s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hμs.lt_top]⟩
  exact (hf.restrict s).integrable hp

private theorem eq_of_forall_inner_indicatorConstLp_eq {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞),
      ⟪indicatorConstLp 2 ht hμt (1 : ℂ), S (indicatorConstLp 2 hs hμs (1 : ℂ))⟫_ℂ =
      ⟪indicatorConstLp 2 ht hμt (1 : ℂ), T (indicatorConstLp 2 hs hμs (1 : ℂ))⟫_ℂ) :
    S = T := by
  suffices hzero : ∀ R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t)
        (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞),
        ⟪indicatorConstLp 2 ht hμt (1 : ℂ), R (indicatorConstLp 2 hs hμs (1 : ℂ))⟫_ℂ = 0) →
        R = 0 by
    refine sub_eq_zero.mp (hzero (S - T) fun s t hs ht hμs hμt ↦ ?_)
    rw [sub_apply, inner_sub_right, h s t hs ht hμs hμt, sub_self]
  intro R hR
  have hR_ind : ∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞),
      R (indicatorConstLp 2 hs hμs (1 : ℂ)) = 0 := fun s hs hμs ↦ by
    refine Lp.ext_iff.mpr ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero _ two_ne_zero
      ENNReal.ofNat_ne_top (fun _ _ hμt ↦ integrableOn_of_memLp one_le_two (Lp.memLp _) hμt.ne)
      fun t ht hμt ↦ ?_).trans (Lp.coeFn_zero ℂ 2 μ).symm)
    rw [← L2.inner_indicatorConstLp_one ht hμt.ne]
    exact hR s t hs ht hμs hμt.ne
  have hadj : R.adjoint = 0 := by
    ext1 f
    rw [zero_apply]
    refine Lp.ext_iff.mpr ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero _ two_ne_zero
      ENNReal.ofNat_ne_top (fun _ _ hμs ↦ integrableOn_of_memLp one_le_two (Lp.memLp _) hμs.ne)
      fun s hs hμs ↦ ?_).trans (Lp.coeFn_zero ℂ 2 μ).symm)
    rw [← L2.inner_indicatorConstLp_one hs hμs.ne, adjoint_inner_right, hR_ind s hs hμs.ne,
      inner_zero_left]
  rw [← adjoint_adjoint R, hadj, map_zero]

private theorem rnDensity_eq_zero_ae_of_map_ae [SigmaFinite μ] {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) {P : X → Prop} (hP : ∀ᵐ x ∂(μ.map φ), P x) :
    ∀ᵐ x ∂μ, rnDensity μ φ x ≠ 0 → P x := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  obtain ⟨E, hsub, hE_meas, hE_zero⟩ := exists_measurable_superset_of_null hP
  have hlin : ∫⁻ x in E, (μ.map φ).rnDeriv μ x ∂μ = 0 := by
    rw [Measure.setLIntegral_rnDeriv hφ.absolutelyContinuous, hE_zero]
  have haeE : ∀ᵐ x ∂(μ.restrict E), (μ.map φ).rnDeriv μ x = 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlin
  rw [ae_restrict_iff' hE_meas] at haeE
  filter_upwards [haeE] with x hx hne
  by_contra hnotP
  exact hne (by simp [rnDensity_apply, hx (hsub hnotP)])

private theorem preimage_measure_ne_top {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    μ (φ ⁻¹' s) ≠ ∞ := by
  rcases hφ with ⟨hm, c, hc, hle⟩
  refine ne_of_lt ?_
  rw [← Measure.map_apply hm hs]
  exact (hle s).trans_lt (ENNReal.mul_lt_top hc.lt_top hμs.lt_top)

private theorem integrableOn_preimage_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {E : Type*}
    [NormedAddCommGroup E] {u : X → E} (hu : MemLp u p μ) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    IntegrableOn u (φ ⁻¹' s) μ :=
  integrableOn_of_memLp hp hu (preimage_measure_ne_top hφ hs hμs)

private theorem absolutelyContinuous_withDensity_map (φ : X → X) (hφ : Measurable φ)
    (w : X → ℝ≥0∞) :
    (μ.withDensity w).map φ ≪ μ.map φ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.map_apply hφ hs] at h0 ⊢
  exact withDensity_absolutelyContinuous μ w h0

private theorem ofReal_le_enorm_real (r : ℝ) : ENNReal.ofReal r ≤ ‖r‖ₑ :=
  (ENNReal.ofReal_le_ofReal (Real.le_norm_self r)).trans_eq
    ((Real.eNorm_eq_ofReal (norm_nonneg r)).symm.trans (eNorm_norm r))

private theorem sigmaFinite_withDensity_map_of_memLp [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : X → ℝ} (hu : MemLp u p μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    SigmaFinite ((μ.withDensity (fun y ↦ ENNReal.ofReal (u y))).map φ) := by
  refine ⟨⟨⟨spanningSets μ, fun _ ↦ trivial, fun n ↦ ?_, iUnion_spanningSets μ⟩⟩⟩
  have hs := measurableSet_spanningSets μ n
  have hint := integrableOn_preimage_of_memLp hp hu hφ hs (measure_spanningSets_lt_top μ n).ne
  rw [Measure.map_apply hφ.1 hs, withDensity_apply _ (hφ.1 hs)]
  exact (lintegral_mono fun x ↦ ofReal_le_enorm_real (u x)).trans_lt hint.2

/-- On a `σ`-finite measure space, `weightedJacobian μ φ u` is essentially bounded whenever
`u ∈ L^∞(μ)` and `HasBoundedCompositionOp μ φ`. -/
theorem memLp_weightedJacobian_top [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    MemLp (weightedJacobian μ φ u) ∞ μ := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  let ν := (μ.withDensity (fun y ↦ ENNReal.ofReal (u y))).map φ
  have : SigmaFinite ν := sigmaFinite_withDensity_map_of_memLp le_top hu hφ
  let uLp := hu.toLp u
  have hubound : ∀ᵐ y ∂μ, ENNReal.ofReal (u y) ≤ ENNReal.ofReal ‖uLp‖ := by
    filter_upwards [hu.coeFn_toLp, Lp.ae_norm_le_norm_top uLp] with y hcoe hle
    exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hcoe ▸ hle))
  have hν_le : ν ≤ ENNReal.ofReal ‖uLp‖ • μ.map φ := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.map_apply hφ.1 hs, withDensity_apply _ (hφ.1 hs), smul_apply, smul_eq_mul,
      Measure.map_apply hφ.1 hs]
    calc ∫⁻ y in φ ⁻¹' s, ENNReal.ofReal (u y) ∂μ
        ≤ ∫⁻ _ in φ ⁻¹' s, ENNReal.ofReal ‖uLp‖ ∂μ :=
          setLIntegral_mono_ae aemeasurable_const (hubound.mono fun _ hy _ ↦ hy)
      _ = ENNReal.ofReal ‖uLp‖ * μ (φ ⁻¹' s) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hrn_map : ν.rnDeriv (μ.map φ) ≤ᵐ[μ.map φ] fun _ ↦ ENNReal.ofReal ‖uLp‖ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ ↦ ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (hν_le s)
  let hLp := hφ.memLp_rnDensity_top.toLp (rnDensity μ φ)
  refine memLp_top_of_bound (measurable_weightedJacobian μ φ u).aestronglyMeasurable
    (‖hLp‖ * ‖uLp‖) ?_
  filter_upwards [rnDensity_eq_zero_ae_of_map_ae hφ hrn_map,
    hφ.memLp_rnDensity_top.coeFn_toLp, Lp.ae_norm_le_norm_top hLp] with x hx hcoe hle
  rw [Real.norm_of_nonneg (weightedJacobian_nonneg μ φ u x), weightedJacobian_def]
  dsimp only
  by_cases h0 : rnDensity μ φ x = 0
  · rw [h0, zero_mul]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have h1 : rnDensity μ φ x ≤ ‖hLp‖ := (Real.le_norm_self _).trans (hcoe ▸ hle)
    have h2 : (ν.rnDeriv (μ.map φ) x).toReal ≤ ‖uLp‖ := by
      simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx h0)
    exact mul_le_mul h1 h2 ENNReal.toReal_nonneg (norm_nonneg _)

private theorem setLIntegral_ofReal_weightedJacobian_of_memLp [SigmaFinite μ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u : X → ℝ} (hu : MemLp u p μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    {s : Set X} (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (weightedJacobian μ φ u x) ∂μ =
      ∫⁻ x in φ ⁻¹' s, ENNReal.ofReal (u x) ∂μ := by
  have : SigmaFinite (μ.map φ) := hφ.sigmaFinite_map
  let ν := (μ.withDensity (fun y ↦ ENNReal.ofReal (u y))).map φ
  have : SigmaFinite ν := sigmaFinite_withDensity_map_of_memLp hp hu hφ
  have hac_ν : ν ≪ μ.map φ := absolutelyContinuous_withDensity_map φ hφ.1 _
  have htop_ae := rnDensity_eq_zero_ae_of_map_ae hφ (Measure.rnDeriv_lt_top ν (μ.map φ))
  have hpoint : ∀ᵐ x ∂μ,
      ENNReal.ofReal (weightedJacobian μ φ u x) =
        (μ.map φ).rnDeriv μ x * ν.rnDeriv (μ.map φ) x := by
    filter_upwards [ofReal_rnDensity_ae_eq_rnDeriv hφ, htop_ae] with x hrn htop
    rw [weightedJacobian_def, ENNReal.ofReal_mul (rnDensity_nonneg μ φ x)]
    by_cases h0 : rnDensity μ φ x = 0
    · have hrn0 : (μ.map φ).rnDeriv μ x = 0 := by rw [← hrn, h0, ENNReal.ofReal_zero]
      rw [h0, hrn0, ENNReal.ofReal_zero, zero_mul, zero_mul]
    · rw [hrn, ENNReal.ofReal_toReal (htop h0).ne]
  calc ∫⁻ x in s, ENNReal.ofReal (weightedJacobian μ φ u x) ∂μ
      = ∫⁻ x in s, (μ.map φ).rnDeriv μ x * ν.rnDeriv (μ.map φ) x ∂μ :=
        lintegral_congr_ae (ae_restrict_of_ae hpoint)
    _ = ∫⁻ x in s, ν.rnDeriv (μ.map φ) x ∂(μ.map φ) :=
        setLIntegral_rnDeriv_mul hφ.absolutelyContinuous
          (Measure.measurable_rnDeriv _ _).aemeasurable hs
    _ = ν s := Measure.setLIntegral_rnDeriv hac_ν s
    _ = ∫⁻ x in φ ⁻¹' s, ENNReal.ofReal (u x) ∂μ := by
        rw [Measure.map_apply hφ.1 hs, withDensity_apply _ (hφ.1 hs)]

private theorem integrableOn_weightedJacobian_of_memLp [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : X → ℝ} (hu : MemLp u p μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    IntegrableOn (weightedJacobian μ φ u) s μ := by
  refine ⟨(measurable_weightedJacobian μ φ u).aestronglyMeasurable.restrict, ?_⟩
  change ∫⁻ x in s, ‖weightedJacobian μ φ u x‖ₑ ∂μ < ∞
  have henorm : ∀ x, ‖weightedJacobian μ φ u x‖ₑ = ENNReal.ofReal (weightedJacobian μ φ u x) :=
    fun x ↦ Real.eNorm_eq_ofReal (weightedJacobian_nonneg μ φ u x)
  simp_rw [henorm, setLIntegral_ofReal_weightedJacobian_of_memLp hp hu hφ hs]
  exact (lintegral_mono fun x ↦ ofReal_le_enorm_real (u x)).trans_lt
    (integrableOn_preimage_of_memLp hp hu hφ hs hμs).2

private theorem setIntegral_weightedJacobian_of_memLp [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : X → ℝ} (hu : MemLp u p μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∫ x in s, weightedJacobian μ φ u x ∂μ = ∫ x in φ ⁻¹' s, u x ∂μ := by
  have hintJ := integrableOn_weightedJacobian_of_memLp hp hu hφ hs hμs
  have hintu := integrableOn_preimage_of_memLp hp hu hφ hs hμs
  have hJ_nn : 0 ≤ᵐ[μ.restrict s] weightedJacobian μ φ u :=
    Filter.Eventually.of_forall (weightedJacobian_nonneg μ φ u)
  have hu_nn_s : 0 ≤ᵐ[μ.restrict (φ ⁻¹' s)] u := ae_restrict_of_ae hu_nn
  have h1 : ENNReal.ofReal (∫ x in s, weightedJacobian μ φ u x ∂μ) =
      ENNReal.ofReal (∫ x in φ ⁻¹' s, u x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintJ hJ_nn,
      ofReal_integral_eq_lintegral_ofReal hintu hu_nn_s,
      setLIntegral_ofReal_weightedJacobian_of_memLp hp hu hφ hs]
  have hJ_int_nn := setIntegral_nonneg_of_ae_restrict hJ_nn
  have hu_int_nn := setIntegral_nonneg_of_ae_restrict hu_nn_s
  simpa [ENNReal.toReal_ofReal hJ_int_nn, ENNReal.toReal_ofReal hu_int_nn] using
    congrArg ENNReal.toReal h1

/-- **Pushforward Radon–Nikodym identity for `weightedJacobian`**: for `u ∈ L^∞(μ)` with
`0 ≤ᵐ[μ] u` and `HasBoundedCompositionOp μ φ`, on every measurable set `s` of finite measure,
`∫ x in s, weightedJacobian μ φ u x ∂μ = ∫ x in φ ⁻¹' s, u x ∂μ`. -/
theorem setIntegral_weightedJacobian [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∫ x in s, weightedJacobian μ φ u x ∂μ = ∫ x in φ ⁻¹' s, u x ∂μ :=
  setIntegral_weightedJacobian_of_memLp le_top hu hu_nn hφ hs hμs

private theorem setIntegral_compOp_indicatorConstLp_one {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (g : Lp ℂ 2 μ) :
    ⟪compOp μ φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ)), g⟫_ℂ = ∫ x in φ ⁻¹' s, g x ∂μ := by
  have hpre_ne := preimage_measure_ne_top hφ hs hμs
  have hcomp_eq : compOp μ φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ)) =
      indicatorConstLp 2 (hφ.1 hs) hpre_ne (1 : ℂ) := by
    refine Lp.ext_iff.mpr ?_
    have hpull := hφ.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs) (c := (1 : ℂ)))
    filter_upwards [coeFn_compOp μ φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ)), hpull,
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hφ.1 hs) (hμs := hpre_ne) (c := (1 : ℂ))]
      with x hc1 hp hc2
    rw [hc1, hp, hc2]
    exact (Set.indicator_comp_right φ (s := s) (g := fun _ ↦ (1 : ℂ))).symm
  rw [hcomp_eq, L2.inner_indicatorConstLp_one (hφ.1 hs) hpre_ne g]

/-- Complex-cast conditional-expectation formula for `weightedJacobian`: when `u ∈ L²(μ)` is
`μ`-almost everywhere nonnegative, `(weightedJacobian μ φ u : X → ℂ)` agrees almost everywhere with
`h_φ · (E^φ(u) ∘ φ⁻¹)`. -/
theorem ofReal_weightedJacobian_ae_eq_rnDensity_mul_condExpQuotL2 [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u 2 μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    (fun x ↦ (weightedJacobian μ φ u x : ℂ)) =ᵐ[μ] fun x ↦ (rnDensity μ φ x : ℂ) *
      condExpQuotL2 μ φ hφ.1
        ((Complex.ofRealCLM.comp_memLp' hu).toLp (Complex.ofRealCLM ∘ u)) x := by
  let uL2 : Lp ℂ 2 μ := (Complex.ofRealCLM.comp_memLp' hu).toLp (Complex.ofRealCLM ∘ u)
  refine (ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs ↦ (integrableOn_weightedJacobian_of_memLp one_le_two hu hφ hs hμs.ne).ofReal)
    (fun _ _ hμs ↦ integrableOn_of_memLp one_le_two
      (Lp.memLp ((compOp μ φ hφ).adjoint uL2)) hμs.ne)
    fun s hs hμs ↦ ?_).trans (coeFn_adjoint_compOp hφ uL2)
  rw [integral_complex_ofReal,
    setIntegral_weightedJacobian_of_memLp one_le_two hu hu_nn hφ hs hμs.ne,
    ← L2.inner_indicatorConstLp_one hs hμs.ne, adjoint_inner_right,
    setIntegral_compOp_indicatorConstLp_one hφ hs hμs.ne,
    setIntegral_congr_ae (hφ.1 hs)
      (((Complex.ofRealCLM.comp_memLp' hu).coeFn_toLp).mono fun _ hx _ ↦ hx)]
  exact integral_complex_ofReal.symm

/-- **Conditional-expectation representation of `weightedJacobian`**: for `u ∈ L²(μ)` with
`0 ≤ᵐ[μ] u` and `HasBoundedCompositionOp μ φ`, `weightedJacobian μ φ u` agrees almost everywhere
with `rnDensity μ φ * (condExpQuotL2 μ φ hφ.1 u).re`. -/
theorem weightedJacobian_ae_eq_rnDensity_mul_condExpQuotL2 [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u 2 μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    weightedJacobian μ φ u =ᵐ[μ] fun x ↦ rnDensity μ φ x *
      (condExpQuotL2 μ φ hφ.1
        ((Complex.ofRealCLM.comp_memLp' hu).toLp (Complex.ofRealCLM ∘ u)) x).re := by
  filter_upwards [ofReal_weightedJacobian_ae_eq_rnDensity_mul_condExpQuotL2 hu hu_nn hφ] with x hx
  simpa [Complex.re_ofReal_mul] using congrArg Complex.re hx

private theorem weightedCompOp_indicatorConstLp_ae {u : X → ℂ} (hu : MemLp u ∞ μ) {φ : X → X}
    (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    weightedCompOp μ u hu φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ)) =ᵐ[μ]
      (φ ⁻¹' s).indicator u := by
  have hpull := hφ.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs) (c := (1 : ℂ)))
  filter_upwards [coeFn_weightedCompOp μ u hu φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ)),
    hpull] with x hw hp
  rw [hw]
  change u x * ((indicatorConstLp 2 hs hμs (1 : ℂ) : X → ℂ) ∘ φ) x = _
  rw [hp]
  by_cases hxs : φ x ∈ s <;> simp [hxs]

/-- **Conjugated multiplication operator identity `C_φ^* ∘L M_u ∘L C_φ = M_{weightedJacobian}`**
for nonnegative `u ∈ L^∞(μ)`. -/
theorem adjoint_compOp_comp_realMulOp_comp_compOp [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hJ : MemLp (weightedJacobian μ φ u) ∞ μ := memLp_weightedJacobian_top hu hφ) :
    (compOp μ φ hφ).adjoint ∘L realMulOp μ u hu ∘L compOp μ φ hφ =
      realMulOp μ (weightedJacobian μ φ u) hJ := by
  refine eq_of_forall_inner_indicatorConstLp_eq fun s t hs ht hμs hμt ↦ ?_
  have hts : MeasurableSet (t ∩ s) := ht.inter hs
  have hμts : μ (t ∩ s) ≠ ∞ := ((measure_mono Set.inter_subset_left).trans_lt hμt.lt_top).ne
  rw [comp_apply, comp_apply, adjoint_inner_right,
    setIntegral_compOp_indicatorConstLp_one hφ ht hμt, L2.inner_indicatorConstLp_one ht hμt]
  have hlhs : ∫ x in φ ⁻¹' t,
      realMulOp μ u hu (compOp μ φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ))) x ∂μ =
      ∫ x in φ ⁻¹' (t ∩ s), (u x : ℂ) ∂μ := by
    have hae : (fun x ↦ realMulOp μ u hu
        (compOp μ φ hφ (indicatorConstLp 2 hs hμs (1 : ℂ))) x) =ᵐ[μ]
        (φ ⁻¹' s).indicator (fun x ↦ (u x : ℂ)) := by
      have h := weightedCompOp_indicatorConstLp_ae (Complex.ofRealCLM.comp_memLp' hu) hφ hs hμs
      rw [weightedCompOp_def, ← realMulOp_def] at h
      exact h
    rw [setIntegral_congr_ae (hφ.1 ht) (hae.mono fun _ hx _ ↦ hx),
      setIntegral_indicator (hφ.1 hs), Set.preimage_inter]
  have hrhs : ∫ x in t,
      realMulOp μ (weightedJacobian μ φ u) hJ (indicatorConstLp 2 hs hμs (1 : ℂ)) x ∂μ =
      ∫ x in t ∩ s, (weightedJacobian μ φ u x : ℂ) ∂μ := by
    have hae : realMulOp μ (weightedJacobian μ φ u) hJ (indicatorConstLp 2 hs hμs (1 : ℂ)) =ᵐ[μ]
        s.indicator (fun x ↦ (weightedJacobian μ φ u x : ℂ)) := by
      filter_upwards [coeFn_realMulOp μ (weightedJacobian μ φ u) hJ
        (indicatorConstLp 2 hs hμs (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs) (c := (1 : ℂ))]
        with x hm hi
      rw [hm, hi]
      by_cases hxs : x ∈ s <;> simp [hxs]
    rw [setIntegral_congr_ae ht (hae.mono fun _ hx _ ↦ hx), setIntegral_indicator hs]
  rw [hlhs, hrhs, integral_complex_ofReal, integral_complex_ofReal,
    setIntegral_weightedJacobian hu hu_nn hφ hts hμts]

/-- Pointwise formula `((C_φ^* ∘L M_u ∘L C_φ) f)(x) = weightedJacobian μ φ u x * f x` for
`0 ≤ᵐ[μ] u`. -/
theorem coeFn_adjoint_compOp_comp_realMulOp_comp_compOp [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (f : Lp ℂ 2 μ) :
    ((compOp μ φ hφ).adjoint ∘L realMulOp μ u hu ∘L compOp μ φ hφ) f =ᵐ[μ]
      fun x ↦ (weightedJacobian μ φ u x : ℂ) * f x := by
  rw [adjoint_compOp_comp_realMulOp_comp_compOp hu hu_nn hφ]
  exact coeFn_realMulOp μ (weightedJacobian μ φ u) _ f

/-- **Signed weighted Radon–Nikodym Jacobian** `J(u, φ) := h_φ · (E^φ(u) ∘ φ⁻¹)` for a general
real-valued weight `u : X → ℝ`, obtained via Jordan decomposition `u = u⁺ - u⁻`. -/
def weightedJacobianReal (μ : Measure X) (φ : X → X) (u : X → ℝ) : X → ℝ :=
  weightedJacobian μ φ (fun x ↦ max (u x) 0) - weightedJacobian μ φ (fun x ↦ max (-u x) 0)

theorem weightedJacobianReal_def (μ : Measure X) (φ : X → X) (u : X → ℝ) :
    weightedJacobianReal μ φ u =
      weightedJacobian μ φ (fun x ↦ max (u x) 0) -
        weightedJacobian μ φ (fun x ↦ max (-u x) 0) := rfl

@[simp, grind =]
theorem weightedJacobianReal_apply (μ : Measure X) (φ : X → X) (u : X → ℝ) (x : X) :
    weightedJacobianReal μ φ u x =
      weightedJacobian μ φ (fun y ↦ max (u y) 0) x -
        weightedJacobian μ φ (fun y ↦ max (-u y) 0) x := rfl

@[fun_prop]
theorem measurable_weightedJacobianReal (μ : Measure X) (φ : X → X) (u : X → ℝ) :
    Measurable (weightedJacobianReal μ φ u) :=
  (measurable_weightedJacobian μ φ _).sub (measurable_weightedJacobian μ φ _)

private theorem memLp_posPart_top {u : X → ℝ} (hu : MemLp u ∞ μ) :
    MemLp (fun x ↦ max (u x) 0) ∞ μ := by
  let uLp := hu.toLp u
  refine memLp_top_of_bound
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    ‖uLp‖ ?_
  filter_upwards [hu.coeFn_toLp, Lp.ae_norm_le_norm_top uLp] with x hcoe hle
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((Real.le_norm_self _).trans (hcoe ▸ hle)) (norm_nonneg _)

/-- On a `σ`-finite space, `weightedJacobianReal μ φ u` belongs to `L^∞(μ)` whenever `u ∈ L^∞(μ)`
and `HasBoundedCompositionOp μ φ`. -/
theorem memLp_weightedJacobianReal_top [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    MemLp (weightedJacobianReal μ φ u) ∞ μ :=
  (memLp_weightedJacobian_top (memLp_posPart_top hu) hφ).sub
    (memLp_weightedJacobian_top (memLp_posPart_top hu.neg) hφ)

/-- When `0 ≤ᵐ[μ] u`, `weightedJacobianReal μ φ u` agrees almost everywhere with
`weightedJacobian μ φ u`. -/
theorem weightedJacobianReal_eq_of_ae_nonneg [SigmaFinite μ] {u : X → ℝ} (hu_nn : 0 ≤ᵐ[μ] u)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    weightedJacobianReal μ φ u =ᵐ[μ] weightedJacobian μ φ u := by
  have hpos_eq : weightedJacobian μ φ (fun x ↦ max (u x) 0) = weightedJacobian μ φ u := by
    rw [weightedJacobian_def, weightedJacobian_def]
    have hof : (fun y ↦ ENNReal.ofReal (max (u y) 0)) = fun y ↦ ENNReal.ofReal (u y) := by
      ext y
      rcases le_total 0 (u y) with hy | hy
      · rw [max_eq_left hy]
      · rw [max_eq_right hy, ENNReal.ofReal_eq_zero.mpr hy, ENNReal.ofReal_zero]
    rw [hof]
  have hneg_ae : (fun x ↦ max (-u x) 0) =ᵐ[μ] (0 : X → ℝ) :=
    hu_nn.mono fun _ hx ↦ max_eq_right (neg_nonpos.mpr hx)
  have hneg_mem : MemLp (fun x ↦ max (-u x) 0) ∞ μ := MemLp.ae_eq hneg_ae.symm MemLp.zero
  have hJneg_zero : weightedJacobian μ φ (fun x ↦ max (-u x) 0) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s hs hμs ↦ integrableOn_weightedJacobian_of_memLp le_top hneg_mem hφ hs hμs.ne)
      fun s hs hμs ↦ ?_
    rw [setIntegral_weightedJacobian hneg_mem
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hφ hs hμs.ne]
    exact (setIntegral_congr_ae (hφ.1 hs) (hneg_ae.mono fun _ hx _ ↦ hx)).trans (by simp)
  filter_upwards [hJneg_zero] with x hx
  rw [weightedJacobianReal_apply, hpos_eq, hx, Pi.zero_apply, sub_zero]

/-- **Pushforward Radon–Nikodym identity for `weightedJacobianReal`** on arbitrary (possibly signed)
real weights `u ∈ L^∞(μ)`. -/
theorem setIntegral_weightedJacobianReal [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ⊤) :
    ∫ x in s, weightedJacobianReal μ φ u x ∂μ = ∫ x in φ ⁻¹' s, u x ∂μ := by
  have hup : MemLp (fun x ↦ max (u x) 0) ∞ μ := memLp_posPart_top hu
  have hum : MemLp (fun x ↦ max (-u x) 0) ∞ μ := memLp_posPart_top hu.neg
  rw [weightedJacobianReal_def,
    integral_sub' (integrableOn_weightedJacobian_of_memLp le_top hup hφ hs hμs)
      (integrableOn_weightedJacobian_of_memLp le_top hum hφ hs hμs),
    setIntegral_weightedJacobian hup (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hφ hs
      hμs,
    setIntegral_weightedJacobian hum (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hφ hs
      hμs,
    ← integral_sub (integrableOn_preimage_of_memLp le_top hup hφ hs hμs)
      (integrableOn_preimage_of_memLp le_top hum hφ hs hμs)]
  refine setIntegral_congr_fun (hφ.1 hs) fun x _ ↦ ?_
  rcases le_total 0 (u x) with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

private theorem realMulOp_sub {u v : X → ℝ} (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ)
    (huv : MemLp (u - v) ∞ μ := hu.sub hv) :
    realMulOp μ (u - v) huv = realMulOp μ u hu - realMulOp μ v hv := by
  ext f
  filter_upwards [coeFn_realMulOp μ (u - v) huv f, coeFn_realMulOp μ u hu f,
    coeFn_realMulOp μ v hv f, Lp.coeFn_sub (realMulOp μ u hu f) (realMulOp μ v hv f)]
    with x hsub hu' hv' hlp
  rw [sub_apply, hlp, Pi.sub_apply, hu', hv', hsub, Pi.sub_apply, Complex.ofReal_sub, sub_mul]

/-- **Conjugated multiplication operator identity `C_φ^* ∘L M_u ∘L C_φ = M_{weightedJacobianReal}`**
for arbitrary real-valued `u ∈ L^∞(μ)`. -/
theorem adjoint_compOp_comp_realMulOp_comp_compOp_real [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hJ : MemLp (weightedJacobianReal μ φ u) ∞ μ := memLp_weightedJacobianReal_top hu hφ) :
    (compOp μ φ hφ).adjoint ∘L realMulOp μ u hu ∘L compOp μ φ hφ =
      realMulOp μ (weightedJacobianReal μ φ u) hJ := by
  have hup : MemLp (fun x ↦ max (u x) 0) ∞ μ := memLp_posPart_top hu
  have hum : MemLp (fun x ↦ max (-u x) 0) ∞ μ := memLp_posPart_top hu.neg
  have hu_decomp : realMulOp μ u hu = realMulOp μ _ hup - realMulOp μ _ hum := by
    rw [← realMulOp_sub hup hum]
    refine realMulOp_congr_ae hu _ (Filter.Eventually.of_forall fun x ↦ ?_)
    rcases le_total 0 (u x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hJ_decomp : realMulOp μ (weightedJacobianReal μ φ u) hJ =
      realMulOp μ _ (memLp_weightedJacobian_top hup hφ) -
        realMulOp μ _ (memLp_weightedJacobian_top hum hφ) := by
    rw [← realMulOp_sub]
    exact realMulOp_congr_ae _ _ (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hu_decomp, sub_comp, comp_sub,
    adjoint_compOp_comp_realMulOp_comp_compOp hup
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hφ,
    adjoint_compOp_comp_realMulOp_comp_compOp hum
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hφ,
    hJ_decomp]

/-- **Co-Gram conjugated multiplication identity**:
`C_φ ∘L M_u ∘L C_φ^* = M_{(u ∘ φ) · (h_φ ∘ φ)} ∘L E^φ`. -/
theorem compOp_comp_realMulOp_comp_adjoint_compOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hmem : MemLp (fun x ↦ u (φ x) * rnDensity μ φ (φ x)) ∞ μ :=
      (hu.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving).mul
        (hφ.memLp_rnDensity_top.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving)) :
    compOp μ φ hφ ∘L realMulOp μ u hu ∘L (compOp μ φ hφ).adjoint =
      realMulOp μ (fun x ↦ u (φ x) * rnDensity μ φ (φ x)) hmem ∘L condExpL2Op μ φ hφ.1 := by
  have huφ := hu.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving
  have hhφ := hφ.memLp_rnDensity_top.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving
  rw [← comp_assoc, compOp_comp_realMulOp μ hφ hu huφ, comp_assoc,
    compOp_comp_adjoint_compOp hφ hhφ, ← comp_assoc, realMulOp_comp_realMulOp μ huφ hhφ]
  congr 1

/-- Pointwise formula `((C_φ ∘L M_u ∘L C_φ^*) f)(x) = u(φ(x)) · h_φ(φ(x)) · (E^φ f)(x)`. -/
theorem coeFn_compOp_comp_realMulOp_comp_adjoint_compOp [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    (compOp μ φ hφ ∘L realMulOp μ u hu ∘L (compOp μ φ hφ).adjoint) f =ᵐ[μ]
      fun x ↦ ((u (φ x) * rnDensity μ φ (φ x) : ℝ) : ℂ) * condExpL2Op μ φ hφ.1 f x := by
  rw [compOp_comp_realMulOp_comp_adjoint_compOp hu hφ]
  exact coeFn_realMulOp μ _ _ (condExpL2Op μ φ hφ.1 f)

private theorem ae_eq_zero_on_zero_locus_of_mem_ker_orthogonal [SigmaFinite μ] {u : X → ℝ}
    (hu : MemLp u ∞ μ) {g : Lp ℂ 2 μ}
    (hg : g ∈ (LinearMap.ker (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))ᗮ) :
    ∀ᵐ x ∂μ, u x = 0 → g x = 0 := by
  let umk : X → ℝ := hu.aestronglyMeasurable.mk u
  have humk_meas : Measurable umk := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let Z : Set X := {x : X | umk x = 0}
  have hZ : MeasurableSet Z := humk_meas (measurableSet_singleton 0)
  have hind_zero : Z.indicator (g : X → ℂ) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ hμs ↦ (integrableOn_of_memLp one_le_two (Lp.memLp g) hμs.ne).indicator hZ)
      fun s hs hμs ↦ ?_
    rw [setIntegral_indicator hZ]
    have hsZ : MeasurableSet (s ∩ Z) := hs.inter hZ
    have hμsZ : μ (s ∩ Z) ≠ ∞ := ((measure_mono Set.inter_subset_left).trans_lt hμs).ne
    let h : Lp ℂ 2 μ := indicatorConstLp 2 hsZ hμsZ (1 : ℂ)
    have hh_ker : h ∈ LinearMap.ker (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := by
      rw [LinearMap.mem_ker]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [coeFn_realMulOp μ u hu h,
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hsZ) (hμs := hμsZ) (c := (1 : ℂ)),
        hu.aestronglyMeasurable.ae_eq_mk, Lp.coeFn_zero ℂ 2 μ] with x hm hi humk hx0
      change (realMulOp μ u hu h : X → ℂ) x = (0 : Lp ℂ 2 μ) x
      change u x = umk x at humk
      rw [hm, hi, humk, hx0, Pi.zero_apply]
      by_cases hmem : x ∈ s ∩ Z
      · have hz : umk x = 0 := hmem.2
        simp [hmem, hz]
      · simp [hmem]
    rw [← L2.inner_indicatorConstLp_one hsZ hμsZ g]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ g).mp hg h hh_ker)
  filter_upwards [hu.aestronglyMeasurable.ae_eq_mk, hind_zero] with x humk hind hu0
  have hxZ : x ∈ Z := humk.symm.trans hu0
  simpa [hxZ] using hind

private theorem mem_ker_orthogonal_of_mem_topologicalClosure_range_realMulOp {u : X → ℝ}
    (hu : MemLp u ∞ μ) {g : Lp ℂ 2 μ}
    (hg : g ∈ (LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)).topologicalClosure) :
    g ∈ (LinearMap.ker (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))ᗮ := by
  have horth := (realMulOp μ u hu).orthogonal_range
  rw [adjoint_realMulOp] at horth
  rw [← horth, Submodule.orthogonal_orthogonal_eq_closure]
  exact hg

/-- **Pointwise `M_u`-adjoint of `C_φ` without closed range**: for `0 ≤ᵐ[μ] u`, whenever `C_φ`
admits an `M_u`-adjoint,
`(M_u.semiAdjoint C_φ f)(x) = u(x)⁻¹ χ_{S(u)}(x) h_φ(x) (E^φ(M_u f) ∘ φ⁻¹)(x)` almost everywhere. -/
theorem coeFn_semiAdjoint_realMulOp_compOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hT : (realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ)) (f : Lp ℂ 2 μ) :
    (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) f =ᵐ[μ]
      fun x ↦ (if u x ≠ 0 then ((u x : ℂ)⁻¹) else 0) * (rnDensity μ φ x : ℂ) *
        condExpQuotL2 μ φ hφ.1 (realMulOp μ u hu f) x := by
  have hrange := range_semiAdjoint_le (nonneg_realMulOp_of_ae_nonneg hu hu_nn) (compOp μ φ hφ)
    ⟨f, rfl⟩
  have hzero := ae_eq_zero_on_zero_locus_of_mem_ker_orthogonal hu
    (mem_ker_orthogonal_of_mem_topologicalClosure_range_realMulOp hu hrange)
  have heq_op : realMulOp μ u hu ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) f) =
      (compOp μ φ hφ).adjoint (realMulOp μ u hu f) :=
    DFunLike.congr_fun (comp_semiAdjoint hT) f
  have hlhs := coeFn_realMulOp μ u hu ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) f)
  rw [heq_op] at hlhs
  filter_upwards [hlhs.symm.trans (coeFn_adjoint_compOp hφ (realMulOp μ u hu f)), hzero]
    with x hmul hx0
  split_ifs with hux
  · rw [mul_assoc, ← hmul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hux)]
  · push Not at hux
    rw [zero_mul, zero_mul]
    exact hx0 hux

/-- **Pointwise `M_u`-Gram formula `((C_φ^{\sharp_{M_u}} ∘L C_φ) f)(x)`**: for `0 ≤ᵐ[μ] u`, whenever
`C_φ` admits an `M_u`-adjoint, `(M_u.semiAdjoint C_φ (C_φ f))(x) = u(x)⁻¹ χ_{S(u)}(x) J(x) f(x)`
almost everywhere without assuming closed range of `M_u`. -/
theorem coeFn_semiAdjoint_realMulOp_compOp_compOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hT : (realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ)) (f : Lp ℂ 2 μ) :
    (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) (compOp μ φ hφ f) =ᵐ[μ]
      fun x ↦ (if u x ≠ 0 then ((u x)⁻¹ * weightedJacobian μ φ u x : ℂ) else 0) * f x := by
  have hrange := range_semiAdjoint_le (nonneg_realMulOp_of_ae_nonneg hu hu_nn) (compOp μ φ hφ)
    ⟨compOp μ φ hφ f, rfl⟩
  have hzero := ae_eq_zero_on_zero_locus_of_mem_ker_orthogonal hu
    (mem_ker_orthogonal_of_mem_topologicalClosure_range_realMulOp hu hrange)
  have heq_op : realMulOp μ u hu
      ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) (compOp μ φ hφ f)) =
      ((compOp μ φ hφ).adjoint ∘L realMulOp μ u hu ∘L compOp μ φ hφ) f :=
    DFunLike.congr_fun (comp_semiAdjoint hT) (compOp μ φ hφ f)
  have hlhs := coeFn_realMulOp μ u hu
    ((realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) (compOp μ φ hφ f))
  rw [heq_op] at hlhs
  filter_upwards [hlhs.symm.trans (coeFn_adjoint_compOp_comp_realMulOp_comp_compOp hu hu_nn hφ f),
    hzero] with x hmul hx0
  split_ifs with hux
  · rw [Complex.ofReal_inv, mul_assoc, ← hmul,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hux)]
  · push Not at hux
    rw [zero_mul]
    exact hx0 hux

/-- **Pointwise formula for the bounded Moore–Penrose pseudoinverse `M_u^\dagger`** when `M_u` has
closed range: `(M_u.moorePenrose h_closed g)(x) = u(x)⁻¹ χ_{S(u)}(x) g(x)` almost everywhere. -/
theorem coeFn_moorePenrose_realMulOp [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (h_closed : IsClosed (LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) :
      Set (Lp ℂ 2 μ)))
    (g : Lp ℂ 2 μ) :
    (realMulOp μ u hu).moorePenrose h_closed g =ᵐ[μ]
      fun x ↦ (if u x ≠ 0 then ((u x : ℂ)⁻¹) else 0) * g x := by
  have : CompleteSpace
      (LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) := h_closed.completeSpace_coe
  have hzero := ae_eq_zero_on_zero_locus_of_mem_ker_orthogonal hu
    ((realMulOp μ u hu).moorePenrose_apply_mem_ker_orthogonal h_closed g)
  have horth_mem : g - realMulOp μ u hu ((realMulOp μ u hu).moorePenrose h_closed g) ∈
      (LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))ᗮ := by
    rw [(realMulOp μ u hu).apply_moorePenrose_eq_starProjection h_closed g]
    exact Submodule.sub_starProjection_mem_orthogonal g
  have hker : realMulOp μ u hu
      (g - realMulOp μ u hu ((realMulOp μ u hu).moorePenrose h_closed g)) = 0 := by
    have horth := (realMulOp μ u hu).orthogonal_range
    rw [adjoint_realMulOp] at horth
    rw [horth] at horth_mem
    exact horth_mem
  have hA0 : realMulOp μ u hu
      (g - realMulOp μ u hu ((realMulOp μ u hu).moorePenrose h_closed g)) =ᵐ[μ] 0 := by
    rw [hker]
    exact Lp.coeFn_zero ℂ 2 μ
  filter_upwards [coeFn_realMulOp μ u hu
      (g - realMulOp μ u hu ((realMulOp μ u hu).moorePenrose h_closed g)),
    Lp.coeFn_sub g (realMulOp μ u hu ((realMulOp μ u hu).moorePenrose h_closed g)),
    coeFn_realMulOp μ u hu ((realMulOp μ u hu).moorePenrose h_closed g), hA0, hzero]
    with x hm1 hsub hm2 hz0 hx0
  split_ifs with hux
  · have huc : (u x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hux
    have h1 : (u x : ℂ) *
        (g x - (u x : ℂ) * (realMulOp μ u hu).moorePenrose h_closed g x) = 0 := by
      rw [← hm2, ← Pi.sub_apply, ← hsub, ← hm1, hz0, Pi.zero_apply]
    have h2 : (u x : ℂ) * (realMulOp μ u hu).moorePenrose h_closed g x = g x :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left huc)).symm
    rw [← h2, inv_mul_cancel_left₀ huc]
  · push Not at hux
    rw [zero_mul]
    exact hx0 hux

/-- **Moore–Penrose representation of the reduced `M_u`-adjoint of `C_φ`** under closed range of
`M_u`: `M_u.semiAdjoint C_φ = M_u^\dagger ∘L C_φ^* ∘L M_u`. -/
theorem semiAdjoint_realMulOp_compOp_eq_moorePenrose_comp {u : X → ℝ} (hu : MemLp u ∞ μ)
    (h_closed : IsClosed (LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) :
      Set (Lp ℂ 2 μ)))
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hT : (realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ)) :
    (realMulOp μ u hu).semiAdjoint (compOp μ φ hφ) =
      (realMulOp μ u hu).moorePenrose h_closed ∘L (compOp μ φ hφ).adjoint ∘L realMulOp μ u hu :=
  semiAdjoint_eq_moorePenrose_comp h_closed hT

/-- Pointwise evaluation of `M_u^\dagger ∘L C_φ^* ∘L M_u` under closed range of `M_u` (matching the
general formula even without assuming `HasSemiAdjoint`). -/
theorem coeFn_moorePenrose_realMulOp_comp_adjoint_compOp_comp_realMulOp [SigmaFinite μ]
    {u : X → ℝ} (hu : MemLp u ∞ μ)
    (h_closed : IsClosed (LinearMap.range (realMulOp μ u hu : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) :
      Set (Lp ℂ 2 μ)))
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    ((realMulOp μ u hu).moorePenrose h_closed ∘L (compOp μ φ hφ).adjoint ∘L realMulOp μ u hu) f
      =ᵐ[μ] fun x ↦ (if u x ≠ 0 then ((u x : ℂ)⁻¹) else 0) * (rnDensity μ φ x : ℂ) *
        condExpQuotL2 μ φ hφ.1 (realMulOp μ u hu f) x := by
  filter_upwards [coeFn_moorePenrose_realMulOp hu h_closed
    ((compOp μ φ hφ).adjoint (realMulOp μ u hu f)),
    coeFn_adjoint_compOp hφ (realMulOp μ u hu f)] with x hmp hadj
  simp only [comp_apply]
  rw [hmp, hadj, mul_assoc]

end WeightedCalculus

/-! ### Part B: Weighted Composition Operators: Gram, Co-Gram, Modulus, and Counterexample -/

section WeightedCompOp

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- **Squared-norm weighted Jacobian** `h_φ · (E^φ(‖u‖²) ∘ φ⁻¹)` governing the Gram operator
`W_{u, φ}^* ∘L W_{u, φ}` and modulus `|W_{u, φ}|` of a complex weighted composition operator. -/
def weightedWeightNormSq (μ : Measure X) (φ : X → X) (u : X → ℂ) : X → ℝ :=
  weightedJacobian μ φ (fun x ↦ ‖u x‖ ^ 2)

theorem weightedWeightNormSq_def (μ : Measure X) (φ : X → X) (u : X → ℂ) :
    weightedWeightNormSq μ φ u = weightedJacobian μ φ (fun x ↦ ‖u x‖ ^ 2) := rfl

@[simp, grind =]
theorem weightedWeightNormSq_apply (μ : Measure X) (φ : X → X) (u : X → ℂ) (x : X) :
    weightedWeightNormSq μ φ u x = weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2) x := rfl

@[fun_prop]
theorem measurable_weightedWeightNormSq (μ : Measure X) (φ : X → X) (u : X → ℂ) :
    Measurable (weightedWeightNormSq μ φ u) :=
  measurable_weightedJacobian μ φ _

theorem weightedWeightNormSq_nonneg (μ : Measure X) (φ : X → X) (u : X → ℂ) (x : X) :
    0 ≤ weightedWeightNormSq μ φ u x :=
  weightedJacobian_nonneg μ φ _ x

private theorem memLp_norm_sq_top {u : X → ℂ} (hu : MemLp u ∞ μ) :
    MemLp (fun x ↦ ‖u x‖ ^ 2) ∞ μ :=
  MemLp.ae_eq (Filter.Eventually.of_forall fun x ↦ (sq ‖u x‖).symm) (hu.norm.mul hu.norm)

theorem memLp_weightedWeightNormSq_top [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    MemLp (weightedWeightNormSq μ φ u) ∞ μ :=
  memLp_weightedJacobian_top (memLp_norm_sq_top hu) hφ

/-- **Gram operator of `W_{u, φ}`**: `W_{u, φ}^* ∘L W_{u, φ} = M_{weightedJacobian(‖u‖²)}`. -/
theorem adjoint_weightedCompOp_comp_weightedCompOp [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hJ : MemLp (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2)) ∞ μ :=
      memLp_weightedWeightNormSq_top hu hφ) :
    (weightedCompOp μ u hu φ hφ).adjoint ∘L weightedCompOp μ u hu φ hφ =
      realMulOp μ (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2)) hJ := by
  have hstar_mul : mulOp μ (star u) hu.star ∘L mulOp μ u hu =
      realMulOp μ (fun y ↦ ‖u y‖ ^ 2) (memLp_norm_sq_top hu) := by
    rw [mulOp_comp_mulOp, realMulOp_def]
    refine mulOp_congr_ae _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
    change conj (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.conj_mul]
    exact (Complex.ofReal_pow ‖u x‖ 2).symm
  calc (weightedCompOp μ u hu φ hφ).adjoint ∘L weightedCompOp μ u hu φ hφ
      = (compOp μ φ hφ).adjoint ∘L (mulOp μ (star u) hu.star ∘L mulOp μ u hu) ∘L
          compOp μ φ hφ := by
          rw [weightedCompOp_def, adjoint_comp, adjoint_mulOp, comp_assoc, comp_assoc]
    _ = (compOp μ φ hφ).adjoint ∘L realMulOp μ (fun y ↦ ‖u y‖ ^ 2) (memLp_norm_sq_top hu) ∘L
          compOp μ φ hφ := by rw [hstar_mul]
    _ = realMulOp μ (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2)) hJ :=
        adjoint_compOp_comp_realMulOp_comp_compOp (memLp_norm_sq_top hu)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hφ hJ

/-- Pointwise Gram formula `((W_{u, φ}^* ∘L W_{u, φ}) f)(x) = h_φ(x) (E^φ(‖u‖²) ∘ φ⁻¹)(x) f(x)`. -/
theorem coeFn_adjoint_weightedCompOp_comp_weightedCompOp [SigmaFinite μ] {u : X → ℂ}
    (hu : MemLp u ∞ μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    ((weightedCompOp μ u hu φ hφ).adjoint ∘L weightedCompOp μ u hu φ hφ) f =ᵐ[μ]
      fun x ↦ (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2) x : ℂ) * f x := by
  rw [adjoint_weightedCompOp_comp_weightedCompOp hu hφ]
  exact coeFn_realMulOp μ _ _ f

/-- **Co-Gram operator of `W_{u, φ}`**:
`W_{u, φ} ∘L W_{u, φ}^* = M_u ∘L M_{h_φ ∘ φ} ∘L E^φ ∘L M_{\overline{u}}`. -/
theorem weightedCompOp_comp_adjoint_weightedCompOp [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hmem : MemLp (rnDensity μ φ ∘ φ) ∞ μ :=
      hφ.memLp_rnDensity_top.comp_quasiMeasurePreserving_top hφ.quasiMeasurePreserving) :
    weightedCompOp μ u hu φ hφ ∘L (weightedCompOp μ u hu φ hφ).adjoint =
      mulOp μ u hu ∘L realMulOp μ (rnDensity μ φ ∘ φ) hmem ∘L condExpL2Op μ φ hφ.1 ∘L
        mulOp μ (star u) hu.star := by
  calc weightedCompOp μ u hu φ hφ ∘L (weightedCompOp μ u hu φ hφ).adjoint
      = mulOp μ u hu ∘L (compOp μ φ hφ ∘L (compOp μ φ hφ).adjoint) ∘L
          mulOp μ (star u) hu.star := by
          rw [weightedCompOp_def, adjoint_comp, adjoint_mulOp, comp_assoc, comp_assoc]
    _ = mulOp μ u hu ∘L realMulOp μ (rnDensity μ φ ∘ φ) hmem ∘L condExpL2Op μ φ hφ.1 ∘L
          mulOp μ (star u) hu.star := by
          rw [compOp_comp_adjoint_compOp hφ hmem, comp_assoc]

/-- Pointwise co-Gram formula
`((W_{u, φ} ∘L W_{u, φ}^*) f)(x) = u(x) · h_φ(φ(x)) · E^φ(\overline{u} · f)(x)`. -/
theorem coeFn_weightedCompOp_comp_adjoint_weightedCompOp [SigmaFinite μ] {u : X → ℂ}
    (hu : MemLp u ∞ μ) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    (weightedCompOp μ u hu φ hφ ∘L (weightedCompOp μ u hu φ hφ).adjoint) f =ᵐ[μ]
      fun x ↦ u x * (rnDensity μ φ (φ x) : ℂ) *
        condExpL2Op μ φ hφ.1 (mulOp μ (star u) hu.star f) x := by
  rw [weightedCompOp_comp_adjoint_weightedCompOp hu hφ]
  filter_upwards [coeFn_mulOp μ u hu
    (realMulOp μ (rnDensity μ φ ∘ φ) _ (condExpL2Op μ φ hφ.1 (mulOp μ (star u) hu.star f))),
    coeFn_realMulOp μ (rnDensity μ φ ∘ φ) _ (condExpL2Op μ φ hφ.1 (mulOp μ (star u) hu.star f))]
    with x hm hr
  simp only [comp_apply]
  rw [hm, hr, Function.comp_apply, mul_assoc]

/-- **Operator modulus of `W_{u, φ}`**: `|W_{u, φ}| = M_{√(weightedJacobian(‖u‖²))}`. -/
theorem modulus_weightedCompOp [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ)
    (hsqrt : MemLp (fun x ↦ Real.sqrt (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2) x)) ∞ μ :=
      memLp_sqrt_top_of_memLp_top (memLp_weightedWeightNormSq_top hu hφ)) :
    (weightedCompOp μ u hu φ hφ).modulus =
      realMulOp μ (fun x ↦ Real.sqrt (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2) x)) hsqrt := by
  symm
  refine eq_modulus_iff.mpr ⟨?_, ?_⟩
  · exact nonneg_iff_isPositive.mp (nonneg_realMulOp_of_ae_nonneg hsqrt
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _))
  · rw [realMulOp_comp_realMulOp, adjoint_weightedCompOp_comp_weightedCompOp hu hφ]
    exact realMulOp_congr_ae _ _
      (Filter.Eventually.of_forall fun x ↦ Real.mul_self_sqrt (weightedJacobian_nonneg μ φ _ x))

/-- Pointwise modulus formula
`(|W_{u, φ}| f)(x) = √(h_φ(x) (E^φ(‖u‖²) ∘ φ⁻¹)(x)) · f(x)`. -/
theorem coeFn_modulus_weightedCompOp [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) (f : Lp ℂ 2 μ) :
    (weightedCompOp μ u hu φ hφ).modulus f =ᵐ[μ]
      fun x ↦ (Real.sqrt (weightedJacobian μ φ (fun y ↦ ‖u y‖ ^ 2) x) : ℂ) * f x := by
  rw [modulus_weightedCompOp hu hφ]
  exact coeFn_realMulOp μ _ _ f

/-- **Complex-weight counterexample for unconjugated `W^*`, `W^* W`, `W W^*`, and `|W|`**: on
`Fin 2` with counting measure, `φ = id`, and constant weight `u ≡ i` (`i² = -1 ≠ 1 = |i|²`),
the unconjugated formulas `h_φ E(u f) ∘ φ⁻¹`, `h_φ (E(u²) ∘ φ⁻¹) f`, and `u (h_φ ∘ φ) E(u f)` all
disagree almost everywhere with `W^* f`, `(W^* W) f`, and `(W W^*) f`. -/
theorem exists_weightedCompOp_complex_unconjugated_formulas_false :
    ∃ (u : Fin 2 → ℂ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (hu2 : MemLp (u ^ 2) ∞ (Measure.count : Measure (Fin 2)))
      (φ : Fin 2 → Fin 2) (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ)
      (f : Lp ℂ 2 (Measure.count : Measure (Fin 2))),
      ¬ ((weightedCompOp Measure.count u hu φ hφ).adjoint f =ᵐ[Measure.count]
        fun x ↦ (rnDensity Measure.count φ x : ℂ) *
          condExpQuotL2 Measure.count φ hφ.1 (mulOp Measure.count u hu f) x) ∧
      ¬ (((weightedCompOp Measure.count u hu φ hφ).adjoint ∘L
          weightedCompOp Measure.count u hu φ hφ) f =ᵐ[Measure.count]
        fun x ↦ (rnDensity Measure.count φ x : ℂ) *
          condExpQuotL2 Measure.count φ hφ.1 (mulOp Measure.count (u ^ 2) hu2 f) x) ∧
      ¬ ((weightedCompOp Measure.count u hu φ hφ ∘L
          (weightedCompOp Measure.count u hu φ hφ).adjoint) f =ᵐ[Measure.count]
        fun x ↦ u x * (rnDensity Measure.count φ (φ x) : ℂ) *
          condExpL2Op Measure.count φ hφ.1 (mulOp Measure.count u hu f) x) := by
  let u : Fin 2 → ℂ := fun _ ↦ Complex.I
  have hu : MemLp u ∞ (Measure.count : Measure (Fin 2)) := memLp_top_const Complex.I
  have hu2 : MemLp (u ^ 2) ∞ (Measure.count : Measure (Fin 2)) :=
    MemLp.ae_eq (Filter.Eventually.of_forall fun x ↦ (sq (u x)).symm) (hu.mul hu)
  let hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) id := .id Measure.count
  have hμu : (Measure.count : Measure (Fin 2)) (Set.univ : Set (Fin 2)) ≠ ∞ := by simp
  let f : Lp ℂ 2 (Measure.count : Measure (Fin 2)) :=
    indicatorConstLp 2 MeasurableSet.univ hμu (1 : ℂ)
  have hf_val : ∀ x : Fin 2, f x = 1 := fun x ↦
    (Measure.ae_count_iff.mp
      (indicatorConstLp_coeFn (p := 2) (μ := Measure.count) (hs := MeasurableSet.univ)
        (hμs := hμu) (c := (1 : ℂ))) x).trans (Set.indicator_of_mem (Set.mem_univ x) _)
  have hrn : ∀ x : Fin 2, rnDensity (Measure.count : Measure (Fin 2)) id x = 1 := fun x ↦ by
    have hae := coeFn_adjoint_compOp_comp_compOp hφ f
    rw [compOp_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.id_apply] at hae
    have hx := Measure.ae_count_iff.mp hae x
    exact Complex.ofReal_injective (by simpa [hf_val x] using hx.symm)
  have hcond : condExpL2Op (Measure.count : Measure (Fin 2)) id measurable_id =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 2))) := by
    simpa [compOp_id Measure.count hφ] using condExpL2Op_comp_compOp Measure.count hφ
  have hquot : ∀ g : Lp ℂ 2 (Measure.count : Measure (Fin 2)), ∀ x : Fin 2,
      condExpQuotL2 Measure.count id measurable_id g x = g x := by
    intro g x
    have hae := condExpQuotL2_comp_ae_eq Measure.count id measurable_id g
    rw [hcond, ContinuousLinearMap.id_apply] at hae
    exact Measure.ae_count_iff.mp hae x
  have hW : weightedCompOp Measure.count u hu id hφ = mulOp Measure.count u hu := by
    rw [weightedCompOp_def, compOp_id, comp_id]
  have hmul_u : (mulOp Measure.count u hu f) 0 = Complex.I := by
    simpa [u, hf_val 0] using Measure.ae_count_iff.mp (coeFn_mulOp Measure.count u hu f) 0
  have hmul_star : (mulOp Measure.count (star u) hu.star f) 0 = -Complex.I := by
    simpa [u, hf_val 0] using
      Measure.ae_count_iff.mp (coeFn_mulOp Measure.count (star u) hu.star f) 0
  have hmul_sq : (mulOp Measure.count (u ^ 2) hu2 f) 0 = -1 := by
    simpa [u, hf_val 0] using Measure.ae_count_iff.mp (coeFn_mulOp Measure.count (u ^ 2) hu2 f) 0
  refine ⟨u, hu, hu2, id, hφ, f, ?_, ?_, ?_⟩
  · intro h
    have h0 := Measure.ae_count_iff.mp h 0
    dsimp only at h0
    rw [hW, adjoint_mulOp, hmul_star, hrn 0, hquot, hmul_u] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  · intro h
    have h0 := Measure.ae_count_iff.mp h 0
    dsimp only at h0
    have hlhs : ((weightedCompOp Measure.count u hu id hφ).adjoint ∘L
        weightedCompOp Measure.count u hu id hφ) f 0 = 1 := by
      have h1 := Measure.ae_count_iff.mp
        (coeFn_mulOp Measure.count (star u) hu.star (mulOp Measure.count u hu f)) 0
      dsimp only at h1
      rw [hW, adjoint_mulOp, comp_apply, h1, hmul_u]
      simp [u]
    rw [hlhs, hrn 0, hquot, hmul_sq] at h0
    norm_num at h0
  · intro h
    have h0 := Measure.ae_count_iff.mp h 0
    dsimp only at h0
    have hlhs : (weightedCompOp Measure.count u hu id hφ ∘L
        (weightedCompOp Measure.count u hu id hφ).adjoint) f 0 = 1 := by
      have h1 := Measure.ae_count_iff.mp
        (coeFn_mulOp Measure.count u hu (mulOp Measure.count (star u) hu.star f)) 0
      dsimp only at h1
      rw [hW, adjoint_mulOp, comp_apply, h1, hmul_star]
      simp [u]
    rw [hlhs, hrn (id 0), hcond, ContinuousLinearMap.id_apply, hmul_u] at h0
    simp only [u, Complex.ofReal_one, mul_one, Complex.I_mul_I] at h0
    norm_num at h0

end WeightedCompOp

/-! ### Part C: `M_u`-Self-Adjointness of `C_φ` and Campbell–Jamison Characterizations -/

section SelfAdjoint

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- **Equivalence of `M_u`-self-adjointness of `C_φ` and self-adjointness of `W_{u, φ}`**: for any
real-valued `u ∈ L^∞(μ)` and `HasBoundedCompositionOp μ φ`, the following are equivalent:
1. `C_φ` is `M_u`-self-adjoint (`IsSemiSelfAdjoint (realMulOp μ u hu) (compOp μ φ hφ)`);
2. `M_u ∘L C_φ = C_φ^* ∘L M_u`;
3. the weighted composition operator `W_{u, φ} = M_u ∘L C_φ` is self-adjoint on `L²(μ)`. -/
theorem isSemiSelfAdjoint_realMulOp_compOp_tfae {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    [(realMulOp μ u hu).IsSemiSelfAdjoint (compOp μ φ hφ),
      realMulOp μ u hu ∘L compOp μ φ hφ = (compOp μ φ hφ).adjoint ∘L realMulOp μ u hu,
      IsSelfAdjoint
        (weightedCompOp μ (Complex.ofRealCLM ∘ u)
          (Complex.ofRealCLM.comp_memLp' hu) φ hφ)].TFAE := by
  tfae_have 1 ↔ 3 := by
    rw [isSemiSelfAdjoint_def, weightedCompOp_def, realMulOp_def]
  tfae_have 1 ↔ 2 := by
    rw [isSemiSelfAdjoint_def, isSelfAdjoint_iff', adjoint_comp, adjoint_realMulOp, eq_comm]
  tfae_finish

/-- Semi-inner-product characterization of `M_u`-self-adjointness of `C_φ`:
`⟨g, C_φ f⟩_{M_u} = ⟨C_φ g, f⟩_{M_u}` for all `f, g ∈ L²(μ)`. -/
theorem isSemiSelfAdjoint_realMulOp_compOp_iff_deformedInner {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    (realMulOp μ u hu).IsSemiSelfAdjoint (compOp μ φ hφ) ↔
      ∀ f g : Lp ℂ 2 μ,
        (realMulOp μ u hu).deformedInner g (compOp μ φ hφ f) =
          (realMulOp μ u hu).deformedInner (compOp μ φ hφ g) f := by
  have h12 := (isSemiSelfAdjoint_realMulOp_compOp_tfae hu hφ).out 1 2
  rw [h12]
  refine ⟨fun h f g ↦ ?_, fun h ↦ ?_⟩
  · rw [deformedInner_apply, deformedInner_apply, ← comp_apply, h, comp_apply, adjoint_inner_right]
  · ext1 f
    refine ext_inner_left ℂ fun g ↦ ?_
    have hfg := h f g
    rwa [deformedInner_apply, deformedInner_apply, ← comp_apply, ← adjoint_inner_right,
      ← comp_apply] at hfg

/-- **Complex weighted Radon–Nikodym Jacobian** `J_{\mathbb{C}}(u, φ) := h_φ · (E^φ(u) ∘ φ⁻¹)`
defined componentwise via real and imaginary parts. -/
def weightedJacobianComplex (μ : Measure X) (φ : X → X) (u : X → ℂ) : X → ℂ :=
  fun x ↦ (weightedJacobianReal μ φ (fun y ↦ (u y).re) x : ℂ) +
    Complex.I * (weightedJacobianReal μ φ (fun y ↦ (u y).im) x : ℂ)

theorem weightedJacobianComplex_def (μ : Measure X) (φ : X → X) (u : X → ℂ) :
    weightedJacobianComplex μ φ u =
      fun x ↦ (weightedJacobianReal μ φ (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (weightedJacobianReal μ φ (fun y ↦ (u y).im) x : ℂ) := rfl

@[simp, grind =]
theorem weightedJacobianComplex_apply (μ : Measure X) (φ : X → X) (u : X → ℂ) (x : X) :
    weightedJacobianComplex μ φ u x =
      (weightedJacobianReal μ φ (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (weightedJacobianReal μ φ (fun y ↦ (u y).im) x : ℂ) := rfl

@[fun_prop]
theorem measurable_weightedJacobianComplex (μ : Measure X) (φ : X → X) (u : X → ℂ) :
    Measurable (weightedJacobianComplex μ φ u) :=
  ((Complex.continuous_ofReal.measurable.comp (measurable_weightedJacobianReal μ φ _)).add
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_weightedJacobianReal μ φ _))))

/-- On a `σ`-finite space, `weightedJacobianComplex μ φ u` belongs to `L^∞(μ)` whenever
`u ∈ L^∞(μ)` and `HasBoundedCompositionOp μ φ`. -/
theorem memLp_weightedJacobianComplex_top [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    MemLp (weightedJacobianComplex μ φ u) ∞ μ :=
  (Complex.ofRealCLM.comp_memLp'
    (memLp_weightedJacobianReal_top (Complex.reCLM.comp_memLp' hu) hφ)).add
    ((Complex.ofRealCLM.comp_memLp'
      (memLp_weightedJacobianReal_top (Complex.imCLM.comp_memLp' hu) hφ)).const_mul Complex.I)

/-- **Pushforward Radon–Nikodym identity for `weightedJacobianComplex`** on `u ∈ L^∞(μ)`. -/
theorem setIntegral_weightedJacobianComplex [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ⊤) :
    ∫ x in s, weightedJacobianComplex μ φ u x ∂μ = ∫ x in φ ⁻¹' s, u x ∂μ := by
  have hre : MemLp (fun y ↦ (u y).re) ∞ μ := Complex.reCLM.comp_memLp' hu
  have him : MemLp (fun y ↦ (u y).im) ∞ μ := Complex.imCLM.comp_memLp' hu
  have hJre_int : IntegrableOn
      (fun x ↦ (weightedJacobianReal μ φ (fun y ↦ (u y).re) x : ℂ)) s μ :=
    (integrableOn_of_memLp le_top (memLp_weightedJacobianReal_top hre hφ) hμs).ofReal
  have hJim_int : IntegrableOn
      (fun x ↦ Complex.I * (weightedJacobianReal μ φ (fun y ↦ (u y).im) x : ℂ)) s μ :=
    (integrableOn_of_memLp le_top (memLp_weightedJacobianReal_top him hφ) hμs).ofReal.const_mul
      Complex.I
  rw [weightedJacobianComplex_def, integral_add hJre_int hJim_int, integral_const_mul,
    integral_complex_ofReal, setIntegral_weightedJacobianReal hre hφ hs hμs,
    integral_complex_ofReal, setIntegral_weightedJacobianReal him hφ hs hμs]
  have hu_int := integrableOn_preimage_of_memLp le_top hu hφ hs hμs
  have hre_eq : ∫ x in φ ⁻¹' s, (u x).re ∂μ = (∫ x in φ ⁻¹' s, u x ∂μ).re :=
    integral_re hu_int
  have him_eq : ∫ x in φ ⁻¹' s, (u x).im ∂μ = (∫ x in φ ⁻¹' s, u x ∂μ).im :=
    integral_im hu_int
  rw [hre_eq, him_eq, mul_comm Complex.I, Complex.re_add_im]

theorem weightedJacobianComplex_ofReal (μ : Measure X) (φ : X → X) (u : X → ℝ) (x : X) :
    weightedJacobianComplex μ φ (Complex.ofRealCLM ∘ u) x = (weightedJacobianReal μ φ u x : ℂ) := by
  have hz : weightedJacobianReal μ φ (fun _ ↦ 0) x = 0 := by
    rw [weightedJacobianReal_apply]
    have h0 : (fun _ : X ↦ max (-(0 : ℝ)) 0) = fun _ : X ↦ max (0 : ℝ) 0 := by simp
    rw [h0, sub_self]
  change (weightedJacobianReal μ φ u x : ℂ) +
    Complex.I * (weightedJacobianReal μ φ (fun _ ↦ 0) x : ℂ) = _
  rw [hz, Complex.ofReal_zero, mul_zero, add_zero]

private theorem isSelfAdjoint_weightedCompOp_iff_setIntegral_eq {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSelfAdjoint (weightedCompOp μ u hu φ hφ) ↔
      ∀ s t : Set X, MeasurableSet s → MeasurableSet t → μ s ≠ ⊤ → μ t ≠ ⊤ →
        ∫ x in s ∩ φ ⁻¹' t, u x ∂μ = ∫ x in φ ⁻¹' s ∩ t, star (u x) ∂μ := by
  let W := weightedCompOp μ u hu φ hφ
  have hinner : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hμs : μ s ≠ ⊤) (hμt : μ t ≠ ⊤),
      ⟪indicatorConstLp 2 hs hμs (1 : ℂ), W (indicatorConstLp 2 ht hμt (1 : ℂ))⟫_ℂ =
        ∫ x in s ∩ φ ⁻¹' t, u x ∂μ := fun s t hs ht hμs hμt ↦ by
    rw [L2.inner_indicatorConstLp_one hs hμs,
      setIntegral_congr_ae hs ((weightedCompOp_indicatorConstLp_ae hu hφ ht hμt).mono
        fun _ hx _ ↦ hx),
      setIntegral_indicator (hφ.1 ht), Set.inter_comm]
  have hadj_inner : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hμs : μ s ≠ ⊤) (hμt : μ t ≠ ⊤),
      ⟪indicatorConstLp 2 hs hμs (1 : ℂ), W.adjoint (indicatorConstLp 2 ht hμt (1 : ℂ))⟫_ℂ =
        ∫ x in φ ⁻¹' s ∩ t, star (u x) ∂μ := fun s t hs ht hμs hμt ↦ by
    rw [adjoint_inner_right, ← inner_conj_symm, hinner t s ht hs hμt hμs, ← integral_conj,
      Set.inter_comm]
    rfl
  rw [isSelfAdjoint_iff']
  refine ⟨fun h s t hs ht hμs hμt ↦ ?_, fun h ↦ ?_⟩
  · rw [← hinner s t hs ht hμs hμt, ← hadj_inner s t hs ht hμs hμt, h]
  · exact eq_of_forall_inner_indicatorConstLp_eq fun t s ht hs hμt hμs ↦ by
      rw [hadj_inner s t hs ht hμs hμt, hinner s t hs ht hμs hμt, h s t hs ht hμs hμt]

private theorem ae_pos_forward_of_setIntegral_diff_zero [SigmaFinite μ] {v : X → ℝ}
    (hv : MemLp v ∞ μ) {φ : X → X} (hmφ : Measurable φ)
    (hdiff : ∀ s : Set X, MeasurableSet s → μ s ≠ ⊤ → ∫ x in s \ φ ⁻¹' (φ ⁻¹' s), v x ∂μ = 0)
    {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ x ∂μ, 0 < hv.aestronglyMeasurable.mk v x → x ∈ B → φ (φ x) ∈ B := by
  let vmk : X → ℝ := hv.aestronglyMeasurable.mk v
  have hvmk_meas : Measurable vmk := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hvmk_mem : MemLp vmk ∞ μ := MemLp.ae_eq hv.aestronglyMeasurable.ae_eq_mk hv
  let P : Set X := {x : X | 0 < vmk x}
  have hP : MeasurableSet P := measurableSet_lt measurable_const hvmk_meas
  have hPn : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∉ (B ∩ P ∩ spanningSets μ n) \ φ ⁻¹' (φ ⁻¹' B) := fun n ↦ by
    let s := B ∩ P ∩ spanningSets μ n
    have hs : MeasurableSet s := (hB.inter hP).inter (measurableSet_spanningSets μ n)
    have hμs : μ s ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    let E := s \ φ ⁻¹' (φ ⁻¹' s)
    have hE : MeasurableSet E := hs.diff (hmφ (hmφ hs))
    have hμE : μ E ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt hμs.lt_top).ne
    have hint0 : ∫ x in E, vmk x ∂μ = 0 := by
      rw [← setIntegral_congr_ae hE (hv.aestronglyMeasurable.ae_eq_mk.mono fun _ hx _ ↦ hx)]
      exact hdiff s hs hμs
    have hnnE : (0 : X → ℝ) ≤ᵐ[μ.restrict E] vmk :=
      (ae_restrict_iff' hE).mpr (Filter.Eventually.of_forall fun x hx ↦ (hx.1.1.2 : 0 < vmk x).le)
    have hae0 : ∀ᵐ x ∂(μ.restrict E), vmk x = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnnE (integrableOn_of_memLp le_top hvmk_mem hμE)).mp
        hint0
    filter_upwards [(ae_restrict_iff' hE).mp hae0] with x hx hmem
    have hpos : 0 < vmk x := hmem.1.1.2
    exact hpos.ne' (hx ⟨hmem.1, fun hx2 ↦ hmem.2 hx2.1.1⟩)
  filter_upwards [ae_all_iff.mpr hPn] with x hxP hgt hxB
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : x ∈ _)
  by_contra hnot
  exact hxP n ⟨⟨⟨hxB, hgt⟩, hxn⟩, hnot⟩

private theorem ae_preimage_iff_of_setIntegral_diff_zero [SigmaFinite μ] {v : X → ℝ}
    (hv : MemLp v ∞ μ) {φ : X → X} (hmφ : Measurable φ)
    (hdiff : ∀ s : Set X, MeasurableSet s → μ s ≠ ⊤ → ∫ x in s \ φ ⁻¹' (φ ⁻¹' s), v x ∂μ = 0) :
    ∀ B : Set X, MeasurableSet B → ∀ᵐ x ∂μ, v x ≠ 0 → (φ (φ x) ∈ B ↔ x ∈ B) := by
  have hdiff_neg : ∀ s : Set X, MeasurableSet s → μ s ≠ ⊤ →
      ∫ x in s \ φ ⁻¹' (φ ⁻¹' s), (-v) x ∂μ = 0 := fun s hs hμs ↦ by
    rw [Pi.neg_def, integral_neg, hdiff s hs hμs, neg_zero]
  have hforward : ∀ B : Set X, MeasurableSet B → ∀ᵐ x ∂μ, v x ≠ 0 → x ∈ B → φ (φ x) ∈ B := by
    intro B hB
    filter_upwards [hv.aestronglyMeasurable.ae_eq_mk, hv.neg.aestronglyMeasurable.ae_eq_mk,
      ae_pos_forward_of_setIntegral_diff_zero hv hmφ hdiff hB,
      ae_pos_forward_of_setIntegral_diff_zero hv.neg hmφ hdiff_neg hB]
      with x hmk hmk_neg hpos hneg hne hxB
    rcases lt_trichotomy (v x) 0 with hlt | heq | hgt
    · exact hneg (by simpa [← hmk_neg] using hlt) hxB
    · exact absurd heq hne
    · exact hpos (by rwa [← hmk]) hxB
  intro B hB
  filter_upwards [hforward B hB, hforward Bᶜ hB.compl] with x h1 h2 hne
  refine ⟨fun hφ2 ↦ ?_, h1 hne⟩
  by_contra hxB
  exact h2 hne hxB hφ2

/-- **Complex Campbell–Jamison Theorem**: on a `σ`-finite measure space `(X, μ)`, a complex
weighted composition operator `W_{u, φ} = M_u ∘L C_φ` is self-adjoint on `L²(μ)` if and only if
`weightedJacobianComplex μ φ (star u) =ᵐ[μ] u` and `φ ∘ φ` preserves every measurable set almost
everywhere on the support `S_J = {x | J_{\mathbb{C}}(\overline{u}, φ)(x) ≠ 0}`. -/
theorem isSelfAdjoint_weightedCompOp_iff_complex [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSelfAdjoint (weightedCompOp μ u hu φ hφ) ↔
      weightedJacobianComplex μ φ (star u) =ᵐ[μ] u ∧
        ∀ s : Set X, MeasurableSet s →
          ∀ᵐ x ∂μ, x ∈ {x | weightedJacobianComplex μ φ (star u) x ≠ 0} →
            (φ (φ x) ∈ s ↔ x ∈ s) := by
  rw [isSelfAdjoint_weightedCompOp_iff_setIntegral_eq hu hφ]
  refine ⟨fun h ↦ ?_, fun ⟨hJ, hper⟩ s t hs ht hμs hμt ↦ ?_⟩
  · have hJ : weightedJacobianComplex μ φ (star u) =ᵐ[μ] u := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun t _ hμt ↦ integrableOn_of_memLp le_top
          (memLp_weightedJacobianComplex_top hu.star hφ) hμt.ne)
        (fun t _ hμt ↦ integrableOn_of_memLp le_top hu hμt.ne)
        fun t ht hμt ↦ ?_
      rw [setIntegral_weightedJacobianComplex hu.star hφ ht hμt.ne]
      have hmonoL : Monotone (fun n ↦ spanningSets μ n ∩ φ ⁻¹' t) :=
        fun _ _ hij ↦ Set.inter_subset_inter_left _ (spanningSets_mono hij)
      have hmonoR : Monotone (fun n ↦ φ ⁻¹' spanningSets μ n ∩ t) :=
        fun _ _ hij ↦ Set.inter_subset_inter_left _ (Set.preimage_mono (spanningSets_mono hij))
      have hunionL : (⋃ n, spanningSets μ n ∩ φ ⁻¹' t) = φ ⁻¹' t := by
        rw [← Set.iUnion_inter, iUnion_spanningSets μ, Set.univ_inter]
      have hunionR : (⋃ n, φ ⁻¹' spanningSets μ n ∩ t) = t := by
        rw [← Set.iUnion_inter, ← Set.preimage_iUnion, iUnion_spanningSets μ,
          Set.preimage_univ, Set.univ_inter]
      have hintL : IntegrableOn u (⋃ n, spanningSets μ n ∩ φ ⁻¹' t) μ :=
        hunionL.symm ▸ integrableOn_preimage_of_memLp le_top hu hφ ht hμt.ne
      have hintR : IntegrableOn (fun x ↦ star (u x)) (⋃ n, φ ⁻¹' spanningSets μ n ∩ t) μ :=
        hunionR.symm ▸ integrableOn_of_memLp le_top hu.star hμt.ne
      have htendL := tendsto_setIntegral_of_monotone
        (fun n ↦ (measurableSet_spanningSets μ n).inter (hφ.1 ht)) hmonoL hintL
      have htendR := tendsto_setIntegral_of_monotone
        (fun n ↦ (hφ.1 (measurableSet_spanningSets μ n)).inter ht) hmonoR hintR
      rw [hunionL] at htendL
      rw [hunionR] at htendR
      have hseq : (fun n ↦ ∫ x in spanningSets μ n ∩ φ ⁻¹' t, u x ∂μ) =
          fun n ↦ ∫ x in φ ⁻¹' spanningSets μ n ∩ t, star (u x) ∂μ :=
        funext fun n ↦ h (spanningSets μ n) t (measurableSet_spanningSets μ n) ht
          (measure_spanningSets_lt_top μ n).ne hμt.ne
      rw [hseq] at htendL
      have heq_int : ∫ x in φ ⁻¹' t, u x ∂μ = ∫ x in t, star (u x) ∂μ :=
        (tendsto_nhds_unique htendR htendL).symm
      simpa [← integral_conj] using congrArg (starRingEnd ℂ) heq_int
    have hdiff_u : ∀ s : Set X, MeasurableSet s → μ s ≠ ⊤ →
        ∫ x in s \ φ ⁻¹' (φ ⁻¹' s), u x ∂μ = 0 := fun s hs hμs ↦ by
      have hpre_ne := preimage_measure_ne_top hφ hs hμs
      have h1 := h s (φ ⁻¹' s) hs (hφ.1 hs) hμs hpre_ne
      have hstar_int : ∫ x in φ ⁻¹' s, star (u x) ∂μ = ∫ x in s, u x ∂μ := by
        change ∫ x in φ ⁻¹' s, (star u) x ∂μ = _
        rw [← setIntegral_weightedJacobianComplex hu.star hφ hs hμs]
        exact setIntegral_congr_ae hs (hJ.mono fun _ hx _ ↦ hx)
      rw [Set.inter_self, hstar_int] at h1
      have hints := integrableOn_of_memLp le_top hu hμs
      have hdisj : Disjoint (s \ φ ⁻¹' (φ ⁻¹' s)) (s ∩ φ ⁻¹' (φ ⁻¹' s)) :=
        Set.disjoint_sdiff_left.mono_right Set.inter_subset_right
      have hunion := setIntegral_union hdisj (hs.inter (hφ.1 (hφ.1 hs)))
        (hints.mono_set Set.sdiff_subset) (hints.mono_set Set.inter_subset_left)
      rw [Set.sdiff_union_inter, ← h1] at hunion
      linear_combination -hunion
    have hper_re := ae_preimage_iff_of_setIntegral_diff_zero (Complex.reCLM.comp_memLp' hu) hφ.1
      fun s hs hμs ↦ by
        have hints := integrableOn_of_memLp le_top hu
          (((measure_mono Set.sdiff_subset).trans_lt hμs.lt_top).ne :
            μ (s \ φ ⁻¹' (φ ⁻¹' s)) ≠ ⊤)
        simpa using (Complex.reCLM.integral_comp_comm hints).trans
          (by rw [hdiff_u s hs hμs]; simp)
    have hper_im := ae_preimage_iff_of_setIntegral_diff_zero (Complex.imCLM.comp_memLp' hu) hφ.1
      fun s hs hμs ↦ by
        have hints := integrableOn_of_memLp le_top hu
          (((measure_mono Set.sdiff_subset).trans_lt hμs.lt_top).ne :
            μ (s \ φ ⁻¹' (φ ⁻¹' s)) ≠ ⊤)
        simpa using (Complex.imCLM.integral_comp_comm hints).trans
          (by rw [hdiff_u s hs hμs]; simp)
    refine ⟨hJ, fun B hB ↦ ?_⟩
    filter_upwards [hJ, hper_re B hB, hper_im B hB] with x hxJ hre him hxne
    have hux_ne : u x ≠ 0 := by
      change weightedJacobianComplex μ φ (star u) x ≠ 0 at hxne
      rwa [hxJ] at hxne
    by_cases hre0 : (u x).re ≠ 0
    · exact hre hre0
    · push Not at hre0
      exact him fun h0 ↦ hux_ne (Complex.ext hre0 h0)
  · let A := s ∩ φ ⁻¹' t
    have hA : MeasurableSet A := hs.inter (hφ.1 ht)
    have hμA : μ A ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hμs.lt_top).ne
    calc ∫ x in A, u x ∂μ
        = ∫ x in A, weightedJacobianComplex μ φ (star u) x ∂μ :=
          setIntegral_congr_ae hA (hJ.symm.mono fun _ hx _ ↦ hx)
      _ = ∫ x in φ ⁻¹' A, star (u x) ∂μ :=
          setIntegral_weightedJacobianComplex hu.star hφ hA hμA
      _ = ∫ x, (φ ⁻¹' A).indicator (star u) x ∂μ := (integral_indicator (hφ.1 hA)).symm
      _ = ∫ x, (φ ⁻¹' s ∩ t).indicator (star u) x ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hJ, hper t ht] with x hxJ hxt
          by_cases hu0 : u x = 0
          · by_cases hx1 : x ∈ φ ⁻¹' A <;> by_cases hx2 : x ∈ φ ⁻¹' s ∩ t <;>
              simp [hx1, hx2, hu0]
          · have hJ0 : x ∈ {y | weightedJacobianComplex μ φ (star u) y ≠ 0} := by
              change weightedJacobianComplex μ φ (star u) x ≠ 0
              rwa [hxJ]
            have hiff : x ∈ φ ⁻¹' A ↔ x ∈ φ ⁻¹' s ∩ t := by
              simp only [A, Set.preimage_inter, Set.mem_inter_iff, Set.mem_preimage]
              exact and_congr_right fun _ ↦ hxt hJ0
            by_cases hxB : x ∈ φ ⁻¹' s ∩ t
            · rw [Set.indicator_of_mem (hiff.mpr hxB), Set.indicator_of_mem hxB]
            · rw [Set.indicator_of_notMem (mt hiff.mp hxB), Set.indicator_of_notMem hxB]
      _ = ∫ x in φ ⁻¹' s ∩ t, star (u x) ∂μ := integral_indicator ((hφ.1 hs).inter ht)

private theorem ae_period_two_iff_forall_measurableSet [MeasurableSpace.CountablySeparated X]
    {φ : X → X} {S : Set X} :
    (∀ s : Set X, MeasurableSet s → ∀ᵐ x ∂μ, x ∈ S → (φ (φ x) ∈ s ↔ x ∈ s)) ↔
      ∀ᵐ x ∂μ, x ∈ S → φ (φ x) = x := by
  refine ⟨fun h ↦ ?_, fun h s _ ↦ h.mono fun x hx hxS ↦ by rw [hx hxS]⟩
  obtain ⟨ψ, hψ_meas, hψ_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hn : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ S → (ψ (φ (φ x)) n = true ↔ ψ x n = true) := fun n ↦
    h {x : X | ψ x n = true} ((measurable_pi_iff.mp hψ_meas n) (measurableSet_singleton true))
  filter_upwards [ae_all_iff.mpr hn] with x hx hxS
  exact hψ_inj (funext fun n ↦ Bool.eq_iff_iff.mpr (hx n hxS))

/-- **Complex Campbell–Jamison Theorem on countably separated spaces**: under
`[MeasurableSpace.CountablySeparated X]`, `W_{u, φ}` is self-adjoint if and only if
`weightedJacobianComplex μ φ (star u) =ᵐ[μ] u` and `φ (φ x) = x` almost everywhere where
`weightedJacobianComplex μ φ (star u) x ≠ 0`. -/
theorem isSelfAdjoint_weightedCompOp_iff_complex_countablySeparated
    [MeasurableSpace.CountablySeparated X] [SigmaFinite μ] {u : X → ℂ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSelfAdjoint (weightedCompOp μ u hu φ hφ) ↔
      weightedJacobianComplex μ φ (star u) =ᵐ[μ] u ∧
        ∀ᵐ x ∂μ, weightedJacobianComplex μ φ (star u) x ≠ 0 → φ (φ x) = x := by
  rw [isSelfAdjoint_weightedCompOp_iff_complex hu hφ, ae_period_two_iff_forall_measurableSet]
  rfl

/-- **Campbell–Jamison Self-Adjointness Theorem for Real Weights**: on a `σ`-finite measure space
`(X, μ)`, the weighted composition operator `W_{u, φ} = M_u ∘L C_φ` with real symbol `u ∈ L^∞(μ)`
is self-adjoint on `L²(μ)` if and only if `weightedJacobianReal μ φ u =ᵐ[μ] u` and `φ ∘ φ`
preserves every measurable set almost everywhere on
`S_J = {x | weightedJacobianReal μ φ u x ≠ 0}`. -/
theorem isSelfAdjoint_weightedCompOp_real_iff [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSelfAdjoint
        (weightedCompOp μ (Complex.ofRealCLM ∘ u) (Complex.ofRealCLM.comp_memLp' hu) φ hφ) ↔
      weightedJacobianReal μ φ u =ᵐ[μ] u ∧
        ∀ s : Set X, MeasurableSet s →
          ∀ᵐ x ∂μ, x ∈ {x | weightedJacobianReal μ φ u x ≠ 0} → (φ (φ x) ∈ s ↔ x ∈ s) := by
  have hstar : star (Complex.ofRealCLM ∘ u) = Complex.ofRealCLM ∘ u :=
    funext fun x ↦ Complex.conj_ofReal (u x)
  rw [isSelfAdjoint_weightedCompOp_iff_complex (Complex.ofRealCLM.comp_memLp' hu) hφ, hstar]
  refine and_congr ?_ (forall₂_congr fun s _ ↦ Filter.eventually_congr ?_)
  · refine ⟨fun h ↦ h.mono fun x hx ↦ Complex.ofReal_injective ?_,
      fun h ↦ h.mono fun x hx ↦ ?_⟩
    · simpa [weightedJacobianComplex_ofReal] using hx
    · simpa [weightedJacobianComplex_ofReal] using congrArg Complex.ofReal hx
  · refine Filter.Eventually.of_forall fun x ↦ imp_congr_left ?_
    change weightedJacobianComplex μ φ (Complex.ofRealCLM ∘ u) x ≠ 0 ↔
      weightedJacobianReal μ φ u x ≠ 0
    rw [weightedJacobianComplex_ofReal, Complex.ofReal_ne_zero]

/-- **Campbell–Jamison Self-Adjointness Theorem on Countably Separated Spaces**: under
`[MeasurableSpace.CountablySeparated X]`, `W_{u, φ}` with real symbol `u ∈ L^∞(μ)` is self-adjoint
on `L²(μ)` if and only if `weightedJacobianReal μ φ u =ᵐ[μ] u` and `φ (φ x) = x` almost everywhere
where `weightedJacobianReal μ φ u x ≠ 0`. -/
theorem isSelfAdjoint_weightedCompOp_real_iff_countablySeparated
    [MeasurableSpace.CountablySeparated X] [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    IsSelfAdjoint
        (weightedCompOp μ (Complex.ofRealCLM ∘ u) (Complex.ofRealCLM.comp_memLp' hu) φ hφ) ↔
      weightedJacobianReal μ φ u =ᵐ[μ] u ∧
        ∀ᵐ x ∂μ, weightedJacobianReal μ φ u x ≠ 0 → φ (φ x) = x := by
  rw [isSelfAdjoint_weightedCompOp_real_iff hu hφ, ae_period_two_iff_forall_measurableSet]
  rfl

/-- **Characterization of `M_u`-self-adjoint composition operators**: for `0 ≤ᵐ[μ] u` with
`u ∈ L^∞(μ)` on a `σ`-finite measure space, `C_φ` is `M_u`-self-adjoint on `L²(μ)` if and only if
`weightedJacobian μ φ u =ᵐ[μ] u` and `φ ∘ φ` preserves every measurable set almost everywhere on
`S_J = {x | weightedJacobian μ φ u x ≠ 0}`. -/
theorem isSemiSelfAdjoint_realMulOp_compOp_iff [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    (realMulOp μ u hu).IsSemiSelfAdjoint (compOp μ φ hφ) ↔
      weightedJacobian μ φ u =ᵐ[μ] u ∧
        ∀ s : Set X, MeasurableSet s →
          ∀ᵐ x ∂μ, x ∈ {x | weightedJacobian μ φ u x ≠ 0} → (φ (φ x) ∈ s ↔ x ∈ s) := by
  have h13 := (isSemiSelfAdjoint_realMulOp_compOp_tfae hu hφ).out 1 3
  rw [h13, isSelfAdjoint_weightedCompOp_real_iff hu hφ]
  have hJeq := weightedJacobianReal_eq_of_ae_nonneg hu_nn hφ
  refine and_congr ⟨fun h ↦ hJeq.symm.trans h, fun h ↦ hJeq.trans h⟩
    (forall₂_congr fun s _ ↦ Filter.eventually_congr ?_)
  filter_upwards [hJeq] with x hx
  exact imp_congr_left (by simp only [hx])

/-- **Characterization of `M_u`-self-adjoint composition operators on countably separated spaces**:
under `[MeasurableSpace.CountablySeparated X]` and `0 ≤ᵐ[μ] u`, `C_φ` is `M_u`-self-adjoint on
`L²(μ)` if and only if `weightedJacobian μ φ u =ᵐ[μ] u` and `φ (φ x) = x` almost everywhere where
`weightedJacobian μ φ u x ≠ 0`. -/
theorem isSemiSelfAdjoint_realMulOp_compOp_iff_countablySeparated
    [MeasurableSpace.CountablySeparated X] [SigmaFinite μ] {u : X → ℝ} (hu : MemLp u ∞ μ)
    (hu_nn : 0 ≤ᵐ[μ] u) {φ : X → X} (hφ : HasBoundedCompositionOp μ φ) :
    (realMulOp μ u hu).IsSemiSelfAdjoint (compOp μ φ hφ) ↔
      weightedJacobian μ φ u =ᵐ[μ] u ∧
        ∀ᵐ x ∂μ, weightedJacobian μ φ u x ≠ 0 → φ (φ x) = x := by
  rw [isSemiSelfAdjoint_realMulOp_compOp_iff hu hu_nn hφ, ae_period_two_iff_forall_measurableSet]
  rfl

/-! #### Counterexamples for Complex Weights and Non-Countably-Separated σ-Algebras -/

/-- **Counterexample to unconjugated `J = u` for complex self-adjoint `W_{u, φ}`**: on `Fin 2`
with counting measure, `φ = Equiv.swap 0 1`, and `u = ![i, -i]`, the weighted composition operator
`W_{u, φ}` is self-adjoint on `L²(μ)`, yet `∫_{φ⁻¹({0})} u = -i ≠ i = ∫_{{0}} u` and
`weightedJacobianComplex μ φ u ≠ᵐ[μ] u`. -/
theorem exists_selfAdjoint_weightedCompOp_complex_ne_jacobian :
    ∃ (u : Fin 2 → ℂ) (hu : MemLp u ∞ (Measure.count : Measure (Fin 2)))
      (φ : Fin 2 → Fin 2) (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ),
      IsSelfAdjoint (weightedCompOp Measure.count u hu φ hφ) ∧
      ∫ x in φ ⁻¹' ({0} : Set (Fin 2)), u x ∂(Measure.count : Measure (Fin 2)) = -Complex.I ∧
      ∫ x in ({0} : Set (Fin 2)), u x ∂(Measure.count : Measure (Fin 2)) = Complex.I ∧
      ¬ (weightedJacobianComplex Measure.count φ u =ᵐ[Measure.count] u) := by
  let μc : Measure (Fin 2) := Measure.count
  let u : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  have hu : MemLp u ∞ μc :=
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [u])
  let φ : Fin 2 → Fin 2 := Equiv.swap 0 1
  have hφ : HasBoundedCompositionOp μc φ := by
    refine ⟨Measurable.of_discrete, 2, ENNReal.ofNat_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
    rw [Measure.map_apply Measurable.of_discrete hs, smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have h1 : (1 : ℝ≥0∞) ≤ μc s := by
        calc (1 : ℝ≥0∞) = μc {x} := by simp [μc]
          _ ≤ μc s := measure_mono (Set.singleton_subset_iff.mpr hx)
      have h2 : μc (φ ⁻¹' s) ≤ 2 := by
        calc μc (φ ⁻¹' s) ≤ μc Set.univ := measure_mono (Set.subset_univ _)
          _ = 2 := by simp [μc]
      exact h2.trans (by simpa using mul_le_mul_right h1 2)
  have hpre0 : φ ⁻¹' ({0} : Set (Fin 2)) = {1} := by
    ext x
    fin_cases x <;> simp [φ]
  have hint_pre : ∫ x in φ ⁻¹' ({0} : Set (Fin 2)), u x ∂μc = -Complex.I := by
    rw [hpre0, integral_singleton]
    simp [μc, u]
  have hint_0 : ∫ x in ({0} : Set (Fin 2)), u x ∂μc = Complex.I := by
    rw [integral_singleton]
    simp [μc, u]
  have hJ_star : weightedJacobianComplex μc φ (star u) =ᵐ[μc] u := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ hμs ↦ integrableOn_of_memLp le_top
        (memLp_weightedJacobianComplex_top hu.star hφ) hμs.ne)
      (fun s _ hμs ↦ integrableOn_of_memLp le_top hu hμs.ne)
      fun s hs hμs ↦ ?_
    rw [setIntegral_weightedJacobianComplex hu.star hφ hs hμs.ne,
      integral_fintype ((hu.star.restrict (φ ⁻¹' s)).integrable le_top),
      integral_fintype ((hu.restrict s).integrable le_top), Fin.sum_univ_two, Fin.sum_univ_two]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
      simp [Measure.real, Measure.restrict_apply (MeasurableSet.singleton _), μc, h0, h1, φ, u]
  have hsa : IsSelfAdjoint (weightedCompOp μc u hu φ hφ) := by
    rw [isSelfAdjoint_weightedCompOp_iff_complex_countablySeparated hu hφ]
    exact ⟨hJ_star, Filter.Eventually.of_forall fun x _ ↦ Equiv.swap_apply_self 0 1 x⟩
  refine ⟨u, hu, φ, hφ, hsa, hint_pre, hint_0, fun hJu ↦ ?_⟩
  have heq := setIntegral_congr_ae (MeasurableSet.singleton (0 : Fin 2))
    (hJu.mono fun _ hx _ ↦ hx)
  rw [setIntegral_weightedJacobianComplex hu hφ (MeasurableSet.singleton 0) (by simp [μc]),
    hint_pre, hint_0] at heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- **Counterexample to pointwise `φ(φ(x)) = x` on non-countably-separated spaces**: on `Fin 2`
equipped with the indiscrete `MeasurableSpace` `⊥`, probability measure `μ` (`μ Set.univ = 1`),
`φ ≡ 0`, and `u ≡ 1`, `W_{u, φ} = 1` is self-adjoint (and `C_φ` is `M_u`-self-adjoint) with
`weightedJacobian μ φ u =ᵐ[μ] 1`, yet `φ (φ 1) = 0 ≠ 1` and `φ (φ x) = x` fails on a set of outer
measure `1`. -/
theorem exists_selfAdjoint_weightedCompOp_indiscrete_not_period_two :
    let _ : MeasurableSpace (Fin 2) := ⊥
    ∃ (μ : Measure (Fin 2)) (u : Fin 2 → ℝ) (hu : MemLp u ∞ μ)
      (φ : Fin 2 → Fin 2) (hφ : HasBoundedCompositionOp μ φ),
      μ Set.univ = 1 ∧
      weightedCompOp μ (Complex.ofRealCLM ∘ u) (Complex.ofRealCLM.comp_memLp' hu) φ hφ = 1 ∧
      IsSelfAdjoint
        (weightedCompOp μ (Complex.ofRealCLM ∘ u) (Complex.ofRealCLM.comp_memLp' hu) φ hφ) ∧
      (realMulOp μ u hu).IsSemiSelfAdjoint (compOp μ φ hφ) ∧
      weightedJacobian μ φ u =ᵐ[μ] u ∧
      φ (φ 1) ≠ 1 ∧
      ¬ (∀ᵐ x ∂μ, weightedJacobian μ φ u x ≠ 0 → φ (φ x) = x) := by
  let m0 : MeasurableSpace (Fin 2) := ⊥
  let μ0 : @Measure (Fin 2) m0 :=
    (@Measure.dirac (Fin 2) ⊤ 0).trim (bot_le : m0 ≤ (⊤ : MeasurableSpace (Fin 2)))
  have hμ_univ : μ0 Set.univ = 1 := by
    rw [trim_measurableSet_eq bot_le (@MeasurableSet.univ (Fin 2) m0)]
    simp
  have : @IsFiniteMeasure (Fin 2) m0 μ0 := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  let u : Fin 2 → ℝ := fun _ ↦ 1
  have hu : @MemLp (Fin 2) ℝ m0 _ _ u ∞ μ0 :=
    memLp_top_of_bound (@measurable_const ℝ (Fin 2) _ m0 1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by norm_num [u])
  let φ : Fin 2 → Fin 2 := fun _ ↦ 0
  have hmφ : @Measurable (Fin 2) (Fin 2) m0 m0 φ := @measurable_const (Fin 2) (Fin 2) m0 m0 0
  have hmap_eq : @Measure.map (Fin 2) (Fin 2) m0 m0 φ μ0 = μ0 := by
    refine @Measure.ext (Fin 2) m0 _ _ fun s hs ↦ ?_
    rw [@Measure.map_apply (Fin 2) (Fin 2) m0 m0 μ0 φ hmφ s hs]
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
  have hφ : @HasBoundedCompositionOp (Fin 2) m0 μ0 φ :=
    ⟨hmφ, 1, ENNReal.one_ne_top, by rw [hmap_eq, one_smul]⟩
  have hcomp_one : @compOp (Fin 2) m0 μ0 φ hφ = 1 := by
    ext1 f
    rw [one_apply_eq_self]
    refine Lp.ext_iff.mpr ?_
    have hsm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    obtain ⟨c, hc⟩ := eq_const_of_measurable_bot hsm.measurable
    have hf_const : (f : Fin 2 → ℂ) =ᵐ[μ0] fun _ ↦ c :=
      hc ▸ (Lp.aestronglyMeasurable f).ae_eq_mk
    have hpull : (f : Fin 2 → ℂ) ∘ φ =ᵐ[μ0] fun _ ↦ c :=
      (@HasBoundedCompositionOp.quasiMeasurePreserving (Fin 2) m0 μ0 φ hφ).ae_eq_comp hf_const
    filter_upwards [@coeFn_compOp (Fin 2) m0 μ0 φ hφ f, hpull, hf_const] with x h1 h2 h3
    rw [h1, h2, h3]
  have hmul_one : @realMulOp (Fin 2) m0 μ0 u hu = 1 := by
    ext1 f
    rw [one_apply_eq_self]
    refine Lp.ext_iff.mpr ?_
    filter_upwards [@coeFn_realMulOp (Fin 2) m0 μ0 u hu f] with x hx
    simp [hx, u]
  have hW_one : @weightedCompOp (Fin 2) m0 μ0 (Complex.ofRealCLM ∘ u)
      (Complex.ofRealCLM.comp_memLp' hu) φ hφ = 1 := by
    rw [@weightedCompOp_def (Fin 2) m0, ← @realMulOp_def (Fin 2) m0 μ0 u hu, hmul_one, hcomp_one,
      one_def, id_comp]
  have hsa : IsSelfAdjoint (@weightedCompOp (Fin 2) m0 μ0 (Complex.ofRealCLM ∘ u)
      (Complex.ofRealCLM.comp_memLp' hu) φ hφ) := hW_one ▸ isPositive_one.isSelfAdjoint
  have hsemi : (@realMulOp (Fin 2) m0 μ0 u hu).IsSemiSelfAdjoint
      (@compOp (Fin 2) m0 μ0 φ hφ) := by
    rw [isSemiSelfAdjoint_def, hmul_one, hcomp_one, one_def, id_comp]
    exact isPositive_one.isSelfAdjoint
  have hJ_eq : @weightedJacobian (Fin 2) m0 μ0 φ u =ᵐ[μ0] u :=
    ((@isSemiSelfAdjoint_realMulOp_compOp_iff (Fin 2) m0 μ0 _ u hu
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) φ hφ).mp hsemi).1
  refine ⟨μ0, u, hu, φ, hφ, hμ_univ, hW_one, hsa, hsemi, hJ_eq, by decide, fun hae ↦ ?_⟩
  have h1_ae : ∀ᵐ x ∂μ0, φ (φ x) = x := by
    filter_upwards [hae, hJ_eq] with x hx hJx
    exact hx (by rw [hJx]; exact one_ne_zero)
  obtain ⟨E, hsub, hE_meas, hE0⟩ := exists_measurable_superset_of_null h1_ae
  have h1_mem : (1 : Fin 2) ∈ E := hsub (by decide : ¬ φ (φ 1) = 1)
  rcases MeasurableSpace.measurableSet_bot_iff.mp hE_meas with rfl | rfl
  · exact h1_mem
  · rw [hμ_univ] at hE0
    exact one_ne_zero hE0

end SelfAdjoint

end Papers.arxiv_2508_05042
