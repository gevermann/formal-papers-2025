module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2503_11099.ErrorFunctionApprox
public import Papers.arxiv_2503_11099.ExtensionDistance
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Exact Cell Distributions and Real-RAM Quadratic Interval Solver

Exact discrete `(γ, δ)`-partition coordinate distributions `(exactCoordP, exactCoordQ)` for
one-dimensional Gaussians, exact identification with `tvFunctional` of the `n`-fold independent
product of discretized ratios (`tvFunctional_exactCoord_eq_gdDiscretize`), and the deterministic
Real-RAM solver for quadratic density-ratio preimage interval probabilities (`quadBandProg`,
`approxQuadPairProg`) used in Section 4 (`lem:one-dim` and `lem:error`) of `arXiv:2503.11099v1`
(*Approximating the Total Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming
Feng, and Piyush Srivastava).

## Main declarations

* `ratio_gaussianReal_std_ae`: `N(0, 1)`-almost-everywhere formula
  `ratio (gaussianReal μ v) (gaussianReal 0 1) x = gaussianPDFReal μ v x / gaussianPDFReal 0 1 x`.
* `exactCoordP`, `exactCoordQ`, `isProbDist_exactCoordP`, `isProbDist_exactCoordQ`: exact discrete
  cell distributions `(P_i, Q_i)` on `Fin (2 * gdNumSteps γ δ + 1)` induced by the
  `(γ, δ)`-partition of the univariate Gaussian density ratio.
* `tvFunctional_exactCoord_eq_gdDiscretize`: exact identification between the product total
  variation distance of `(exactCoordP, exactCoordQ)` and `tvFunctional` of the `(γ, δ)`-discretized
  ratios `gdDiscretize`.
* `IsDetCost`, `natPowProg`, `quadBandProg`, `approxQuadPairProg`: deterministic zero-diag Real-RAM
  helpers and quadratic band Gaussian interval probability evaluator with `O(log^2(1 / ε))` cost.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 4 (`sec:alg`, lines 861–991):
  * `lem:one-dim` (lines 861–928): `ratio_gaussianReal_std_ae`, `exactCoordP`, `exactCoordQ`,
    `quadBandProg`, `approxQuadPairProg`.
  * `lem:error` (lines 950–991): `tvFunctional_exactCoord_eq_gdDiscretize`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Exact Cell Distributions and `tvFunctional` Identification -/

section ExactCellDistributions

/-- Exact Radon–Nikodym ratio `ratio (gaussianReal μ v) (gaussianReal 0 1)` agrees almost
everywhere under `gaussianReal 0 1` with the pointwise quotient of Gaussian PDFs. -/
theorem ratio_gaussianReal_std_ae (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ratio (gaussianReal μ v) (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ gaussianPDFReal μ v x / gaussianPDFReal 0 1 x := by
  have hμ_ac : gaussianReal μ v ≪ volume := gaussianReal_absolutelyContinuous μ hv
  have h0_ac : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hrn_div := Measure.rnDeriv_eq_div hμ_ac h0_ac
  have hrn_μ : (gaussianReal μ v).rnDeriv volume =ᵐ[gaussianReal 0 1] gaussianPDF μ v :=
    ae_iff.mpr (h0_ac (ae_iff.mp (rnDeriv_gaussianReal μ v : ∀ᵐ x ∂volume, _)))
  have hrn_0 : (gaussianReal 0 1).rnDeriv volume =ᵐ[gaussianReal 0 1] gaussianPDF 0 1 :=
    ae_iff.mpr (h0_ac (ae_iff.mp (rnDeriv_gaussianReal 0 1 : ∀ᵐ x ∂volume, _)))
  filter_upwards [hrn_div, hrn_μ, hrn_0] with x hx_div hx_μ hx_0
  rw [ratio_apply, hx_div, hx_μ, hx_0, gaussianPDF_def, gaussianPDF_def]
  have hpdf_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg μ v x),
    ENNReal.toReal_ofReal hpdf_pos.le]

/-- Exact discrete probability distribution `P_i` on `Fin (2 * gdNumSteps γ δ + 1)` obtained by
integrating `gaussianReal μ v` over each `(γ, δ)`-partition cell of the density ratio. -/
@[expose] def exactCoordP (μ : ℝ) (v : ℝ≥0) (γ δ : ℝ)
    (c : Fin (2 * gdNumSteps γ δ + 1)) : ℝ :=
  (gaussianReal μ v).real
    {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
      (gdCellOrderEquiv (gdNumSteps γ δ)).symm c}

lemma exactCoordP_apply (μ : ℝ) (v : ℝ≥0) (γ δ : ℝ) (c : Fin (2 * gdNumSteps γ δ + 1)) :
    exactCoordP μ v γ δ c =
      (gaussianReal μ v).real
        {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
          (gdCellOrderEquiv (gdNumSteps γ δ)).symm c} := rfl

/-- Exact discrete probability distribution `Q_i` on `Fin (2 * gdNumSteps γ δ + 1)` obtained by
integrating `gaussianReal 0 1` over each `(γ, δ)`-partition cell of the density ratio. -/
@[expose] def exactCoordQ (μ : ℝ) (v : ℝ≥0) (γ δ : ℝ)
    (c : Fin (2 * gdNumSteps γ δ + 1)) : ℝ :=
  (gaussianReal 0 1).real
    {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
      (gdCellOrderEquiv (gdNumSteps γ δ)).symm c}

lemma exactCoordQ_apply (μ : ℝ) (v : ℝ≥0) (γ δ : ℝ) (c : Fin (2 * gdNumSteps γ δ + 1)) :
    exactCoordQ μ v γ δ c =
      (gaussianReal 0 1).real
        {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
          (gdCellOrderEquiv (gdNumSteps γ δ)).symm c} := rfl

lemma measurable_gaussianRatioFn (μ : ℝ) (v : ℝ≥0) :
    Measurable fun x ↦ gaussianPDFReal μ v x / gaussianPDFReal 0 1 x :=
  (measurable_gaussianPDFReal μ v).div (measurable_gaussianPDFReal 0 1)

lemma measurableSet_exactCellFiber (μ : ℝ) (v : ℝ≥0) {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (c : Fin (2 * gdNumSteps γ δ + 1)) :
    MeasurableSet {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
      (gdCellOrderEquiv (gdNumSteps γ δ)).symm c} :=
  ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp (measurable_gaussianRatioFn μ v))
    (measurableSet_singleton _)

private lemma isProbDist_measure_cell_aux (P : Measure ℝ) [IsProbabilityMeasure P]
    (μ : ℝ) (v : ℝ≥0) {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    IsProbDist fun c : Fin (2 * gdNumSteps γ δ + 1) ↦
      P.real {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
        (gdCellOrderEquiv (gdNumSteps γ δ)).symm c} := by
  let m := gdNumSteps γ δ
  let e := gdCellOrderEquiv m
  let E : Fin (2 * m + 1) → Set ℝ := fun c ↦
    {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) = e.symm c}
  have hE_disj :
      (↑(Finset.univ : Finset (Fin (2 * m + 1))) : Set (Fin (2 * m + 1))).PairwiseDisjoint E :=
    fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne (e.symm.injective (hx₁.symm.trans hx₂))
  have hE_univ : (⋃ c ∈ (Finset.univ : Finset (Fin (2 * m + 1))), E c) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true, E]
    exact ⟨e (gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x)),
      by simp [Set.mem_ofPred_eq]⟩
  refine isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  rw [← measureReal_biUnion_finset (μ := P) hE_disj
    (fun c _ ↦ measurableSet_exactCellFiber μ v hγ₀ hγ₁ hδ₀ c), hE_univ, probReal_univ]

lemma isProbDist_exactCoordP (μ : ℝ) (v : ℝ≥0) {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) : IsProbDist (exactCoordP μ v γ δ) :=
  isProbDist_measure_cell_aux (gaussianReal μ v) μ v hγ₀ hγ₁ hδ₀

lemma isProbDist_exactCoordQ (μ : ℝ) (v : ℝ≥0) {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) : IsProbDist (exactCoordQ μ v γ δ) :=
  isProbDist_measure_cell_aux (gaussianReal 0 1) μ v hγ₀ hγ₁ hδ₀

private lemma setIntegral_gaussianRatioFn_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∫ x in E, gaussianPDFReal μ v x / gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) =
      (gaussianReal μ v).real E := by
  rw [setIntegral_congr_ae hE ((ratio_gaussianReal_std_ae μ hv).mono fun x hx _ ↦ hx.symm)]
  have hdec := measureReal_eq_singularPart_add_setIntegral_ratio
    (gaussianReal μ v) (gaussianReal 0 1) hE
  have hac : gaussianReal μ v ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous μ hv).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  rw [Measure.singularPart_eq_zero_of_ac hac] at hdec
  simpa using hdec.symm

private lemma exactCoordP_div_exactCoordQ_eq_gdCellMean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (c : Fin (2 * gdNumSteps γ δ + 1))
    (hQ_ne : exactCoordQ μ v γ δ c ≠ 0) :
    exactCoordP μ v γ δ c / exactCoordQ μ v γ δ c =
      gdCellMean γ δ (gaussianReal 0 1) (ratio (gaussianReal μ v) (gaussianReal 0 1))
        ((gdCellOrderEquiv (gdNumSteps γ δ)).symm c) := by
  let Q := gaussianReal 0 1
  let R := ratio (gaussianReal μ v) Q
  let discR := gdDiscretize γ δ Q R
  let cell := (gdCellOrderEquiv (gdNumSteps γ δ)).symm c
  let E₁ : Set ℝ := {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) = cell}
  let E₂ : Set ℝ := {x | gdCellIndex γ δ (R x) = cell}
  let F : Set ℝ := {x | gdCellIndex γ δ (discR x) = cell}
  have hR : IsValidRatio Q R := isValidRatio_ratio (gaussianReal μ v) Q
  have hae_E : E₁ =ᵐ[Q] E₂ := by
    filter_upwards [ratio_gaussianReal_std_ae μ hv] with x hx
    change (gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) = cell) ↔
      (gdCellIndex γ δ (R x) = cell)
    dsimp only [R, Q]
    rw [hx]
  have hE₁ : MeasurableSet E₁ := measurableSet_exactCellFiber μ v hγ₀ hγ₁ hδ₀ c
  have hE₂ : MeasurableSet E₂ :=
    ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp hR.measurable) (measurableSet_singleton _)
  have hQ_eq : exactCoordQ μ v γ δ c = Q.real E₂ := by
    rw [exactCoordQ_apply]
    exact measureReal_congr hae_E
  have hP_eq : exactCoordP μ v γ δ c = ∫ x in E₂, R x ∂Q := by
    rw [exactCoordP_apply, ← setIntegral_gaussianRatioFn_eq μ hv hE₁,
      setIntegral_congr_ae hE₁ ((ratio_gaussianReal_std_ae μ hv).mono fun x hx _ ↦ hx.symm)]
    exact setIntegral_congr_set hae_E
  have hm := gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable
  have hdiscR_m : @Measurable ℝ ℝ (gdSigmaAlgebra γ δ R) _ discR := by
    dsimp only [discR]
    rw [gdDiscretize_def]
    exact stronglyMeasurable_condExp.measurable
  have hF_m : MeasurableSet[gdSigmaAlgebra γ δ R] F :=
    ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp hdiscR_m) (t := {cell}) trivial
  have hF_ae : E₂ =ᵐ[Q] F := ae_eq_gdCellIndex_gdDiscretize hγ₀ hγ₁ hδ₀ hR cell
  have hint_E₂ : ∫ x in E₂, discR x ∂Q = ∫ x in E₂, R x ∂Q := by
    rw [setIntegral_congr_set hF_ae,
      show ∫ x in F, discR x ∂Q = ∫ x in F, R x ∂Q from by
        dsimp only [discR]
        rw [gdDiscretize_def]
        exact setIntegral_condExp hm hR.integrable hF_m,
      ← setIntegral_congr_set hF_ae]
  have hae_const : ∀ᵐ x ∂Q.restrict E₂, discR x = gdCellMean γ δ Q R cell := by
    rw [ae_restrict_iff' hE₂]
    filter_upwards [gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀ hR] with x hx hxE
    exact hx.trans (by rw [show gdCellIndex γ δ (R x) = cell from hxE])
  have hint_eval : ∫ x in E₂, discR x ∂Q = Q.real E₂ * gdCellMean γ δ Q R cell := by
    rw [setIntegral_congr_ae hE₂ (by rw [← ae_restrict_iff' hE₂]; exact hae_const),
      setIntegral_const, smul_eq_mul]
  exact (div_eq_iff hQ_ne).mpr (by rw [hP_eq, hQ_eq, mul_comm, ← hint_eval, hint_E₂])

/-- Identification between the product total variation distance of exact discrete cell
distributions `(exactCoordP, exactCoordQ)` and `tvFunctional` of the `n`-fold independent product
of discretized Gaussian ratios `gdDiscretize`. -/
theorem tvFunctional_exactCoord_eq_gdDiscretize {n : ℕ} (μ : Fin n → ℝ)
    {v : Fin n → ℝ≥0} (hv : ∀ i, v i ≠ 0) {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    probTVDist
        (Measure.pi fun i ↦ (isProbDist_exactCoordP (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure)
        (Measure.pi fun i ↦ (isProbDist_exactCoordQ (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure) =
      tvFunctional (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (nFoldIndepProd fun i ↦ gdDiscretize γ δ (gaussianReal 0 1)
          (ratio (gaussianReal (μ i) (v i)) (gaussianReal 0 1))) := by
  let m := gdNumSteps γ δ
  let e := gdCellOrderEquiv m
  let Q₀ : Measure ℝ := gaussianReal 0 1
  let R : Fin n → ℝ → ℝ := fun i ↦ ratio (gaussianReal (μ i) (v i)) Q₀
  let P_d : ∀ i : Fin n, Measure (Fin (2 * m + 1)) :=
    fun i ↦ (isProbDist_exactCoordP (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure
  let Q_d : ∀ i : Fin n, Measure (Fin (2 * m + 1)) :=
    fun i ↦ (isProbDist_exactCoordQ (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure
  let r_d : ∀ i : Fin n, Fin (2 * m + 1) → ℝ := fun i ↦ ratio (P_d i) (Q_d i)
  let discR : ∀ i : Fin n, ℝ → ℝ := fun i ↦ gdDiscretize γ δ Q₀ (R i)
  let idx : ∀ i : Fin n, ℝ → Fin (2 * m + 1) :=
    fun i x ↦ e (gdCellIndex γ δ (gaussianPDFReal (μ i) (v i) x / gaussianPDFReal 0 1 x))
  have hidx_meas : ∀ i, Measurable (idx i) := fun i ↦ (measurable_of_countable _).comp
    ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp (measurable_gaussianRatioFn (μ i) (v i)))
  have hQ_map : ∀ i, Q₀.map (idx i) = Q_d i := fun i ↦ by
    classical
    ext s _
    rw [Measure.map_apply (hidx_meas i) trivial]
    let sf : Finset (Fin (2 * m + 1)) := Finset.univ.filter (· ∈ s)
    have hpre : idx i ⁻¹' s = ⋃ c ∈ sf,
        {x | gdCellIndex γ δ (gaussianPDFReal (μ i) (v i) x /
          gaussianPDFReal 0 1 x) = e.symm c} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq, idx, sf]
      exact ⟨fun hxs ↦ ⟨idx i x, hxs, (e.symm_apply_apply _).symm⟩,
        fun ⟨c, hcs, hxc⟩ ↦ by rw [hxc, e.apply_symm_apply]; exact hcs⟩
    have hdisj : (sf : Set (Fin (2 * m + 1))).PairwiseDisjoint
        fun c ↦ {x | gdCellIndex γ δ (gaussianPDFReal (μ i) (v i) x /
          gaussianPDFReal 0 1 x) = e.symm c} :=
      fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne (e.symm.injective (hx₁.symm.trans hx₂))
    rw [hpre, measure_biUnion_finset hdisj
        (fun c _ ↦ measurableSet_exactCellFiber _ _ hγ₀ hγ₁ hδ₀ c),
      PMF.toMeasure_apply_fintype]
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter (p := (· ∈ s))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [IsProbDist.toPMF_apply, exactCoordQ_apply, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top Q₀ _)]
  have hPi_map :
      (Measure.pi fun _ : Fin n ↦ Q₀).map (fun x i ↦ idx i (x i)) = Measure.pi Q_d := by
    rw [Measure.pi_map_pi (fun i ↦ (hidx_meas i).aemeasurable)]
    congr 1
    funext i
    exact hQ_map i
  have hr_d_eq : ∀ i, (fun c ↦ r_d i c) =ᵐ[Q_d i]
      fun c ↦ gdCellMean γ δ Q₀ (R i) (e.symm c) := fun i ↦ by
    have hP_pos_of_Q_zero : ∀ c, Q_d i {c} = 0 → P_d i {c} = 0 := fun c hQ0 ↦ by
      have hc0 : exactCoordQ (μ i) (v i) γ δ c = 0 := by
        have h' : ENNReal.ofReal (exactCoordQ (μ i) (v i) γ δ c) = 0 := by
          simpa [Q_d, PMF.toMeasure_apply_singleton, IsProbDist.toPMF_apply] using hQ0
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp h') measureReal_nonneg
      have hc0' : Q₀ {x | gdCellIndex γ δ (gaussianPDFReal (μ i) (v i) x /
          gaussianPDFReal 0 1 x) = e.symm c} = 0 := by
        rw [exactCoordQ_apply, Measure.real] at hc0
        exact ((ENNReal.toReal_eq_zero_iff _).mp hc0).resolve_right (measure_ne_top Q₀ _)
      have hp0 : exactCoordP (μ i) (v i) γ δ c = 0 := by
        rw [exactCoordP_apply, Measure.real, (gaussianReal_absolutelyContinuous (μ i) (hv i)).trans
          (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hc0', ENNReal.toReal_zero]
      change (isProbDist_exactCoordP (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure {c} = 0
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), IsProbDist.toPMF_apply,
        hp0, ENNReal.ofReal_zero]
    have hP_ac : P_d i ≪ Q_d i := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ by
      rw [PMF.toMeasure_apply_fintype] at hQs ⊢
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hcs : c ∈ s
      · have hQc0 : Q_d i {c} = 0 := by
          have hle : Q_d i {c} ≤ ∑ x : Fin (2 * m + 1),
              s.indicator ((isProbDist_exactCoordQ (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF) x := by
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
            simpa [hcs] using Finset.single_le_sum (f := fun x ↦ s.indicator
              ((isProbDist_exactCoordQ (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF) x)
              (fun _ _ ↦ bot_le) (Finset.mem_univ c)
          exact le_antisymm (hle.trans_eq hQs) bot_le
        have hPc0 := hP_pos_of_Q_zero c hQc0
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)] at hPc0
        simp [hcs, hPc0]
      · simp [hcs]
    have hc_sing := Measure.rnDeriv_add_singularPart (P_d i) (Q_d i)
    rw [Measure.singularPart_eq_zero_of_ac hP_ac, add_zero] at hc_sing
    change ∀ᵐ c ∂(Q_d i), r_d i c = gdCellMean γ δ Q₀ (R i) (e.symm c)
    rw [ae_iff]
    have hnull_set : Q_d i {c | Q_d i {c} = 0} = 0 := by
      let nf : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun c ↦ Q_d i {c} = 0
      rw [show {c | Q_d i {c} = 0} = ⋃ c ∈ nf, ({c} : Set _) by ext; simp [nf],
        measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun _ _ ↦ measurableSet_singleton _)]
      exact Finset.sum_eq_zero fun c hc ↦ (Finset.mem_filter.mp hc).2
    refine measure_mono_null (fun c hc_ne ↦ show c ∈ {c | Q_d i {c} = 0} by
      by_contra hQ_ne0
      apply hc_ne
      have hmeas_c := congrArg (fun ν : Measure (Fin (2 * m + 1)) ↦ ν {c}) hc_sing.symm
      rw [withDensity_apply _ (measurableSet_singleton c), lintegral_singleton] at hmeas_c
      have hPc : ((P_d i) {c}).toReal = exactCoordP (μ i) (v i) γ δ c := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), IsProbDist.toPMF_apply,
          ENNReal.toReal_ofReal ((isProbDist_exactCoordP (μ i) (v i) hγ₀ hγ₁ hδ₀).nonneg c)]
      have hQc : ((Q_d i) {c}).toReal = exactCoordQ (μ i) (v i) γ δ c := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), IsProbDist.toPMF_apply,
          ENNReal.toReal_ofReal ((isProbDist_exactCoordQ (μ i) (v i) hγ₀ hγ₁ hδ₀).nonneg c)]
      have hr := congrArg ENNReal.toReal hmeas_c
      rw [hPc, ENNReal.toReal_mul, hQc] at hr
      have hQc_pos : exactCoordQ (μ i) (v i) γ δ c ≠ 0 := fun h0 ↦ hQ_ne0 <|
        ((ENNReal.toReal_eq_zero_iff _).mp (hQc.trans h0)).resolve_right (measure_ne_top _ _)
      dsimp only [r_d]
      rw [ratio_apply, eq_div_of_mul_eq hQc_pos hr.symm]
      exact exactCoordP_div_exactCoordQ_eq_gdCellMean (μ i) (hv i) hγ₀ hγ₁ hδ₀ c hQc_pos)
      hnull_set
  have hpi_congr : nFoldIndepProd r_d =ᵐ[Measure.pi Q_d]
      nFoldIndepProd fun i c ↦ gdCellMean γ δ Q₀ (R i) (e.symm c) := by
    have hae : ∀ i, ∀ᵐ x ∂Measure.pi Q_d,
        r_d i (x i) = gdCellMean γ δ Q₀ (R i) (e.symm (x i)) := fun i ↦
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_eval (μ := Q_d) i) (hr_d_eq i)
    rw [← ae_all_iff] at hae
    filter_upwards [hae] with x hx
    simp only [nFoldIndepProd_apply]
    exact Finset.prod_congr rfl fun i _ ↦ hx i
  have hdisc_ae : nFoldIndepProd discR =ᵐ[Measure.pi fun _ : Fin n ↦ Q₀] fun x ↦
      nFoldIndepProd (fun i c ↦ gdCellMean γ δ Q₀ (R i) (e.symm c)) (fun i ↦ idx i (x i)) := by
    have hae : ∀ i, ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ Q₀),
        discR i (z i) = gdCellMean γ δ Q₀ (R i) (e.symm (idx i (z i))) := fun i ↦ by
      have hcoord : discR i =ᵐ[Q₀] fun x ↦ gdCellMean γ δ Q₀ (R i) (e.symm (idx i x)) := by
        filter_upwards [gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀
          (isValidRatio_ratio (gaussianReal (μ i) (v i)) Q₀),
          ratio_gaussianReal_std_ae (μ i) (hv i)] with x hgd hrat
        change gdDiscretize γ δ Q₀ (R i) x = _
        rw [hgd]
        dsimp only [idx, R]
        rw [e.symm_apply_apply, hrat]
      exact QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ Q₀) i) hcoord
    rw [← ae_all_iff] at hae
    filter_upwards [hae] with z hz
    simp only [nFoldIndepProd_apply]
    exact Finset.prod_congr rfl fun i _ ↦ hz i
  have h_eval_meas : Measurable fun (y : Fin n → Fin (2 * m + 1)) ↦
      nFoldIndepProd (fun i c ↦ gdCellMean γ δ Q₀ (R i) (e.symm c)) y :=
    measurable_nFoldIndepProd fun _ ↦ measurable_of_countable _
  have h_idx_meas : Measurable fun (x : Fin n → ℝ) (i : Fin n) ↦ idx i (x i) :=
    Measurable.of_eval fun i ↦ (hidx_meas i).comp (measurable_pi_apply i)
  rw [probTVDist_pi_eq_tvFunctional_nFoldIndepProd]
  change tvFunctional (Measure.pi Q_d) (nFoldIndepProd r_d) = _
  rw [tvFunctional_congr_ae hpi_congr, tvFunctional_congr_ae hdisc_ae]
  symm
  refine tvFunctional_eq_of_map_eq (h_eval_meas.comp h_idx_meas) h_eval_meas ?_
  change (Measure.pi fun _ : Fin n ↦ Q₀).map
    ((nFoldIndepProd fun i c ↦ gdCellMean γ δ Q₀ (R i) (e.symm c)) ∘ fun x i ↦ idx i (x i)) = _
  rw [← Measure.map_map h_eval_meas h_idx_meas, hPi_map]

end ExactCellDistributions

/-! ### 2. Deterministic Real-RAM Helpers, Power Solver, and Quadratic Interval Solver -/

section QuadraticIntervalSolver

lemma bind_op1 {α β : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α)
    (f : α → RealRAMProg β) :
    (RealRAMProg.op1 o x k).bind f = .op1 o x fun r ↦ (k r).bind f := rfl

lemma bind_op2 {α β : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α)
    (f : α → RealRAMProg β) :
    (RealRAMProg.op2 o x y k).bind f = .op2 o x y fun r ↦ (k r).bind f := rfl

lemma map_eq_bind {α β : Type*} (g : α → β) (p : RealRAMProg α) :
    p.map g = p.bind fun a ↦ .pure (g a) := rfl

lemma ac_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).arithCost = 1 + (k (evalUnaryOp o x)).arithCost := rfl

lemma ac_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).arithCost = 1 + (k (evalBinaryOp o x y)).arithCost := rfl

lemma dg_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).diagSizes = (k (evalUnaryOp o x)).diagSizes := rfl

lemma dg_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).diagSizes = (k (evalBinaryOp o x y)).diagSizes := rfl

lemma rd_op1 {α : Type*} (o : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op1 o x k).runDet = (k (evalUnaryOp o x)).runDet := rfl

lemma rd_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).runDet = (k (evalBinaryOp o x y)).runDet := rfl

lemma evU_neg (x : ℝ) : evalUnaryOp .neg x = -x := rfl
lemma evU_abs (x : ℝ) : evalUnaryOp .abs x = |x| := rfl
lemma evU_sqrt (x : ℝ) : evalUnaryOp .sqrt x = √x := rfl
lemma evU_log (x : ℝ) : evalUnaryOp .log x = Real.log x := rfl
lemma evU_ceil (x : ℝ) : evalUnaryOp .ceil x = (Int.ceil x : ℝ) := rfl
lemma evB_add (x y : ℝ) : evalBinaryOp .add x y = x + y := rfl
lemma evB_sub (x y : ℝ) : evalBinaryOp .sub x y = x - y := rfl
lemma evB_mul (x y : ℝ) : evalBinaryOp .mul x y = x * y := rfl
lemma evB_div (x y : ℝ) : evalBinaryOp .div x y = x / y := rfl
lemma evB_min (x y : ℝ) : evalBinaryOp .min x y = min x y := rfl
lemma evB_max (x y : ℝ) : evalBinaryOp .max x y = max x y := rfl
lemma evB_lt (x y : ℝ) : evalBinaryOp .lt x y = if x < y then 1 else 0 := rfl
lemma evB_le (x y : ℝ) : evalBinaryOp .le x y = if x ≤ y then 1 else 0 := rfl

/-- Deterministic zero-diagonalization Real-RAM program with worst-case `arithCost ≤ C`. -/
def IsDetCost {α : Type*} (C : ℕ) (p : RealRAMProg α) : Prop :=
  p.IsDeterministic ∧ p.diagSizes = [] ∧ p.arithCost ≤ C

lemma isDetCost_iff {α : Type*} (C : ℕ) (p : RealRAMProg α) :
    IsDetCost C p ↔ p.IsDeterministic ∧ p.diagSizes = [] ∧ p.arithCost ≤ C := Iff.rfl

lemma isDetCost_mk {α : Type*} {C : ℕ} {p : RealRAMProg α} (h1 : p.IsDeterministic)
    (h2 : p.diagSizes = []) (h3 : p.arithCost ≤ C) : IsDetCost C p := ⟨h1, h2, h3⟩

lemma IsDetCost.isDeterministic {α : Type*} {C : ℕ} {p : RealRAMProg α} (hp : IsDetCost C p) :
    p.IsDeterministic := hp.1

lemma IsDetCost.diagSizes_eq {α : Type*} {C : ℕ} {p : RealRAMProg α} (hp : IsDetCost C p) :
    p.diagSizes = [] := hp.2.1

lemma IsDetCost.arithCost_le {α : Type*} {C : ℕ} {p : RealRAMProg α} (hp : IsDetCost C p) :
    p.arithCost ≤ C := hp.2.2

lemma isDetCost_pure {α : Type*} (a : α) : IsDetCost 0 (.pure a) := ⟨trivial, rfl, le_rfl⟩

lemma IsDetCost.mono {α : Type*} {C₁ C₂ : ℕ} {p : RealRAMProg α}
    (hp : IsDetCost C₁ p) (h : C₁ ≤ C₂) : IsDetCost C₂ p := ⟨hp.1, hp.2.1, hp.2.2.trans h⟩

lemma IsDetCost.bind {α β : Type*} {C₁ C₂ : ℕ} {p : RealRAMProg α}
    {f : α → RealRAMProg β} (hp : IsDetCost C₁ p) (hf : IsDetCost C₂ (f p.runDet)) :
    IsDetCost (C₁ + C₂) (p.bind f) := by
  induction p generalizing C₁ with
  | pure _ => exact ⟨hf.1, hf.2.1, Nat.le_add_left_of_le hf.2.2⟩
  | op1 o x k ih =>
      obtain ⟨h1, hdg, h2⟩ := ih (evalUnaryOp o x) ⟨hp.1, hp.2.1, le_rfl⟩ hf
      have hhp := hp.2.2
      rw [ac_op1] at hhp
      rw [bind_op1]
      exact ⟨h1, hdg, by rw [ac_op1]; omega⟩
  | op2 o x y k ih =>
      obtain ⟨h1, hdg, h2⟩ := ih (evalBinaryOp o x y) ⟨hp.1, hp.2.1, le_rfl⟩ hf
      have hhp := hp.2.2
      rw [ac_op2] at hhp
      rw [bind_op2]
      exact ⟨h1, hdg, by rw [ac_op2]; omega⟩
  | diag _ _ _ => exact False.elim (List.cons_ne_nil _ _ hp.2.1)
  | bernoulli _ _ _ => exact False.elim hp.1

lemma IsDetCost.map {α β : Type*} {C : ℕ} {p : RealRAMProg α}
    (hp : IsDetCost C p) (g : α → β) : IsDetCost C (p.map g) := by
  rw [map_eq_bind]
  simpa using hp.bind (f := fun a ↦ .pure (g a)) (isDetCost_pure (g p.runDet))

lemma isDetCost_op1 {α : Type*} {C : ℕ} (op : UnaryOp) (x : ℝ) {k : ℝ → RealRAMProg α}
    (hk : IsDetCost C (k (evalUnaryOp op x))) : IsDetCost (C + 1) (.op1 op x k) :=
  ⟨hk.1, hk.2.1, by rw [ac_op1]; have := hk.2.2; omega⟩

lemma isDetCost_op2 {α : Type*} {C : ℕ} (op : BinaryOp) (x y : ℝ) {k : ℝ → RealRAMProg α}
    (hk : IsDetCost C (k (evalBinaryOp op x y))) : IsDetCost (C + 1) (.op2 op x y k) :=
  ⟨hk.1, hk.2.1, by rw [ac_op2]; have := hk.2.2; omega⟩

lemma isDetCost_ite {α : Type*} {C : ℕ} (c : Prop) [Decidable c]
    {t e : RealRAMProg α} (ht : c → IsDetCost C t) (he : ¬c → IsDetCost C e) :
    IsDetCost C (if c then t else e) := by
  by_cases h : c <;> simp [h, ht, he]

lemma runDet_map {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic) (g : α → β) :
    (p.map g).runDet = g p.runDet := RealRAMProg.runDet_bind hp fun a ↦ .pure (g a)

lemma int_ceil_toNat_eq_nat_ceil (x : ℝ) : (Int.ceil x).toNat = Nat.ceil x := by
  by_cases hx : 0 ≤ x
  · have hce : Int.ceil x = (Nat.ceil x : ℤ) := Int.ceil_eq_iff.mpr
      ⟨by exact_mod_cast sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hx),
       by exact_mod_cast Nat.le_ceil x⟩
    rw [hce, Int.toNat_natCast]
  · have hx0 : x ≤ 0 := (not_le.mp hx).le
    rw [Nat.ceil_eq_zero.mpr hx0,
      Int.toNat_of_nonpos (Int.ceil_le.mpr (by exact_mod_cast hx0))]

/-- Exponentiation by squaring `x^k` in `RealRAMProg` (`O(log₂ k)` ops). -/
def natPowProg : ℝ → ℕ → RealRAMProg ℝ
  | _, 0 => .pure 1
  | x, 1 => .pure x
  | x, k + 2 =>
      let m := k + 2
      .op2 .mul x x fun x2 ↦ (natPowProg x2 (m / 2)).bind fun p ↦
        if m % 2 = 0 then .pure p else .op2 .mul x p .pure
termination_by _ k => k

lemma natPowProg_spec (x : ℝ) (k : ℕ) :
    IsDetCost (2 * (Nat.log2 k + 1)) (natPowProg x k) ∧ (natPowProg x k).runDet = x ^ k := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
      rcases k with _ | _ | m
      · have hc0 : IsDetCost (2 * (Nat.log2 0 + 1)) (natPowProg x 0) := by
          simp only [natPowProg]
          exact (isDetCost_pure 1).mono (Nat.zero_le _)
        exact ⟨hc0, by simp [natPowProg]⟩
      · have hc1 : IsDetCost (2 * (Nat.log2 1 + 1)) (natPowProg x 1) := by
          simp only [natPowProg]
          exact (isDetCost_pure x).mono (Nat.zero_le _)
        exact ⟨hc1, by simp [natPowProg]⟩
      · have hdiv_lt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨hc, hr⟩ := ih ((m + 2) / 2) hdiv_lt (x * x)
        have hlog : Nat.log2 ((m + 2) / 2) + 1 = Nat.log2 (m + 2) := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          exact (Nat.log_of_one_lt_of_le (by decide) (by omega)).symm
        have hc' : IsDetCost (2 * Nat.log2 (m + 2)) (natPowProg (x * x) ((m + 2) / 2)) :=
          hc.mono (by rw [hlog])
        have htail : IsDetCost (2 * Nat.log2 (m + 2) + 1)
            ((natPowProg (x * x) ((m + 2) / 2)).bind fun p ↦
              if (m + 2) % 2 = 0 then .pure p else .op2 .mul x p .pure) :=
          hc'.bind (isDetCost_ite ((m + 2) % 2 = 0)
            (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le 1))
            (fun _ ↦ isDetCost_op2 .mul _ _ (isDetCost_pure _)))
        have hfull : IsDetCost (2 * (Nat.log2 (m + 2) + 1)) (natPowProg x (m + 2)) := by
          have hstep := isDetCost_op2 .mul x x
            (k := fun x2 ↦ (natPowProg x2 ((m + 2) / 2)).bind fun p ↦
              if (m + 2) % 2 = 0 then .pure p else .op2 .mul x p .pure) htail
          rw [show (2 * Nat.log2 (m + 2) + 1) + 1 = 2 * (Nat.log2 (m + 2) + 1) by omega] at hstep
          simpa only [natPowProg] using hstep
        refine ⟨hfull, ?_⟩
        rw [natPowProg]
        rw [rd_op2, evB_mul, RealRAMProg.runDet_bind hc.isDeterministic, hr]
        have hdiv_eq : m + 2 = 2 * ((m + 2) / 2) + (m + 2) % 2 := (Nat.div_add_mod _ 2).symm
        by_cases hmod : (m + 2) % 2 = 0
        · simp only [hmod, ↓reduceIte, RealRAMProg.runDet_pure]
          rw [show x * x = x ^ 2 by ring, ← pow_mul]
          conv_rhs => rw [hdiv_eq, hmod, add_zero]
        · have hmod1 : (m + 2) % 2 = 1 := by omega
          simp only [hmod, ↓reduceIte, rd_op2, evB_mul, RealRAMProg.runDet_pure]
          rw [show x * x = x ^ 2 by ring, ← pow_mul, ← pow_succ']
          conv_rhs => rw [hdiv_eq, hmod1]

lemma gaussianPDFReal_div_std_eq (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (z : ℝ) :
    gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = (1 / √(v : ℝ)) *
      Real.exp (((1 - 1 / (v : ℝ)) / 2) * z ^ 2 +
        (μ / (v : ℝ)) * z + (-μ ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
  rw [show (2 : ℝ) * Real.pi * (v : ℝ) = (2 * Real.pi) * (v : ℝ) by ring,
    Real.sqrt_mul (by positivity), mul_inv,
    div_eq_mul_inv ((√(2 * Real.pi))⁻¹ * (√(v : ℝ))⁻¹ * _),
    mul_inv, inv_inv, ← Real.exp_neg]
  have hpi : (√(2 * Real.pi))⁻¹ * √(2 * Real.pi) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (√(2 * Real.pi))⁻¹ * (√(v : ℝ))⁻¹ *
        Real.exp (-(z - μ) ^ 2 / (2 * (v : ℝ))) *
          (√(2 * Real.pi) * Real.exp (-(-z ^ 2 / 2)))
      = ((√(2 * Real.pi))⁻¹ * √(2 * Real.pi)) * (√(v : ℝ))⁻¹ *
          (Real.exp (-(z - μ) ^ 2 / (2 * (v : ℝ))) * Real.exp (-(-z ^ 2 / 2))) := by ring
    _ = (1 / √(v : ℝ)) * Real.exp (((1 - 1 / (v : ℝ)) / 2) * z ^ 2 +
          (μ / (v : ℝ)) * z + (-μ ^ 2 / (2 * (v : ℝ)))) := by
        rw [hpi, one_mul, one_div, ← Real.exp_add]
        congr 2
        field_simp [hv_pos.ne']
        ring

private lemma gaussianReal_singleton_eq_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    (gaussianReal μ v).real ({r} : Set ℝ) = 0 := by
  rw [← Set.Icc_self r, gaussianReal_Icc_eq_erf μ hv le_rfl, sub_self, zero_div]

lemma measureReal_symmDiff_zero_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h1 : P.real (A \ B) = 0) (h2 : P.real (B \ A) = 0) : P.real A = P.real B := by
  have hd1 : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  have hd2 : Disjoint (B ∩ A) (B \ A) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  have hAB : P.real A = P.real (A ∩ B) + P.real (A \ B) := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      ← measure_union hd1 (hA.diff hB), Set.inter_union_sdiff]
  have hBA : P.real B = P.real (A ∩ B) + P.real (B \ A) := by
    simp only [Measure.real]
    rw [Set.inter_comm A B, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      ← measure_union hd2 (hB.diff hA), Set.inter_union_sdiff]
  linarith

private lemma gaussianReal_eq_union_two_Icc {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) {S : Set ℝ}
    (hS : MeasurableSet S) {a₁ b₁ a₂ b₂ : EReal} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hdisj : ∀ z : ℝ,
      ¬(a₁ ≤ (z : EReal) ∧ (z : EReal) ≤ b₁ ∧ a₂ ≤ (z : EReal) ∧ (z : EReal) ≤ b₂))
    (hdiff₁ : ∀ z ∈ S \ ((Real.toEReal ⁻¹' Set.Icc a₁ b₁) ∪
      (Real.toEReal ⁻¹' Set.Icc a₂ b₂)), False)
    (hdiff₂ : ∀ z ∈ ((Real.toEReal ⁻¹' Set.Icc a₁ b₁) ∪
      (Real.toEReal ⁻¹' Set.Icc a₂ b₂)) \ S, False) :
    (gaussianReal μ v).real S =
      gaussianIntervalProb μ v a₁ b₁ + gaussianIntervalProb μ v a₂ b₂ := by
  let I₁ := Real.toEReal ⁻¹' Set.Icc a₁ b₁
  let I₂ := Real.toEReal ⁻¹' Set.Icc a₂ b₂
  have hm₁ : MeasurableSet I₁ := measurableSet_Icc.preimage continuous_coe_real_ereal.measurable
  have hm₂ : MeasurableSet I₂ := measurableSet_Icc.preimage continuous_coe_real_ereal.measurable
  have hnull1 : (gaussianReal μ v).real (S \ (I₁ ∪ I₂)) = 0 := by
    rw [Set.eq_empty_of_forall_notMem hdiff₁, measureReal_empty]
  have hnull2 : (gaussianReal μ v).real ((I₁ ∪ I₂) \ S) = 0 := by
    rw [Set.eq_empty_of_forall_notMem hdiff₂, measureReal_empty]
  have hdj : Disjoint I₁ I₂ :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ hdisj z ⟨hz1.1, hz1.2, hz2.1, hz2.2⟩
  rw [measureReal_symmDiff_zero_iff (gaussianReal μ v) hS (hm₁.union hm₂) hnull1 hnull2,
    measureReal_union hdj hm₂ (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _),
    gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' h1,
    gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' h2]

private lemma quadBand_roots_le (A B C L : ℝ) (hA : 0 < A) (hdisc : 0 ≤ B ^ 2 - 4 * A * (C - L)) :
    let r₁ := (-B - √(B ^ 2 - 4 * A * (C - L))) / (2 * A)
    let r₂ := (-B + √(B ^ 2 - 4 * A * (C - L))) / (2 * A)
    r₁ ≤ r₂ ∧ ∀ z : ℝ,
      ((A * z ^ 2 + B * z + C ≥ L ↔ z ≤ r₁ ∨ r₂ ≤ z) ∧
       (A * z ^ 2 + B * z + C ≤ L ↔ r₁ ≤ z ∧ z ≤ r₂)) := by
  intro r₁ r₂
  have hsqrt : 0 ≤ √(B ^ 2 - 4 * A * (C - L)) := Real.sqrt_nonneg _
  have hle : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) (by linarith)
  refine ⟨hle, fun z ↦ ?_⟩
  have hfac : A * z ^ 2 + B * z + C - L = A * ((z - r₁) * (z - r₂)) := by
    set d := B ^ 2 - 4 * A * (C - L)
    calc A * z ^ 2 + B * z + C - L
        = A * ((z + B / (2 * A)) ^ 2 - d / (4 * A ^ 2)) := by
            dsimp only [d]; field_simp [hA.ne']; ring
      _ = A * ((z + B / (2 * A)) ^ 2 - (√d) ^ 2 / (4 * A ^ 2)) := by
            rw [Real.sq_sqrt hdisc]
      _ = A * ((z - r₁) * (z - r₂)) := by
            dsimp only [r₁, r₂, d]; field_simp [hA.ne']; ring
  have h_pos_nn : 0 ≤ A * ((z - r₁) * (z - r₂)) ↔ 0 ≤ (z - r₁) * (z - r₂) :=
    ⟨fun h ↦ nonneg_of_mul_nonneg_right h hA, fun h ↦ mul_nonneg hA.le h⟩
  have h_pos_np : A * ((z - r₁) * (z - r₂)) ≤ 0 ↔ (z - r₁) * (z - r₂) ≤ 0 :=
    ⟨fun h ↦ nonpos_of_mul_nonpos_right h hA, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hA.le h⟩
  constructor
  · rw [ge_iff_le, ← sub_nonneg, hfac, h_pos_nn]
    exact ⟨fun hz ↦ by
        rcases mul_nonneg_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (sub_nonneg.mp h2)
        · exact Or.inl (sub_nonpos.mp h1),
      fun h ↦ h.elim
        (fun h1 ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1)
          (sub_nonpos.mpr (h1.trans hle)))
        (fun h2 ↦ mul_nonneg (sub_nonneg.mpr (hle.trans h2)) (sub_nonneg.mpr h2))⟩
  · rw [← sub_nonpos, hfac, h_pos_np]
    exact ⟨fun hz ↦ by
        rcases mul_nonpos_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨sub_nonneg.mp h1, sub_nonpos.mp h2⟩
        · exact ⟨by linarith [sub_nonpos.mp h1, sub_nonneg.mp h2],
            by linarith [sub_nonpos.mp h1, sub_nonneg.mp h2]⟩,
      fun ⟨h1, h2⟩ ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)⟩

private lemma quadUpperSolve_roots (A B C U : ℝ) (hA : 0 < A) :
    (B ^ 2 - 4 * A * (C - U) < 0 → ∀ z : ℝ, ¬(A * z ^ 2 + B * z + C ≤ U)) ∧
    (0 ≤ B ^ 2 - 4 * A * (C - U) →
      let r₁ := (-B - √(B ^ 2 - 4 * A * (C - U))) / (2 * A)
      let r₂ := (-B + √(B ^ 2 - 4 * A * (C - U))) / (2 * A)
      r₁ ≤ r₂ ∧ ∀ z : ℝ, A * z ^ 2 + B * z + C ≤ U ↔ r₁ ≤ z ∧ z ≤ r₂) := by
  refine ⟨fun hd z hle ↦ ?_, fun hd ↦ (quadBand_roots_le A B C U hA hd).imp id (fun h z ↦ (h z).2)⟩
  set d := B ^ 2 - 4 * A * (C - U)
  have hcomp : A * z ^ 2 + B * z + C - U = A * (z + B / (2 * A)) ^ 2 + (-d) / (4 * A) := by
    dsimp only [d]; field_simp [hA.ne']; ring
  have hsq : 0 ≤ A * (z + B / (2 * A)) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
  have hd_pos : 0 < (-d) / (4 * A) := div_pos (neg_pos.mpr hd) (by linarith)
  linarith

/-- Union of at most two extended-real closed intervals representing
`{z | L ≤ A z^2 + B z + C ≤ U}`. -/
structure QuadIntervalPair where
  /-- Whether the first closed interval `[a1, b1]` is present. -/
  has1 : Bool
  /-- Left endpoint of the first interval. -/
  a1 : EReal
  /-- Right endpoint of the first interval. -/
  b1 : EReal
  /-- Whether the second closed interval `[a2, b2]` is present. -/
  has2 : Bool
  /-- Left endpoint of the second interval. -/
  a2 : EReal
  /-- Right endpoint of the second interval. -/
  b2 : EReal

private def emptyQuadPair : QuadIntervalPair := ⟨false, ⊥, ⊥, false, ⊥, ⊥⟩
private def singleQuadPair (a b : EReal) : QuadIntervalPair := ⟨true, a, b, false, ⊥, ⊥⟩
private def twoQuadPair (a1 b1 a2 b2 : EReal) : QuadIntervalPair := ⟨true, a1, b1, true, a2, b2⟩

/-- Well-orderedness invariant for each active interval in a `QuadIntervalPair`. -/
def quadPairOrdered (q : QuadIntervalPair) : Prop :=
  (q.has1 = true → q.a1 ≤ q.b1) ∧ (q.has2 = true → q.a2 ≤ q.b2)

/-- Exact univariate Gaussian probability `(gaussianReal μ v).real` over a `QuadIntervalPair`. -/
def pairEval (μ : ℝ) (v : ℝ≥0) (q : QuadIntervalPair) : ℝ :=
  (if q.has1 then gaussianIntervalProb μ v q.a1 q.b1 else 0) +
    (if q.has2 then gaussianIntervalProb μ v q.a2 q.b2 else 0)

private lemma quadPairOrdered_empty : quadPairOrdered emptyQuadPair :=
  ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true⟩

private lemma quadPairOrdered_single {a b : EReal} (h : a ≤ b) :
    quadPairOrdered (singleQuadPair a b) :=
  ⟨fun _ ↦ h, fun h2 ↦ absurd h2 Bool.false_ne_true⟩

private lemma quadPairOrdered_two {a₁ b₁ a₂ b₂ : EReal} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    quadPairOrdered (twoQuadPair a₁ b₁ a₂ b₂) :=
  ⟨fun _ ↦ h₁, fun _ ↦ h₂⟩

private lemma pairEval_empty (μ : ℝ) (v : ℝ≥0) : pairEval μ v emptyQuadPair = 0 := by
  simp [pairEval, emptyQuadPair]

private lemma pairEval_single (μ : ℝ) (v : ℝ≥0) (a b : EReal) :
    pairEval μ v (singleQuadPair a b) = gaussianIntervalProb μ v a b := by
  simp [pairEval, singleQuadPair]

private lemma pairEval_two (μ : ℝ) (v : ℝ≥0) (a₁ b₁ a₂ b₂ : EReal) :
    pairEval μ v (twoQuadPair a₁ b₁ a₂ b₂) =
      gaussianIntervalProb μ v a₁ b₁ + gaussianIntervalProb μ v a₂ b₂ := by
  simp [pairEval, twoQuadPair]

private def quadLowerProg (A B C L : ℝ) : RealRAMProg (Bool × ℝ × ℝ) :=
  .op2 .mul B B fun B2 ↦ .op2 .sub C L fun CL ↦ .op2 .mul 4 A fun fA ↦
    .op2 .mul fA CL fun fACL ↦ .op2 .sub B2 fACL fun d ↦ .op2 .lt d 0 fun isNeg ↦
      if isNeg = 1 then .pure (false, 0, 0)
      else .op1 .sqrt d fun sd ↦ .op1 .neg B fun nB ↦ .op2 .mul 2 A fun tA ↦
        .op2 .sub nB sd fun num1 ↦ .op2 .add nB sd fun num2 ↦
          .op2 .div num1 tA fun r1 ↦ .op2 .div num2 tA fun r2 ↦ .pure (true, r1, r2)

private lemma quadLowerProg_spec (A B C L : ℝ) :
    IsDetCost 13 (quadLowerProg A B C L) ∧
      (quadLowerProg A B C L).runDet =
        let d := B ^ 2 - 4 * A * (C - L)
        if d < 0 then (false, 0, 0) else (true, (-B - √d) / (2 * A), (-B + √d) / (2 * A)) := by
  have hc : IsDetCost 13 (quadLowerProg A B C L) :=
    isDetCost_op2 .mul _ _ <| isDetCost_op2 .sub _ _ <| isDetCost_op2 .mul _ _ <|
    isDetCost_op2 .mul _ _ <| isDetCost_op2 .sub _ _ <| isDetCost_op2 .lt _ _ <|
    isDetCost_ite _ (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le _)) fun _ ↦
      isDetCost_op1 .sqrt _ <| isDetCost_op1 .neg _ <| isDetCost_op2 .mul _ _ <|
      isDetCost_op2 .sub _ _ <| isDetCost_op2 .add _ _ <| isDetCost_op2 .div _ _ <|
      isDetCost_op2 .div _ _ (isDetCost_pure _)
  refine ⟨hc, ?_⟩
  dsimp only [quadLowerProg]
  rw [rd_op2, evB_mul, rd_op2, evB_sub, rd_op2, evB_mul, rd_op2, evB_mul, rd_op2, evB_sub,
    rd_op2, evB_lt]
  set d := B ^ 2 - 4 * A * (C - L)
  have hd : B * B - 4 * A * (C - L) = d := by dsimp [d]; ring
  rw [hd]
  by_cases h : d < 0
  · simp [h]
  · simp [h, rd_op1, evU_sqrt, evU_neg, rd_op2, evB_mul, evB_sub, evB_add, evB_div]

private def quadBandPosProg (A B C : ℝ) (lo? hi? : Option ℝ) : RealRAMProg QuadIntervalPair :=
  match lo?, hi? with
  | none, none => .pure (singleQuadPair ⊥ ⊤)
  | some L, none => (quadLowerProg A B C L).map fun ⟨hasR, r1, r2⟩ ↦
      if hasR then twoQuadPair ⊥ (r1 : EReal) (r2 : EReal) ⊤ else singleQuadPair ⊥ ⊤
  | none, some U => (quadLowerProg A B C U).map fun ⟨hasR, r1, r2⟩ ↦
      if hasR then singleQuadPair (r1 : EReal) (r2 : EReal) else emptyQuadPair
  | some L, some U => .op2 .lt U L fun emp ↦ if emp = 1 then .pure emptyQuadPair
      else (quadLowerProg A B C U).bind fun ⟨hasU, u1, u2⟩ ↦
        if hasU = false then .pure emptyQuadPair
        else (quadLowerProg A B C L).map fun ⟨hasL, l1, l2⟩ ↦
          if hasL = false then singleQuadPair (u1 : EReal) (u2 : EReal)
          else twoQuadPair (u1 : EReal) (l1 : EReal) (l2 : EReal) (u2 : EReal)

private def quadBandPosVal (A B C : ℝ) (lo? hi? : Option ℝ) : QuadIntervalPair :=
  match lo?, hi? with
  | none, none => singleQuadPair ⊥ ⊤
  | some L, none =>
      let d := B ^ 2 - 4 * A * (C - L)
      if d < 0 then singleQuadPair ⊥ ⊤
      else twoQuadPair ⊥ (((-B - √d) / (2 * A) : ℝ) : EReal) (((-B + √d) / (2 * A) : ℝ) : EReal) ⊤
  | none, some U =>
      let d := B ^ 2 - 4 * A * (C - U)
      if d < 0 then emptyQuadPair
      else singleQuadPair (((-B - √d) / (2 * A) : ℝ) : EReal) (((-B + √d) / (2 * A) : ℝ) : EReal)
  | some L, some U =>
      if U < L then emptyQuadPair else
        let dU := B ^ 2 - 4 * A * (C - U)
        if dU < 0 then emptyQuadPair else
          let dL := B ^ 2 - 4 * A * (C - L)
          let u1 := (-B - √dU) / (2 * A)
          let u2 := (-B + √dU) / (2 * A)
          if dL < 0 then singleQuadPair (u1 : EReal) (u2 : EReal)
          else twoQuadPair (u1 : EReal) (((-B - √dL) / (2 * A) : ℝ) : EReal)
            (((-B + √dL) / (2 * A) : ℝ) : EReal) (u2 : EReal)

private lemma quadBandPosProg_spec (A B C : ℝ) (lo? hi? : Option ℝ) :
    IsDetCost 27 (quadBandPosProg A B C lo? hi?) ∧
      (quadBandPosProg A B C lo? hi?).runDet = quadBandPosVal A B C lo? hi? := by
  rcases lo? with _ | L <;> rcases hi? with _ | U
  · exact ⟨(isDetCost_pure _).mono (Nat.zero_le _), rfl⟩
  · obtain ⟨hc, hr⟩ := quadLowerProg_spec A B C U
    refine ⟨(hc.map _).mono (by omega), ?_⟩
    dsimp [quadBandPosProg, quadBandPosVal]
    rw [runDet_map hc.isDeterministic, hr]
    by_cases h : B ^ 2 - 4 * A * (C - U) < 0 <;> simp [h]
  · obtain ⟨hc, hr⟩ := quadLowerProg_spec A B C L
    refine ⟨(hc.map _).mono (by omega), ?_⟩
    dsimp [quadBandPosProg, quadBandPosVal]
    rw [runDet_map hc.isDeterministic, hr]
    by_cases h : B ^ 2 - 4 * A * (C - L) < 0 <;> simp [h]
  · obtain ⟨hcU, hrU⟩ := quadLowerProg_spec A B C U
    obtain ⟨hcL, hrL⟩ := quadLowerProg_spec A B C L
    have htail : IsDetCost 26
        (if (if U < L then (1 : ℝ) else 0) = 1 then .pure emptyQuadPair
        else (quadLowerProg A B C U).bind fun ⟨hasU, u1, u2⟩ ↦
          if hasU = false then .pure emptyQuadPair
          else (quadLowerProg A B C L).map fun ⟨hasL, l1, l2⟩ ↦
            if hasL = false then singleQuadPair (u1 : EReal) (u2 : EReal)
            else twoQuadPair (u1 : EReal) (l1 : EReal) (l2 : EReal) (u2 : EReal)) :=
      isDetCost_ite _ (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le _)) fun _ ↦
        IsDetCost.bind (C₁ := 13) (C₂ := 13) hcU
          (isDetCost_ite (C := 13) _ (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le 13))
            (fun _ ↦ hcL.map _))
    refine ⟨(isDetCost_op2 .lt U L (by rw [evB_lt]; exact htail)).mono (by omega), ?_⟩
    dsimp only [quadBandPosProg, quadBandPosVal]
    rw [rd_op2, evB_lt]
    by_cases hUL : U < L
    · simp only [hUL, ↓reduceIte, RealRAMProg.runDet_pure]
    · simp only [hUL, ↓reduceIte, zero_ne_one]
      rw [RealRAMProg.runDet_bind hcU.isDeterministic, hrU]
      by_cases hdU : B ^ 2 - 4 * A * (C - U) < 0
      · simp only [hdU, ↓reduceIte, RealRAMProg.runDet_pure]
      · simp only [hdU, ↓reduceIte, Bool.true_eq_false]
        rw [runDet_map hcL.isDeterministic, hrL]
        by_cases hdL : B ^ 2 - 4 * A * (C - L) < 0 <;> simp [hdL]

private lemma quadBandPosVal_correct {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) (A B C : ℝ) (hA : 0 < A)
    (lo? hi? : Option ℝ) :
    let q := quadBandPosVal A B C lo? hi?
    let S : Set ℝ := {z | (∀ L ∈ lo?, L ≤ A * z ^ 2 + B * z + C) ∧
      (∀ U ∈ hi?, A * z ^ 2 + B * z + C ≤ U)}
    quadPairOrdered q ∧ (gaussianReal μ v).real S = pairEval μ v q := by
  have hmem : ∀ {a b z : ℝ}, (z : EReal) ∈ Set.Icc (a : EReal) (b : EReal) ↔ a ≤ z ∧ z ≤ b :=
    fun {_ _ _} ↦ ⟨fun h ↦ ⟨EReal.coe_le_coe_iff.mp h.1, EReal.coe_le_coe_iff.mp h.2⟩,
      fun h ↦ ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr h.2⟩⟩
  have hS_meas : MeasurableSet {z : ℝ | (∀ L ∈ lo?, L ≤ A * z ^ 2 + B * z + C) ∧
      (∀ U ∈ hi?, A * z ^ 2 + B * z + C ≤ U)} := by
    have hf : Measurable (fun z : ℝ ↦ A * z ^ 2 + B * z + C) := by fun_prop
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · rcases lo? with _ | L
      · simp [MeasurableSet.univ]
      · simp only [Option.mem_def, Option.some.injEq, forall_eq']
        exact measurableSet_Ici.preimage hf
    · rcases hi? with _ | U
      · simp [MeasurableSet.univ]
      · simp only [Option.mem_def, Option.some.injEq, forall_eq']
        exact measurableSet_Iic.preimage hf
  rcases lo? with _ | L <;> rcases hi? with _ | U
  · refine ⟨quadPairOrdered_single bot_le, ?_⟩
    have huniv : {z : ℝ | (∀ L ∈ (none : Option ℝ), L ≤ A * z ^ 2 + B * z + C) ∧
        (∀ U ∈ (none : Option ℝ), A * z ^ 2 + B * z + C ≤ U)} = Set.univ := by ext; simp
    have hpre : Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊤ = Set.univ := by ext; simp
    rw [huniv]
    dsimp only [quadBandPosVal]
    rw [pairEval_single,
      gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (bot_le : (⊥ : EReal) ≤ ⊤), hpre]
  · dsimp only [quadBandPosVal]
    have hS_eq : {z : ℝ | (∀ L ∈ (none : Option ℝ), L ≤ A * z ^ 2 + B * z + C) ∧
        (∀ U' ∈ some U, A * z ^ 2 + B * z + C ≤ U')} = {z : ℝ | A * z ^ 2 + B * z + C ≤ U} := by
      ext; simp
    set d := B ^ 2 - 4 * A * (C - U)
    by_cases hd : d < 0
    · simp only [hd, ↓reduceIte]
      have hemp : {z : ℝ | A * z ^ 2 + B * z + C ≤ U} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz ↦ (quadUpperSolve_roots A B C U hA).1 hd z hz
      rw [hS_eq, hemp, measureReal_empty]
      exact ⟨quadPairOrdered_empty, (pairEval_empty μ v).symm⟩
    · simp only [hd, ↓reduceIte]
      obtain ⟨hle, hiff⟩ := (quadUpperSolve_roots A B C U hA).2 (not_lt.mp hd)
      refine ⟨quadPairOrdered_single (EReal.coe_le_coe_iff.mpr hle), ?_⟩
      have heq : {z : ℝ | A * z ^ 2 + B * z + C ≤ U} = Real.toEReal ⁻¹' Set.Icc
          (((-B - √d) / (2 * A) : ℝ) : EReal) (((-B + √d) / (2 * A) : ℝ) : EReal) := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmem]; exact hiff z
      rw [hS_eq, heq, pairEval_single,
        gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (EReal.coe_le_coe_iff.mpr hle)]
  · dsimp only [quadBandPosVal]
    have hS_eq : {z : ℝ | (∀ L' ∈ some L, L' ≤ A * z ^ 2 + B * z + C) ∧
        (∀ U ∈ (none : Option ℝ), A * z ^ 2 + B * z + C ≤ U)} =
        {z : ℝ | L ≤ A * z ^ 2 + B * z + C} := by
      ext; simp
    set d := B ^ 2 - 4 * A * (C - L)
    by_cases hd : d < 0
    · simp only [hd, ↓reduceIte]
      refine ⟨quadPairOrdered_single bot_le, ?_⟩
      have huniv : {z : ℝ | L ≤ A * z ^ 2 + B * z + C} = Set.univ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_contra hlt
        exact (quadUpperSolve_roots A B C L hA).1 hd z (le_of_not_ge hlt)
      have hpre : Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊤ = Set.univ := by ext; simp
      rw [hS_eq, huniv, pairEval_single,
        gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (bot_le : (⊥ : EReal) ≤ ⊤),
        hpre]
    · simp only [hd, ↓reduceIte]
      obtain ⟨hle, hiff⟩ := quadBand_roots_le A B C L hA (not_lt.mp hd)
      set r₁ := (-B - √d) / (2 * A)
      set r₂ := (-B + √d) / (2 * A)
      refine ⟨quadPairOrdered_two bot_le le_top, ?_⟩
      by_cases hlt_r : r₁ < r₂
      · rw [pairEval_two]
        exact gaussianReal_eq_union_two_Icc hv hS_meas (by simp) (by simp)
          (fun z ⟨_, hz1, hz2, _⟩ ↦ by
            have := (EReal.coe_le_coe_iff.mp hz2).trans (EReal.coe_le_coe_iff.mp hz1)
            linarith)
          (fun z ⟨hzS, hzU⟩ ↦ hzU (by
            have hzL : L ≤ A * z ^ 2 + B * z + C := hzS.1 L rfl
            rcases (hiff z).1.mp hzL with h1 | h2
            · exact Or.inl ⟨by simp, EReal.coe_le_coe_iff.mpr h1⟩
            · exact Or.inr ⟨EReal.coe_le_coe_iff.mpr h2, by simp⟩))
          (fun z ⟨hzU, hzS⟩ ↦ hzS ⟨fun L' hL' ↦ by
            obtain rfl := Option.some.inj hL'
            refine (hiff z).1.mpr ?_
            rcases hzU with ⟨_, h1⟩ | ⟨h2, _⟩
            · exact Or.inl (EReal.coe_le_coe_iff.mp h1)
            · exact Or.inr (EReal.coe_le_coe_iff.mp h2), fun _ hU ↦ by simp at hU⟩)
      · have heq_r : r₁ = r₂ := le_antisymm hle (not_lt.mp hlt_r)
        have heq_univ : {z : ℝ | L ≤ A * z ^ 2 + B * z + C} = Set.univ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact (hiff z).1.mpr (by rw [← heq_r]; exact le_total z r₁)
        have hIcc1 : Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) (r₁ : EReal) = Set.Iic r₁ := by ext; simp
        have hIcc2 : Real.toEReal ⁻¹' Set.Icc (r₂ : EReal) ⊤ = Set.Ici r₁ := by
          ext; simp [heq_r]
        have hsum1 : (gaussianReal μ v).real (Set.Iic r₁) + (gaussianReal μ v).real (Set.Ici r₁) =
            (gaussianReal μ v).real Set.univ := by
          have hunion : Set.Iic r₁ ∪ Set.Ici r₁ = Set.univ := by
            ext z
            simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
            exact le_total z r₁
          have hinter : Set.Iic r₁ ∩ Set.Ici r₁ = {r₁} := by
            ext z; simp [le_antisymm_iff]
          have h := measureReal_union_add_inter (μ := gaussianReal μ v) (s := Set.Iic r₁)
            (t := Set.Ici r₁) measurableSet_Ici (h₁ := measure_ne_top _ _)
            (h₂ := measure_ne_top _ _)
          rw [hunion, hinter, gaussianReal_singleton_eq_zero μ hv.ne' r₁, add_zero] at h
          exact h.symm
        rw [hS_eq, heq_univ, pairEval_two,
          gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (bot_le : (⊥ : EReal) ≤ _),
          gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (le_top : _ ≤ (⊤ : EReal)),
          hIcc1, hIcc2]
        exact hsum1.symm
  · dsimp only [quadBandPosVal]
    have hS_eq : {z : ℝ | (∀ L' ∈ some L, L' ≤ A * z ^ 2 + B * z + C) ∧
        (∀ U' ∈ some U, A * z ^ 2 + B * z + C ≤ U')} =
        {z : ℝ | L ≤ A * z ^ 2 + B * z + C ∧ A * z ^ 2 + B * z + C ≤ U} := by
      ext; simp
    by_cases hUL : U < L
    · simp only [hUL, ↓reduceIte]
      have hemp : {z : ℝ | L ≤ A * z ^ 2 + B * z + C ∧ A * z ^ 2 + B * z + C ≤ U} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ by linarith
      rw [hS_eq, hemp, measureReal_empty]
      exact ⟨quadPairOrdered_empty, (pairEval_empty μ v).symm⟩
    · simp only [hUL, ↓reduceIte]
      set dU := B ^ 2 - 4 * A * (C - U)
      by_cases hdU : dU < 0
      · simp only [hdU, ↓reduceIte]
        have hemp : {z : ℝ | L ≤ A * z ^ 2 + B * z + C ∧ A * z ^ 2 + B * z + C ≤ U} = ∅ :=
          Set.eq_empty_of_forall_notMem fun z ⟨_, h2⟩ ↦
            (quadUpperSolve_roots A B C U hA).1 hdU z h2
        rw [hS_eq, hemp, measureReal_empty]
        exact ⟨quadPairOrdered_empty, (pairEval_empty μ v).symm⟩
      · simp only [hdU, ↓reduceIte]
        obtain ⟨hu_le, hu_iff⟩ := (quadUpperSolve_roots A B C U hA).2 (not_lt.mp hdU)
        set u1 := (-B - √dU) / (2 * A)
        set u2 := (-B + √dU) / (2 * A)
        set dL := B ^ 2 - 4 * A * (C - L)
        by_cases hdL : dL < 0
        · simp only [hdL, ↓reduceIte]
          refine ⟨quadPairOrdered_single (EReal.coe_le_coe_iff.mpr hu_le), ?_⟩
          have hL_all : ∀ z, L ≤ A * z ^ 2 + B * z + C := fun z ↦ by
            by_contra hlt
            exact (quadUpperSolve_roots A B C L hA).1 hdL z (le_of_not_ge hlt)
          have heq : {z : ℝ | L ≤ A * z ^ 2 + B * z + C ∧ A * z ^ 2 + B * z + C ≤ U} =
              Real.toEReal ⁻¹' Set.Icc (u1 : EReal) (u2 : EReal) := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmem]
            exact ⟨fun ⟨_, hzU⟩ ↦ (hu_iff z).mp hzU, fun h ↦ ⟨hL_all z, (hu_iff z).mpr h⟩⟩
          rw [hS_eq, heq, pairEval_single,
            gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne'
              (EReal.coe_le_coe_iff.mpr hu_le)]
        · simp only [hdL, ↓reduceIte]
          obtain ⟨hl_le, hl_iff⟩ := quadBand_roots_le A B C L hA (not_lt.mp hdL)
          set l1 := (-B - √dL) / (2 * A)
          set l2 := (-B + √dL) / (2 * A)
          have hsqrt_le : √dL ≤ √dU := Real.sqrt_le_sqrt
            (by have : L ≤ U := not_lt.mp hUL; dsimp [dL, dU]; nlinarith)
          have hu1_le_l1 : u1 ≤ l1 := div_le_div_of_nonneg_right (by linarith) (by linarith)
          have hl2_le_u2 : l2 ≤ u2 := div_le_div_of_nonneg_right (by linarith) (by linarith)
          refine ⟨quadPairOrdered_two (EReal.coe_le_coe_iff.mpr hu1_le_l1)
            (EReal.coe_le_coe_iff.mpr hl2_le_u2), ?_⟩
          rw [pairEval_two]
          by_cases hl_lt : l1 < l2
          · exact gaussianReal_eq_union_two_Icc hv hS_meas
              (EReal.coe_le_coe_iff.mpr hu1_le_l1) (EReal.coe_le_coe_iff.mpr hl2_le_u2)
              (fun z ⟨_, hz1, hz2, _⟩ ↦ by
                have h1 := EReal.coe_le_coe_iff.mp hz1
                have h2 := EReal.coe_le_coe_iff.mp hz2
                linarith)
              (fun z ⟨hzS, hzU⟩ ↦ hzU (by
                obtain ⟨hzu1, hzu2⟩ := (hu_iff z).mp (hzS.2 U rfl)
                rcases (hl_iff z).1.mp (hzS.1 L rfl) with hzl1 | hzl2
                · exact Or.inl ⟨EReal.coe_le_coe_iff.mpr hzu1, EReal.coe_le_coe_iff.mpr hzl1⟩
                · exact Or.inr ⟨EReal.coe_le_coe_iff.mpr hzl2, EReal.coe_le_coe_iff.mpr hzu2⟩))
              (fun z ⟨hzU, hzS⟩ ↦ hzS ⟨fun L' hL' ↦ by
                obtain rfl := Option.some.inj hL'
                rcases hzU with ⟨_, hz2⟩ | ⟨hz1, _⟩
                · exact (hl_iff z).1.mpr (Or.inl (EReal.coe_le_coe_iff.mp hz2))
                · exact (hl_iff z).1.mpr (Or.inr (EReal.coe_le_coe_iff.mp hz1)), fun U' hU' ↦ by
                obtain rfl := Option.some.inj hU'
                rcases hzU with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
                · have h1 := EReal.coe_le_coe_iff.mp hz1
                  have h2 := EReal.coe_le_coe_iff.mp hz2
                  exact (hu_iff z).mpr ⟨h1, h2.trans (hl_le.trans hl2_le_u2)⟩
                · have h1 := EReal.coe_le_coe_iff.mp hz1
                  have h2 := EReal.coe_le_coe_iff.mp hz2
                  exact (hu_iff z).mpr ⟨(hu1_le_l1.trans hl_le).trans h1, h2⟩⟩)
          · have heql : l1 = l2 := le_antisymm hl_le (not_lt.mp hl_lt)
            have hIcc1 : Real.toEReal ⁻¹' Set.Icc (u1 : EReal) (l1 : EReal) = Set.Icc u1 l1 := by
              ext; simp
            have hIcc2 : Real.toEReal ⁻¹' Set.Icc (l2 : EReal) (u2 : EReal) = Set.Icc l1 u2 := by
              ext; simp [heql]
            have hS_eq' : {z : ℝ | L ≤ A * z ^ 2 + B * z + C ∧ A * z ^ 2 + B * z + C ≤ U} =
                Set.Icc u1 u2 := by
              ext z
              simp only [Set.mem_ofPred_eq, Set.mem_Icc]
              exact ⟨fun ⟨_, hzU⟩ ↦ (hu_iff z).mp hzU, fun hz ↦
                ⟨(hl_iff z).1.mpr (by rw [← heql]; exact le_total z l1), (hu_iff z).mpr hz⟩⟩
            have hsum := measureReal_union_add_inter (μ := gaussianReal μ v) (s := Set.Icc u1 l1)
              (t := Set.Icc l1 u2) measurableSet_Icc
              (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _)
            rw [Set.Icc_union_Icc_eq_Icc hu1_le_l1 (heql ▸ hl2_le_u2),
              show Set.Icc u1 l1 ∩ Set.Icc l1 u2 = {l1} by
                ext z; simp [le_antisymm_iff, hu1_le_l1, heql ▸ hl2_le_u2],
              gaussianReal_singleton_eq_zero μ hv.ne' l1, add_zero] at hsum
            rw [hS_eq, hS_eq',
              gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne'
                (EReal.coe_le_coe_iff.mpr hu1_le_l1),
              gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne'
                (EReal.coe_le_coe_iff.mpr hl2_le_u2),
              hIcc1, hIcc2, hsum]

private def linBandPosProg (B C : ℝ) (lo? hi? : Option ℝ) : RealRAMProg QuadIntervalPair :=
  match lo?, hi? with
  | none, none => .pure (singleQuadPair ⊥ ⊤)
  | some L, none =>
      .op2 .sub L C fun LC ↦ .op2 .div LC B fun r ↦ .pure (singleQuadPair (r : EReal) ⊤)
  | none, some U =>
      .op2 .sub U C fun UC ↦ .op2 .div UC B fun r ↦ .pure (singleQuadPair ⊥ (r : EReal))
  | some L, some U =>
      .op2 .lt U L fun emp ↦ if emp = 1 then .pure emptyQuadPair
      else .op2 .sub L C fun LC ↦ .op2 .sub U C fun UC ↦ .op2 .div LC B fun r1 ↦
        .op2 .div UC B fun r2 ↦ .pure (singleQuadPair (r1 : EReal) (r2 : EReal))

private lemma linBandPosProg_spec {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) {B : ℝ} (hBp : 0 < B)
    (C : ℝ) (lo? hi? : Option ℝ) :
    IsDetCost 5 (linBandPosProg B C lo? hi?) ∧ quadPairOrdered (linBandPosProg B C lo? hi?).runDet ∧
      (gaussianReal μ v).real {z | (∀ L ∈ lo?, L ≤ B * z + C) ∧ (∀ U ∈ hi?, B * z + C ≤ U)} =
        pairEval μ v (linBandPosProg B C lo? hi?).runDet := by
  have hmem : ∀ {a b z : ℝ}, (z : EReal) ∈ Set.Icc (a : EReal) (b : EReal) ↔ a ≤ z ∧ z ≤ b :=
    fun {_ _ _} ↦ ⟨fun h ↦ ⟨EReal.coe_le_coe_iff.mp h.1, EReal.coe_le_coe_iff.mp h.2⟩,
      fun h ↦ ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr h.2⟩⟩
  rcases lo? with _ | L <;> rcases hi? with _ | U
  · refine ⟨(isDetCost_pure _).mono (Nat.zero_le _), quadPairOrdered_single bot_le, ?_⟩
    have huniv : {z : ℝ | (∀ L ∈ (none : Option ℝ), L ≤ B * z + C) ∧
        (∀ U ∈ (none : Option ℝ), B * z + C ≤ U)} = Set.univ := by ext; simp
    have hpre : Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊤ = Set.univ := by ext; simp
    rw [huniv]
    dsimp only [linBandPosProg]
    rw [RealRAMProg.runDet_pure, pairEval_single,
      gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (bot_le : (⊥ : EReal) ≤ ⊤), hpre]
  · refine ⟨isDetCost_op2 .sub _ _ <| isDetCost_op2 .div _ _ <| (isDetCost_pure _).mono (by omega),
      quadPairOrdered_single bot_le, ?_⟩
    have heq : {z : ℝ | (∀ L ∈ (none : Option ℝ), L ≤ B * z + C) ∧
        (∀ U' ∈ some U, B * z + C ≤ U')} =
        Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) (((U - C) / B : ℝ) : EReal) := by
      ext z
      simp only [Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq,
        Set.mem_preimage, Set.mem_Icc, bot_le, true_and, EReal.coe_le_coe_iff, le_div_iff₀ hBp]
      exact ⟨fun ⟨_, h⟩ ↦ by linarith [h U rfl, mul_comm z B],
        fun h ↦ ⟨fun _ h' ↦ by simp at h', fun U' hU' ↦ by subst hU'; linarith [mul_comm z B]⟩⟩
    dsimp only [linBandPosProg]
    rw [rd_op2, evB_sub, rd_op2, evB_div, RealRAMProg.runDet_pure, heq, pairEval_single,
      gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (bot_le : (⊥ : EReal) ≤ _)]
  · refine ⟨isDetCost_op2 .sub _ _ <| isDetCost_op2 .div _ _ <| (isDetCost_pure _).mono (by omega),
      quadPairOrdered_single le_top, ?_⟩
    have heq : {z : ℝ | (∀ L' ∈ some L, L' ≤ B * z + C) ∧
        (∀ U ∈ (none : Option ℝ), B * z + C ≤ U)} =
        Real.toEReal ⁻¹' Set.Icc (((L - C) / B : ℝ) : EReal) ⊤ := by
      ext z
      simp only [Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq,
        Set.mem_preimage, Set.mem_Icc, le_top, and_true, EReal.coe_le_coe_iff, div_le_iff₀ hBp]
      exact ⟨fun ⟨h, _⟩ ↦ by linarith [h L rfl, mul_comm z B],
        fun h ↦ ⟨fun L' hL' ↦ by subst hL'; linarith [mul_comm z B], fun _ h' ↦ by simp at h'⟩⟩
    dsimp only [linBandPosProg]
    rw [rd_op2, evB_sub, rd_op2, evB_div, RealRAMProg.runDet_pure, heq, pairEval_single,
      gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (le_top : _ ≤ (⊤ : EReal))]
  · refine ⟨isDetCost_op2 .lt U L <|
      isDetCost_ite _ (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le _))
        (fun _ ↦ isDetCost_op2 .sub _ _ <| isDetCost_op2 .sub _ _ <| isDetCost_op2 .div _ _ <|
          isDetCost_op2 .div _ _ (isDetCost_pure _)), ?_⟩
    have hS_eq : {z : ℝ | (∀ L' ∈ some L, L' ≤ B * z + C) ∧ (∀ U' ∈ some U, B * z + C ≤ U')} =
        {z : ℝ | L ≤ B * z + C ∧ B * z + C ≤ U} := by
      ext; simp
    dsimp only [linBandPosProg]
    rw [rd_op2, evB_lt]
    by_cases hUL : U < L
    · simp only [hUL, ↓reduceIte, RealRAMProg.runDet_pure]
      have hemp : {z : ℝ | L ≤ B * z + C ∧ B * z + C ≤ U} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ by linarith
      rw [hS_eq, hemp, measureReal_empty]
      exact ⟨quadPairOrdered_empty, (pairEval_empty μ v).symm⟩
    · have hle : (L - C) / B ≤ (U - C) / B := div_le_div_of_nonneg_right (by linarith) hBp.le
      simp only [hUL, ↓reduceIte, zero_ne_one, rd_op2, evB_sub, evB_div, RealRAMProg.runDet_pure]
      refine ⟨quadPairOrdered_single (EReal.coe_le_coe_iff.mpr hle), ?_⟩
      have heq : {z : ℝ | L ≤ B * z + C ∧ B * z + C ≤ U} =
          Real.toEReal ⁻¹' Set.Icc (((L - C) / B : ℝ) : EReal) (((U - C) / B : ℝ) : EReal) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmem, div_le_iff₀ hBp, le_div_iff₀ hBp]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [mul_comm z B], by linarith [mul_comm z B]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith [mul_comm z B], by linarith [mul_comm z B]⟩⟩
      rw [hS_eq, heq, pairEval_single,
        gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (EReal.coe_le_coe_iff.mpr hle)]

private def quadBandLinProg (B C : ℝ) (lo? hi? : Option ℝ) : RealRAMProg QuadIntervalPair :=
  .op2 .lt 0 B fun bPos ↦ .op2 .lt B 0 fun bNeg ↦
    if bPos = 1 then linBandPosProg B C lo? hi?
    else if bNeg = 1 then
      .op1 .neg B fun nB ↦ .op1 .neg C fun nC ↦
        linBandPosProg nB nC (hi?.map fun x ↦ -x) (lo?.map fun x ↦ -x)
    else
      (match lo? with
        | none => RealRAMProg.pure (1 : ℝ)
        | some L => RealRAMProg.op2 .le L C .pure).bind fun okL ↦
        (match hi? with
          | none => RealRAMProg.pure (1 : ℝ)
          | some U => RealRAMProg.op2 .le C U .pure).map fun okU ↦
          if okL = 1 ∧ okU = 1 then singleQuadPair ⊥ ⊤ else emptyQuadPair

private lemma quadBandLinProg_spec {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) (B C : ℝ) (lo? hi? : Option ℝ) :
    IsDetCost 9 (quadBandLinProg B C lo? hi?) ∧
      quadPairOrdered (quadBandLinProg B C lo? hi?).runDet ∧
      (gaussianReal μ v).real {z | (∀ L ∈ lo?, L ≤ B * z + C) ∧ (∀ U ∈ hi?, B * z + C ≤ U)} =
        pairEval μ v (quadBandLinProg B C lo? hi?).runDet := by
  have hcL : IsDetCost 1
      (match lo? with
      | none => RealRAMProg.pure (1 : ℝ)
      | some L => RealRAMProg.op2 .le L C .pure) := by
    cases lo? with
    | none => exact (isDetCost_pure _).mono (Nat.zero_le _)
    | some L => exact isDetCost_op2 .le L C (isDetCost_pure _)
  have hcU : IsDetCost 1
      (match hi? with
      | none => RealRAMProg.pure (1 : ℝ)
      | some U => RealRAMProg.op2 .le C U .pure) := by
    cases hi? with
    | none => exact (isDetCost_pure _).mono (Nat.zero_le _)
    | some U => exact isDetCost_op2 .le C U (isDetCost_pure _)
  have hc : IsDetCost 9 (quadBandLinProg B C lo? hi?) := by
    refine isDetCost_op2 .lt 0 B <| isDetCost_op2 .lt B 0 <| isDetCost_ite _
      (fun hBp ↦ by
        rw [evB_lt] at hBp
        split_ifs at hBp with h
        · exact (linBandPosProg_spec (μ := μ) hv (B := B) h C lo? hi?).1.mono (by omega)
        · exact absurd hBp zero_ne_one)
      (fun _ ↦ isDetCost_ite _
        (fun hBn ↦ by
          rw [evB_lt] at hBn
          split_ifs at hBn with h
          · exact isDetCost_op1 .neg B <| isDetCost_op1 .neg C <|
              (linBandPosProg_spec (μ := μ) hv (B := -B) (neg_pos.mpr h) (-C) _ _).1.mono
                (by omega)
          · exact absurd hBn zero_ne_one)
        (fun _ ↦ ((IsDetCost.bind (C₁ := 1) (C₂ := 1) hcL (hcU.map _))).mono (by omega)))
  refine ⟨hc, ?_⟩
  dsimp only [quadBandLinProg]
  rw [rd_op2, evB_lt, rd_op2, evB_lt]
  by_cases hBp : 0 < B
  · simp only [hBp, ↓reduceIte]
    exact (linBandPosProg_spec (μ := μ) hv (B := B) hBp C lo? hi?).2
  · simp only [hBp, ↓reduceIte, zero_ne_one]
    by_cases hBn : B < 0
    · simp only [hBn, ↓reduceIte, rd_op1, evU_neg]
      have hset : {z : ℝ | (∀ L ∈ lo?, L ≤ B * z + C) ∧ (∀ U ∈ hi?, B * z + C ≤ U)} =
          {z : ℝ | (∀ L' ∈ hi?.map fun x ↦ -x, L' ≤ (-B) * z + (-C)) ∧
            (∀ U' ∈ lo?.map fun x ↦ -x, (-B) * z + (-C) ≤ U')} := by
        ext z
        simp only [Set.mem_ofPred_eq, Option.mem_def, Option.map_eq_some_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦
            ⟨fun _ ⟨U, hU, hUr⟩ ↦ by subst hUr; linarith [h2 U hU],
             fun _ ⟨L, hL, hLr⟩ ↦ by subst hLr; linarith [h1 L hL]⟩,
          fun ⟨h1, h2⟩ ↦
            ⟨fun L hL ↦ by linarith [h2 (-L) ⟨L, hL, rfl⟩],
             fun U hU ↦ by linarith [h1 (-U) ⟨U, hU, rfl⟩]⟩⟩
      rw [hset]
      exact (linBandPosProg_spec (μ := μ) hv (B := -B) (neg_pos.mpr hBn) (-C) _ _).2
    · have hB0 : B = 0 := le_antisymm (not_lt.mp hBp) (not_lt.mp hBn)
      simp only [hBn, ↓reduceIte, zero_ne_one]
      rw [RealRAMProg.runDet_bind hcL.isDeterministic, runDet_map hcU.isDeterministic]
      have hokL : (match lo? with
            | none => RealRAMProg.pure (1 : ℝ)
            | some L => RealRAMProg.op2 .le L C .pure).runDet = 1 ↔ (∀ L ∈ lo?, L ≤ C) := by
        cases lo? with
        | none => simp [RealRAMProg.runDet_pure]
        | some L =>
            rw [rd_op2, evB_le, RealRAMProg.runDet_pure]
            split_ifs with h <;> simp [h]
      have hokU : (match hi? with
            | none => RealRAMProg.pure (1 : ℝ)
            | some U => RealRAMProg.op2 .le C U .pure).runDet = 1 ↔ (∀ U ∈ hi?, C ≤ U) := by
        cases hi? with
        | none => simp [RealRAMProg.runDet_pure]
        | some U =>
            rw [rd_op2, evB_le, RealRAMProg.runDet_pure]
            split_ifs with h <;> simp [h]
      by_cases hboth : (∀ L ∈ lo?, L ≤ C) ∧ (∀ U ∈ hi?, C ≤ U)
      · have h1 : (match lo? with
              | none => RealRAMProg.pure (1 : ℝ)
              | some L => RealRAMProg.op2 .le L C .pure).runDet = 1 ∧
            (match hi? with
              | none => RealRAMProg.pure (1 : ℝ)
              | some U => RealRAMProg.op2 .le C U .pure).runDet = 1 :=
          ⟨hokL.mpr hboth.1, hokU.mpr hboth.2⟩
        simp only [h1, ↓reduceIte, and_self]
        have huniv : {z : ℝ | (∀ L ∈ lo?, L ≤ B * z + C) ∧ (∀ U ∈ hi?, B * z + C ≤ U)} =
            Set.univ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hB0, zero_mul, zero_add]
          exact ⟨fun L hL ↦ hboth.1 L hL, fun U hU ↦ hboth.2 U hU⟩
        have hpre : Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊤ = Set.univ := by ext; simp
        refine ⟨quadPairOrdered_single bot_le, ?_⟩
        rw [huniv, pairEval_single,
          gaussianIntervalProb_eq_gaussianReal_preimage_Icc μ hv.ne' (bot_le : (⊥ : EReal) ≤ ⊤),
          hpre]
      · have hnot : ¬((match lo? with
            | none => RealRAMProg.pure (1 : ℝ)
            | some L => RealRAMProg.op2 .le L C .pure).runDet = 1 ∧
            (match hi? with
            | none => RealRAMProg.pure (1 : ℝ)
            | some U => RealRAMProg.op2 .le C U .pure).runDet = 1) :=
          fun ⟨hl, hu⟩ ↦ hboth ⟨hokL.mp hl, hokU.mp hu⟩
        simp only [hnot, ↓reduceIte]
        have hemp : {z : ℝ | (∀ L ∈ lo?, L ≤ B * z + C) ∧ (∀ U ∈ hi?, B * z + C ≤ U)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz ↦ hboth (by simpa [hB0] using hz)
        rw [hemp, measureReal_empty]
        exact ⟨quadPairOrdered_empty, (pairEval_empty μ v).symm⟩

/-- Deterministic zero-diag Real-RAM solver decomposing `{z | lo? ≤ A z^2 + B z + C ≤ hi?}`
into `QuadIntervalPair` (at most 2 extended-real closed intervals) in `≤ 29` arithmetic ops. -/
def quadBandProg (A B C : ℝ) (lo? hi? : Option ℝ) : RealRAMProg QuadIntervalPair :=
  .op2 .lt 0 A fun aPos ↦ .op2 .lt A 0 fun aNeg ↦
    if aPos = 1 then quadBandPosProg A B C lo? hi?
    else if aNeg = 1 then
      quadBandPosProg (-A) (-B) (-C) (hi?.map fun x ↦ -x) (lo?.map fun x ↦ -x)
    else quadBandLinProg B C lo? hi?

lemma quadBandProg_spec {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) (A B C : ℝ) (lo? hi? : Option ℝ) :
    IsDetCost 29 (quadBandProg A B C lo? hi?) ∧
      quadPairOrdered (quadBandProg A B C lo? hi?).runDet ∧
      (gaussianReal μ v).real {z | (∀ L ∈ lo?, L ≤ A * z ^ 2 + B * z + C) ∧
        (∀ U ∈ hi?, A * z ^ 2 + B * z + C ≤ U)} =
        pairEval μ v (quadBandProg A B C lo? hi?).runDet := by
  refine ⟨(isDetCost_op2 .lt 0 A <| isDetCost_op2 .lt A 0 <| isDetCost_ite _
    (fun _ ↦ (quadBandPosProg_spec A B C lo? hi?).1) (fun _ ↦ isDetCost_ite _
      (fun _ ↦ (quadBandPosProg_spec (-A) (-B) (-C) _ _).1)
      (fun _ ↦ (quadBandLinProg_spec (μ := μ) hv B C lo? hi?).1.mono (by omega)))).mono
        (by omega), ?_⟩
  dsimp only [quadBandProg]
  rw [rd_op2, evB_lt, rd_op2, evB_lt]
  by_cases hAp : 0 < A
  · simp only [hAp, ↓reduceIte, (quadBandPosProg_spec A B C lo? hi?).2]
    exact quadBandPosVal_correct hv A B C hAp lo? hi?
  · simp only [hAp, ↓reduceIte, zero_ne_one]
    by_cases hAn : A < 0
    · simp only [hAn, ↓reduceIte, (quadBandPosProg_spec (-A) (-B) (-C) _ _).2]
      have hset : {z : ℝ | (∀ L ∈ lo?, L ≤ A * z ^ 2 + B * z + C) ∧
          (∀ U ∈ hi?, A * z ^ 2 + B * z + C ≤ U)} =
          {z : ℝ | (∀ L' ∈ hi?.map fun x ↦ -x, L' ≤ (-A) * z ^ 2 + (-B) * z + (-C)) ∧
            (∀ U' ∈ lo?.map fun x ↦ -x, (-A) * z ^ 2 + (-B) * z + (-C) ≤ U')} := by
        ext z
        simp only [Set.mem_ofPred_eq, Option.mem_def, Option.map_eq_some_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦
            ⟨fun _ ⟨U, hU, hUr⟩ ↦ by subst hUr; linarith [h2 U hU],
             fun _ ⟨L, hL, hLr⟩ ↦ by subst hLr; linarith [h1 L hL]⟩,
          fun ⟨h1, h2⟩ ↦
            ⟨fun L hL ↦ by linarith [h2 (-L) ⟨L, hL, rfl⟩],
             fun U hU ↦ by linarith [h1 (-U) ⟨U, hU, rfl⟩]⟩⟩
      rw [hset]
      exact quadBandPosVal_correct hv (-A) (-B) (-C) (neg_pos.mpr hAn) _ _
    · have hA0 : A = 0 := le_antisymm (not_lt.mp hAp) (not_lt.mp hAn)
      simp only [hAn, ↓reduceIte, zero_ne_one]
      simpa [hA0] using (quadBandLinProg_spec (μ := μ) hv B C lo? hi?).2

/-- Deterministic Real-RAM evaluator approximating `pairEval μ v q` within additive error `ε`
using two calls to `approxGaussianIntervalProg`. -/
def approxQuadPairProg (μ σ2 ε : ℝ) (q : QuadIntervalPair) : RealRAMProg ℝ :=
  (if q.has1 then approxGaussianIntervalProg μ σ2 q.a1 q.b1 (ε / 2) else .pure 0).bind fun x₁ ↦
    (if q.has2 then approxGaussianIntervalProg μ σ2 q.a2 q.b2 (ε / 2) else .pure 0).bind
      fun x₂ ↦ .op2 .add x₁ x₂ .pure

lemma approxQuadPairProg_spec (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε)
    (q : QuadIntervalPair) (hq : quadPairOrdered q) :
    IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 1)
        (approxQuadPairProg μ (v : ℝ) ε q) ∧
      0 ≤ (approxQuadPairProg μ (v : ℝ) ε q).runDet ∧
      |(approxQuadPairProg μ (v : ℝ) ε q).runDet - pairEval μ v q| ≤ ε := by
  let p₁ := if q.has1 then approxGaussianIntervalProg μ (v : ℝ) q.a1 q.b1 (ε / 2) else .pure 0
  let p₂ := if q.has2 then approxGaussianIntervalProg μ (v : ℝ) q.a2 q.b2 (ε / 2) else .pure 0
  have hc1 : IsDetCost (16020 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2) p₁ := by
    dsimp [p₁]
    split_ifs
    · exact ⟨approxGaussianIntervalProg_isDeterministic _ _ _ _ _,
        approxGaussianIntervalProg_diagSizes _ _ _ _ _,
        approxGaussianIntervalProg_arithCost_le _ _ _ _ _⟩
    · exact (isDetCost_pure 0).mono (Nat.zero_le _)
  have hc2 : IsDetCost (16020 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2) p₂ := by
    dsimp [p₂]
    split_ifs
    · exact ⟨approxGaussianIntervalProg_isDeterministic _ _ _ _ _,
        approxGaussianIntervalProg_diagSizes _ _ _ _ _,
        approxGaussianIntervalProg_arithCost_le _ _ _ _ _⟩
    · exact (isDetCost_pure 0).mono (Nat.zero_le _)
  have hc_tail : IsDetCost (16020 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 1)
      (p₂.bind fun x₂ ↦ .op2 .add p₁.runDet x₂ .pure) :=
    hc2.bind (isDetCost_op2 .add _ _ (isDetCost_pure _))
  have hc : IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 1)
      (approxQuadPairProg μ (v : ℝ) ε q) :=
    (hc1.bind hc_tail).mono (by omega)
  have hrun : (approxQuadPairProg μ (v : ℝ) ε q).runDet = p₁.runDet + p₂.runDet := by
    dsimp [approxQuadPairProg]
    rw [RealRAMProg.runDet_bind hc1.isDeterministic, RealRAMProg.runDet_bind hc2.isDeterministic]
    rfl
  have hp1_nn : 0 ≤ p₁.runDet := by
    dsimp [p₁]
    split_ifs
    · exact approxGaussianIntervalProg_nonneg _ _ _ _ _
    · exact le_rfl
  have hp2_nn : 0 ≤ p₂.runDet := by
    dsimp [p₂]
    split_ifs
    · exact approxGaussianIntervalProg_nonneg _ _ _ _ _
    · exact le_rfl
  have hp1_err : |p₁.runDet - (if q.has1 then gaussianIntervalProb μ v q.a1 q.b1 else 0)| ≤
      ε / 2 := by
    dsimp [p₁]
    split_ifs with h
    · exact abs_approxGaussianIntervalProg_sub_le μ (NNReal.coe_pos.mpr hv) (hq.1 h) (by positivity)
    · simp only [RealRAMProg.runDet_pure, sub_self, abs_zero]
      positivity
  have hp2_err : |p₂.runDet - (if q.has2 then gaussianIntervalProb μ v q.a2 q.b2 else 0)| ≤
      ε / 2 := by
    dsimp [p₂]
    split_ifs with h
    · exact abs_approxGaussianIntervalProg_sub_le μ (NNReal.coe_pos.mpr hv) (hq.2 h) (by positivity)
    · simp only [RealRAMProg.runDet_pure, sub_self, abs_zero]
      positivity
  refine ⟨hc, hrun ▸ add_nonneg hp1_nn hp2_nn, ?_⟩
  rw [hrun, pairEval]
  rw [show (p₁.runDet + p₂.runDet) -
      ((if q.has1 then gaussianIntervalProb μ v q.a1 q.b1 else 0) +
        (if q.has2 then gaussianIntervalProb μ v q.a2 q.b2 else 0)) =
      (p₁.runDet - (if q.has1 then gaussianIntervalProb μ v q.a1 q.b1 else 0)) +
        (p₂.runDet - (if q.has2 then gaussianIntervalProb μ v q.a2 q.b2 else 0)) by ring]
  linarith [abs_add_le (p₁.runDet - (if q.has1 then gaussianIntervalProb μ v q.a1 q.b1 else 0))
    (p₂.runDet - (if q.has2 then gaussianIntervalProb μ v q.a2 q.b2 else 0))]

end QuadraticIntervalSolver

end Papers.arxiv_2503_11099
