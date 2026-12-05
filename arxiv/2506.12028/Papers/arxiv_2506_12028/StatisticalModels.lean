module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Regular Parametric Statistical Models and Information-Geometric Tensors

This module formalizes genuine parametric statistical models on arbitrary measurable sample spaces
`(Y, μ)` over open parameter domains in `EuclideanSpace ℝ (Fin n)`, their probability-measure and
Radon–Nikodym APIs, centered score and Bartlett identities, fundamental information-geometric
tensors (Fisher information matrix, exponential and mixture Christoffel symbols of the first and
second kinds, and the Amari–Chentsov skewness tensor), coordinate dual metric compatibility,
parametric power-integral smoothness, and sufficient-statistic invariance under Neyman–Fisher
factorization under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12028.fisherMatrixAux`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel`,
  `Papers.arxiv_2506_12028.HasLocalPowerDominant`: regular parametric statistical models with
  locally dominated density and cross-entropy integrands, positive definite Fisher information, and
  local power-integrand domination for differentiating `D_α` and `D_ρ` under `∫ ... ∂μ`.
- `Papers.arxiv_2506_12028.RegularStatisticalModel.modelMeasure`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.isProbabilityMeasure_modelMeasure`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.absolutelyContinuous_modelMeasure`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.rnDeriv_modelMeasure_base`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.rnDeriv_modelMeasure`: probability measures,
  mutual absolute continuity, and Radon–Nikodym derivatives.
- `Papers.arxiv_2506_12028.RegularStatisticalModel.expect`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.logLik`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.score`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.logLikHess`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.expect_score_eq_zero`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.expect_logLikHess_add_mul_score_eq_zero`:
  centered score identity and Bartlett's second identity.
- `Papers.arxiv_2506_12028.RegularStatisticalModel.fisherMatrix`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.expChristoffel1`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.amariChentsov1`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.mixChristoffel1`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.expChristoffel2`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.mixChristoffel2`,
  `Papers.arxiv_2506_12028.RegularStatisticalModel.amariChentsov2`: Fisher metric, `e`- and `m`-
  connection coefficients, Amari–Chentsov tensor, coordinate dual metric compatibility, and
  sufficient-statistic invariance.

## Source correspondence

- `renyi_volume_forms.tex`:
  - `\label{sect: introduction}`, `\label{eq: Fisher definition}`: `RegularStatisticalModel`,
    `fisherMatrix`, `expect_score_eq_zero`, `expect_logLikHess_add_mul_score_eq_zero`,
    `fisherMatrix_eq_neg_expect_logLikHess`.
  - `\label{sect: KL geometry}`,
    `\label{eq: Amari Chentsov Tensor definition}`: `expChristoffel1`, `amariChentsov1`,
    `mixChristoffel1`, `expChristoffel2`, `mixChristoffel2`, `amariChentsov2`,
    `fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1`,
    `fisherMatrix_eq_sufficient`, `expChristoffel1_eq_sufficient`, `mixChristoffel1_eq_sufficient`,
    `amariChentsov1_eq_sufficient`.
  - `\label{eq: renyi divergence}`,
    `\label{eq: hartigans prior family definition}`: `HasLocalPowerDominant`,
    `integrable_power_of_hasLocalPowerDominant`, `contDiffOn_integral_power`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Matrix

namespace Papers.arxiv_2506_12028

/-! ### Private Calculus and Parametric-Integral Helpers -/

private lemma aesm_fderiv_apply_of_aesm {H Y E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set H} (hU : IsOpen U) {F : H → Y → E}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun x ↦ F x y) U)
    {x : H} (hx : x ∈ U) (v : H) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x v) μ := by
  classical
  have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ inv_ne_zero (by positivity)⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmem : ∀ᶠ m : ℕ in atTop, x + ((m : ℝ) + 1)⁻¹ • v ∈ U := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      htend.mono_right nhdsWithin_le_nhds
    have hx0 : x + (0 : ℝ) • v ∈ U := by simpa using hx
    exact (hcont.tendsto 0).comp h0 (hU.mem_nhds hx0)
  let seq : ℕ → Y → E := fun m y ↦
    if x + ((m : ℝ) + 1)⁻¹ • v ∈ U then
      ((m : ℝ) + 1) • (F (x + ((m : ℝ) + 1)⁻¹ • v) y - F x y)
    else 0
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun m ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · dsimp only [seq]
    split_ifs with hm
    · exact ((hmeas _ hm).sub (hmeas x hx)).const_smul ((m : ℝ) + 1)
    · exact aestronglyMeasurable_const
  · have hfd : HasFDerivAt (fun z ↦ F z y) (fderiv ℝ (fun z ↦ F z y) x) (x + (0 : ℝ) • v) := by
      simpa using ((hdiff y x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • v) y) (fderiv ℝ (fun z ↦ F z y) x v) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact hfd.comp_hasDerivAt (0 : ℝ) hline
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • v) y - F x y)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (fun z ↦ F z y) x v)) := by
      simpa [slope_def_module] using hd.tendsto_slope_zero
    refine (hsl.comp htend).congr' ?_
    filter_upwards [hmem] with m hm
    simp [seq, hm, inv_inv]

private lemma aesm_fderiv_of_aesm {H Y E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set H} (hU : IsOpen U) {F : H → Y → E}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ y, DifferentiableOn ℝ (fun x ↦ F x y) U)
    {x : H} (hx : x ∈ U) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x) μ := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ H
  have hrepr : ∀ L : H →L[ℝ] E,
      L = ∑ i, (b.coord i).toContinuousLinearMap.smulRight (L (b i)) := by
    intro L
    ext w
    have hw : w = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
    calc L w = L (∑ i, b.repr w i • b i) := congrArg L hw
      _ = ∑ i, b.repr w i • L (b i) := by rw [map_sum]; simp_rw [map_smul]
      _ = (∑ i, (b.coord i).toContinuousLinearMap.smulRight (L (b i))) w := by
        simp [sum_apply, Module.Basis.coord_apply]
  have hterm : ∀ i, AEStronglyMeasurable
      (fun y ↦ (b.coord i).toContinuousLinearMap.smulRight
        (fderiv ℝ (fun z ↦ F z y) x (b i))) μ := by
    intro i
    let Φ : E →L[ℝ] (H →L[ℝ] E) :=
      ContinuousLinearMap.smulRightL ℝ H E (b.coord i).toContinuousLinearMap
    exact Φ.continuous.comp_aestronglyMeasurable
      (aesm_fderiv_apply_of_aesm hU hmeas hdiff hx (b i))
  have hsum : AEStronglyMeasurable
      (fun y ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight
        (fderiv ℝ (fun z ↦ F z y) x (b i))) μ := by
    induction (Finset.univ : Finset (Module.Basis.ofVectorSpaceIndex ℝ H)) using
        Finset.induction_on with
    | empty =>
      simpa using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Y ↦ (0 : H →L[ℝ] E)) μ)
    | insert i s hi ih =>
      refine ((hterm i).add ih).congr (ae_of_all _ fun y ↦ ?_)
      simp [Finset.sum_insert hi]
  exact hsum.congr (ae_of_all _ fun y ↦ (hrepr _).symm)

private lemma aesm_ftaylorSeriesWithin_of_aesm {H Y : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace Y] {μ : Measure Y}
    {U : Set H} (hU : IsOpen U) {F : H → Y → ℝ}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun x ↦ F x y) U) :
    ∀ (m : ℕ) {x : H}, x ∈ U →
      AEStronglyMeasurable (fun y ↦ ftaylorSeriesWithin ℝ (fun z ↦ F z y) U x m) μ := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have h0 : (fun y ↦ ftaylorSeriesWithin ℝ (fun z ↦ F z y) U x 0) =
        fun y ↦ (continuousMultilinearCurryFin0 ℝ H ℝ).symm (F x y) := by
      ext y v
      simp [ftaylorSeriesWithin]
    rw [h0]
    exact (continuousMultilinearCurryFin0 ℝ H ℝ).symm.continuous.comp_aestronglyMeasurable
      (hmeas x hx)
  | succ m ih =>
    intro x hx
    have hlt : ((m : ℕ∞) : ℕ∞ω) < ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast ENat.natCast_lt_top m
    have hdiff_m : ∀ y, DifferentiableOn ℝ
        (fun z ↦ ftaylorSeriesWithin ℝ (fun w ↦ F w y) U z m) U := by
      intro y z hz
      have hser := (hsmooth y).ftaylorSeriesWithin hU.uniqueDiffOn
      exact (hser.fderivWithin m hlt z hz).differentiableWithinAt
    have hfderiv_eq : ∀ y,
        ftaylorSeriesWithin ℝ (fun w ↦ F w y) U x (m + 1) =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ H) ℝ).symm
            (fderiv ℝ (fun z ↦ ftaylorSeriesWithin ℝ (fun w ↦ F w y) U z m) x) := by
      intro y
      have hser := (hsmooth y).ftaylorSeriesWithin hU.uniqueDiffOn
      have hfdw := hser.fderivWithin m hlt x hx
      rw [(hfdw.hasFDerivAt (hU.mem_nhds hx)).fderiv]
      exact (LinearIsometryEquiv.symm_apply_apply
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ H) ℝ)
        (ftaylorSeriesWithin ℝ (fun w ↦ F w y) U x (m + 1))).symm
    have haesm_f := aesm_fderiv_of_aesm hU (fun z hz ↦ ih hz) hdiff_m hx
    exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ H) ℝ).symm.continuous.comp_aestronglyMeasurable haesm_f).congr
      (ae_of_all _ fun y ↦ (hfderiv_eq y).symm)

private lemma contDiffOn_integral_of_local_dom {H Y : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace Y] {μ : Measure Y}
    {U : Set H} {F : H → Y → ℝ}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun x ↦ F x y) U)
    {K : ℕ∞}
    (hdom : ∀ x₀ ∈ U, ∀ (m : ℕ), (m : ℕ∞) ≤ K → ∃ ε > 0, Metric.ball x₀ ε ⊆ U ∧
      ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y, ∀ x ∈ Metric.ball x₀ ε,
        ‖iteratedFDeriv ℝ m (fun z ↦ F z y) x‖ ≤ B y) :
    ContDiffOn ℝ K (fun x ↦ ∫ y, F x y ∂μ) U := by
  intro x₀ hx₀
  rw [contDiffWithinAt_iff_forall_nat_le]
  intro K₀ hK₀
  classical
  choose εf hεf_pos hεf_sub Bf hBf_int hBf_le using
    fun m : Fin (K₀ + 1) ↦ hdom x₀ hx₀ m ((Nat.cast_le.2 (Fin.is_le m)).trans hK₀)
  let s : Finset (Fin (K₀ + 1)) := Finset.univ
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let ε : ℝ := s.inf' hs_ne εf
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun m _ ↦ hεf_pos m
  have hε_le : ∀ m : Fin (K₀ + 1), ε ≤ εf m := fun m ↦ Finset.inf'_le εf (Finset.mem_univ m)
  have hball_sub : Metric.ball x₀ ε ⊆ U :=
    (Metric.ball_subset_ball (hε_le 0)).trans (hεf_sub 0)
  have hball_open : IsOpen (Metric.ball x₀ ε) := Metric.isOpen_ball
  let bound : ℕ → Y → ℝ := fun m y ↦ if hm : m ≤ K₀ then Bf ⟨m, Nat.lt_succ_of_le hm⟩ y else 0
  rw [contDiffWithinAt_nat]
  refine ⟨Metric.ball x₀ ε, ?_, _,
    hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound)
      (p := fun x y ↦ ftaylorSeriesWithin ℝ (fun z ↦ F z y) (Metric.ball x₀ ε) x)
      hball_open ?_ ?_ ?_ ?_⟩
  · rw [insert_eq_of_mem hx₀]
    exact nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hε_pos)
  · intro x hx m _
    exact aesm_ftaylorSeriesWithin_of_aesm hball_open
      (fun z hz ↦ hmeas z (hball_sub hz)) (fun y ↦ (hsmooth y).mono hball_sub) m hx
  · refine ae_of_all _ fun y x hx m hm ↦ ?_
    have hmK : m ≤ K₀ := by exact_mod_cast hm
    simp only [bound, hmK, ↓reduceDIte]
    change ‖iteratedFDerivWithin ℝ m (fun z ↦ F z y) (Metric.ball x₀ ε) x‖ ≤ _
    rw [iteratedFDerivWithin_of_isOpen m hball_open hx]
    exact hBf_le ⟨m, Nat.lt_succ_of_le hmK⟩ y x (Metric.ball_subset_ball (hε_le _) hx)
  · intro m hm
    have hmK : m ≤ K₀ := by exact_mod_cast hm
    simpa [bound, hmK] using hBf_int ⟨m, Nat.lt_succ_of_le hmK⟩
  · exact ae_of_all _ fun y ↦
      ((hsmooth y).mono hball_sub).of_le (by exact_mod_cast le_top) |>.ftaylorSeriesWithin
        hball_open.uniqueDiffOn

private lemma fderiv_integral_apply_of_local_dom {H Y : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace Y] {μ : Measure Y}
    {U : Set H} (hU : IsOpen U) {F : H → Y → ℝ}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hsmooth : ∀ y, ContDiffOn ℝ ∞ (fun x ↦ F x y) U)
    {x₀ : H} (hx₀ : x₀ ∈ U) {ε : ℝ} (hε_pos : 0 < ε) (hε_sub : Metric.ball x₀ ε ⊆ U)
    (hF_int : Integrable (F x₀) μ)
    {B : Y → ℝ} (hB_int : Integrable B μ)
    (hB_le : ∀ y, ∀ x ∈ Metric.ball x₀ ε, ‖fderiv ℝ (fun z ↦ F z y) x‖ ≤ B y)
    (v : H) :
    Integrable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x₀ v) μ ∧
      fderiv ℝ (fun x ↦ ∫ y, F x y ∂μ) x₀ v = ∫ y, fderiv ℝ (fun z ↦ F z y) x₀ v ∂μ := by
  have hdiff_all : ∀ y, DifferentiableOn ℝ (fun z ↦ F z y) U :=
    fun y ↦ (hsmooth y).differentiableOn (by simp)
  have hF'_meas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x₀) μ :=
    aesm_fderiv_of_aesm hU hmeas hdiff_all hx₀
  have hhas : HasFDerivAt (fun x ↦ ∫ y, F x y ∂μ) (∫ y, fderiv ℝ (fun z ↦ F z y) x₀ ∂μ) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun x y ↦ fderiv ℝ (fun z ↦ F z y) x)
      (Metric.ball_mem_nhds x₀ hε_pos) ?_ hF_int hF'_meas
      (ae_of_all _ hB_le) hB_int ?_
    · filter_upwards [Metric.ball_mem_nhds x₀ hε_pos] with x hx
      exact hmeas x (hε_sub hx)
    · exact ae_of_all _ fun y x hx ↦
        ((hdiff_all y x (hε_sub hx)).differentiableAt (hU.mem_nhds (hε_sub hx))).hasFDerivAt
  have hF'_int : Integrable (fun y ↦ fderiv ℝ (fun z ↦ F z y) x₀) μ :=
    hB_int.mono' hF'_meas (ae_of_all _ fun y ↦ hB_le y x₀ (Metric.mem_ball_self hε_pos))
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hF'_int, by
    rw [hhas.fderiv, ← ContinuousLinearMap.integral_apply hF'_int v]⟩

private lemma contDiffOn_fderiv_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {f : H → ℝ} (hf : ContDiffOn ℝ ∞ f U) (v : H) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ f x v) U :=
  ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp))).congr fun x hx ↦ by
    simp [fderivWithin_of_isOpen hU hx]

/-! ### Section 1: Regular Parametric Statistical Models and Information Tensors -/

/-- Auxiliary Fisher information matrix associated to a parametric density `p` and reference
measure `μ`, with `(i, j)` entry `∫ y, p θ y * (∂_i log p_θ(y) * ∂_j log p_θ(y)) ∂μ`. -/
@[expose] def fisherMatrixAux {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (μ : Measure Y)
    (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ y, p θ y *
      (fderiv ℝ (fun x ↦ Real.log (p x y)) θ (EuclideanSpace.single i 1) *
        fderiv ℝ (fun x ↦ Real.log (p x y)) θ (EuclideanSpace.single j 1)) ∂μ

@[simp, grind =]
theorem fisherMatrixAux_apply {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (μ : Measure Y)
    (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fisherMatrixAux p μ θ i j =
      ∫ y, p θ y *
        (fderiv ℝ (fun x ↦ Real.log (p x y)) θ (EuclideanSpace.single i 1) *
          fderiv ℝ (fun x ↦ Real.log (p x y)) θ (EuclideanSpace.single j 1)) ∂μ :=
  rfl

/-- A regular `n`-dimensional parametric statistical model on a measurable sample space `(Y, μ)`
over an open parameter domain `domain : Opens (EuclideanSpace ℝ (Fin n))`, with strictly positive
normalized smooth densities `p_θ(y)`, Cramér/Amari local `μ`-integrable domination of parameter
derivatives of `p_θ` and of `p_θ * log p_{θ'}`, and positive definite Fisher information matrix on
`domain`. -/
structure RegularStatisticalModel (n : ℕ) (Y : Type*) [MeasurableSpace Y] (μ : Measure Y) where
  /-- Open parameter space `Θ ⊆ ℝ^n`. -/
  domain : Opens (EuclideanSpace ℝ (Fin n))
  /-- Parametric probability density `p_θ(y)` with respect to `μ`. -/
  density : EuclideanSpace ℝ (Fin n) → Y → ℝ
  /-- `μ`-a.e. strong measurability of `y ↦ p_θ(y)` for every `θ ∈ domain`. -/
  aesm_density : ∀ θ ∈ (domain : Set _), AEStronglyMeasurable (density θ) μ
  /-- Strict positivity `0 < p_θ(y)` for every `θ ∈ domain` and `y : Y`. -/
  density_pos : ∀ θ ∈ (domain : Set _), ∀ y, 0 < density θ y
  /-- `μ`-integrability of `y ↦ p_θ(y)` for every `θ ∈ domain`. -/
  integrable_density : ∀ θ ∈ (domain : Set _), Integrable (density θ) μ
  /-- Unit normalization `∫ y, p_θ(y) ∂μ = 1` for every `θ ∈ domain`. -/
  integral_density : ∀ θ ∈ (domain : Set _), ∫ y, density θ y ∂μ = 1
  /-- Smoothness `C^∞` in `θ ∈ domain` of `θ ↦ p_θ(y)` for every sample point `y : Y`. -/
  contDiffOn_density : ∀ y, ContDiffOn ℝ ∞ (fun θ ↦ density θ y) (domain : Set _)
  /-- Local `μ`-integrable domination of iterated parameter derivatives of `p_θ(y)`. -/
  local_density_dom :
    ∀ θ₀ ∈ (domain : Set _), ∀ m : ℕ,
      ∃ ε > 0, Metric.ball θ₀ ε ⊆ (domain : Set _) ∧
        ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y, ∀ θ ∈ Metric.ball θ₀ ε,
          ‖iteratedFDeriv ℝ m (fun x ↦ density x y) θ‖ ≤ B y
  /-- Local `μ`-integrable domination of iterated parameter derivatives of the cross-entropy
  integrand `(θ, θ') ↦ p_θ(y) * log p_{θ'}(y)` (and hence of `p_θ log(p_θ / p_{θ'})` and all score
  and log-likelihood-Hessian products). -/
  local_density_mul_log_dom :
    ∀ θ₀ ∈ (domain : Set _), ∀ θ₀' ∈ (domain : Set _), ∀ m : ℕ,
      ∃ ε > 0, Metric.ball θ₀ ε ⊆ (domain : Set _) ∧ Metric.ball θ₀' ε ⊆ (domain : Set _) ∧
        ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y,
          ∀ θ ∈ Metric.ball θ₀ ε, ∀ θ' ∈ Metric.ball θ₀' ε,
            ‖iteratedFDeriv ℝ m
              (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                density q.1 y * Real.log (density q.2 y))
              (θ, θ')‖ ≤ B y
  /-- Positive definiteness of the Fisher information matrix on `domain`. -/
  fisher_posDef : ∀ θ ∈ (domain : Set _), (fisherMatrixAux density μ θ).PosDef

/-- Local `μ`-integrable domination condition for `p_θ(y)^a * p_{θ'}(y)^b` and its iterated
derivatives in `(θ, θ')` up to total order `3` on small balls `B(θ₀, ε) × B(θ₀', ε)` inside
`M.domain`, enabling differentiation of Amari's `α`-divergence and Rényi's `ρ`-divergence under
`∫ ... ∂μ`. -/
@[expose] def HasLocalPowerDominant {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (M : RegularStatisticalModel n Y μ) (a b : ℝ) : Prop :=
  ∀ θ₀ ∈ (M.domain : Set _), ∀ θ₀' ∈ (M.domain : Set _), ∀ m ≤ 3,
    ∃ ε > 0, Metric.ball θ₀ ε ⊆ (M.domain : Set _) ∧ Metric.ball θ₀' ε ⊆ (M.domain : Set _) ∧
      ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y,
        ∀ θ ∈ Metric.ball θ₀ ε, ∀ θ' ∈ Metric.ball θ₀' ε,
          ‖iteratedFDeriv ℝ m
            (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              M.density q.1 y ^ a * M.density q.2 y ^ b) (θ, θ')‖ ≤ B y

theorem HasLocalPowerDominant.def {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (M : RegularStatisticalModel n Y μ) (a b : ℝ) :
    HasLocalPowerDominant M a b ↔
      ∀ θ₀ ∈ (M.domain : Set _), ∀ θ₀' ∈ (M.domain : Set _), ∀ m ≤ 3,
        ∃ ε > 0, Metric.ball θ₀ ε ⊆ (M.domain : Set _) ∧
          Metric.ball θ₀' ε ⊆ (M.domain : Set _) ∧
          ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y,
            ∀ θ ∈ Metric.ball θ₀ ε, ∀ θ' ∈ Metric.ball θ₀' ε,
              ‖iteratedFDeriv ℝ m
                (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                  M.density q.1 y ^ a * M.density q.2 y ^ b) (θ, θ')‖ ≤ B y :=
  Iff.rfl

namespace RegularStatisticalModel

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  (M : RegularStatisticalModel n Y μ)

/-- The model probability measure `P_θ = p_θ · μ` on `Y`. -/
@[expose] def modelMeasure (θ : EuclideanSpace ℝ (Fin n)) : Measure Y :=
  μ.withDensity (fun y ↦ ENNReal.ofReal (M.density θ y))

theorem modelMeasure_def (θ : EuclideanSpace ℝ (Fin n)) :
    M.modelMeasure θ = μ.withDensity (fun y ↦ ENNReal.ofReal (M.density θ y)) :=
  rfl

/-- For every `θ ∈ M.domain`, `M.modelMeasure θ` is a probability measure on `Y`. -/
theorem isProbabilityMeasure_modelMeasure {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    IsProbabilityMeasure (M.modelMeasure θ) where
  measure_univ := by
    rw [modelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (M.integrable_density θ hθ)
        (ae_of_all _ fun y ↦ (M.density_pos θ hθ y).le),
      M.integral_density θ hθ, ENNReal.ofReal_one]

/-- Every model measure `M.modelMeasure θ` is absolutely continuous with respect to `μ`. -/
theorem absolutelyContinuous_modelMeasure_base (θ : EuclideanSpace ℝ (Fin n)) :
    M.modelMeasure θ ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- For `θ ∈ M.domain`, the reference measure `μ` is absolutely continuous with respect to
`M.modelMeasure θ` since `p_θ > 0` everywhere. -/
theorem base_absolutelyContinuous_modelMeasure {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) :
    μ ≪ M.modelMeasure θ := by
  refine withDensity_absolutelyContinuous' (M.aesm_density θ hθ).aemeasurable.ennreal_ofReal ?_
  filter_upwards with y
  exact (ENNReal.ofReal_pos.mpr (M.density_pos θ hθ y)).ne'

/-- Any model measure `M.modelMeasure θ` is absolutely continuous with respect to
`M.modelMeasure θ'` whenever `θ' ∈ M.domain`. -/
theorem absolutelyContinuous_modelMeasure (θ : EuclideanSpace ℝ (Fin n))
    {θ' : EuclideanSpace ℝ (Fin n)} (hθ' : θ' ∈ M.domain) :
    M.modelMeasure θ ≪ M.modelMeasure θ' :=
  (M.absolutelyContinuous_modelMeasure_base θ).trans (M.base_absolutelyContinuous_modelMeasure hθ')

private lemma sigmaFinite_base_of_mem {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    SigmaFinite μ := by
  have _ : IsProbabilityMeasure (M.modelMeasure θ) := M.isProbabilityMeasure_modelMeasure hθ
  have hrec : (M.modelMeasure θ).withDensity (fun y ↦ (ENNReal.ofReal (M.density θ y))⁻¹) = μ :=
    withDensity_inv_same₀ (M.aesm_density θ hθ).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (M.density_pos θ hθ y)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  rw [← hrec]
  refine SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun y ↦ ?_)
  simp [(ENNReal.ofReal_pos.mpr (M.density_pos θ hθ y)).ne']

/-- Radon–Nikodym derivative of `M.modelMeasure θ` with respect to the reference measure `μ`. -/
theorem rnDeriv_modelMeasure_base {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    (M.modelMeasure θ).rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (M.density θ y) := by
  have _ : SigmaFinite μ := M.sigmaFinite_base_of_mem hθ
  exact Measure.rnDeriv_withDensity₀ μ (M.aesm_density θ hθ).aemeasurable.ennreal_ofReal

/-- Radon–Nikodym derivative between `M.modelMeasure θ` and `M.modelMeasure θ'` (`μ`-a.e.). -/
theorem rnDeriv_modelMeasure {θ θ' : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    (M.modelMeasure θ).rnDeriv (M.modelMeasure θ') =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (M.density θ y / M.density θ' y) := by
  have _ : SigmaFinite μ := M.sigmaFinite_base_of_mem hθ
  have _ : IsProbabilityMeasure (M.modelMeasure θ) := M.isProbabilityMeasure_modelMeasure hθ
  have _ : IsProbabilityMeasure (M.modelMeasure θ') := M.isProbabilityMeasure_modelMeasure hθ'
  have hr : (M.modelMeasure θ).rnDeriv (M.modelMeasure θ') =ᵐ[μ]
      fun y ↦ (ENNReal.ofReal (M.density θ' y))⁻¹ * (M.modelMeasure θ).rnDeriv μ y := by
    refine Measure.rnDeriv_withDensity_right (M.modelMeasure θ) μ
      (M.aesm_density θ' hθ').aemeasurable.ennreal_ofReal ?_
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
    exact ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (M.density_pos θ' hθ' y)).ne'
  filter_upwards [hr, M.rnDeriv_modelMeasure_base hθ] with y hy1 hy2
  rw [hy1, hy2, ← ENNReal.ofReal_inv_of_pos (M.density_pos θ' hθ' y),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (M.density_pos θ' hθ' y).le), inv_mul_eq_div]

/-- Expectation `\mathbb{P}_θ[f] = ∫ y, p_θ(y) * f(y) ∂μ` under parameter `θ`. -/
@[expose] def expect (θ : EuclideanSpace ℝ (Fin n)) (f : Y → ℝ) : ℝ :=
  ∫ y, M.density θ y * f y ∂μ

@[simp, grind =]
theorem expect_apply (θ : EuclideanSpace ℝ (Fin n)) (f : Y → ℝ) :
    M.expect θ f = ∫ y, M.density θ y * f y ∂μ :=
  rfl

/-- Log-likelihood `log p_θ(y)`. -/
@[expose] def logLik (θ : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ :=
  Real.log (M.density θ y)

@[simp, grind =]
theorem logLik_apply (θ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    M.logLik θ y = Real.log (M.density θ y) :=
  rfl

/-- First-order coordinate score `∂_i log p_θ(y)` in coordinate direction `i : Fin n`. -/
@[expose] def score (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ :=
  fderiv ℝ (fun x ↦ M.logLik x y) θ (EuclideanSpace.single i 1)

@[simp, grind =]
theorem score_apply (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    M.score i θ y = fderiv ℝ (fun x ↦ M.logLik x y) θ (EuclideanSpace.single i 1) :=
  rfl

/-- Second-order coordinate Hessian `∂_i ∂_j log p_θ(y)` of the log-likelihood. -/
@[expose] def logLikHess (i j : Fin n) (θ : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ :=
  fderiv ℝ (fun x ↦ M.score j x y) θ (EuclideanSpace.single i 1)

@[simp, grind =]
theorem logLikHess_apply (i j : Fin n) (θ : EuclideanSpace ℝ (Fin n)) (y : Y) :
    M.logLikHess i j θ y = fderiv ℝ (fun x ↦ M.score j x y) θ (EuclideanSpace.single i 1) :=
  rfl

/-- Smoothness of `θ ↦ log p_θ(y)` on `M.domain`. -/
theorem contDiffOn_logLik (y : Y) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.logLik θ y) (M.domain : Set _) :=
  (M.contDiffOn_density y).log fun θ hθ ↦ (M.density_pos θ hθ y).ne'

/-- Smoothness of `θ ↦ score i θ y` on `M.domain`. -/
theorem contDiffOn_score (i : Fin n) (y : Y) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.score i θ y) (M.domain : Set _) :=
  contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_logLik y) (EuclideanSpace.single i 1)

/-- Smoothness of `θ ↦ logLikHess i j θ y` on `M.domain`. -/
theorem contDiffOn_logLikHess (i j : Fin n) (y : Y) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.logLikHess i j θ y) (M.domain : Set _) :=
  contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_score j y) (EuclideanSpace.single i 1)

/-- Pointwise identity `∂_i log p_θ(y) = (∂_i p_θ(y)) / p_θ(y)` for `θ ∈ M.domain`. -/
theorem score_eq_fderiv_density_div {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i : Fin n) (y : Y) :
    M.score i θ y =
      fderiv ℝ (fun x ↦ M.density x y) θ (EuclideanSpace.single i 1) / M.density θ y := by
  have hd := ((M.contDiffOn_density y).differentiableOn (by simp) θ hθ).differentiableAt
    (M.domain.isOpen.mem_nhds hθ)
  change fderiv ℝ (fun x ↦ Real.log (M.density x y)) θ (EuclideanSpace.single i 1) = _
  rw [(hd.hasFDerivAt.log (M.density_pos θ hθ y).ne').fderiv]
  simp [div_eq_inv_mul]

/-- Pointwise identity `p_θ(y) * ∂_i log p_θ(y) = ∂_i p_θ(y)` for `θ ∈ M.domain`. -/
theorem density_mul_score {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i : Fin n) (y : Y) :
    M.density θ y * M.score i θ y =
      fderiv ℝ (fun x ↦ M.density x y) θ (EuclideanSpace.single i 1) := by
  rw [M.score_eq_fderiv_density_div hθ i y, mul_div_cancel₀ _ (M.density_pos θ hθ y).ne']

/-- Symmetry of the log-likelihood Hessian `∂_i ∂_j log p_θ(y) = ∂_j ∂_i log p_θ(y)`. -/
theorem logLikHess_symm {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) (y : Y) :
    M.logLikHess i j θ y = M.logLikHess j i θ y := by
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ M.logLik x y) θ :=
    (M.contDiffOn_logLik y).contDiffAt (M.domain.isOpen.mem_nhds hθ)
  have h2 : ∀ a b : Fin n, M.logLikHess a b θ y =
      fderiv ℝ (fderiv ℝ (fun x ↦ M.logLik x y)) θ
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ M.logLik x y)) θ :=
      (((M.contDiffOn_logLik y).fderivWithin M.domain.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr
        fun z hz ↦ (fderivWithin_of_isOpen M.domain.isOpen hz).symm).differentiableOn (by simp)
        θ hθ |>.differentiableAt (M.domain.isOpen.mem_nhds hθ)
    have happ : HasFDerivAt (fun x ↦ M.score b x y)
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
          (fderiv ℝ (fderiv ℝ (fun x ↦ M.logLik x y)) θ)) θ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
        θ hfd.hasFDerivAt
    change fderiv ℝ (fun x ↦ M.score b x y) θ (EuclideanSpace.single a 1) = _
    rw [happ.fderiv]; rfl
  rw [h2 i j, h2 j i]
  exact hcd.isSymmSndFDerivAt (n := ∞) (by simp)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Pointwise identity `p_θ(y) * (∂_i ∂_j log p_θ(y) + ∂_i log p_θ(y) * ∂_j log p_θ(y)) =
∂_i ∂_j p_θ(y)` on `M.domain`. -/
theorem density_mul_logLikHess_add_mul_score {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) (y : Y) :
    M.density θ y * (M.logLikHess i j θ y + M.score i θ y * M.score j θ y) =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1) := by
  have hd := ((M.contDiffOn_density y).differentiableOn (by simp) θ hθ).differentiableAt
    (M.domain.isOpen.mem_nhds hθ)
  have hs := ((M.contDiffOn_score j y).differentiableOn (by simp) θ hθ).differentiableAt
    (M.domain.isOpen.mem_nhds hθ)
  have heq : (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1)) =ᶠ[𝓝 θ]
      (fun x ↦ M.density x y * M.score j x y) := by
    filter_upwards [M.domain.isOpen.mem_nhds hθ] with x hx
    exact (M.density_mul_score hx j y).symm
  have hmul : HasFDerivAt (fun x ↦ M.density x y * M.score j x y)
      (M.density θ y • fderiv ℝ (fun x ↦ M.score j x y) θ +
        M.score j θ y • fderiv ℝ (fun x ↦ M.density x y) θ) θ :=
    hd.hasFDerivAt.mul hs.hasFDerivAt
  rw [heq.fderiv_eq, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← M.density_mul_score hθ i y, logLikHess]
  ring

/-- `AEStronglyMeasurable` property of `y ↦ score i θ y` for `θ ∈ M.domain`. -/
theorem aesm_score {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i : Fin n) :
    AEStronglyMeasurable (M.score i θ) μ :=
  aesm_fderiv_apply_of_aesm M.domain.isOpen
    (fun x hx ↦ (M.aesm_density x hx).aemeasurable.log.aestronglyMeasurable)
    (fun y ↦ (M.contDiffOn_logLik y).differentiableOn (by simp)) hθ (EuclideanSpace.single i 1)

/-- `AEStronglyMeasurable` property of `y ↦ logLikHess i j θ y` for `θ ∈ M.domain`. -/
theorem aesm_logLikHess {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j : Fin n) :
    AEStronglyMeasurable (M.logLikHess i j θ) μ :=
  aesm_fderiv_apply_of_aesm M.domain.isOpen (fun x hx ↦ M.aesm_score hx j)
    (fun y ↦ (M.contDiffOn_score j y).differentiableOn (by simp)) hθ (EuclideanSpace.single i 1)

/-- Zero-mean score identity `\mathbb{P}_θ[∂_i log p_θ] = 0` obtained by differentiating
`∫ y, p_θ(y) ∂μ = 1` under the integral sign. -/
theorem expect_score_eq_zero {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i : Fin n) :
    M.expect θ (M.score i θ) = 0 := by
  obtain ⟨ε, hε_pos, hε_sub, B, hB_int, hB_le⟩ := M.local_density_dom θ hθ 1
  obtain ⟨_, hfd⟩ := fderiv_integral_apply_of_local_dom M.domain.isOpen M.aesm_density
    M.contDiffOn_density hθ hε_pos hε_sub (M.integrable_density θ hθ) hB_int
    (fun y x hx ↦ by simpa [norm_iteratedFDeriv_one] using hB_le y x hx)
    (EuclideanSpace.single i 1)
  have hconst : (fun x ↦ ∫ y, M.density x y ∂μ) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [M.domain.isOpen.mem_nhds hθ] with x hx; exact M.integral_density x hx
  have h0 : fderiv ℝ (fun x ↦ ∫ y, M.density x y ∂μ) θ (EuclideanSpace.single i 1) = 0 := by
    rw [hconst.fderiv_eq, fderiv_const_apply]; rfl
  rw [h0] at hfd
  rw [expect, integral_congr_ae (ae_of_all _ fun y ↦ M.density_mul_score hθ i y), ← hfd]

/-- Integrability of `y ↦ p_θ(y) * score i θ y` for `θ ∈ M.domain`. -/
theorem integrable_density_mul_score {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i : Fin n) : Integrable (fun y ↦ M.density θ y * M.score i θ y) μ := by
  obtain ⟨ε, hε_pos, hε_sub, B, hB_int, hB_le⟩ := M.local_density_dom θ hθ 1
  exact (fderiv_integral_apply_of_local_dom M.domain.isOpen M.aesm_density
    M.contDiffOn_density hθ hε_pos hε_sub (M.integrable_density θ hθ) hB_int
    (fun y x hx ↦ by simpa [norm_iteratedFDeriv_one] using hB_le y x hx)
    (EuclideanSpace.single i 1)).1.congr (ae_of_all _ fun y ↦ (M.density_mul_score hθ i y).symm)

/-- Bartlett's second identity `\mathbb{P}_θ[∂_i ∂_j log p_θ + ∂_i log p_θ ∂_j log p_θ] = 0`
obtained by differentiating `∫ y, ∂_j p_θ(y) ∂μ = 0` under the integral sign. -/
theorem expect_logLikHess_add_mul_score_eq_zero {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) :
    M.expect θ (fun y ↦ M.logLikHess i j θ y + M.score i θ y * M.score j θ y) = 0 := by
  let v_j : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  obtain ⟨ε₁, hε₁_pos, hε₁_sub, B₁, hB₁_int, hB₁_le⟩ := M.local_density_dom θ hθ 1
  obtain ⟨ε₂, hε₂_pos, hε₂_sub, B₂, hB₂_int, hB₂_le⟩ := M.local_density_dom θ hθ 2
  have hsm1 := fun y ↦ contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_density y) v_j
  have hmeas1 : ∀ x ∈ (M.domain : Set _),
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) x v_j) μ :=
    fun x hx ↦ aesm_fderiv_apply_of_aesm M.domain.isOpen M.aesm_density
      (fun y ↦ (M.contDiffOn_density y).differentiableOn (by simp)) hx v_j
  have hint1 : Integrable (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) θ v_j) μ := by
    refine (hB₁_int.const_mul ‖v_j‖).mono' (hmeas1 θ hθ) (ae_of_all _ fun y ↦ ?_)
    calc ‖fderiv ℝ (fun z ↦ M.density z y) θ v_j‖
      _ ≤ ‖fderiv ℝ (fun z ↦ M.density z y) θ‖ * ‖v_j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖v_j‖ * ‖iteratedFDeriv ℝ 1 (fun z ↦ M.density z y) θ‖ := by
        rw [norm_iteratedFDeriv_one, mul_comm]
      _ ≤ ‖v_j‖ * B₁ y :=
        mul_le_mul_of_nonneg_left (hB₁_le y θ (Metric.mem_ball_self hε₁_pos)) (norm_nonneg _)
  have hbound2 : ∀ y, ∀ x ∈ Metric.ball θ ε₂,
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w v_j) x‖ ≤ ‖v_j‖ * B₂ y := by
    intro y x hx
    have hcd : ContDiffAt ℝ ∞ (fderiv ℝ (fun z ↦ M.density z y)) x := by
      have hf := (M.contDiffOn_density y).fderivWithin M.domain.isOpen.uniqueDiffOn
        (m := ∞) (by simp)
      exact (hf.congr fun z hz ↦ (fderivWithin_of_isOpen M.domain.isOpen hz).symm).contDiffAt
        (M.domain.isOpen.mem_nhds (hε₂_sub hx))
    calc ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w v_j) x‖
      _ = ‖iteratedFDeriv ℝ 1 (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w v_j) x‖ :=
        (norm_iteratedFDeriv_one _).symm
      _ ≤ ‖v_j‖ * ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fun z ↦ M.density z y)) x‖ :=
        norm_iteratedFDeriv_clm_apply_const hcd (by exact_mod_cast le_top)
      _ = ‖v_j‖ * ‖iteratedFDeriv ℝ 2 (fun z ↦ M.density z y) x‖ := by
        rw [norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v_j‖ * B₂ y := mul_le_mul_of_nonneg_left (hB₂_le y x hx) (norm_nonneg _)
  obtain ⟨_, hfd2⟩ := fderiv_integral_apply_of_local_dom M.domain.isOpen hmeas1 hsm1 hθ
    hε₂_pos hε₂_sub hint1 (hB₂_int.const_mul ‖v_j‖) hbound2 (EuclideanSpace.single i 1)
  have hzero1 : (fun x ↦ ∫ y, fderiv ℝ (fun z ↦ M.density z y) x v_j ∂μ)
      =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [M.domain.isOpen.mem_nhds hθ] with x hx
    rw [← integral_congr_ae (ae_of_all _ fun y ↦ M.density_mul_score hx j y)]
    exact M.expect_score_eq_zero hx j
  have h0 : fderiv ℝ (fun x ↦ ∫ y, fderiv ℝ (fun z ↦ M.density z y) x v_j ∂μ) θ
      (EuclideanSpace.single i 1) = 0 := by
    rw [hzero1.fderiv_eq, fderiv_const_apply]
    rfl
  rw [h0] at hfd2
  rw [expect, integral_congr_ae
    (ae_of_all _ fun y ↦ M.density_mul_logLikHess_add_mul_score hθ i j y), ← hfd2]

/-! #### Compact Bivariate Derivative Domination for Score and Hessian Products -/

private def crossLog (M : RegularStatisticalModel n Y μ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ :=
  M.density q.1 y * M.logLik q.2 y

private lemma contDiffOn_crossLog (y : Y) :
    ContDiffOn ℝ ∞ (fun q ↦ M.crossLog q y) ((M.domain : Set _) ×ˢ (M.domain : Set _)) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.density q.1 y) ((M.domain : Set _) ×ˢ (M.domain : Set _)) :=
    (M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1
  have h2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M.logLik q.2 y) ((M.domain : Set _) ×ˢ (M.domain : Set _)) :=
    (M.contDiffOn_logLik y).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  exact h1.mul h2

private lemma fderiv_biv_fst {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f q.1) (hg : DifferentiableAt ℝ g q.2) (i : Fin n) :
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f r.1 * g r.2) q
      (EuclideanSpace.single i 1, 0) =
      fderiv ℝ f q.1 (EuclideanSpace.single i 1) * g q.2 := by
  let p₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hfull : HasFDerivAt
      (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f r.1 * g r.2)
      (f q.1 • (fderiv ℝ g q.2).comp p₂ + g q.2 • (fderiv ℝ f q.1).comp p₁) q :=
    (hf.hasFDerivAt.comp q p₁.hasFDerivAt).mul (hg.hasFDerivAt.comp q p₂.hasFDerivAt)
  rw [hfull.fderiv]
  simp [p₁, p₂, mul_comm]

private lemma fderiv_biv_snd {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f q.1) (hg : DifferentiableAt ℝ g q.2) (i : Fin n) :
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f r.1 * g r.2) q
      (0, EuclideanSpace.single i 1) =
      f q.1 * fderiv ℝ g q.2 (EuclideanSpace.single i 1) := by
  let p₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hfull : HasFDerivAt
      (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f r.1 * g r.2)
      (f q.1 • (fderiv ℝ g q.2).comp p₂ + g q.2 • (fderiv ℝ f q.1).comp p₁) q :=
    (hf.hasFDerivAt.comp q p₁.hasFDerivAt).mul (hg.hasFDerivAt.comp q p₂.hasFDerivAt)
  rw [hfull.fderiv]
  simp [p₁, p₂]

private def BivDom (M : RegularStatisticalModel n Y μ)
    (G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Y → ℝ) : Prop :=
  (∀ y, ContDiffOn ℝ ∞ (fun q ↦ G q y) ((M.domain : Set _) ×ˢ (M.domain : Set _))) ∧
  ∀ θ₀ ∈ (M.domain : Set _), ∀ θ₀' ∈ (M.domain : Set _), ∀ m : ℕ,
    ∃ ε > 0, Metric.ball θ₀ ε ⊆ (M.domain : Set _) ∧ Metric.ball θ₀' ε ⊆ (M.domain : Set _) ∧
      ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y,
        ∀ θ ∈ Metric.ball θ₀ ε, ∀ θ' ∈ Metric.ball θ₀' ε,
          ‖iteratedFDeriv ℝ m (fun q ↦ G q y) (θ, θ')‖ ≤ B y

private lemma bivDom_crossLog : M.BivDom M.crossLog :=
  ⟨M.contDiffOn_crossLog, M.local_density_mul_log_dom⟩

private lemma bivDom_fderiv_congr
    {G G' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hG : M.BivDom G)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hcongr : ∀ y, EqOn (fun q ↦ G' q y) (fun q ↦ fderiv ℝ (fun r ↦ G r y) q v)
      ((M.domain : Set _) ×ˢ (M.domain : Set _))) :
    M.BivDom G' := by
  let U2 : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  refine ⟨fun y ↦ ?_, fun θ₀ hθ₀ θ₀' hθ₀' m ↦ ?_⟩
  · have hf := (hG.1 y).fderivWithin hU2.uniqueDiffOn (m := ∞) (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hf).congr fun q hq ↦ by
      have hq' := hcongr y hq
      dsimp only at hq' ⊢
      rw [hq', Function.comp_apply, ContinuousLinearMap.apply_apply,
        fderivWithin_of_isOpen hU2 hq]
  · obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hG.2 θ₀ hθ₀ θ₀' hθ₀' (m + 1)
    refine ⟨ε, hε_pos, hε1, hε2, fun y ↦ ‖v‖ * B y, hB_int.const_mul ‖v‖,
      fun y θ hθ θ' hθ' ↦ ?_⟩
    have hq_mem : (θ, θ') ∈ U2 := ⟨hε1 hθ, hε2 hθ'⟩
    have heq : iteratedFDeriv ℝ m (fun q ↦ G' q y) (θ, θ') =
        iteratedFDeriv ℝ m (fun q ↦ fderiv ℝ (fun r ↦ G r y) q v) (θ, θ') := by
      rw [← iteratedFDerivWithin_of_isOpen m hU2 hq_mem,
        ← iteratedFDerivWithin_of_isOpen m hU2 hq_mem]
      exact iteratedFDerivWithin_congr (hcongr y) hq_mem m
    have hcd : ContDiffAt ℝ ∞ (fderiv ℝ (fun r ↦ G r y)) (θ, θ') := by
      have hf := (hG.1 y).fderivWithin hU2.uniqueDiffOn (m := ∞) (by simp)
      exact (hf.congr fun q hq ↦ (fderivWithin_of_isOpen hU2 hq).symm).contDiffAt
        (hU2.mem_nhds hq_mem)
    rw [heq]
    calc ‖iteratedFDeriv ℝ m (fun q ↦ fderiv ℝ (fun r ↦ G r y) q v) (θ, θ')‖
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ (fun r ↦ G r y)) (θ, θ')‖ :=
        norm_iteratedFDeriv_clm_apply_const hcd (by exact_mod_cast le_top)
      _ = ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) (fun r ↦ G r y) (θ, θ')‖ := by
        rw [norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖ * B y := mul_le_mul_of_nonneg_left (hB_le y θ hθ θ' hθ') (norm_nonneg v)

private lemma diag_dom_of_bivDom
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hG : M.BivDom G) :
    ∀ θ₀ ∈ (M.domain : Set _), ∀ m : ℕ,
      ∃ ε > 0, Metric.ball θ₀ ε ⊆ (M.domain : Set _) ∧
        ∃ B : Y → ℝ, Integrable B μ ∧ ∀ y, ∀ θ ∈ Metric.ball θ₀ ε,
          ‖iteratedFDeriv ℝ m (fun x ↦ G (x, x) y) θ‖ ≤ B y := by
  let diag : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)
  let U2 : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  have hU2 : IsOpen U2 := M.domain.isOpen.prod M.domain.isOpen
  have hpre : diag ⁻¹' U2 = (M.domain : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp [diag, U2]
  intro θ₀ hθ₀ m
  obtain ⟨ε, hε_pos, hε1, _, B, hB_int, hB_le⟩ := hG.2 θ₀ hθ₀ θ₀ hθ₀ m
  let C : ℝ := ∏ _ : Fin m, ‖diag‖
  refine ⟨ε, hε_pos, hε1, fun y ↦ B y * C, hB_int.mul_const C, fun y θ hθ ↦ ?_⟩
  have hθ_mem : θ ∈ (M.domain : Set _) := hε1 hθ
  have hle_m : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
  have hcd_within := (hG.1 y).of_le hle_m
  have heq1 : iteratedFDeriv ℝ m (fun x ↦ G (x, x) y) θ =
      iteratedFDerivWithin ℝ m ((fun q ↦ G q y) ∘ diag) (diag ⁻¹' U2) θ := by
    rw [hpre]
    exact (iteratedFDerivWithin_of_isOpen m M.domain.isOpen hθ_mem).symm
  rw [heq1, diag.iteratedFDerivWithin_comp_right hcd_within hU2.uniqueDiffOn
    (hpre.symm ▸ M.domain.isOpen.uniqueDiffOn) ⟨hθ_mem, hθ_mem⟩ le_rfl,
    iteratedFDerivWithin_of_isOpen m hU2 ⟨hθ_mem, hθ_mem⟩]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (hB_le y θ hθ θ hθ) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private lemma bivDom_density_score (k : Fin n) :
    M.BivDom (fun q y ↦ M.density q.1 y * M.score k q.2 y) := by
  refine M.bivDom_fderiv_congr M.bivDom_crossLog (0, EuclideanSpace.single k 1) fun y q hq ↦ ?_
  dsimp only
  have hf := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
    (M.domain.isOpen.mem_nhds hq.1)
  have hg := ((M.contDiffOn_logLik y).differentiableOn (by simp) q.2 hq.2).differentiableAt
    (M.domain.isOpen.mem_nhds hq.2)
  exact (fderiv_biv_snd hf hg k).symm

private lemma bivDom_fisher (j k : Fin n) :
    M.BivDom (fun q y ↦ M.density q.1 y * (M.score j q.1 y * M.score k q.2 y)) := by
  refine M.bivDom_fderiv_congr (M.bivDom_density_score k) (EuclideanSpace.single j 1, 0)
    fun y q hq ↦ ?_
  dsimp only
  have hf := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
    (M.domain.isOpen.mem_nhds hq.1)
  have hg := ((M.contDiffOn_score k y).differentiableOn (by simp) q.2 hq.2).differentiableAt
    (M.domain.isOpen.mem_nhds hq.2)
  rw [fderiv_biv_fst hf hg j, ← M.density_mul_score hq.1 j y, mul_assoc]

private lemma bivDom_logLikHess (i j : Fin n) :
    M.BivDom (fun q y ↦ M.density q.1 y * M.logLikHess i j q.2 y) := by
  refine M.bivDom_fderiv_congr (M.bivDom_density_score j) (0, EuclideanSpace.single i 1)
    fun y q hq ↦ ?_
  dsimp only
  have hf := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
    (M.domain.isOpen.mem_nhds hq.1)
  have hg := ((M.contDiffOn_score j y).differentiableOn (by simp) q.2 hq.2).differentiableAt
    (M.domain.isOpen.mem_nhds hq.2)
  exact (fderiv_biv_snd hf hg i).symm

private lemma bivDom_expChristoffel1 (i j k : Fin n) :
    M.BivDom (fun q y ↦ M.density q.1 y * (M.logLikHess i j q.2 y * M.score k q.1 y)) := by
  refine M.bivDom_fderiv_congr (M.bivDom_logLikHess i j) (EuclideanSpace.single k 1, 0)
    fun y q hq ↦ ?_
  dsimp only
  have hf := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
    (M.domain.isOpen.mem_nhds hq.1)
  have hg := ((M.contDiffOn_logLikHess i j y).differentiableOn (by simp) q.2 hq.2).differentiableAt
    (M.domain.isOpen.mem_nhds hq.2)
  rw [fderiv_biv_fst hf hg k, ← M.density_mul_score hq.1 k y]
  ring

private lemma bivDom_mixChristoffel1 (i j k : Fin n) :
    M.BivDom (fun q y ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w (EuclideanSpace.single j 1))
        q.1 (EuclideanSpace.single i 1) * M.score k q.2 y) := by
  have hb1 : M.BivDom (fun q y ↦
      fderiv ℝ (fun z ↦ M.density z y) q.1 (EuclideanSpace.single j 1) * M.score k q.2 y) := by
    refine M.bivDom_fderiv_congr (M.bivDom_density_score k) (EuclideanSpace.single j 1, 0)
      fun y q hq ↦ ?_
    dsimp only
    have hf := ((M.contDiffOn_density y).differentiableOn (by simp) q.1 hq.1).differentiableAt
      (M.domain.isOpen.mem_nhds hq.1)
    have hg := ((M.contDiffOn_score k y).differentiableOn (by simp) q.2 hq.2).differentiableAt
      (M.domain.isOpen.mem_nhds hq.2)
    exact (fderiv_biv_fst hf hg j).symm
  refine M.bivDom_fderiv_congr hb1 (EuclideanSpace.single i 1, 0) fun y q hq ↦ ?_
  dsimp only
  have hsm_part1 := contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_density y)
    (EuclideanSpace.single j 1)
  have hf := (hsm_part1.differentiableOn (by simp) q.1 hq.1).differentiableAt
    (M.domain.isOpen.mem_nhds hq.1)
  have hg := ((M.contDiffOn_score k y).differentiableOn (by simp) q.2 hq.2).differentiableAt
    (M.domain.isOpen.mem_nhds hq.2)
  exact (fderiv_biv_fst hf hg i).symm

/-! #### Fundamental Information-Geometric Tensors -/

/-- Fisher information matrix `({}^{\mathrm{F}} g_{ij}(θ))` with `(i, j)` entry
`\mathbb{P}_θ[∂_i log p_θ · ∂_j log p_θ]`. -/
@[expose] def fisherMatrix (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M.expect θ (fun y ↦ M.score i θ y * M.score j θ y)

theorem fisherMatrix_def (θ : EuclideanSpace ℝ (Fin n)) :
    M.fisherMatrix θ = fisherMatrixAux M.density μ θ := rfl

@[simp, grind =]
theorem fisherMatrix_apply (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    M.fisherMatrix θ i j = M.expect θ (fun y ↦ M.score i θ y * M.score j θ y) := rfl

/-- Symmetry of the Fisher information matrix `M.fisherMatrix θ`. -/
theorem fisherMatrix_isSymm (θ : EuclideanSpace ℝ (Fin n)) : (M.fisherMatrix θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fisherMatrix_apply, expect]; congr 1 with y; ring

/-- Positive definiteness of `M.fisherMatrix θ` for every `θ ∈ M.domain`. -/
theorem fisherMatrix_posDef {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    (M.fisherMatrix θ).PosDef := M.fisher_posDef θ hθ

/-- Strict positivity of `\det ({}^{\mathrm{F}} g(θ))` for every `θ ∈ M.domain`. -/
theorem fisherMatrix_det_pos {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    0 < (M.fisherMatrix θ).det := (M.fisherMatrix_posDef hθ).det_pos

/-- Invertibility (`IsUnit`) of `M.fisherMatrix θ` for every `θ ∈ M.domain`. -/
theorem fisherMatrix_isUnit {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    IsUnit (M.fisherMatrix θ) := (M.fisherMatrix_posDef hθ).isUnit

/-- Smoothness (`C^∞`) of each entry `θ ↦ M.fisherMatrix θ i j` on `M.domain`. -/
theorem contDiffOn_fisherMatrix_apply (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.fisherMatrix θ i j) (M.domain : Set _) :=
  contDiffOn_integral_of_local_dom
    (fun x hx ↦ (M.aesm_density x hx).mul ((M.aesm_score hx i).mul (M.aesm_score hx j)))
    (fun y ↦ (M.contDiffOn_density y).mul ((M.contDiffOn_score i y).mul (M.contDiffOn_score j y)))
    fun θ₀ hθ₀ m _ ↦ M.diag_dom_of_bivDom (M.bivDom_fisher i j) θ₀ hθ₀ m

/-- Smoothness (`C^∞`) of the matrix entries `θ ↦ (M.fisherMatrix θ : Fin n → Fin n → ℝ)`. -/
theorem contDiffOn_fisherMatrix :
    ContDiffOn ℝ ∞ (fun θ (i j : Fin n) ↦ M.fisherMatrix θ i j) (M.domain : Set _) := by
  rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
  exact M.contDiffOn_fisherMatrix_apply i j

/-- Integrability of `y ↦ p_θ(y) * (score i θ y * score j θ y)` for `θ ∈ M.domain`. -/
theorem integrable_density_mul_score_mul_score {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) :
    Integrable (fun y ↦ M.density θ y * (M.score i θ y * M.score j θ y)) μ := by
  obtain ⟨ε, hε_pos, _, B, hB_int, hB_le⟩ := M.diag_dom_of_bivDom (M.bivDom_fisher i j) θ hθ 0
  refine hB_int.mono' ((M.aesm_density θ hθ).mul ((M.aesm_score hθ i).mul (M.aesm_score hθ j)))
    (ae_of_all _ fun y ↦ ?_)
  simpa using hB_le y θ (Metric.mem_ball_self hε_pos)

/-- Integrability of `y ↦ p_θ(y) * logLikHess i j θ y` for `θ ∈ M.domain`. -/
theorem integrable_density_mul_logLikHess {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) :
    Integrable (fun y ↦ M.density θ y * M.logLikHess i j θ y) μ := by
  obtain ⟨ε, hε_pos, _, B, hB_int, hB_le⟩ := M.diag_dom_of_bivDom (M.bivDom_logLikHess i j) θ hθ 0
  refine hB_int.mono' ((M.aesm_density θ hθ).mul (M.aesm_logLikHess hθ i j))
    (ae_of_all _ fun y ↦ ?_)
  simpa using hB_le y θ (Metric.mem_ball_self hε_pos)

/-- Negative-Hessian representation `{}^{\mathrm{F}} g_{ij}(θ) = -\mathbb{P}_θ[∂_i ∂_j log p_θ]`. -/
theorem fisherMatrix_eq_neg_expect_logLikHess {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) : M.fisherMatrix θ i j = -M.expect θ (M.logLikHess i j θ) := by
  have hbart := M.expect_logLikHess_add_mul_score_eq_zero hθ i j
  have hsplit : M.expect θ (fun y ↦ M.logLikHess i j θ y + M.score i θ y * M.score j θ y) =
      M.expect θ (M.logLikHess i j θ) + M.fisherMatrix θ i j := by
    simp only [expect, fisherMatrix_apply, mul_add]
    exact integral_add (M.integrable_density_mul_logLikHess hθ i j)
      (M.integrable_density_mul_score_mul_score hθ i j)
  linarith

/-- Exponential connection Christoffel symbol of the first kind
`{}^{(e)}\Gamma_{ijk}(θ) = \mathbb{P}_θ[∂_i ∂_j log p_θ · ∂_k log p_θ]`. -/
@[expose] def expChristoffel1 (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  M.expect θ (fun y ↦ M.logLikHess i j θ y * M.score k θ y)

@[simp, grind =]
theorem expChristoffel1_apply (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    M.expChristoffel1 θ i j k = M.expect θ (fun y ↦ M.logLikHess i j θ y * M.score k θ y) := rfl

/-- Amari–Chentsov skewness tensor of the first kind
`C_{ijk}(θ) = \mathbb{P}_θ[∂_i log p_θ · ∂_j log p_θ · ∂_k log p_θ]`. -/
@[expose] def amariChentsov1 (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  M.expect θ (fun y ↦ M.score i θ y * M.score j θ y * M.score k θ y)

@[simp, grind =]
theorem amariChentsov1_apply (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    M.amariChentsov1 θ i j k =
      M.expect θ (fun y ↦ M.score i θ y * M.score j θ y * M.score k θ y) := rfl

/-- Mixture connection Christoffel symbol of the first kind
`{}^{(m)}\Gamma_{ijk}(θ) = {}^{(e)}\Gamma_{ijk}(θ) + C_{ijk}(θ)`. -/
@[expose] def mixChristoffel1 (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  M.expChristoffel1 θ i j k + M.amariChentsov1 θ i j k

@[simp, grind =]
theorem mixChristoffel1_apply (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    M.mixChristoffel1 θ i j k = M.expChristoffel1 θ i j k + M.amariChentsov1 θ i j k := rfl

/-- Torsion-free symmetry `{}^{(e)}\Gamma_{ijk}(θ) = {}^{(e)}\Gamma_{jik}(θ)` on `M.domain`. -/
theorem expChristoffel1_symm {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    M.expChristoffel1 θ i j k = M.expChristoffel1 θ j i k := by
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [M.logLikHess_symm hθ i j y]

/-- Total symmetry of `C_{ijk}(θ)` in `(i, j)`. -/
theorem amariChentsov1_swap12 (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    M.amariChentsov1 θ i j k = M.amariChentsov1 θ j i k := by
  simp only [amariChentsov1_apply, expect]; congr 1 with y; ring

/-- Total symmetry of `C_{ijk}(θ)` in `(j, k)`. -/
theorem amariChentsov1_swap23 (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    M.amariChentsov1 θ i j k = M.amariChentsov1 θ i k j := by
  simp only [amariChentsov1_apply, expect]; congr 1 with y; ring

/-- Total symmetry of `C_{ijk}(θ)` in `(i, k)`. -/
theorem amariChentsov1_swap13 (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    M.amariChentsov1 θ i j k = M.amariChentsov1 θ k j i := by
  simp only [amariChentsov1_apply, expect]; congr 1 with y; ring

/-- Torsion-free symmetry `{}^{(m)}\Gamma_{ijk}(θ) = {}^{(m)}\Gamma_{jik}(θ)` on `M.domain`. -/
theorem mixChristoffel1_symm {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    M.mixChristoffel1 θ i j k = M.mixChristoffel1 θ j i k := by
  rw [mixChristoffel1_apply, mixChristoffel1_apply, M.expChristoffel1_symm hθ i j k,
    M.amariChentsov1_swap12 θ i j k]

/-- Integrability of the `expChristoffel1` integrand on `M.domain`. -/
theorem integrable_expChristoffel1 {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    Integrable (fun y ↦ M.density θ y * (M.logLikHess i j θ y * M.score k θ y)) μ := by
  obtain ⟨ε, hε_pos, _, B, hB_int, hB_le⟩ :=
    M.diag_dom_of_bivDom (M.bivDom_expChristoffel1 i j k) θ hθ 0
  refine hB_int.mono'
    ((M.aesm_density θ hθ).mul ((M.aesm_logLikHess hθ i j).mul (M.aesm_score hθ k)))
    (ae_of_all _ fun y ↦ ?_)
  simpa using hB_le y θ (Metric.mem_ball_self hε_pos)

private lemma aesm_fderiv2_density {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j : Fin n) :
    AEStronglyMeasurable (fun y ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w (EuclideanSpace.single j 1))
        θ (EuclideanSpace.single i 1)) μ := by
  have hmeas1 : ∀ x ∈ (M.domain : Set _), AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1)) μ :=
    fun x hx ↦ aesm_fderiv_apply_of_aesm M.domain.isOpen M.aesm_density
      (fun y ↦ (M.contDiffOn_density y).differentiableOn (by simp)) hx (EuclideanSpace.single j 1)
  have hsm1 := fun y ↦ contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_density y)
    (EuclideanSpace.single j 1)
  exact aesm_fderiv_apply_of_aesm M.domain.isOpen hmeas1
    (fun y ↦ (hsm1 y).differentiableOn (by simp)) hθ (EuclideanSpace.single i 1)

/-- Integrability of `(∂_i ∂_j p_θ(y)) * score k θ y` on `M.domain`. -/
theorem integrable_fderiv2_density_mul_score {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    Integrable (fun y ↦
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w (EuclideanSpace.single j 1))
        θ (EuclideanSpace.single i 1) * M.score k θ y) μ := by
  obtain ⟨ε, hε_pos, _, B, hB_int, hB_le⟩ :=
    M.diag_dom_of_bivDom (M.bivDom_mixChristoffel1 i j k) θ hθ 0
  refine hB_int.mono' ((M.aesm_fderiv2_density hθ i j).mul (M.aesm_score hθ k))
    (ae_of_all _ fun y ↦ ?_)
  simpa using hB_le y θ (Metric.mem_ball_self hε_pos)

/-- Integrability of the `amariChentsov1` integrand on `M.domain`. -/
theorem integrable_amariChentsov1 {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (i j k : Fin n) :
    Integrable (fun y ↦ M.density θ y * (M.score i θ y * M.score j θ y * M.score k θ y)) μ := by
  have hdiff := (M.integrable_fderiv2_density_mul_score hθ i j k).sub
    (M.integrable_expChristoffel1 hθ i j k)
  refine hdiff.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  have hid := M.density_mul_logLikHess_add_mul_score hθ i j y
  calc fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ M.density z y) w (EuclideanSpace.single j 1))
        θ (EuclideanSpace.single i 1) * M.score k θ y -
        M.density θ y * (M.logLikHess i j θ y * M.score k θ y)
    _ = M.density θ y * (M.logLikHess i j θ y + M.score i θ y * M.score j θ y) * M.score k θ y -
          M.density θ y * (M.logLikHess i j θ y * M.score k θ y) := by rw [← hid]
    _ = M.density θ y * (M.score i θ y * M.score j θ y * M.score k θ y) := by ring

/-- Integral representation `{}^{(m)}\Gamma_{ijk}(θ) = ∫ y, (∂_i ∂_j p_θ(y)) ∂_k log p_θ(y) ∂μ`. -/
theorem mixChristoffel1_eq_integral_fderiv2_density {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (i j k : Fin n) :
    M.mixChristoffel1 θ i j k =
      ∫ y, fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1))
        θ (EuclideanSpace.single i 1) * M.score k θ y ∂μ := by
  rw [mixChristoffel1_apply, expChristoffel1_apply, amariChentsov1_apply, expect, expect,
    ← integral_add (M.integrable_expChristoffel1 hθ i j k) (M.integrable_amariChentsov1 hθ i j k)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hid := M.density_mul_logLikHess_add_mul_score hθ i j y
  calc M.density θ y * (M.logLikHess i j θ y * M.score k θ y) +
        M.density θ y * (M.score i θ y * M.score j θ y * M.score k θ y)
    _ = M.density θ y * (M.logLikHess i j θ y + M.score i θ y * M.score j θ y) * M.score k θ y := by
          ring
    _ = fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1))
          θ (EuclideanSpace.single i 1) * M.score k θ y := by rw [hid]

/-- Smoothness (`C^∞`) of `expChristoffel1` on `M.domain`. -/
theorem contDiffOn_expChristoffel1 (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.expChristoffel1 θ i j k) (M.domain : Set _) :=
  contDiffOn_integral_of_local_dom
    (fun x hx ↦ (M.aesm_density x hx).mul ((M.aesm_logLikHess hx i j).mul (M.aesm_score hx k)))
    (fun y ↦ (M.contDiffOn_density y).mul
      ((M.contDiffOn_logLikHess i j y).mul (M.contDiffOn_score k y)))
    fun θ₀ hθ₀ m _ ↦ M.diag_dom_of_bivDom (M.bivDom_expChristoffel1 i j k) θ₀ hθ₀ m

/-- Smoothness (`C^∞`) of `mixChristoffel1` on `M.domain`. -/
theorem contDiffOn_mixChristoffel1 (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.mixChristoffel1 θ i j k) (M.domain : Set _) := by
  have hsm2 := fun y ↦ contDiffOn_fderiv_apply M.domain.isOpen
    (contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_density y) (EuclideanSpace.single j 1))
    (EuclideanSpace.single i 1)
  have hcd := contDiffOn_integral_of_local_dom (K := (⊤ : ℕ∞))
    (fun x hx ↦ (M.aesm_fderiv2_density hx i j).mul (M.aesm_score hx k))
    (fun y ↦ (hsm2 y).mul (M.contDiffOn_score k y))
    fun θ₀ hθ₀ m _ ↦ M.diag_dom_of_bivDom (M.bivDom_mixChristoffel1 i j k) θ₀ hθ₀ m
  exact hcd.congr fun θ hθ ↦ M.mixChristoffel1_eq_integral_fderiv2_density hθ i j k

/-- Smoothness (`C^∞`) of `amariChentsov1` on `M.domain`. -/
theorem contDiffOn_amariChentsov1 (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ M.amariChentsov1 θ i j k) (M.domain : Set _) := by
  have hsub := (M.contDiffOn_mixChristoffel1 i j k).sub (M.contDiffOn_expChristoffel1 i j k)
  exact hsub.congr fun θ _ ↦ by simp [mixChristoffel1]

/-- Coordinate dual metric compatibility of `{}^{(m)}\nabla` and `{}^{(e)}\nabla` with respect to
the Fisher information metric: `∂_i {}^{\mathrm{F}} g_{jk}(θ) = {}^{(m)}\Gamma_{ijk}(θ) +
{}^{(e)}\Gamma_{ikj}(θ)`. -/
theorem fderiv_fisherMatrix_eq_mixChristoffel1_add_expChristoffel1
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i j k : Fin n) :
    fderiv ℝ (fun x ↦ M.fisherMatrix x j k) θ (EuclideanSpace.single i 1) =
      M.mixChristoffel1 θ i j k + M.expChristoffel1 θ i k j := by
  obtain ⟨ε, hε_pos, hε_sub, B, hB_int, hB_le⟩ :=
    M.diag_dom_of_bivDom (M.bivDom_fisher j k) θ hθ 1
  obtain ⟨_, hfd⟩ := fderiv_integral_apply_of_local_dom M.domain.isOpen
    (F := fun x y ↦ M.density x y * (M.score j x y * M.score k x y))
    (fun x hx ↦ (M.aesm_density x hx).mul ((M.aesm_score hx j).mul (M.aesm_score hx k)))
    (fun y ↦ (M.contDiffOn_density y).mul ((M.contDiffOn_score j y).mul (M.contDiffOn_score k y)))
    hθ hε_pos hε_sub (M.integrable_density_mul_score_mul_score hθ j k) hB_int
    (fun y x hx ↦ by simpa [norm_iteratedFDeriv_one] using hB_le y x hx)
    (EuclideanSpace.single i 1)
  change fderiv ℝ (fun x ↦ ∫ y, M.density x y * (M.score j x y * M.score k x y) ∂μ) θ
      (EuclideanSpace.single i 1) = _
  rw [hfd, M.mixChristoffel1_eq_integral_fderiv2_density hθ i j k, expChristoffel1_apply, expect,
    ← integral_add (M.integrable_fderiv2_density_mul_score hθ i j k)
      (M.integrable_expChristoffel1 hθ i k j)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hev : (fun x ↦ M.density x y * (M.score j x y * M.score k x y)) =ᶠ[𝓝 θ]
      (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1) * M.score k x y) := by
    filter_upwards [M.domain.isOpen.mem_nhds hθ] with x hx
    rw [← M.density_mul_score hx j y, mul_assoc]
  have hs1 := contDiffOn_fderiv_apply M.domain.isOpen (M.contDiffOn_density y)
    (EuclideanSpace.single j 1)
  have hd1 := (hs1.differentiableOn (by simp) θ hθ).differentiableAt (M.domain.isOpen.mem_nhds hθ)
  have hd2 := ((M.contDiffOn_score k y).differentiableOn (by simp) θ hθ).differentiableAt
    (M.domain.isOpen.mem_nhds hθ)
  have hmul : HasFDerivAt
      (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1) * M.score k x y)
      (fderiv ℝ (fun z ↦ M.density z y) θ (EuclideanSpace.single j 1) •
          fderiv ℝ (fun x ↦ M.score k x y) θ +
        M.score k θ y •
          fderiv ℝ (fun x ↦ fderiv ℝ (fun z ↦ M.density z y) x (EuclideanSpace.single j 1)) θ) θ :=
    hd1.hasFDerivAt.mul hd2.hasFDerivAt
  rw [hev.fderiv_eq, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← M.density_mul_score hθ j y, logLikHess]
  ring

/-! #### Second-Kind Connection Coefficients and Skewness Tensor -/

/-- Exponential connection Christoffel symbol of the second kind
`{}^{(e)}\Gamma^k_{ij}(θ) = ∑ ℓ, ({}^{\mathrm{F}} g(θ))^{-1}_{kℓ} {}^{(e)}\Gamma_{ijℓ}(θ)`. -/
@[expose] def expChristoffel2 (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ k l * M.expChristoffel1 θ i j l

@[simp, grind =]
theorem expChristoffel2_apply (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    M.expChristoffel2 θ k i j =
      ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ k l * M.expChristoffel1 θ i j l :=
  rfl

/-- Mixture connection Christoffel symbol of the second kind
`{}^{(m)}\Gamma^k_{ij}(θ) = ∑ ℓ, ({}^{\mathrm{F}} g(θ))^{-1}_{kℓ} {}^{(m)}\Gamma_{ijℓ}(θ)`. -/
@[expose] def mixChristoffel2 (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ k l * M.mixChristoffel1 θ i j l

@[simp, grind =]
theorem mixChristoffel2_apply (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    M.mixChristoffel2 θ k i j =
      ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ k l * M.mixChristoffel1 θ i j l :=
  rfl

/-- Amari–Chentsov tensor of type `(1, 2)` (`C^k_{ij}(θ) = ∑ ℓ, ({}^{\mathrm{F}} g(θ))^{-1}_{kℓ}
C_{ijℓ}(θ)`). -/
@[expose] def amariChentsov2 (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ k l * M.amariChentsov1 θ i j l

@[simp, grind =]
theorem amariChentsov2_apply (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    M.amariChentsov2 θ k i j =
      ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ k l * M.amariChentsov1 θ i j l :=
  rfl

/-- Difference identity `{}^{(m)}\Gamma^k_{ij}(θ) - {}^{(e)}\Gamma^k_{ij}(θ) = C^k_{ij}(θ)`
(`C = {}^{(m)}\nabla - {}^{(e)}\nabla`). -/
theorem mixChristoffel2_sub_expChristoffel2 (θ : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) :
    M.mixChristoffel2 θ k i j - M.expChristoffel2 θ k i j = M.amariChentsov2 θ k i j := by
  simp only [mixChristoffel2_apply, expChristoffel2_apply, amariChentsov2_apply,
    mixChristoffel1_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! #### Parametric Integral Helpers for Wave 2 Divergences (`D_KL`, `D_α`, `D_ρ`) -/

/-- Smoothness (`C^∞`) of `(θ, θ') ↦ ∫ y, p_θ(y) * log p_{θ'}(y) ∂μ` on `M.domain ×ˢ M.domain`. -/
theorem contDiffOn_integral_density_mul_logLik :
    ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∫ y, M.density q.1 y * M.logLik q.2 y ∂μ)
      ((M.domain : Set _) ×ˢ (M.domain : Set _)) := by
  let U2 : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  refine contDiffOn_integral_of_local_dom (U := U2)
    (fun q hq ↦ (M.aesm_density q.1 hq.1).mul
      (M.aesm_density q.2 hq.2).aemeasurable.log.aestronglyMeasurable)
    M.contDiffOn_crossLog fun q₀ hq₀ m _ ↦ ?_
  obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ :=
    M.local_density_mul_log_dom q₀.1 hq₀.1 q₀.2 hq₀.2 m
  refine ⟨ε, hε_pos, ?_, B, hB_int, fun y q hq ↦ ?_⟩
  · rw [← ball_prod_same]
    exact Set.prod_mono hε1 hε2
  · rw [← ball_prod_same] at hq
    exact hB_le y q.1 hq.1 q.2 hq.2

private lemma aesm_rpow_density {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (a : ℝ) :
    AEStronglyMeasurable (fun y ↦ M.density θ y ^ a) μ := by
  have heq : (fun y ↦ M.density θ y ^ a) = fun y ↦ Real.exp (a * Real.log (M.density θ y)) := by
    ext y
    rw [Real.rpow_def_of_pos (M.density_pos θ hθ y), mul_comm]
  rw [heq]
  exact ((M.aesm_density θ hθ).aemeasurable.log.const_mul a).exp.aestronglyMeasurable

/-- Under `HasLocalPowerDominant M a b`, `y ↦ p_θ(y)^a * p_{θ'}(y)^b` is `μ`-integrable for all
`θ, θ' ∈ M.domain`. -/
theorem integrable_power_of_hasLocalPowerDominant {a b : ℝ} (hdom : HasLocalPowerDominant M a b)
    {θ θ' : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (hθ' : θ' ∈ M.domain) :
    Integrable (fun y ↦ M.density θ y ^ a * M.density θ' y ^ b) μ := by
  obtain ⟨ε, hε_pos, _, _, B, hB_int, hB_le⟩ := hdom θ hθ θ' hθ' 0 (Nat.zero_le 3)
  refine hB_int.mono' ((M.aesm_rpow_density hθ a).mul (M.aesm_rpow_density hθ' b))
    (ae_of_all _ fun y ↦ ?_)
  simpa using hB_le y θ (Metric.mem_ball_self hε_pos) θ' (Metric.mem_ball_self hε_pos)

/-- Under `HasLocalPowerDominant M a b`, `(θ, θ') ↦ ∫ y, p_θ(y)^a * p_{θ'}(y)^b ∂μ` is `C^3` on
`M.domain ×ˢ M.domain`. -/
theorem contDiffOn_integral_power {a b : ℝ} (hdom : HasLocalPowerDominant M a b) :
    ContDiffOn ℝ (3 : ℕ)
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∫ y, M.density q.1 y ^ a * M.density q.2 y ^ b ∂μ)
      ((M.domain : Set _) ×ˢ (M.domain : Set _)) := by
  let U2 : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (M.domain : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (M.domain : Set (EuclideanSpace ℝ (Fin n)))
  refine contDiffOn_integral_of_local_dom (K := (3 : ℕ)) (U := U2)
    (fun q hq ↦ (M.aesm_rpow_density hq.1 a).mul (M.aesm_rpow_density hq.2 b))
    (fun y ↦ ?_) fun q₀ hq₀ m hm ↦ ?_
  · have hc1 : ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ M.density q.1 y) U2 :=
      (M.contDiffOn_density y).comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1
    have hc2 : ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ M.density q.2 y) U2 :=
      (M.contDiffOn_density y).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
    exact (hc1.rpow_const_of_ne fun q hq ↦ (M.density_pos q.1 hq.1 y).ne').mul
      (hc2.rpow_const_of_ne fun q hq ↦ (M.density_pos q.2 hq.2 y).ne')
  · have hm3 : m ≤ 3 := Nat.cast_le.mp hm
    obtain ⟨ε, hε_pos, hε1, hε2, B, hB_int, hB_le⟩ := hdom q₀.1 hq₀.1 q₀.2 hq₀.2 m hm3
    refine ⟨ε, hε_pos, ?_, B, hB_int, fun y q hq ↦ ?_⟩
    · rw [← ball_prod_same]
      exact Set.prod_mono hε1 hε2
    · rw [← ball_prod_same] at hq
      exact hB_le y q.1 hq.1 q.2 hq.2

/-! #### Sufficient-Statistic Invariance under Neyman–Fisher Factorization -/

section Sufficiency

variable {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {μ₁ : Measure Y₁}
  {μ₂ : Measure Y₂} (M₁ : RegularStatisticalModel n Y₁ μ₁) (M₂ : RegularStatisticalModel n Y₂ μ₂)

/-- Score pullback `M₁.score i θ y = M₂.score i θ (T y)` under Neyman–Fisher factorization. -/
theorem score_eq_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ} (hh_pos : ∀ y, 0 < h y)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain) (i : Fin n) (y : Y₁) :
    M₁.score i θ y = M₂.score i θ (T y) := by
  have hev : (fun x ↦ M₁.logLik x y) =ᶠ[𝓝 θ] (fun x ↦ M₂.logLik x (T y) + Real.log (h y)) := by
    filter_upwards [M₁.domain.isOpen.mem_nhds hθ] with x hx
    simp [logLik, hfact x hx y, Real.log_mul (M₂.density_pos x (hdom hx) (T y)).ne' (hh_pos y).ne']
  have hd := ((M₂.contDiffOn_logLik (T y)).differentiableOn (by simp) θ (hdom hθ)).differentiableAt
    (M₂.domain.isOpen.mem_nhds (hdom hθ))
  simp only [score_apply, hev.fderiv_eq, (hd.hasFDerivAt.add_const (Real.log (h y))).fderiv]

/-- Log-likelihood Hessian pullback `M₁.logLikHess i j θ y = M₂.logLikHess i j θ (T y)` under
Neyman–Fisher factorization. -/
theorem logLikHess_eq_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ} (hh_pos : ∀ y, 0 < h y)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain) (i j : Fin n) (y : Y₁) :
    M₁.logLikHess i j θ y = M₂.logLikHess i j θ (T y) := by
  have hev : (fun x ↦ M₁.score j x y) =ᶠ[𝓝 θ] (fun x ↦ M₂.score j x (T y)) := by
    filter_upwards [M₁.domain.isOpen.mem_nhds hθ] with x hx
    exact score_eq_sufficient M₁ M₂ hh_pos hdom hfact hx j y
  simp only [logLikHess_apply, hev.fderiv_eq]

/-- Expectation pullback `M₁.expect θ (g ∘ T) = M₂.expect θ g` under Neyman–Fisher factorization. -/
theorem expect_comp_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ}
    (hT : Measurable T) (hh_meas : AEMeasurable h μ₁) (hh_pos : ∀ y, 0 < h y)
    (hmap : (μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T = μ₂)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain)
    {g : Y₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    M₁.expect θ (fun y ↦ g (T y)) = M₂.expect θ g := by
  have hg_prod : AEStronglyMeasurable (fun y₂ ↦ M₂.density θ y₂ * g y₂)
      ((μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T) := by
    rw [hmap]; exact (M₂.aesm_density θ (hdom hθ)).mul hg
  calc M₁.expect θ (fun y ↦ g (T y))
    _ = ∫ y, (ENNReal.ofReal (h y)).toReal • (M₂.density θ (T y) * g (T y)) ∂μ₁ := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_pos y).le, hfact θ hθ y]; ring
    _ = ∫ y, M₂.density θ (T y) * g (T y) ∂(μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))) :=
      (integral_withDensity_eq_integral_toReal_smul₀ hh_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _).symm
    _ = ∫ y₂, M₂.density θ y₂ * g y₂ ∂((μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T) :=
      (integral_map hT.aemeasurable hg_prod).symm
    _ = M₂.expect θ g := by congr 1

/-- Invariance of the Fisher information matrix under sufficient statistics. -/
theorem fisherMatrix_eq_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ}
    (hT : Measurable T) (hh_meas : AEMeasurable h μ₁) (hh_pos : ∀ y, 0 < h y)
    (hmap : (μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T = μ₂)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain) :
    M₁.fisherMatrix θ = M₂.fisherMatrix θ := by
  ext i j
  have hc : M₁.expect θ (fun y ↦ M₁.score i θ y * M₁.score j θ y) =
      M₁.expect θ (fun y ↦ M₂.score i θ (T y) * M₂.score j θ (T y)) := by
    congr 1 with y
    rw [score_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ i y,
      score_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ j y]
  exact hc.trans (expect_comp_sufficient M₁ M₂ hT hh_meas hh_pos hmap hdom hfact hθ
    ((M₂.aesm_score (hdom hθ) i).mul (M₂.aesm_score (hdom hθ) j)))

/-- Invariance of the exponential connection `{}^{(e)}\Gamma_{ijk}` under sufficient statistics. -/
theorem expChristoffel1_eq_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ}
    (hT : Measurable T) (hh_meas : AEMeasurable h μ₁) (hh_pos : ∀ y, 0 < h y)
    (hmap : (μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T = μ₂)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain) :
    M₁.expChristoffel1 θ = M₂.expChristoffel1 θ := by
  ext i j k
  have hc : M₁.expect θ (fun y ↦ M₁.logLikHess i j θ y * M₁.score k θ y) =
      M₁.expect θ (fun y ↦ M₂.logLikHess i j θ (T y) * M₂.score k θ (T y)) := by
    congr 1 with y
    rw [logLikHess_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ i j y,
      score_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ k y]
  exact hc.trans (expect_comp_sufficient M₁ M₂ hT hh_meas hh_pos hmap hdom hfact hθ
    ((M₂.aesm_logLikHess (hdom hθ) i j).mul (M₂.aesm_score (hdom hθ) k)))

/-- Invariance of the Amari–Chentsov skewness tensor `C_{ijk}` under sufficient statistics. -/
theorem amariChentsov1_eq_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ}
    (hT : Measurable T) (hh_meas : AEMeasurable h μ₁) (hh_pos : ∀ y, 0 < h y)
    (hmap : (μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T = μ₂)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain) :
    M₁.amariChentsov1 θ = M₂.amariChentsov1 θ := by
  ext i j k
  have hc : M₁.expect θ (fun y ↦ M₁.score i θ y * M₁.score j θ y * M₁.score k θ y) =
      M₁.expect θ (fun y ↦ M₂.score i θ (T y) * M₂.score j θ (T y) * M₂.score k θ (T y)) := by
    congr 1 with y
    rw [score_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ i y,
      score_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ j y,
      score_eq_sufficient M₁ M₂ hh_pos hdom hfact hθ k y]
  exact hc.trans (expect_comp_sufficient M₁ M₂ hT hh_meas hh_pos hmap hdom hfact hθ
    (((M₂.aesm_score (hdom hθ) i).mul (M₂.aesm_score (hdom hθ) j)).mul
      (M₂.aesm_score (hdom hθ) k)))

/-- Invariance of the mixture connection `{}^{(m)}\Gamma_{ijk}` under sufficient statistics. -/
theorem mixChristoffel1_eq_sufficient {T : Y₁ → Y₂} {h : Y₁ → ℝ}
    (hT : Measurable T) (hh_meas : AEMeasurable h μ₁) (hh_pos : ∀ y, 0 < h y)
    (hmap : (μ₁.withDensity (fun y ↦ ENNReal.ofReal (h y))).map T = μ₂)
    (hdom : (M₁.domain : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (M₂.domain : Set (EuclideanSpace ℝ (Fin n))))
    (hfact : ∀ x ∈ (M₁.domain : Set _), ∀ y, M₁.density x y = M₂.density x (T y) * h y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M₁.domain) :
    M₁.mixChristoffel1 θ = M₂.mixChristoffel1 θ := by
  ext i j k
  rw [mixChristoffel1_apply, mixChristoffel1_apply,
    congrFun (congrFun (congrFun
      (expChristoffel1_eq_sufficient M₁ M₂ hT hh_meas hh_pos hmap hdom hfact hθ) i) j) k,
    congrFun (congrFun (congrFun
      (amariChentsov1_eq_sufficient M₁ M₂ hT hh_meas hh_pos hmap hdom hfact hθ) i) j) k]

end Sufficiency

end RegularStatisticalModel

end Papers.arxiv_2506_12028
