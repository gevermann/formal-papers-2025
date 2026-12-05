module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.MeasureTheory.Geometric.EuclideanFourierDimension
public import PaperLib.MeasureTheory.Geometric.FourierDimension
public import PaperLib.Probability.StochasticProcess.EuclideanGraph
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for the Fourier Dimension of Fractional Brownian Graphs

Core definitions and API for Lee and Tindel (`arXiv:2510.09818v1`), establishing the Fourier
dimension of the graph of a fractional Brownian motion with Hurst parameter `H ∈ (0, 1)`:

1. Graph and image measures (`graphMeasure`, `imageMeasure`), Fourier transforms (`graphFourier`,
   `imageFourier`), and the graph set (`pathGraphSet`).
2. Ordered simplex (`simplexDelta`), Rademacher tuples (`rademacherSet`, `rademacherZeroSum`),
   active/nonzero positions (`activePositions`, `nonZeroPositions`), and embeddings/projections
   (`activeEmb`, `nonZeroEmb`, `extendVar`, `restrictNonZero`, `activeCoeffs`, `nonZeroCoeffs`).
3. Simplex integration-by-parts operations (`phiMinusSign`, `phiPlusSign`, `phiMinusFun`,
   `phiPlusFun`, `partialDeriv`, `SigmaOp`, `SigmaChoice`, `J1`, `J2`, `J3`, `applySigmaSigns`,
   `applySigmaFun`, `simplexOscIntegral`, `sigmaOscIntegral`).
4. Variance kernel (`fbmVarKernel`), repaired/literal Gaussian factors (`fbmGaussianExp`,
   `fbmGaussianExpLiteral`), `2`-partitions (`twoPartitions`), shift tuples (`thetaSet`), and
   singularity integral (`uIntegral`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_09818

/-! ### 1. Graph and Image Measures and Fourier Transforms -/

section GraphAndImageMeasures

/-- Canonical point `(t, B t.toNNReal)` on the 2-dimensional graph of `B : ℝ≥0 → ℝ`. -/
noncomputable def graphPathPt (B : ℝ≥0 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  MeasureTheory.euclideanGraphPt t (WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal))

theorem graphPathPt_def (B : ℝ≥0 → ℝ) (t : ℝ) :
    graphPathPt B t =
      MeasureTheory.euclideanGraphPt t (WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal)) := by
  rfl

@[simp, grind =]
theorem graphPathPt_zero (B : ℝ≥0 → ℝ) (t : ℝ) : graphPathPt B t 0 = t := by rfl

@[simp, grind =]
theorem graphPathPt_one (B : ℝ≥0 → ℝ) (t : ℝ) : graphPathPt B t 1 = B t.toNNReal := by rfl

/-- Continuity on `S` of `t ↦ B t.toNNReal` implies continuity of `graphPathPt B` on `S`. -/
theorem continuousOn_graphPathPt {B : ℝ≥0 → ℝ} {S : Set ℝ}
    (hB : ContinuousOn (fun t : ℝ ↦ B t.toNNReal) S) :
    ContinuousOn (graphPathPt B) S := by
  rw [show graphPathPt B = fun t : ℝ ↦ MeasureTheory.euclideanGraphPt (m := 1) t
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal)) from funext (graphPathPt_def B)]
  exact (continuous_euclideanGraphPt (m := 1)).comp_continuousOn
    (continuousOn_id.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun _ ↦ hB)))

/-- Continuity of `B : ℝ≥0 → ℝ` implies global continuity of `graphPathPt B`. -/
theorem continuous_graphPathPt {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    Continuous (graphPathPt B) :=
  continuousOn_univ.mp (continuousOn_graphPathPt (hB.comp continuous_real_toNNReal).continuousOn)

/-- The graph embedding `t ↦ graphPathPt B t` is injective. -/
theorem injective_graphPathPt (B : ℝ≥0 → ℝ) : Function.Injective (graphPathPt B) := fun _ _ h ↦ by
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h

/-- A.e. measurability of `graphPathPt B` on `[0, 1]` iff `t ↦ B t.toNNReal` is a.e. measurable. -/
theorem aemeasurable_graphPathPt_iff (B : ℝ≥0 → ℝ) :
    AEMeasurable (graphPathPt B) (volume.restrict (Set.Icc (0 : ℝ) 1)) ↔
      AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨fun h ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp_aemeasurable h,
    fun h ↦ ?_⟩
  rw [show graphPathPt B = fun t : ℝ ↦ MeasureTheory.euclideanGraphPt (m := 1) t
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal)) from funext (graphPathPt_def B)]
  have hvec : AEMeasurable (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun _ ↦ h)
  exact (continuous_euclideanGraphPt (m := 1)).measurable.comp_aemeasurable
    (aemeasurable_id.prodMk hvec)

/-- The graph set `{(t, B t) : t ∈ [0, 1]}` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pathGraphSet (B : ℝ≥0 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  MeasureTheory.euclideanGraphSet
    (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal)) (Set.Icc (0 : ℝ) 1)

theorem pathGraphSet_def (B : ℝ≥0 → ℝ) :
    pathGraphSet B = MeasureTheory.euclideanGraphSet
      (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal)) (Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem mem_pathGraphSet_iff {B : ℝ≥0 → ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ pathGraphSet B ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, graphPathPt B t = z := by rfl

/-- `pathGraphSet B` as the image of `Set.Icc 0 1` under `graphPathPt B`. -/
theorem pathGraphSet_eq_image (B : ℝ≥0 → ℝ) :
    pathGraphSet B = graphPathPt B '' Set.Icc (0 : ℝ) 1 := by rfl

/-- If `t ↦ B t.toNNReal` is continuous on `[0, 1]`, then `pathGraphSet B` is closed. -/
theorem pathGraphSet_isClosed {B : ℝ≥0 → ℝ}
    (hB : ContinuousOn (fun t : ℝ ↦ B t.toNNReal) (Set.Icc (0 : ℝ) 1)) :
    IsClosed (pathGraphSet B) := by
  rw [pathGraphSet_eq_image]
  exact (isCompact_Icc.image_of_continuousOn (continuousOn_graphPathPt hB)).isClosed

/-- Occupation graph measure on `ℝ²` pushing forward Lebesgue measure on `[0, 1]` via
`graphPathPt B`. -/
noncomputable def graphMeasure (B : ℝ≥0 → ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (graphPathPt B)

theorem graphMeasure_def (B : ℝ≥0 → ℝ) :
    graphMeasure B = (volume.restrict (Set.Icc (0 : ℝ) 1)).map (graphPathPt B) := by rfl

/-- `graphMeasure B` is a probability measure for a.e. measurable `t ↦ B t.toNNReal` on `[0, 1]`. -/
theorem isProbabilityMeasure_graphMeasure {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IsProbabilityMeasure (graphMeasure B) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [graphMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff ((aemeasurable_graphPathPt_iff B).mpr hB)).mpr hprob

/-- `graphMeasure B` is a probability measure for `ContinuousOn` paths on `[0, 1]`. -/
theorem isProbabilityMeasure_graphMeasure_of_continuousOn {B : ℝ≥0 → ℝ}
    (hB : ContinuousOn (fun t : ℝ ↦ B t.toNNReal) (Set.Icc (0 : ℝ) 1)) :
    IsProbabilityMeasure (graphMeasure B) :=
  isProbabilityMeasure_graphMeasure (hB.aemeasurable measurableSet_Icc)

/-- For continuous `t ↦ B t.toNNReal` on `[0, 1]`, `graphMeasure B (pathGraphSet B)ᶜ = 0`. -/
theorem graphMeasure_compl_pathGraphSet_eq_zero {B : ℝ≥0 → ℝ}
    (hB : ContinuousOn (fun t : ℝ ↦ B t.toNNReal) (Set.Icc (0 : ℝ) 1)) :
    graphMeasure B (pathGraphSet B)ᶜ = 0 := by
  have hmeas_G : MeasurableSet (pathGraphSet B) := (pathGraphSet_isClosed hB).measurableSet
  have hae : AEMeasurable (graphPathPt B) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (aemeasurable_graphPathPt_iff B).mpr (hB.aemeasurable measurableSet_Icc)
  rw [graphMeasure_def, Measure.map_congr hae.ae_eq_mk,
    Measure.map_apply hae.measurable_mk hmeas_G.compl]
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) {t | ¬ hae.mk (graphPathPt B) t ∈ pathGraphSet B} = 0
  rw [← ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae.ae_eq_mk] with t ht hgt
  exact hgt ▸ ⟨t, ht, rfl⟩

/-- Occupation image measure on `ℝ` pushing forward Lebesgue measure on `[0, 1]` via `B`. -/
noncomputable def imageMeasure (B : ℝ≥0 → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ B t.toNNReal)

theorem imageMeasure_def (B : ℝ≥0 → ℝ) :
    imageMeasure B = (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ B t.toNNReal) := by
  rfl

/-- `imageMeasure B` is a probability measure for a.e. measurable `t ↦ B t.toNNReal` on `[0, 1]`. -/
theorem isProbabilityMeasure_imageMeasure {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IsProbabilityMeasure (imageMeasure B) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [imageMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hB).mpr hprob

/-- `imageMeasure B` is the pushforward of `graphMeasure B` along the second coordinate. -/
theorem imageMeasure_eq_map_graphMeasure {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    imageMeasure B = (graphMeasure B).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := by
  have hproj : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hae : AEMeasurable (graphPathPt B) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (aemeasurable_graphPathPt_iff B).mpr hB
  rw [graphMeasure_def, Measure.map_congr hae.ae_eq_mk,
    Measure.map_map hproj.measurable hae.measurable_mk, imageMeasure_def]
  refine Measure.map_congr ?_
  filter_upwards [hae.ae_eq_mk] with t ht
  dsimp only [Function.comp_apply]
  rw [← ht, graphPathPt_one]

private lemma volume_Icc_unit_ne_zero : volume.restrict (Set.Icc (0 : ℝ) 1) ≠ 0 := by
  intro h
  have := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h
  simp at this

/-- Fourier transform of `graphMeasure B` at frequency `(ξ₁, ξ₂) ∈ ℝ²`. -/
noncomputable def graphFourier (B : ℝ≥0 → ℝ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  MeasureTheory.fourierMeasure (graphMeasure B) (WithLp.toLp 2 ![ξ₁, ξ₂])

theorem graphFourier_def (B : ℝ≥0 → ℝ) :
    graphFourier B = fun ξ₁ ξ₂ ↦
      MeasureTheory.fourierMeasure (graphMeasure B) (WithLp.toLp 2 ![ξ₁, ξ₂]) := by rfl

theorem graphFourier_apply (B : ℝ≥0 → ℝ) (ξ₁ ξ₂ : ℝ) :
    graphFourier B ξ₁ ξ₂ =
      MeasureTheory.fourierMeasure (graphMeasure B) (WithLp.toLp 2 ![ξ₁, ξ₂]) := by rfl

/-- Integral representation of `graphFourier B ξ₁ ξ₂` over `[0, 1]`. -/
theorem graphFourier_eq_integral {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ξ₁ ξ₂ : ℝ) :
    graphFourier B ξ₁ ξ₂ =
      ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-((2 * Real.pi * (ξ₁ * t + ξ₂ * B t.toNNReal) : ℝ) : ℂ) * Complex.I) := by
  rw [graphFourier_apply, MeasureTheory.fourierMeasure_def, graphMeasure_def,
    integral_map ((aemeasurable_graphPathPt_iff B).mpr hB)
      (MeasureTheory.measurable_expChar (WithLp.toLp 2 ![ξ₁, ξ₂])).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [MeasureTheory.expChar_def, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, graphPathPt_zero, graphPathPt_one]
  congr 1; push_cast; ring

/-- The norm of `graphFourier B ξ₁ ξ₂` is at most `1`. -/
theorem norm_graphFourier_le_one (B : ℝ≥0 → ℝ) (ξ₁ ξ₂ : ℝ) : ‖graphFourier B ξ₁ ξ₂‖ ≤ 1 := by
  by_cases hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1))
  · have : IsProbabilityMeasure (graphMeasure B) := isProbabilityMeasure_graphMeasure hB
    rw [graphFourier_apply]; exact MeasureTheory.norm_fourierMeasure_le_one _ _
  · have hdirac : graphMeasure B = Measure.dirac Classical.ofNonempty := by
      rw [graphMeasure_def]
      exact Measure.map_of_not_aemeasurable_of_ne_zero (mt (aemeasurable_graphPathPt_iff B).mp hB)
        volume_Icc_unit_ne_zero
    rw [graphFourier_apply, hdirac]
    exact MeasureTheory.norm_fourierMeasure_le_one _ _

/-- Fourier transform of `imageMeasure B` at frequency `ξ₂ ∈ ℝ`. -/
noncomputable def imageFourier (B : ℝ≥0 → ℝ) (ξ₂ : ℝ) : ℂ :=
  MeasureTheory.realMeasureFourier (imageMeasure B) ξ₂

theorem imageFourier_def (B : ℝ≥0 → ℝ) :
    imageFourier B = fun ξ₂ ↦ MeasureTheory.realMeasureFourier (imageMeasure B) ξ₂ := by rfl

theorem imageFourier_apply (B : ℝ≥0 → ℝ) (ξ₂ : ℝ) :
    imageFourier B ξ₂ = MeasureTheory.realMeasureFourier (imageMeasure B) ξ₂ := by rfl

/-- Integral representation of `imageFourier B ξ₂` over `[0, 1]`. -/
theorem imageFourier_eq_integral {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ξ₂ : ℝ) :
    imageFourier B ξ₂ =
      ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-((2 * Real.pi * ξ₂ * B t.toNNReal : ℝ) : ℂ) * Complex.I) := by
  have hint : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (-((2 * Real.pi * x * ξ₂ : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ B t.toNNReal)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  rw [imageFourier_apply, MeasureTheory.realMeasureFourier_def, imageMeasure_def,
    integral_map hB hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [show 2 * Real.pi * B t.toNNReal * ξ₂ = 2 * Real.pi * ξ₂ * B t.toNNReal by ring]

/-- For a.e. measurable `B`, `imageFourier` equals the vertical slice `ξ₁ = 0` of `graphFourier`. -/
theorem imageFourier_eq_graphFourier_zero {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (ξ₂ : ℝ) :
    imageFourier B ξ₂ = graphFourier B 0 ξ₂ := by
  rw [imageFourier_eq_integral hB, graphFourier_eq_integral hB]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring_nf)

/-- The norm of `imageFourier B ξ₂` is at most `1`. -/
theorem norm_imageFourier_le_one (B : ℝ≥0 → ℝ) (ξ₂ : ℝ) : ‖imageFourier B ξ₂‖ ≤ 1 := by
  by_cases hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1))
  · rw [imageFourier_eq_graphFourier_zero hB]; exact norm_graphFourier_le_one B 0 ξ₂
  · have hdirac : imageMeasure B = Measure.dirac Classical.ofNonempty := by
      rw [imageMeasure_def]
      exact Measure.map_of_not_aemeasurable_of_ne_zero hB volume_Icc_unit_ne_zero
    rw [imageFourier_apply, hdirac]
    exact MeasureTheory.norm_realMeasureFourier_le_one _ _

end GraphAndImageMeasures

/-! ### 2. Simplex and Rademacher Sets -/

section SimplexAndRademacher

/-- The open ordered simplex `{u : Fin n → ℝ | 0 < u 0 < ⋯ < u (n - 1) < T}`. -/
def simplexDelta (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ (∀ i, u i < T) ∧ StrictMono u}

@[simp, grind =]
theorem mem_simplexDelta_iff {n : ℕ} {T : ℝ} {u : Fin n → ℝ} :
    u ∈ simplexDelta n T ↔ (∀ i, 0 < u i) ∧ (∀ i, u i < T) ∧ StrictMono u := by rfl

/-- `simplexDelta n T` is an open subset of `Fin n → ℝ`. -/
theorem isOpen_simplexDelta (n : ℕ) (T : ℝ) : IsOpen (simplexDelta n T) := by
  have heq : simplexDelta n T =
      (⋂ i : Fin n, {u : Fin n → ℝ | 0 < u i}) ∩
      (⋂ i : Fin n, {u : Fin n → ℝ | u i < T}) ∩
      (⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {u : Fin n → ℝ | u p.1.1 < u p.1.2}) := by
    ext u
    simp only [mem_simplexDelta_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
    exact ⟨fun ⟨h0, hT, hm⟩ ↦ ⟨⟨h0, hT⟩, fun _ _ h ↦ hm h⟩,
      fun ⟨⟨h0, hT⟩, hm⟩ ↦ ⟨h0, hT, fun _ _ h ↦ hm _ _ h⟩⟩
  rw [heq]
  exact ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))

/-- `simplexDelta n T` is Borel measurable in `Fin n → ℝ`. -/
theorem measurableSet_simplexDelta (n : ℕ) (T : ℝ) : MeasurableSet (simplexDelta n T) :=
  (isOpen_simplexDelta n T).measurableSet

/-- Monotonicity of `simplexDelta` in the upper endpoint `T`. -/
theorem simplexDelta_mono_T {n : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    simplexDelta n T₁ ⊆ simplexDelta n T₂ := fun _ hu ↦
  ⟨hu.1, fun i ↦ lt_of_lt_of_le (hu.2.1 i) hT, hu.2.2⟩

/-- Volume upper bound `volume (simplexDelta n T) ≤ ENNReal.ofReal (T ^ n)` for `0 ≤ T`. -/
theorem volume_simplexDelta_le (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (simplexDelta n T) ≤ ENNReal.ofReal (T ^ n) := by
  have hsub : simplexDelta n T ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) T) :=
    fun _ hu i _ ↦ ⟨hu.1 i, hu.2.1 i⟩
  calc volume (simplexDelta n T)
      ≤ volume (Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) T)) := measure_mono hsub
    _ = ∏ _ : Fin n, volume (Set.Ioo (0 : ℝ) T) := by rw [MeasureTheory.volume_pi, Measure.pi_pi]
    _ = ENNReal.ofReal (T ^ n) := by simp [Real.volume_Ioo, ENNReal.ofReal_pow hT]

/-- The finset of Rademacher sign tuples `{-1, 1}^n`. -/
def rademacherSet (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ ({-1, 1} : Finset ℤ)

@[simp, grind =]
theorem mem_rademacherSet_iff {n : ℕ} {ε : Fin n → ℤ} :
    ε ∈ rademacherSet n ↔ ∀ i, ε i = -1 ∨ ε i = 1 := by simp [rademacherSet]

/-- Every entry of `ε ∈ rademacherSet n` is nonzero. -/
theorem rademacherSet_ne_zero {n : ℕ} {ε : Fin n → ℤ} (hε : ε ∈ rademacherSet n) (i : Fin n) :
    ε i ≠ 0 := by rcases (mem_rademacherSet_iff.mp hε) i with h | h <;> omega

/-- Every entry of `ε ∈ rademacherSet n` has absolute value `1`. -/
theorem rademacherSet_abs_eq_one {n : ℕ} {ε : Fin n → ℤ} (hε : ε ∈ rademacherSet n) (i : Fin n) :
    |ε i| = 1 := by rcases (mem_rademacherSet_iff.mp hε) i with h | h <;> simp [h]

/-- The finset of zero-sum Rademacher tuples of even length `2 * q`. -/
def rademacherZeroSum (q : ℕ) : Finset (Fin (2 * q) → ℤ) :=
  (rademacherSet (2 * q)).filter (fun ε ↦ ∑ i, ε i = 0)

@[simp, grind =]
theorem mem_rademacherZeroSum_iff {q : ℕ} {ε : Fin (2 * q) → ℤ} :
    ε ∈ rademacherZeroSum q ↔ (∀ i, ε i = -1 ∨ ε i = 1) ∧ ∑ i, ε i = 0 := by
  simp [rademacherZeroSum]

end SimplexAndRademacher

/-! ### 3. Active Positions, Partial Embeddings, and Coefficient Projections -/

section ActiveAndNonZeroPositions

/-- Positions in `α : Fin n → Option ℤ` that are active (`some _`, not `none`). -/
def activePositions {n : ℕ} (α : Fin n → Option ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ (α i).isSome)

@[simp, grind =]
theorem mem_activePositions_iff {n : ℕ} {α : Fin n → Option ℤ} {i : Fin n} :
    i ∈ activePositions α ↔ (α i).isSome := by simp [activePositions]

/-- Positions in `α : Fin n → Option ℤ` carrying a nonzero integer entry. -/
def nonZeroPositions {n : ℕ} (α : Fin n → Option ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ α i ≠ none ∧ α i ≠ some 0)

@[simp, grind =]
theorem mem_nonZeroPositions_iff {n : ℕ} {α : Fin n → Option ℤ} {i : Fin n} :
    i ∈ nonZeroPositions α ↔ ∃ z : ℤ, α i = some z ∧ z ≠ 0 := by
  simp only [nonZeroPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  cases α i <;> simp

/-- Every nonzero position is an active position. -/
theorem nonZeroPositions_subset_activePositions {n : ℕ} (α : Fin n → Option ℤ) :
    nonZeroPositions α ⊆ activePositions α := fun _ hi ↦ by
  obtain ⟨z, hz, _⟩ := mem_nonZeroPositions_iff.mp hi
  exact mem_activePositions_iff.mpr (by simp [hz])

/-- Increasing enumeration of `activePositions α` inside `Fin n`. -/
def activeEmb {n : ℕ} (α : Fin n → Option ℤ) : Fin (activePositions α).card ↪o Fin n :=
  (activePositions α).orderEmbOfFin rfl

theorem activeEmb_def {n : ℕ} (α : Fin n → Option ℤ) :
    activeEmb α = (activePositions α).orderEmbOfFin rfl := by rfl

theorem activeEmb_mem {n : ℕ} (α : Fin n → Option ℤ) (k : Fin (activePositions α).card) :
    activeEmb α k ∈ activePositions α := Finset.orderEmbOfFin_mem (activePositions α) rfl k

theorem activeEmb_strictMono {n : ℕ} (α : Fin n → Option ℤ) : StrictMono (activeEmb α) :=
  (activeEmb α).strictMono

/-- Increasing enumeration of `nonZeroPositions α` inside `Fin n`. -/
def nonZeroEmb {n : ℕ} (α : Fin n → Option ℤ) : Fin (nonZeroPositions α).card ↪o Fin n :=
  (nonZeroPositions α).orderEmbOfFin rfl

theorem nonZeroEmb_def {n : ℕ} (α : Fin n → Option ℤ) :
    nonZeroEmb α = (nonZeroPositions α).orderEmbOfFin rfl := by rfl

theorem nonZeroEmb_mem {n : ℕ} (α : Fin n → Option ℤ) (k : Fin (nonZeroPositions α).card) :
    nonZeroEmb α k ∈ nonZeroPositions α := Finset.orderEmbOfFin_mem (nonZeroPositions α) rfl k

theorem nonZeroEmb_strictMono {n : ℕ} (α : Fin n → Option ℤ) : StrictMono (nonZeroEmb α) :=
  (nonZeroEmb α).strictMono

/-- Extend `u : Fin (activePositions α).card → ℝ` to `Fin n → ℝ`, placing `0` on `none` coords. -/
noncomputable def extendVar {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin (activePositions α).card → ℝ) : Fin n → ℝ :=
  Function.extend (activeEmb α) u (fun _ ↦ 0)

theorem extendVar_def {n : ℕ} (α : Fin n → Option ℤ) (u : Fin (activePositions α).card → ℝ) :
    extendVar α u = Function.extend (activeEmb α) u (fun _ ↦ 0) := by rfl

@[simp]
theorem extendVar_activeEmb {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin (activePositions α).card → ℝ) (k : Fin (activePositions α).card) :
    extendVar α u (activeEmb α k) = u k := by
  rw [extendVar_def]; exact (activeEmb α).injective.extend_apply u (fun _ ↦ 0) k

theorem extendVar_of_notMem {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin (activePositions α).card → ℝ) {i : Fin n} (hi : i ∉ activePositions α) :
    extendVar α u i = 0 := by
  rw [extendVar_def]
  exact Function.extend_apply' u (fun _ ↦ 0) i (by rintro ⟨k, rfl⟩; exact hi (activeEmb_mem α k))

@[simp]
theorem extendVar_of_none {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin (activePositions α).card → ℝ) {i : Fin n} (hi : α i = none) :
    extendVar α u i = 0 := extendVar_of_notMem α u (by simp [hi])

/-- Restrict `u : Fin n → ℝ` to the nonzero positions of `α`. -/
def restrictNonZero {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) :
    Fin (nonZeroPositions α).card → ℝ := fun k ↦ u (nonZeroEmb α k)

@[simp]
theorem restrictNonZero_apply {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ)
    (k : Fin (nonZeroPositions α).card) : restrictNonZero α u k = u (nonZeroEmb α k) := by rfl

/-- Integer coefficients of `α` along `activePositions α`. -/
def activeCoeffs {n : ℕ} (α : Fin n → Option ℤ) : Fin (activePositions α).card → ℤ :=
  fun k ↦ (α (activeEmb α k)).getD 0

@[simp]
theorem activeCoeffs_apply {n : ℕ} (α : Fin n → Option ℤ) (k : Fin (activePositions α).card) :
    activeCoeffs α k = (α (activeEmb α k)).getD 0 := by rfl

/-- At `activeEmb α k`, `α` equals `some (activeCoeffs α k)`. -/
theorem some_activeCoeffs {n : ℕ} (α : Fin n → Option ℤ) (k : Fin (activePositions α).card) :
    α (activeEmb α k) = some (activeCoeffs α k) := by
  have hk := mem_activePositions_iff.mp (activeEmb_mem α k)
  rw [activeCoeffs_apply]
  cases h : α (activeEmb α k) <;> simp_all

/-- Integer coefficients of `α` along `nonZeroPositions α`. -/
def nonZeroCoeffs {n : ℕ} (α : Fin n → Option ℤ) : Fin (nonZeroPositions α).card → ℤ :=
  fun k ↦ (α (nonZeroEmb α k)).getD 0

@[simp]
theorem nonZeroCoeffs_apply {n : ℕ} (α : Fin n → Option ℤ) (k : Fin (nonZeroPositions α).card) :
    nonZeroCoeffs α k = (α (nonZeroEmb α k)).getD 0 := by rfl

/-- Every entry of `nonZeroCoeffs α` is nonzero. -/
theorem nonZeroCoeffs_ne_zero {n : ℕ} (α : Fin n → Option ℤ)
    (k : Fin (nonZeroPositions α).card) : nonZeroCoeffs α k ≠ 0 := by
  obtain ⟨z, hz, hzne⟩ := mem_nonZeroPositions_iff.mp (nonZeroEmb_mem α k)
  simpa [nonZeroCoeffs_apply, hz] using hzne

/-- At `nonZeroEmb α k`, `α` equals `some (nonZeroCoeffs α k)`. -/
theorem some_nonZeroCoeffs {n : ℕ} (α : Fin n → Option ℤ) (k : Fin (nonZeroPositions α).card) :
    α (nonZeroEmb α k) = some (nonZeroCoeffs α k) := by
  obtain ⟨z, hz, _⟩ := mem_nonZeroPositions_iff.mp (nonZeroEmb_mem α k)
  simp [nonZeroCoeffs_apply, hz]

private lemma sum_orderEmb_eq {n : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin n)) (f : Fin n → M) :
    ∑ k : Fin S.card, f (S.orderEmbOfFin rfl k) = ∑ i ∈ S, f i := by
  refine Finset.sum_bij (fun k _ ↦ S.orderEmbOfFin rfl k)
    (fun k _ ↦ Finset.orderEmbOfFin_mem S rfl k)
    (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h) ?_ (fun _ _ ↦ rfl)
  intro i hi
  have hi' : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨k, rfl⟩ := hi'
  exact ⟨k, Finset.mem_univ k, rfl⟩

/-- Sum of active coefficients equals the total sum `(α i).getD 0` over `Fin n`. -/
theorem sum_activeCoeffs_eq_sum {n : ℕ} (α : Fin n → Option ℤ) :
    ∑ k, activeCoeffs α k = ∑ i, (α i).getD 0 := by
  simp_rw [activeCoeffs_apply, activeEmb_def]
  rw [sum_orderEmb_eq (activePositions α) (fun i ↦ (α i).getD 0)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_activePositions_iff, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hi
  simp [hi]

/-- Sum of nonzero coefficients equals the total sum `(α i).getD 0` over `Fin n`. -/
theorem sum_nonZeroCoeffs_eq_sum {n : ℕ} (α : Fin n → Option ℤ) :
    ∑ k, nonZeroCoeffs α k = ∑ i, (α i).getD 0 := by
  simp_rw [nonZeroCoeffs_apply, nonZeroEmb_def]
  rw [sum_orderEmb_eq (nonZeroPositions α) (fun i ↦ (α i).getD 0)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_nonZeroPositions_iff] at hi
  cases h : α i with
  | none => simp
  | some z =>
    by_cases hz : z = 0
    · simp [hz]
    · exact False.elim (hi ⟨z, h, hz⟩)

/-- Inner product identity relating `activeCoeffs α` and `extendVar α u`. -/
theorem sum_activeCoeffs_mul_eq {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin (activePositions α).card → ℝ) :
    ∑ k, (activeCoeffs α k : ℝ) * u k = ∑ i, ((α i).getD 0 : ℝ) * extendVar α u i := by
  have heq : ∀ k, ((activeCoeffs α k : ℝ) * u k) =
      ((α (activeEmb α k)).getD 0 : ℝ) * extendVar α u (activeEmb α k) := fun k ↦ by simp
  simp_rw [heq, activeEmb_def]
  rw [sum_orderEmb_eq (activePositions α) (fun i ↦ ((α i).getD 0 : ℝ) * extendVar α u i)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [extendVar_of_notMem α u hi, mul_zero]

end ActiveAndNonZeroPositions

/-! ### 4. Simplex Integration-by-Parts Operations -/

section SimplexIBPOps

/-- Lower-boundary sign operation `Φ_k^-`: erases `k` and, if `0 < k.1`, adds `α k` to `k - 1`. -/
def phiMinusSign {n : ℕ} (k : Fin n) (α : Fin n → Option ℤ) : Fin n → Option ℤ :=
  if 0 < k.1 then
    let kPrev : Fin n := ⟨k.1 - 1, by omega⟩
    Function.update (Function.update α k none) kPrev (Option.map₂ (· + ·) (α kPrev) (α k))
  else
    Function.update α k none

theorem phiMinusSign_def {n : ℕ} (k : Fin n) (α : Fin n → Option ℤ) :
    phiMinusSign k α =
      if 0 < k.1 then
        let kPrev : Fin n := ⟨k.1 - 1, by omega⟩
        Function.update (Function.update α k none) kPrev (Option.map₂ (· + ·) (α kPrev) (α k))
      else Function.update α k none := by rfl

theorem phiMinusSign_apply_zero {n : ℕ} {k : Fin n} (hk : k.1 = 0) (α : Fin n → Option ℤ) :
    phiMinusSign k α = Function.update α k none := by simp [phiMinusSign_def, hk]

theorem phiMinusSign_apply_pos {n : ℕ} {k : Fin n} (hk : 0 < k.1) (α : Fin n → Option ℤ) :
    phiMinusSign k α =
      Function.update (Function.update α k none) ⟨k.1 - 1, by omega⟩
        (Option.map₂ (· + ·) (α ⟨k.1 - 1, by omega⟩) (α k)) := by simp [phiMinusSign_def, hk]

@[simp]
theorem phiMinusSign_self {n : ℕ} (k : Fin n) (α : Fin n → Option ℤ) :
    phiMinusSign k α k = none := by
  by_cases hk : 0 < k.1
  · rw [phiMinusSign_apply_pos hk]
    have hne : k ≠ ⟨k.1 - 1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    simp [hne]
  · rw [phiMinusSign_apply_zero (Nat.eq_zero_of_not_pos hk), Function.update_self]

theorem phiMinusSign_prev {n : ℕ} {k : Fin n} (hk : 0 < k.1) (α : Fin n → Option ℤ) :
    phiMinusSign k α ⟨k.1 - 1, by omega⟩ =
      Option.map₂ (· + ·) (α ⟨k.1 - 1, by omega⟩) (α k) := by
  rw [phiMinusSign_apply_pos hk, Function.update_self]

theorem phiMinusSign_of_ne {n : ℕ} {k i : Fin n} (α : Fin n → Option ℤ)
    (hik : i ≠ k) (hiprev : ∀ hk : 0 < k.1, i ≠ ⟨k.1 - 1, by omega⟩) :
    phiMinusSign k α i = α i := by
  by_cases hk : 0 < k.1
  · rw [phiMinusSign_apply_pos hk, Function.update_of_ne (hiprev hk), Function.update_of_ne hik]
  · rw [phiMinusSign_apply_zero (Nat.eq_zero_of_not_pos hk), Function.update_of_ne hik]

/-- Upper-boundary sign operation `Φ_k^+`: erases `k` and, if `k.1 + 1 < n`, adds `α k` to
`k + 1`. -/
def phiPlusSign {n : ℕ} (k : Fin n) (α : Fin n → Option ℤ) : Fin n → Option ℤ :=
  if hk : k.1 + 1 < n then
    let kNext : Fin n := ⟨k.1 + 1, hk⟩
    Function.update (Function.update α k none) kNext (Option.map₂ (· + ·) (α kNext) (α k))
  else
    Function.update α k none

theorem phiPlusSign_def {n : ℕ} (k : Fin n) (α : Fin n → Option ℤ) :
    phiPlusSign k α =
      if hk : k.1 + 1 < n then
        let kNext : Fin n := ⟨k.1 + 1, hk⟩
        Function.update (Function.update α k none) kNext (Option.map₂ (· + ·) (α kNext) (α k))
      else Function.update α k none := by rfl

theorem phiPlusSign_apply_lt {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) (α : Fin n → Option ℤ) :
    phiPlusSign k α =
      Function.update (Function.update α k none) ⟨k.1 + 1, hk⟩
        (Option.map₂ (· + ·) (α ⟨k.1 + 1, hk⟩) (α k)) := by simp [phiPlusSign_def, hk]

theorem phiPlusSign_apply_last {n : ℕ} {k : Fin n} (hk : ¬ k.1 + 1 < n)
    (α : Fin n → Option ℤ) : phiPlusSign k α = Function.update α k none := by
  simp [phiPlusSign_def, hk]

@[simp]
theorem phiPlusSign_self {n : ℕ} (k : Fin n) (α : Fin n → Option ℤ) :
    phiPlusSign k α k = none := by
  by_cases hk : k.1 + 1 < n
  · rw [phiPlusSign_apply_lt hk]
    have hne : k ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ by simp [Fin.ext_iff] at h
    simp [hne]
  · rw [phiPlusSign_apply_last hk, Function.update_self]

theorem phiPlusSign_next {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) (α : Fin n → Option ℤ) :
    phiPlusSign k α ⟨k.1 + 1, hk⟩ = Option.map₂ (· + ·) (α ⟨k.1 + 1, hk⟩) (α k) := by
  rw [phiPlusSign_apply_lt hk, Function.update_self]

theorem phiPlusSign_of_ne {n : ℕ} {k i : Fin n} (α : Fin n → Option ℤ)
    (hik : i ≠ k) (hinext : ∀ hk : k.1 + 1 < n, i ≠ ⟨k.1 + 1, hk⟩) :
    phiPlusSign k α i = α i := by
  by_cases hk : k.1 + 1 < n
  · rw [phiPlusSign_apply_lt hk, Function.update_of_ne (hinext hk), Function.update_of_ne hik]
  · rw [phiPlusSign_apply_last hk, Function.update_of_ne hik]

/-- Lower-boundary substitution `Φ_k^-(G)` on functions `(Fin n → ℝ) → ℝ`. -/
def phiMinusFun {n : ℕ} (k : Fin n) (G : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  if 0 < k.1 then fun u ↦ G (Function.update u k (u ⟨k.1 - 1, by omega⟩))
  else fun u ↦ G (Function.update u k 0)

theorem phiMinusFun_def {n : ℕ} (k : Fin n) (G : (Fin n → ℝ) → ℝ) :
    phiMinusFun k G =
      if 0 < k.1 then fun u ↦ G (Function.update u k (u ⟨k.1 - 1, by omega⟩))
      else fun u ↦ G (Function.update u k 0) := by rfl

theorem phiMinusFun_apply_zero {n : ℕ} {k : Fin n} (hk : k.1 = 0)
    (G : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    phiMinusFun k G u = G (Function.update u k 0) := by simp [phiMinusFun_def, hk]

theorem phiMinusFun_apply_pos {n : ℕ} {k : Fin n} (hk : 0 < k.1)
    (G : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    phiMinusFun k G u = G (Function.update u k (u ⟨k.1 - 1, by omega⟩)) := by
  simp [phiMinusFun_def, hk]

/-- Upper-boundary substitution `Φ_k^+(G)` on functions `(Fin n → ℝ) → ℝ`. -/
def phiPlusFun {n : ℕ} (T : ℝ) (k : Fin n) (G : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  if hk : k.1 + 1 < n then fun u ↦ G (Function.update u k (u ⟨k.1 + 1, hk⟩))
  else fun u ↦ G (Function.update u k T)

theorem phiPlusFun_def {n : ℕ} (T : ℝ) (k : Fin n) (G : (Fin n → ℝ) → ℝ) :
    phiPlusFun T k G =
      if hk : k.1 + 1 < n then fun u ↦ G (Function.update u k (u ⟨k.1 + 1, hk⟩))
      else fun u ↦ G (Function.update u k T) := by rfl

theorem phiPlusFun_apply_lt {n : ℕ} (T : ℝ) {k : Fin n} (hk : k.1 + 1 < n)
    (G : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    phiPlusFun T k G u = G (Function.update u k (u ⟨k.1 + 1, hk⟩)) := by simp [phiPlusFun_def, hk]

theorem phiPlusFun_apply_last {n : ℕ} (T : ℝ) {k : Fin n} (hk : ¬ k.1 + 1 < n)
    (G : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    phiPlusFun T k G u = G (Function.update u k T) := by simp [phiPlusFun_def, hk]

/-- Partial derivative `∂_{u_k} G` with respect to the `k`-th coordinate. -/
noncomputable def partialDeriv {n : ℕ} (k : Fin n) (G : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun u ↦ deriv (fun t ↦ G (Function.update u k t)) (u k)

theorem partialDeriv_apply {n : ℕ} (k : Fin n) (G : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    partialDeriv k G u = deriv (fun t ↦ G (Function.update u k t)) (u k) := by rfl

/-- Elementary integration-by-parts operations applied at odd (0-based even) coordinates. -/
inductive SigmaOp
  /-- Evaluate at the lower simplex boundary (`Φ^-`). -/
  | phiMinus
  /-- Evaluate at the upper simplex boundary (`Φ^+`). -/
  | phiPlus
  /-- Differentiate with respect to the coordinate (`∂`). -/
  | deriv
  deriving DecidableEq

/-- Explicit `Fintype` instance on `SigmaOp` (scoped to `Papers.arxiv_2510_09818`). -/
scoped instance instFintypeSigmaOp : Fintype SigmaOp where
  elems := ⟨[SigmaOp.phiMinus, SigmaOp.phiPlus, SigmaOp.deriv], by decide⟩
  complete x := by cases x <;> simp

/-- A tuple of `q` operations indexed by `Fin q` acting on 0-based even coordinates `2 * j`. -/
abbrev SigmaChoice (q : ℕ) := Fin q → SigmaOp

/-- Indices `j : Fin q` where `σ j = .phiMinus`. -/
def J1 {q : ℕ} (σ : SigmaChoice q) : Finset (Fin q) :=
  Finset.univ.filter (fun j ↦ σ j = .phiMinus)

@[simp, grind =]
theorem mem_J1_iff {q : ℕ} {σ : SigmaChoice q} {j : Fin q} :
    j ∈ J1 σ ↔ σ j = .phiMinus := by simp [J1]

/-- Indices `j : Fin q` where `σ j = .phiPlus`. -/
def J2 {q : ℕ} (σ : SigmaChoice q) : Finset (Fin q) :=
  Finset.univ.filter (fun j ↦ σ j = .phiPlus)

theorem J2_def {q : ℕ} (σ : SigmaChoice q) :
    J2 σ = Finset.univ.filter (fun j ↦ σ j = .phiPlus) := by rfl

@[simp, grind =]
theorem mem_J2_iff {q : ℕ} {σ : SigmaChoice q} {j : Fin q} :
    j ∈ J2 σ ↔ σ j = .phiPlus := by simp [J2]

/-- Indices `j : Fin q` where `σ j = .deriv`. -/
def J3 {q : ℕ} (σ : SigmaChoice q) : Finset (Fin q) :=
  Finset.univ.filter (fun j ↦ σ j = .deriv)

@[simp, grind =]
theorem mem_J3_iff {q : ℕ} {σ : SigmaChoice q} {j : Fin q} :
    j ∈ J3 σ ↔ σ j = .deriv := by simp [J3]

theorem disjoint_J1_J2 {q : ℕ} (σ : SigmaChoice q) : Disjoint (J1 σ) (J2 σ) :=
  Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    rw [mem_J1_iff] at hj1; rw [mem_J2_iff] at hj2; rw [hj1] at hj2; cases hj2

theorem disjoint_J1_J3 {q : ℕ} (σ : SigmaChoice q) : Disjoint (J1 σ) (J3 σ) :=
  Finset.disjoint_left.mpr fun j hj1 hj3 ↦ by
    rw [mem_J1_iff] at hj1; rw [mem_J3_iff] at hj3; rw [hj1] at hj3; cases hj3

theorem disjoint_J2_J3 {q : ℕ} (σ : SigmaChoice q) : Disjoint (J2 σ) (J3 σ) :=
  Finset.disjoint_left.mpr fun j hj2 hj3 ↦ by
    rw [mem_J2_iff] at hj2; rw [mem_J3_iff] at hj3; rw [hj2] at hj3; cases hj3

theorem J1_union_J2_union_J3 {q : ℕ} (σ : SigmaChoice q) :
    J1 σ ∪ J2 σ ∪ J3 σ = Finset.univ := by
  ext j; simp only [Finset.mem_union, mem_J1_iff, mem_J2_iff, mem_J3_iff, Finset.mem_univ, iff_true]
  cases σ j <;> simp

theorem card_J1_union_J2_add_J3 {q : ℕ} (σ : SigmaChoice q) :
    (J1 σ ∪ J2 σ).card + (J3 σ).card = q := by
  have hdisj : Disjoint (J1 σ ∪ J2 σ) (J3 σ) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_J1_J3 σ, disjoint_J2_J3 σ⟩
  rw [← Finset.card_union_of_disjoint hdisj, J1_union_J2_union_J3, Finset.card_univ,
    Fintype.card_fin]

/-- Apply boundary sign operations of `σ` sequentially at even positions `2 * j` of `ε`. -/
def applySigmaSigns {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) : Fin (2 * q) → Option ℤ :=
  (List.finRange q).foldl
    (fun α j ↦
      let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
      match σ j with
      | .phiMinus => phiMinusSign k α
      | .phiPlus => phiPlusSign k α
      | .deriv => α)
    (fun i ↦ some (ε i))

theorem applySigmaSigns_def {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    applySigmaSigns σ ε =
      (List.finRange q).foldl
        (fun α j ↦
          let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
          match σ j with
          | .phiMinus => phiMinusSign k α
          | .phiPlus => phiPlusSign k α
          | .deriv => α)
        (fun i ↦ some (ε i)) := by rfl

private def sigmaSignStep {q : ℕ} (σ : SigmaChoice q) (α : Fin (2 * q) → Option ℤ) (j : Fin q) :
    Fin (2 * q) → Option ℤ :=
  let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
  match σ j with
  | .phiMinus => phiMinusSign k α
  | .phiPlus => phiPlusSign k α
  | .deriv => α

private def sigmaSignPrefix {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) (m : ℕ) :
    Fin (2 * q) → Option ℤ := fun i ↦
  if i.1 % 2 = 0 then
    let j : Fin q := ⟨i.1 / 2, by omega⟩
    if j.1 < m then (if σ j = .deriv then some (ε i) else none) else some (ε i)
  else
    let j : Fin q := ⟨i.1 / 2, by omega⟩
    some (ε i + (if j.1 < m ∧ σ j = .phiPlus then ε ⟨2 * j.1, by omega⟩ else 0) +
      if hj : j.1 + 1 < q then
        if j.1 + 1 < m ∧ σ ⟨j.1 + 1, hj⟩ = .phiMinus then ε ⟨2 * j.1 + 2, by omega⟩ else 0
      else 0)

private lemma sigmaSignPrefix_zero {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    sigmaSignPrefix σ ε 0 = fun i ↦ some (ε i) := by
  funext i; dsimp only [sigmaSignPrefix]
  by_cases h : i.1 % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.not_lt_zero, false_and, add_zero]
    split_ifs <;> simp

private lemma sigmaSignPrefix_self {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ)
    {m : ℕ} (hm : m < q) :
    sigmaSignPrefix σ ε m ⟨2 * m, by omega⟩ = some (ε ⟨2 * m, by omega⟩) := by
  dsimp only [sigmaSignPrefix]
  simp [show (2 * m) % 2 = 0 by omega]

private lemma sigmaSignStep_prefix {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ)
    {m : ℕ} (hm : m < q) :
    sigmaSignStep σ (sigmaSignPrefix σ ε m) ⟨m, hm⟩ = sigmaSignPrefix σ ε (m + 1) := by
  let k₀ : Fin (2 * q) := ⟨2 * m, by omega⟩
  have hself : sigmaSignPrefix σ ε m k₀ = some (ε k₀) := sigmaSignPrefix_self σ ε hm
  have hdiv_k0 : k₀.1 / 2 = m := by dsimp only [k₀]; omega
  have hev_k0 : k₀.1 % 2 = 0 := by dsimp only [k₀]; omega
  have hk_lt : k₀.1 + 1 < 2 * q := by dsimp only [k₀]; omega
  have hcond_eq : ∀ {i : Fin (2 * q)} (hev : ¬ i.1 % 2 = 0)
      (h1_no : i.1 / 2 = m → σ ⟨m, hm⟩ ≠ .phiPlus)
      (h2_no : i.1 / 2 + 1 = m → σ ⟨m, hm⟩ ≠ .phiMinus),
      sigmaSignPrefix σ ε m i = sigmaSignPrefix σ ε (m + 1) i := by
    intro i hev h1_no h2_no
    dsimp only [sigmaSignPrefix]; simp only [hev, ↓reduceIte]
    have h1 : (i.1 / 2 < m ∧ σ ⟨i.1 / 2, by omega⟩ = .phiPlus) ↔
        (i.1 / 2 < m + 1 ∧ σ ⟨i.1 / 2, by omega⟩ = .phiPlus) := by
      refine ⟨fun ⟨hlt, hs⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hs⟩, fun ⟨hlt, hs⟩ ↦ ?_⟩
      by_cases hjm : i.1 / 2 = m
      · exact absurd ((Fin.ext hjm : (⟨i.1 / 2, by omega⟩ : Fin q) = ⟨m, hm⟩) ▸ hs) (h1_no hjm)
      · exact ⟨by omega, hs⟩
    simp only [h1]; congr 1; congr 1
    by_cases hj : i.1 / 2 + 1 < q
    · have h2 : (i.1 / 2 + 1 < m ∧ σ ⟨i.1 / 2 + 1, hj⟩ = .phiMinus) ↔
          (i.1 / 2 + 1 < m + 1 ∧ σ ⟨i.1 / 2 + 1, hj⟩ = .phiMinus) := by
        refine ⟨fun ⟨hlt, hs⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hs⟩, fun ⟨hlt, hs⟩ ↦ ?_⟩
        by_cases hjm : i.1 / 2 + 1 = m
        · exact absurd ((Fin.ext hjm : (⟨i.1 / 2 + 1, hj⟩ : Fin q) = ⟨m, hm⟩) ▸ hs) (h2_no hjm)
        · exact ⟨by omega, hs⟩
      simp only [hj, ↓reduceDIte, h2]
    · simp only [hj, ↓reduceDIte]
  cases hσ : σ ⟨m, hm⟩ with
  | deriv =>
    rw [show sigmaSignStep σ (sigmaSignPrefix σ ε m) ⟨m, hm⟩ = sigmaSignPrefix σ ε m by
      simp [sigmaSignStep, hσ]]
    funext i
    by_cases hev : i.1 % 2 = 0
    · dsimp only [sigmaSignPrefix]; simp only [hev, ↓reduceIte]
      by_cases hjm : i.1 / 2 = m
      · simp [hjm, hσ]
      · simp [show (i.1 / 2 < m) ↔ (i.1 / 2 < m + 1) by omega]
    · exact hcond_eq hev (fun _ ↦ by simp [hσ]) (fun _ ↦ by simp [hσ])
  | phiMinus =>
    rw [show sigmaSignStep σ (sigmaSignPrefix σ ε m) ⟨m, hm⟩ =
      phiMinusSign k₀ (sigmaSignPrefix σ ε m) by simp [sigmaSignStep, hσ, k₀]]
    funext i
    by_cases hik : i = k₀
    · subst hik; rw [phiMinusSign_self]
      dsimp only [sigmaSignPrefix]
      simp [hev_k0, hdiv_k0, hσ]
    · by_cases hiprev : ∃ hk : 0 < k₀.1, i = ⟨k₀.1 - 1, by omega⟩
      · obtain ⟨hk, rfl⟩ := hiprev
        rw [phiMinusSign_prev hk, hself]
        have hmpos : 0 < m := by dsimp only [k₀] at hk; omega
        have hmod : (k₀.1 - 1) % 2 = 1 := by dsimp only [k₀]; omega
        have hdiv : (k₀.1 - 1) / 2 = m - 1 := by dsimp only [k₀]; omega
        have hdiv1 : m - 1 + 1 = m := by omega
        have hid : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * q)) = k₀ :=
          Fin.ext (by dsimp only [k₀]; omega)
        dsimp only [sigmaSignPrefix]
        simp [hmod, hdiv, hdiv1, hm, hσ, hid, Option.map₂, show m - 1 < m by omega,
          show m - 1 < m + 1 by omega]
      · push Not at hiprev
        rw [phiMinusSign_of_ne _ hik hiprev]
        by_cases hev : i.1 % 2 = 0
        · have hjm : i.1 / 2 ≠ m := fun h ↦ hik (Fin.ext (by dsimp only [k₀]; omega))
          dsimp only [sigmaSignPrefix]
          simp only [hev, ↓reduceIte, show (i.1 / 2 < m) ↔ (i.1 / 2 < m + 1) by omega]
        · exact hcond_eq hev (fun _ ↦ by simp [hσ]) fun heq _ ↦
            hiprev (by dsimp only [k₀]; omega) (Fin.ext (by dsimp only [k₀]; omega))
  | phiPlus =>
    rw [show sigmaSignStep σ (sigmaSignPrefix σ ε m) ⟨m, hm⟩ =
      phiPlusSign k₀ (sigmaSignPrefix σ ε m) by simp [sigmaSignStep, hσ, k₀]]
    funext i
    by_cases hik : i = k₀
    · subst hik; rw [phiPlusSign_self]
      dsimp only [sigmaSignPrefix]
      simp [hev_k0, hdiv_k0, hσ]
    · by_cases hinext : i = ⟨k₀.1 + 1, hk_lt⟩
      · subst hinext; rw [phiPlusSign_next hk_lt, hself]
        have hmod : (k₀.1 + 1) % 2 = 1 := by dsimp only [k₀]; omega
        have hdiv : (k₀.1 + 1) / 2 = m := by dsimp only [k₀]; omega
        dsimp only [sigmaSignPrefix]
        simp only [hmod, one_ne_zero, ↓reduceIte, hdiv, Nat.lt_irrefl, false_and,
          Nat.lt_succ_self, true_and, hσ, Option.map₂, Option.bind_some, Option.map_some]
        by_cases hj : m + 1 < q
        · simp [hj, show ¬ m + 1 < m by omega]; ring
        · simp [hj]; ring
      · rw [phiPlusSign_of_ne _ hik (fun _ ↦ hinext)]
        by_cases hev : i.1 % 2 = 0
        · have hjm : i.1 / 2 ≠ m := fun h ↦ hik (Fin.ext (by dsimp only [k₀]; omega))
          dsimp only [sigmaSignPrefix]
          simp only [hev, ↓reduceIte, show (i.1 / 2 < m) ↔ (i.1 / 2 < m + 1) by omega]
        · exact hcond_eq hev (fun heq _ ↦ hinext (Fin.ext (by dsimp only [k₀]; omega)))
            (fun _ ↦ by simp [hσ])

private lemma applySigmaSigns_eq_prefix {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    ∀ m ≤ q, ((List.finRange q).take m).foldl (sigmaSignStep σ) (fun i ↦ some (ε i)) =
      sigmaSignPrefix σ ε m := fun m ↦ by
  induction m with
  | zero => intro _; simp [sigmaSignPrefix_zero]
  | succ m ih =>
    intro hm
    have htake : (List.finRange q).take (m + 1) = (List.finRange q).take m ++ [⟨m, hm⟩] := by
      have hm_len : m < (List.finRange q).length := by simpa using hm
      rw [List.take_add_one, List.getElem?_eq_getElem hm_len, Option.toList_some,
        List.getElem_finRange]
      rfl
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_succ_le hm), sigmaSignStep_prefix σ ε hm]

/-- Closed-form evaluation of `applySigmaSigns σ ε` at even (0-based) positions `2 * j`. -/
theorem applySigmaSigns_even {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) (j : Fin q) :
    applySigmaSigns σ ε ⟨2 * j.1, by omega⟩ =
      if σ j = .deriv then some (ε ⟨2 * j.1, by omega⟩) else none := by
  have h := congrFun (applySigmaSigns_eq_prefix σ ε q le_rfl) ⟨2 * j.1, by omega⟩
  rw [List.take_of_length_le (by simp)] at h
  change applySigmaSigns σ ε ⟨2 * j.1, by omega⟩ = _ at h
  rw [h]; dsimp only [sigmaSignPrefix]
  have hev : (2 * j.1) % 2 = 0 := by omega
  simp [hev, j.2]

/-- Closed-form evaluation of `applySigmaSigns σ ε` at odd (0-based) positions `2 * j + 1`. -/
theorem applySigmaSigns_odd {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) (j : Fin q) :
    applySigmaSigns σ ε ⟨2 * j.1 + 1, by omega⟩ =
      some (ε ⟨2 * j.1 + 1, by omega⟩ +
        (if σ j = .phiPlus then ε ⟨2 * j.1, by omega⟩ else 0) +
        (if hj : j.1 + 1 < q then
          if σ ⟨j.1 + 1, hj⟩ = .phiMinus then ε ⟨2 * j.1 + 2, by omega⟩ else 0
        else 0)) := by
  have h := congrFun (applySigmaSigns_eq_prefix σ ε q le_rfl) ⟨2 * j.1 + 1, by omega⟩
  rw [List.take_of_length_le (by simp)] at h
  change applySigmaSigns σ ε ⟨2 * j.1 + 1, by omega⟩ = _ at h
  rw [h]; dsimp only [sigmaSignPrefix]
  have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
  have hj1 : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp only [hmod, one_ne_zero, ↓reduceIte, hj1, j.2, true_and]
  congr 1; by_cases hj : j.1 + 1 < q <;> simp [hj]

private lemma fin_sum_univ_two_mul {q : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * q) → M) :
    ∑ i : Fin (2 * q), f i = ∑ j : Fin q, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin q × Fin 2 ≃ Fin (2 * q) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun _ ↦ by ext; dsimp only; omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_two]; simp [e]

/-- Exact sum identity: `Φ_0^-` removes `ε 0`, whereas all other operations preserve the sum. -/
theorem applySigmaSigns_sum_eq {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    ∑ i : Fin (2 * q), (applySigmaSigns σ ε i).getD 0 =
      (∑ i : Fin (2 * q), ε i) -
        if hq : 0 < q then (if σ ⟨0, hq⟩ = .phiMinus then ε ⟨0, by omega⟩ else 0) else 0 := by
  rw [fin_sum_univ_two_mul (fun i ↦ (applySigmaSigns σ ε i).getD 0), fin_sum_univ_two_mul ε]
  simp only [applySigmaSigns_even, applySigmaSigns_odd, Option.getD_some]
  have hget : ∀ j : Fin q,
      (if σ j = .deriv then some (ε ⟨2 * j.1, by omega⟩) else none).getD 0 =
        if σ j = .deriv then ε ⟨2 * j.1, by omega⟩ else 0 := fun j ↦ by cases σ j <;> simp
  simp_rw [hget]
  rcases q with _ | n
  · simp
  · simp only [Finset.sum_add_distrib, Nat.zero_lt_succ, ↓reduceDIte]
    have hshift :
        (∑ j : Fin (n + 1), if hj : j.1 + 1 < n + 1 then
          (if σ ⟨j.1 + 1, hj⟩ = .phiMinus then ε ⟨2 * j.1 + 2, by omega⟩ else 0) else 0) =
        ∑ m : Fin n, if σ m.succ = .phiMinus then ε ⟨2 * m.succ.1, by omega⟩ else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : (m.castSucc).1 + 1 < n + 1 := by simp
      simp only [hm, ↓reduceDIte]
      have hid1 : (⟨(m.castSucc).1 + 1, hm⟩ : Fin (n + 1)) = m.succ := by ext; rfl
      have hid2 : (⟨2 * (m.castSucc).1 + 2, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨2 * m.succ.1, by omega⟩ := by ext; dsimp; omega
      rw [hid1, hid2]
    rw [hshift, Fin.sum_univ_succ (f := fun j : Fin (n + 1) ↦
        if σ j = .deriv then ε ⟨2 * j.1, by omega⟩ else 0),
      Fin.sum_univ_succ (f := fun j : Fin (n + 1) ↦
        if σ j = .phiPlus then ε ⟨2 * j.1, by omega⟩ else 0),
      Fin.sum_univ_succ (f := fun j : Fin (n + 1) ↦ ε ⟨2 * j.1, by omega⟩)]
    have htail :
        (∑ m : Fin n, (if σ m.succ = .deriv then ε ⟨2 * m.succ.1, by omega⟩ else 0)) +
        (∑ m : Fin n, (if σ m.succ = .phiPlus then ε ⟨2 * m.succ.1, by omega⟩ else 0)) +
        (∑ m : Fin n, (if σ m.succ = .phiMinus then ε ⟨2 * m.succ.1, by omega⟩ else 0)) =
        ∑ m : Fin n, ε ⟨2 * m.succ.1, by omega⟩ := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by cases σ m.succ <;> simp
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    have h0e : (⟨0, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * (0 : Fin (n + 1)).1, by omega⟩ := rfl
    rw [h0, h0e]
    cases hσ0 : σ 0 with
    | phiMinus =>
      simp only [Fin.val_zero, mul_zero, show SigmaOp.phiMinus ≠ .deriv by decide,
        show SigmaOp.phiMinus ≠ .phiPlus by decide, ↓reduceIte]
      linear_combination htail
    | phiPlus =>
      simp only [Fin.val_zero, mul_zero, show SigmaOp.phiPlus ≠ .deriv by decide,
        show SigmaOp.phiPlus ≠ .phiMinus by decide, ↓reduceIte]
      linear_combination htail
    | deriv =>
      simp only [Fin.val_zero, mul_zero, show SigmaOp.deriv ≠ .phiPlus by decide,
        show SigmaOp.deriv ≠ .phiMinus by decide, ↓reduceIte]
      linear_combination htail

/-- When `∑ i, ε i = 0` and `σ 0 ≠ .phiMinus`, the sum of `(applySigmaSigns σ ε i).getD 0`
is `0`. -/
theorem applySigmaSigns_sum_zero {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ)
    (hε : ∑ i, ε i = 0) (hσ0 : ∀ hq : 0 < q, σ ⟨0, hq⟩ ≠ .phiMinus) :
    ∑ i : Fin (2 * q), (applySigmaSigns σ ε i).getD 0 = 0 := by
  rw [applySigmaSigns_sum_eq, hε, zero_sub]
  split_ifs with hq h0
  · exact False.elim (hσ0 hq h0)
  · rfl
  · rfl

/-- When `ε ∈ rademacherSet (2 * q)`, every active entry of `applySigmaSigns σ ε` has
`|z| ≤ 3`. -/
theorem applySigmaSigns_abs_le_three {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (i : Fin (2 * q)) (z : ℤ)
    (hz : applySigmaSigns σ ε i = some z) : |z| ≤ 3 := by
  have hle1 : ∀ k : Fin (2 * q), |ε k| ≤ 1 := fun k ↦ by rw [rademacherSet_abs_eq_one hε k]
  rcases Nat.even_or_odd' i.1 with ⟨j, hj | hj⟩
  · have hi_eq : i = ⟨2 * j, by omega⟩ := Fin.ext hj
    rw [hi_eq, applySigmaSigns_even σ ε ⟨j, by omega⟩] at hz
    split_ifs at hz
    rw [← Option.some.inj hz]
    exact (hle1 ⟨2 * j, by omega⟩).trans (by norm_num)
  · have hi_eq : i = ⟨2 * j + 1, by omega⟩ := Fin.ext hj
    rw [hi_eq, applySigmaSigns_odd σ ε ⟨j, by omega⟩] at hz
    rw [← Option.some.inj hz]
    have h2 : |(if σ ⟨j, by omega⟩ = .phiPlus then ε ⟨2 * j, by omega⟩ else 0)| ≤ 1 := by
      split_ifs <;> [exact hle1 _; norm_num]
    have h3 : |(if hj1 : j + 1 < q then
        if σ ⟨j + 1, hj1⟩ = .phiMinus then ε ⟨2 * j + 2, by omega⟩ else 0 else 0)| ≤ 1 := by
      split_ifs <;> [exact hle1 _; norm_num; norm_num]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h3).trans (by
      linarith [hle1 ⟨2 * j + 1, by omega⟩]))

/-- Number of active positions after `applySigmaSigns σ ε` is `q + (J3 σ).card`. -/
theorem card_activePositions_applySigmaSigns {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    (activePositions (applySigmaSigns σ ε)).card = q + (J3 σ).card := by
  have hfilter : activePositions (applySigmaSigns σ ε) =
      (Finset.univ.image (fun j : Fin q ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * q)))) ∪
      ((J3 σ).image (fun j : Fin q ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q)))) := by
    ext i
    simp only [mem_activePositions_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, mem_J3_iff]
    rcases Nat.even_or_odd' i.1 with ⟨j, hj | hj⟩
    · have hjq : j < q := by omega
      rw [show i = ⟨2 * j, by omega⟩ from Fin.ext hj, applySigmaSigns_even σ ε ⟨j, hjq⟩]
      refine ⟨fun h ↦ Or.inr ⟨⟨j, hjq⟩, by by_contra hne; simp [hne] at h, rfl⟩, ?_⟩
      rintro (⟨j', hj'⟩ | ⟨j', hσ', hj'⟩)
      · simp [Fin.ext_iff] at hj'; omega
      · obtain rfl : j' = ⟨j, hjq⟩ := Fin.ext (by simp [Fin.ext_iff] at hj'; omega)
        simp [hσ']
    · rw [show i = ⟨2 * j + 1, by omega⟩ from Fin.ext hj, applySigmaSigns_odd σ ε ⟨j, by omega⟩]
      exact ⟨fun _ ↦ Or.inl ⟨⟨j, by omega⟩, rfl⟩, fun _ ↦ by simp⟩
  have hdisj : Disjoint
      (Finset.univ.image (fun j : Fin q ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * q))))
      ((J3 σ).image (fun j : Fin q ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q)))) :=
    Finset.disjoint_left.mpr fun _ hi1 hi2 ↦ by
      rcases Finset.mem_image.mp hi1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨_, _, h⟩
      simp [Fin.ext_iff] at h; omega
  have hinj1 : Function.Injective (fun j : Fin q ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * q))) :=
    fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)
  have hinj2 : Function.Injective (fun j : Fin q ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q))) :=
    fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)
  rw [hfilter, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]

/-- Apply the function operations `σ` sequentially from `j = 0` to `q - 1` at `2 * j`. -/
noncomputable def applySigmaFun {q : ℕ} (T : ℝ) (σ : SigmaChoice q)
    (G : (Fin (2 * q) → ℝ) → ℝ) : (Fin (2 * q) → ℝ) → ℝ :=
  (List.finRange q).foldl
    (fun F j ↦
      let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
      match σ j with
      | .phiMinus => phiMinusFun k F
      | .phiPlus => phiPlusFun T k F
      | .deriv => partialDeriv k F)
    G

theorem applySigmaFun_def {q : ℕ} (T : ℝ) (σ : SigmaChoice q) (G : (Fin (2 * q) → ℝ) → ℝ) :
    applySigmaFun T σ G =
      (List.finRange q).foldl
        (fun F j ↦
          let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
          match σ j with
          | .phiMinus => phiMinusFun k F
          | .phiPlus => phiPlusFun T k F
          | .deriv => partialDeriv k F)
        G := by rfl

@[simp]
theorem applySigmaFun_zero (T : ℝ) (σ : SigmaChoice 0) (G : (Fin (2 * 0) → ℝ) → ℝ) :
    applySigmaFun T σ G = G := by simp [applySigmaFun_def]

/-- The partial-simplex oscillatory integral `ℐ^λ_T[α, G]`. -/
noncomputable def simplexOscIntegral {n : ℕ} (T lam : ℝ) (α : Fin n → Option ℤ)
    (G : (Fin n → ℝ) → ℝ) : ℂ :=
  ∫ u in simplexDelta (activePositions α).card T,
    Complex.exp (-((2 * Real.pi * lam * (∑ k, (activeCoeffs α k : ℝ) * u k) : ℝ) : ℂ) *
      Complex.I) * (G (extendVar α u) : ℂ)

theorem simplexOscIntegral_def {n : ℕ} (T lam : ℝ) (α : Fin n → Option ℤ)
    (G : (Fin n → ℝ) → ℝ) :
    simplexOscIntegral T lam α G =
      ∫ u in simplexDelta (activePositions α).card T,
        Complex.exp (-((2 * Real.pi * lam * (∑ k, (activeCoeffs α k : ℝ) * u k) : ℝ) : ℂ) *
          Complex.I) * (G (extendVar α u) : ℂ) := by rfl

/-- Triangle-inequality bound on `‖simplexOscIntegral T lam α G‖`. -/
theorem norm_simplexOscIntegral_le {n : ℕ} (T lam : ℝ) (α : Fin n → Option ℤ)
    (G : (Fin n → ℝ) → ℝ) :
    ‖simplexOscIntegral T lam α G‖ ≤
      ∫ u in simplexDelta (activePositions α).card T, |G (extendVar α u)| := by
  rw [simplexOscIntegral_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- Signed integration-by-parts term `ℐ[σ; ε, G] = (-1)^(# J2 σ) ℐ[σ(ε), σ(G)]`. -/
noncomputable def sigmaOscIntegral {q : ℕ} (T lam : ℝ) (σ : SigmaChoice q)
    (ε : Fin (2 * q) → ℤ) (G : (Fin (2 * q) → ℝ) → ℝ) : ℂ :=
  (-1 : ℂ) ^ (J2 σ).card *
    simplexOscIntegral T lam (applySigmaSigns σ ε) (applySigmaFun T σ G)

theorem sigmaOscIntegral_def {q : ℕ} (T lam : ℝ) (σ : SigmaChoice q)
    (ε : Fin (2 * q) → ℤ) (G : (Fin (2 * q) → ℝ) → ℝ) :
    sigmaOscIntegral T lam σ ε G =
      (-1 : ℂ) ^ (J2 σ).card *
        simplexOscIntegral T lam (applySigmaSigns σ ε) (applySigmaFun T σ G) := by rfl

/-- Norm bound on `sigmaOscIntegral` dropping the unit-modulus sign factor `(-1)^(# J2 σ)`. -/
theorem norm_sigmaOscIntegral_le {q : ℕ} (T lam : ℝ) (σ : SigmaChoice q)
    (ε : Fin (2 * q) → ℤ) (G : (Fin (2 * q) → ℝ) → ℝ) :
    ‖sigmaOscIntegral T lam σ ε G‖ ≤
      ∫ u in simplexDelta (activePositions (applySigmaSigns σ ε)).card T,
        |applySigmaFun T σ G (extendVar (applySigmaSigns σ ε) u)| := by
  rw [sigmaOscIntegral_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_simplexOscIntegral_le T lam (applySigmaSigns σ ε) (applySigmaFun T σ G)

end SimplexIBPOps

/-! ### 5. Variance Kernel, Gaussian Factor, Partitions, and Singularity Integrals -/

section VarianceAndSingularity

/-- Negative variance kernel `g_a(s) = -∑_{i,j} a_i a_j fbmCov H (s_i)_+ (s_j)_+`. -/
noncomputable def fbmVarKernel {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (s : Fin I → ℝ) : ℝ :=
  -∑ i : Fin I, ∑ j : Fin I, a i * a j * fbmCov H (s i).toNNReal (s j).toNNReal

theorem fbmVarKernel_def {I : ℕ} (H : ℝ) (a : Fin I → ℝ) :
    fbmVarKernel H a = fun s ↦
      -∑ i : Fin I, ∑ j : Fin I, a i * a j * fbmCov H (s i).toNNReal (s j).toNNReal := by rfl

theorem fbmVarKernel_apply {I : ℕ} (H : ℝ) (a : Fin I → ℝ) (s : Fin I → ℝ) :
    fbmVarKernel H a s =
      -∑ i : Fin I, ∑ j : Fin I, a i * a j * fbmCov H (s i).toNNReal (s j).toNNReal := by rfl

/-- For `0 < H ≤ 1`, `fbmVarKernel H a s ≤ 0` by positive semidefiniteness of `fbmCov H`. -/
theorem fbmVarKernel_nonpos {I : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (a : Fin I → ℝ) (s : Fin I → ℝ) : fbmVarKernel H a s ≤ 0 := by
  rw [fbmVarKernel_apply, neg_nonpos]
  let J : Finset ℝ≥0 := Finset.univ.image (fun i : Fin I ↦ (s i).toNNReal)
  let c : J → ℝ := fun t ↦ ∑ i : Fin I with (s i).toNNReal = t.1, a i
  have hpsd := (isCovarianceKernel_fbmCov hH0 hH1 J).dotProduct_mulVec_nonneg c
  have hsplit : ∀ (f : Fin I → ℝ),
      (∑ i : Fin I, f i) = ∑ t : J, ∑ i : Fin I with (s i).toNNReal = t.1, f i := fun f ↦ by
    rw [Finset.sum_coe_sort J (fun t ↦ ∑ i : Fin I with (s i).toNNReal = t, f i),
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := J)
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) f]
  have hsum :
      (∑ i : Fin I, ∑ j : Fin I, a i * a j * fbmCov H (s i).toNNReal (s j).toNNReal) =
        star c ⬝ᵥ (Matrix.of (fun t₁ t₂ : J ↦ fbmCov H t₁.1 t₂.1)).mulVec c := by
    rw [hsplit]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, c]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [Finset.mul_sum]
    have hswap :
        (∑ i ∈ Finset.univ.filter (fun i : Fin I ↦ (s i).toNNReal = t₁.1),
          ∑ j : Fin I, a i * a j * fbmCov H (s i).toNNReal (s j).toNNReal) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin I ↦ (s i).toNNReal = t₁.1),
          ∑ t₂ : J, ∑ j ∈ Finset.univ.filter (fun j : Fin I ↦ (s j).toNNReal = t₂.1),
            a i * a j * fbmCov H t₁.1 t₂.1 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hsplit]
        exact Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun j hj ↦ by
          rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
  rw [hsum]
  exact hpsd

/-- Repaired Gaussian factor `G_α(u) = exp (2 * π^2 * g_α(u))` matching
`E[exp (-2π i ∑ a_j B_{s_j})] = exp (-2π^2 Var(∑ a_j B_{s_j}))`. -/
noncomputable def fbmGaussianExp (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) : ℝ :=
  Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) u)

theorem fbmGaussianExp_def (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) :
    fbmGaussianExp H α = fun u ↦
      Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) u) := by rfl

theorem fbmGaussianExp_apply (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) :
    fbmGaussianExp H α u =
      Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) u) := by rfl

theorem fbmGaussianExp_pos (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) :
    0 < fbmGaussianExp H α u := by rw [fbmGaussianExp_apply]; exact Real.exp_pos _

/-- For `0 < H ≤ 1`, `fbmGaussianExp H α u ≤ 1`. -/
theorem fbmGaussianExp_le_one {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) : fbmGaussianExp H α u ≤ 1 := by
  rw [fbmGaussianExp_apply, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (fbmVarKernel_nonpos hH0 hH1 _ _)

/-- Literal paper Gaussian factor `exp (π * g_α(u))` for the literal-formula counterexample. -/
noncomputable def fbmGaussianExpLiteral (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin n → ℝ) : ℝ :=
  Real.exp (Real.pi * fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) u)

theorem fbmGaussianExpLiteral_def (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) :
    fbmGaussianExpLiteral H α = fun u ↦
      Real.exp (Real.pi * fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) u) := by rfl

theorem fbmGaussianExpLiteral_apply (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) :
    fbmGaussianExpLiteral H α u =
      Real.exp (Real.pi * fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) u) := by rfl

theorem fbmGaussianExpLiteral_pos (H : ℝ) {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) :
    0 < fbmGaussianExpLiteral H α u := by rw [fbmGaussianExpLiteral_apply]; exact Real.exp_pos _

/-- For `0 < H ≤ 1`, `fbmGaussianExpLiteral H α u ≤ 1`. -/
theorem fbmGaussianExpLiteral_le_one {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {n : ℕ} (α : Fin n → Option ℤ) (u : Fin n → ℝ) : fbmGaussianExpLiteral H α u ≤ 1 := by
  rw [fbmGaussianExpLiteral_apply, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (fbmVarKernel_nonpos hH0 hH1 _ _)

/-- Set `𝒫₂(S)` of partitions of `S : Finset (Fin I)` into blocks of size `1` or `2`. -/
def twoPartitions {I : ℕ} (S : Finset (Fin I)) : Finset (Finset (Finset (Fin I))) :=
  S.powerset.powerset.filter fun P ↦
    (∀ B ∈ P, B.card = 1 ∨ B.card = 2) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    P.biUnion id = S

@[simp, grind =]
theorem mem_twoPartitions_iff {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} :
    P ∈ twoPartitions S ↔
      (∀ B ∈ P, B.card = 1 ∨ B.card = 2) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧ P.biUnion id = S := by
  simp only [twoPartitions, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hc, hd, hu⟩ ↦
    ⟨fun B hB ↦ hu ▸ Finset.subset_biUnion_of_mem id hB, hc, hd, hu⟩⟩

theorem twoPartitions_empty {I : ℕ} : twoPartitions (∅ : Finset (Fin I)) = {∅} := by
  ext P; simp only [mem_twoPartitions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hc, _, hu⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp, by simp, by simp⟩⟩
  by_contra hne
  obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hB0 : B = ∅ := Finset.subset_empty.mp (hu ▸ Finset.subset_biUnion_of_mem id hB)
  subst hB0; rcases hc ∅ hB with h | h <;> simp at h

theorem card_le_of_mem_twoPartitions {I : ℕ} {S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) : P.card ≤ S.card := by
  obtain ⟨hcard, hdisj, hunion⟩ := mem_twoPartitions_iff.mp hP
  have hsum : S.card = ∑ B ∈ P, B.card := by
    rw [← hunion]
    exact Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
      hdisj B₁ (Finset.mem_coe.mp hB₁) B₂ (Finset.mem_coe.mp hB₂) hne
  rw [hsum]
  calc P.card = ∑ _ ∈ P, 1 := by simp
    _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum fun B hB ↦ by rcases hcard B hB with h | h <;> omega

/-- Finite set `Θ(P)` of shift vectors `θ : Fin I → ℤ` in `{-1, 0, 1}^I` compatible with `P`. -/
def thetaSet {I : ℕ} (P : Finset (Finset (Fin I))) : Finset (Fin I → ℤ) :=
  (Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)).filter fun θ ↦
    ∀ i : Fin I,
      ({i} ∉ P → θ i = 0) ∧
      ({i} ∈ P → i.1 = 0 → θ i = 1) ∧
      ({i} ∈ P → i.1 + 1 = I → θ i = -1) ∧
      ({i} ∈ P → 0 < i.1 → i.1 + 1 < I → θ i = -1 ∨ θ i = 1)

@[simp, grind =]
theorem mem_thetaSet_iff {I : ℕ} {P : Finset (Finset (Fin I))} {θ : Fin I → ℤ} :
    θ ∈ thetaSet P ↔
      (∀ i : Fin I, θ i = -1 ∨ θ i = 0 ∨ θ i = 1) ∧
      (∀ i : Fin I,
        ({i} ∉ P → θ i = 0) ∧ ({i} ∈ P → i.1 = 0 → θ i = 1) ∧
        ({i} ∈ P → i.1 + 1 = I → θ i = -1) ∧
        ({i} ∈ P → 0 < i.1 → i.1 + 1 < I → θ i = -1 ∨ θ i = 1)) := by
  simp [thetaSet]

/-- For every `θ ∈ thetaSet P`, `θ i ≠ 0` holds if and only if `{i} ∈ P`. -/
theorem mem_thetaSet_ne_zero_iff {I : ℕ} {P : Finset (Finset (Fin I))}
    {θ : Fin I → ℤ} (hθ : θ ∈ thetaSet P) (i : Fin I) :
    θ i ≠ 0 ↔ ({i} : Finset (Fin I)) ∈ P := by
  have hi := (mem_thetaSet_iff.mp hθ).2 i
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (hi.1 hnot), fun hmem ↦ ?_⟩
  by_cases hi0 : i.1 = 0
  · rw [hi.2.1 hmem hi0]; norm_num
  · by_cases hiI : i.1 + 1 = I
    · rw [hi.2.2.1 hmem hiI]; norm_num
    · rcases hi.2.2.2 hmem (Nat.pos_of_ne_zero hi0) (by omega) with h | h <;> simp [h]

/-- Predecessor coordinate `s_{i-1}` with the boundary convention `s_0 = 0` at `i = 0`. -/
def prevCoord {I : ℕ} (s : Fin I → ℝ) (i : Fin I) : ℝ :=
  if 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0

theorem prevCoord_def {I : ℕ} (s : Fin I → ℝ) (i : Fin I) :
    prevCoord s i = if 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0 := by rfl

@[simp]
theorem prevCoord_zero {I : ℕ} (s : Fin I → ℝ) {i : Fin I} (hi : i.1 = 0) :
    prevCoord s i = 0 := by simp [prevCoord_def, hi]

theorem prevCoord_of_pos {I : ℕ} (s : Fin I → ℝ) {i : Fin I} (hi : 0 < i.1) :
    prevCoord s i = s ⟨i.1 - 1, by omega⟩ := by simp [prevCoord_def, hi]

/-- Shifted coordinate `s_{i + d}` for integer offset `d : ℤ`, defaulting to `0` out of range. -/
def shiftCoord {I : ℕ} (s : Fin I → ℝ) (i : Fin I) (d : ℤ) : ℝ :=
  let idx : ℤ := (i.1 : ℤ) + d
  if 0 ≤ idx then if hI : idx.toNat < I then s ⟨idx.toNat, hI⟩ else 0 else 0

theorem shiftCoord_def {I : ℕ} (s : Fin I → ℝ) (i : Fin I) (d : ℤ) :
    shiftCoord s i d =
      let idx : ℤ := (i.1 : ℤ) + d
      if 0 ≤ idx then if hI : idx.toNat < I then s ⟨idx.toNat, hI⟩ else 0 else 0 := by rfl

@[simp]
theorem shiftCoord_zero {I : ℕ} (s : Fin I → ℝ) (i : Fin I) :
    shiftCoord s i 0 = s i := by simp [shiftCoord_def, i.2]

theorem shiftCoord_one {I : ℕ} (s : Fin I → ℝ) {i : Fin I} (hi : i.1 + 1 < I) :
    shiftCoord s i 1 = s ⟨i.1 + 1, hi⟩ := by
  rw [shiftCoord_def]
  have h0 : 0 ≤ (i.1 : ℤ) + 1 := by omega
  have hto : ((i.1 : ℤ) + 1).toNat = i.1 + 1 := by omega
  simp only [h0, ↓reduceIte, hto, hi, ↓reduceDIte]

theorem shiftCoord_neg_one {I : ℕ} (s : Fin I → ℝ) {i : Fin I} (hi : 0 < i.1) :
    shiftCoord s i (-1) = s ⟨i.1 - 1, by omega⟩ := by
  rw [shiftCoord_def]
  have h0 : 0 ≤ (i.1 : ℤ) + (-1) := by omega
  have hto : ((i.1 : ℤ) + (-1)).toNat = i.1 - 1 := by omega
  have hI : i.1 - 1 < I := by omega
  simp only [h0, ↓reduceIte, hto, hI, ↓reduceDIte]

/-- The singularity integral `U(I, P, J^*, θ)` over `simplexDelta I T`. -/
noncomputable def uIntegral (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (θ : Fin I → ℤ) : ℝ :=
  ∫ s in simplexDelta I T,
    Real.exp (- K ^ q * ∑ i ∈ Jstar, (s i - prevCoord s i) ^ (2 * H)) *
      (∏ B ∈ P.filter (·.card = 2),
        if hB : B.Nonempty then (s (B.max' hB) - s (B.min' hB)) ^ (2 * H - 2) else 1) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin I ↦ θ i ≠ 0),
        |s i - shiftCoord s i (θ i)| ^ (2 * H - 1))

theorem uIntegral_def (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (θ : Fin I → ℤ) :
    uIntegral H K q I T P Jstar θ =
      ∫ s in simplexDelta I T,
        Real.exp (- K ^ q * ∑ i ∈ Jstar, (s i - prevCoord s i) ^ (2 * H)) *
          (∏ B ∈ P.filter (·.card = 2),
            if hB : B.Nonempty then (s (B.max' hB) - s (B.min' hB)) ^ (2 * H - 2) else 1) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin I ↦ θ i ≠ 0),
            |s i - shiftCoord s i (θ i)| ^ (2 * H - 1)) := by rfl

/-- When `θ ∈ thetaSet P`, the `1`-block product in `uIntegral` matches `{i | {i} ∈ P}`. -/
theorem uIntegral_eq_singleton_prod (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I))
    {θ : Fin I → ℤ} (hθ : θ ∈ thetaSet P) :
    uIntegral H K q I T P Jstar θ =
      ∫ s in simplexDelta I T,
        Real.exp (- K ^ q * ∑ i ∈ Jstar, (s i - prevCoord s i) ^ (2 * H)) *
          (∏ B ∈ P.filter (·.card = 2),
            if hB : B.Nonempty then (s (B.max' hB) - s (B.min' hB)) ^ (2 * H - 2) else 1) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin I ↦ ({i} : Finset (Fin I)) ∈ P),
            |s i - shiftCoord s i (θ i)| ^ (2 * H - 1)) := by
  rw [uIntegral_def]
  have hfilt : Finset.univ.filter (fun i : Fin I ↦ θ i ≠ 0) =
      Finset.univ.filter (fun i : Fin I ↦ ({i} : Finset (Fin I)) ∈ P) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_thetaSet_ne_zero_iff hθ i
  simp_rw [hfilt]

/-- When `θ ∈ thetaSet P`, `uIntegral` matches the `1`-block product over
`P.filter (·.card = 1)`. -/
theorem uIntegral_eq_singleton_finset_prod (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I))
    {θ : Fin I → ℤ} (hθ : θ ∈ thetaSet P) :
    uIntegral H K q I T P Jstar θ =
      ∫ s in simplexDelta I T,
        Real.exp (- K ^ q * ∑ i ∈ Jstar, (s i - prevCoord s i) ^ (2 * H)) *
          (∏ B ∈ P.filter (·.card = 2),
            if hB : B.Nonempty then (s (B.max' hB) - s (B.min' hB)) ^ (2 * H - 2) else 1) *
          (∏ B ∈ P.filter (·.card = 1),
            if hB : B.Nonempty then
              |s (B.min' hB) - shiftCoord s (B.min' hB) (θ (B.min' hB))| ^ (2 * H - 1)
            else 1) := by
  rw [uIntegral_eq_singleton_prod H K q I T P Jstar hθ]
  congr 1; ext s; congr 1
  refine Finset.prod_bij (fun i _ ↦ ({i} : Finset (Fin I)))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.card_singleton i⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) ?_ ?_
  · intro B hB
    rw [Finset.mem_filter] at hB
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hB.2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hB.1⟩, rfl⟩
  · intro i _
    have hne : ({i} : Finset (Fin I)).Nonempty := Finset.singleton_nonempty i
    simp [hne]

end VarianceAndSingularity

end Papers.arxiv_2510_09818
