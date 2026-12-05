
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Hnizdo, G. Vaman, "Novel distributional
   Laplacians and a Coulomb-gauge problem", arXiv:2509.00282, https://arxiv.org/abs/2509.00282v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions for Distributional Laplacians and Coulomb Gauge Transformation

This module defines the canonical 3D Euclidean coordinates, cylindrical radius, distributional
Laplacian, cylindrical axis line-delta distribution `h(z) δ(s)/s`, regularized kernels, and
Lorenz-to-Coulomb electromagnetic potentials studied by V. Hnizdo and G. Vaman in
`arXiv:2509.00282v1`.

## Main declarations

* `Euclid3`: three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
* `cylPoint`, `axisPoint`, `cylRadius`: Cartesian-to-cylindrical coordinate maps (`s = √(x²+y²)`).
* `arsinhCyl`, `arsinhCylSource`: the kernel `arsinh(a(z - b)/s)` and its classical Laplacian
  source `a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2}`.
* `logCylRadius`, `logArsinhKernel`, `logArsinhKernelReg`: logarithmic kernels `ln(s)`,
  `ln[a(z - b) + √(s² + a²(z - b)²)]`, and its `ε`-regularization.
* `regRemainderB`, `regRemainderC`: regularizing remainder terms `B` and `C` from Appendix
  Eqs. `(A2)`–`(A4)`.
* `distLaplacian`, `cylAxisDelta`: the distributional Laplacian `Δ̄` on `𝓓'(⊤, ℝ)` and the
  cylindrical line-delta distribution `h(z) δ(s)/s`.
* `lorentzGamma`, `lorenzScalarPotential`, `lorenzVectorPotential`, `coulombGaugeFunction`,
  `coulombScalarPotential`, `coulombVectorPotential`, `suddenMotionExtraDist`: electromagnetic
  gauge transformation quantities from Sections 3–4.

## Source correspondence

* `DistributionalLaplacians.tex`: `\label{classL}`, `\label{DeltaLnEps}`–`\label{C}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00282

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions Real

/-- Three-dimensional Euclidean space `ℝ³` with standard inner product. -/
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Point in `Euclid3` with Cartesian coordinates `(x, y, z)`. -/
def cylPoint (x y z : ℝ) : Euclid3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

/-- Defining formula for `cylPoint`. -/
lemma cylPoint_def (x y z : ℝ) :
    cylPoint x y z = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z] := by
  rw [cylPoint]

@[simp]
lemma cylPoint_zero (x y z : ℝ) : cylPoint x y z 0 = x := by
  rw [cylPoint_def]; rfl

@[simp]
lemma cylPoint_one (x y z : ℝ) : cylPoint x y z 1 = y := by
  rw [cylPoint_def]; rfl

@[simp]
lemma cylPoint_two (x y z : ℝ) : cylPoint x y z 2 = z := by
  rw [cylPoint_def]; rfl

/-- Point `(0, 0, z)` on the cylindrical symmetry axis `s = 0`. -/
def axisPoint (z : ℝ) : Euclid3 := cylPoint 0 0 z

/-- Defining formula for `axisPoint`. -/
lemma axisPoint_def (z : ℝ) : axisPoint z = cylPoint 0 0 z := by
  rw [axisPoint]

@[simp]
lemma axisPoint_zero (z : ℝ) : axisPoint z 0 = 0 := by
  rw [axisPoint_def, cylPoint_zero]

@[simp]
lemma axisPoint_one (z : ℝ) : axisPoint z 1 = 0 := by
  rw [axisPoint_def, cylPoint_one]

@[simp]
lemma axisPoint_two (z : ℝ) : axisPoint z 2 = z := by
  rw [axisPoint_def, cylPoint_two]

/-- Cylindrical radial coordinate `s = √(x² + y²)` on `Euclid3`. -/
def cylRadius (r : Euclid3) : ℝ :=
  Real.sqrt (r 0 ^ 2 + r 1 ^ 2)

/-- Defining formula for `cylRadius`. -/
lemma cylRadius_def (r : Euclid3) :
    cylRadius r = Real.sqrt (r 0 ^ 2 + r 1 ^ 2) := by
  rw [cylRadius]

@[simp]
lemma cylRadius_nonneg (r : Euclid3) : 0 ≤ cylRadius r := by
  rw [cylRadius_def]; exact Real.sqrt_nonneg _

@[simp]
lemma cylRadius_sq (r : Euclid3) : cylRadius r ^ 2 = r 0 ^ 2 + r 1 ^ 2 := by
  rw [cylRadius_def]; exact Real.sq_sqrt (by positivity)

@[simp]
lemma cylRadius_axisPoint (z : ℝ) : cylRadius (axisPoint z) = 0 := by
  simp [cylRadius_def]

@[simp]
lemma cylRadius_cylPoint (x y z : ℝ) :
    cylRadius (cylPoint x y z) = Real.sqrt (x ^ 2 + y ^ 2) := by
  simp [cylRadius_def]

/-- The function `arsinh(a(z - b) / s)` in cylindrical coordinates. -/
def arsinhCyl (a b : ℝ) (r : Euclid3) : ℝ :=
  Real.arsinh (a * (r 2 - b) / cylRadius r)

/-- Defining formula for `arsinhCyl`. -/
lemma arsinhCyl_def (a b : ℝ) (r : Euclid3) :
    arsinhCyl a b r = Real.arsinh (a * (r 2 - b) / cylRadius r) := by
  rw [arsinhCyl]

/-- Classical Laplacian source `a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2}`. -/
def arsinhCylSource (a b : ℝ) (r : Euclid3) : ℝ :=
  a * (1 - a ^ 2) * (r 2 - b) / (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) ^ ((3 : ℝ) / 2)

/-- Defining formula for `arsinhCylSource`. -/
lemma arsinhCylSource_def (a b : ℝ) (r : Euclid3) :
    arsinhCylSource a b r =
      a * (1 - a ^ 2) * (r 2 - b) /
        (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [arsinhCylSource]

/-- The radial logarithm `ln(s)` in cylindrical coordinates. -/
def logCylRadius (r : Euclid3) : ℝ :=
  Real.log (cylRadius r)

/-- Defining formula for `logCylRadius`. -/
lemma logCylRadius_def (r : Euclid3) :
    logCylRadius r = Real.log (cylRadius r) := by
  rw [logCylRadius]

/-- The logarithmic kernel `ln[a(z - b) + √(s² + a²(z - b)²)]`. -/
def logArsinhKernel (a b : ℝ) (r : Euclid3) : ℝ :=
  Real.log (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2))

/-- Defining formula for `logArsinhKernel`. -/
lemma logArsinhKernel_def (a b : ℝ) (r : Euclid3) :
    logArsinhKernel a b r =
      Real.log (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2)) := by
  rw [logArsinhKernel]

/-- The `ε`-regularized logarithmic kernel `ln[a(z - b) + √(s² + a²(z - b)² + ε²)]`. -/
def logArsinhKernelReg (a b ε : ℝ) (r : Euclid3) : ℝ :=
  Real.log (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2))

/-- Defining formula for `logArsinhKernelReg`. -/
lemma logArsinhKernelReg_def (a b ε : ℝ) (r : Euclid3) :
    logArsinhKernelReg a b ε r =
      Real.log (a * (r 2 - b) +
        Real.sqrt (cylRadius r ^ 2 + a ^ 2 * (r 2 - b) ^ 2 + ε ^ 2)) := by
  rw [logArsinhKernelReg]

/-- Regularizing remainder coefficient `B` from Appendix Eq. `(A3)`. -/
def regRemainderB (a b ε : ℝ) (r : Euclid3) : ℝ :=
  2 / ((cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2) *
    (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2)) ^ 2)

/-- Defining formula for `regRemainderB`. -/
lemma regRemainderB_def (a b ε : ℝ) (r : Euclid3) :
    regRemainderB a b ε r =
      2 / ((cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2) *
        (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2)) ^ 2) := by
  rw [regRemainderB]

/-- Regularizing remainder coefficient `C` from Appendix Eq. `(A4)`. -/
def regRemainderC (a b ε : ℝ) (r : Euclid3) : ℝ :=
  (a * (r 2 - b)) / ((cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) *
    (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2)) ^ 2)

/-- Defining formula for `regRemainderC`. -/
lemma regRemainderC_def (a b ε : ℝ) (r : Euclid3) :
    regRemainderC a b ε r =
      (a * (r 2 - b)) / ((cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) *
        (a * (r 2 - b) + Real.sqrt (cylRadius r ^ 2 + (a * (r 2 - b)) ^ 2 + ε ^ 2)) ^ 2) := by
  rw [regRemainderC]

/-- The distributional Laplacian `Δ̄` on `𝓓'(⊤, ℝ)` in three dimensions. -/
def distLaplacian :
    𝓓'((⊤ : Opens Euclid3), ℝ) →L[ℝ] 𝓓'((⊤ : Opens Euclid3), ℝ) :=
  LineDeriv.laplacianCLM ℝ Euclid3 𝓓'((⊤ : Opens Euclid3), ℝ)

/-- Defining formula for `distLaplacian`. -/
lemma distLaplacian_def :
    distLaplacian = LineDeriv.laplacianCLM ℝ Euclid3 𝓓'((⊤ : Opens Euclid3), ℝ) := by
  rw [distLaplacian]

/-- Evaluation of `distLaplacian T` on a smooth compactly supported test function `φ`:
`⟨Δ̄ T, φ⟩ = ⟨T, Δ φ⟩`. -/
@[simp]
theorem distLaplacian_apply (T : 𝓓'((⊤ : Opens Euclid3), ℝ))
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    distLaplacian T φ = T (LineDeriv.laplacianCLM ℝ Euclid3 𝓓((⊤ : Opens Euclid3), ℝ) φ) := by
  rw [distLaplacian_def, LineDeriv.laplacianCLM, LineDeriv.laplacianCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM, map_sum, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Distribution.lineDerivOp_apply_apply, LineDeriv.lineDerivOp_neg, neg_neg]

/-- Evaluation of `distLaplacian` on a locally integrable function `f`:
`⟨Δ̄ f, φ⟩ = ∫ r, Δ φ r * f r`. -/
theorem distLaplacian_ofFun_apply {f : Euclid3 → ℝ} (hf : LocallyIntegrable f volume)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    distLaplacian (Distribution.ofFun (⊤ : Opens Euclid3) f volume ⊤) φ =
      ∫ r : Euclid3, Δ (φ : Euclid3 → ℝ) r * f r := by
  rw [distLaplacian_apply, Distribution.ofFun_apply (hf.locallyIntegrableOn _)]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  simp [TestFunction.laplacianCLM_apply, smul_eq_mul]

/-- The 1D Lebesgue measure pushed forward onto the `z`-axis `s = 0` inside `Euclid3`. -/
def axisMeasure : Measure Euclid3 :=
  Measure.map axisPoint volume

/-- Defining formula for `axisMeasure`. -/
lemma axisMeasure_def : axisMeasure = Measure.map axisPoint volume := by
  rw [axisMeasure]

private lemma continuous_axisPoint : Continuous axisPoint := by
  have hlin : axisPoint = fun z : ℝ ↦ z • axisPoint 1 := by
    ext z i
    fin_cases i <;> simp
  rw [hlin]
  exact continuous_id.smul continuous_const

private lemma isClosedEmbedding_axisPoint : IsClosedEmbedding axisPoint := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_axisPoint ?_ ?_
  · intro z₁ z₂ h
    have := congrArg (fun r : Euclid3 ↦ r 2) h
    simpa using this
  · intro F hF
    have himg : axisPoint '' F =
        {r : Euclid3 | r 0 = 0} ∩ ({r : Euclid3 | r 1 = 0} ∩ {r : Euclid3 | r 2 ∈ F}) := by
      ext r
      simp only [mem_image, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp [hz]
      · rintro ⟨h0, h1, h2⟩
        refine ⟨r 2, h2, ?_⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [himg]
    have hc0 : Continuous fun r : Euclid3 ↦ r 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun r : Euclid3 ↦ r 1 := PiLp.continuous_apply 2 _ 1
    have hc2 : Continuous fun r : Euclid3 ↦ r 2 := PiLp.continuous_apply 2 _ 2
    exact (isClosed_eq hc0 continuous_const).inter
      ((isClosed_eq hc1 continuous_const).inter (hF.preimage hc2))

/-- The cylindrical line-delta distribution `h(z) δ(s)/s` on `Euclid3`, normalized by
`∫₀^∞ ds δ(s) = 1` in cylindrical volume `d³r = s ds dφ dz`, so that
`⟨h(z) δ(s)/s, φ⟩ = 2π ∫ z, h(z) φ(0, 0, z)`. -/
def cylAxisDelta (h : ℝ → ℝ) : 𝓓'((⊤ : Opens Euclid3), ℝ) :=
  (2 * Real.pi) •
    Distribution.ofFun (⊤ : Opens Euclid3) (fun r : Euclid3 ↦ h (r 2)) axisMeasure ⊤

/-- Defining formula for `cylAxisDelta`. -/
lemma cylAxisDelta_def (h : ℝ → ℝ) :
    cylAxisDelta h = (2 * Real.pi) •
      Distribution.ofFun (⊤ : Opens Euclid3) (fun r : Euclid3 ↦ h (r 2)) axisMeasure ⊤ := by
  rw [cylAxisDelta]

private lemma locallyIntegrable_axis_of_locallyIntegrable {h : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) :
    LocallyIntegrable (fun r : Euclid3 ↦ h (r 2)) axisMeasure := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hpre : IsCompact (axisPoint ⁻¹' K) := isClosedEmbedding_axisPoint.isCompact_preimage hK
  have hmeas : Measurable axisPoint := continuous_axisPoint.measurable
  have hmeas2 : Measurable (fun r : Euclid3 ↦ r 2) := (PiLp.continuous_apply 2 _ 2).measurable
  have hInt : IntegrableOn h (axisPoint ⁻¹' K) volume := hh.integrableOn_isCompact hpre
  have hmap2 : Measure.map (fun r : Euclid3 ↦ r 2)
      (Measure.map axisPoint (volume.restrict (axisPoint ⁻¹' K))) =
      volume.restrict (axisPoint ⁻¹' K) := by
    rw [Measure.map_map hmeas2 hmeas]
    simp [Function.comp_def]
  have hae : AEStronglyMeasurable (fun r : Euclid3 ↦ h (r 2))
      (Measure.map axisPoint (volume.restrict (axisPoint ⁻¹' K))) :=
    (hmap2.symm ▸ hInt.aestronglyMeasurable).comp_measurable hmeas2
  rw [axisMeasure_def, IntegrableOn, Measure.restrict_map hmeas hK.measurableSet,
    integrable_map_measure hae hmeas.aemeasurable]
  exact hInt

/-- Evaluation of `cylAxisDelta h` on a test function `φ` when `h` is locally integrable. -/
theorem cylAxisDelta_apply {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    cylAxisDelta h φ = 2 * Real.pi * ∫ z : ℝ, h z * φ (axisPoint z) := by
  have hloc := locallyIntegrable_axis_of_locallyIntegrable hh
  have hmeas : Measurable axisPoint := continuous_axisPoint.measurable
  rw [cylAxisDelta_def, smul_apply,
    Distribution.ofFun_apply (hloc.locallyIntegrableOn _), axisMeasure_def,
    integral_map hmeas.aemeasurable]
  · simp [smul_eq_mul, mul_comm]
  · exact (φ.integrable_smul (hloc.locallyIntegrableOn _)).aestronglyMeasurable

@[simp]
theorem cylAxisDelta_zero : cylAxisDelta 0 = 0 := by
  rw [cylAxisDelta_def]
  exact smul_eq_zero.mpr (Or.inr Distribution.ofFun_zero)

theorem cylAxisDelta_add {h₁ h₂ : ℝ → ℝ}
    (hh₁ : LocallyIntegrable h₁ volume) (hh₂ : LocallyIntegrable h₂ volume) :
    cylAxisDelta (h₁ + h₂) = cylAxisDelta h₁ + cylAxisDelta h₂ := by
  have h1 := (locallyIntegrable_axis_of_locallyIntegrable hh₁).locallyIntegrableOn
    (⊤ : Opens Euclid3)
  have h2 := (locallyIntegrable_axis_of_locallyIntegrable hh₂).locallyIntegrableOn
    (⊤ : Opens Euclid3)
  rw [cylAxisDelta_def, cylAxisDelta_def, cylAxisDelta_def, ← smul_add]
  congr 1
  convert Distribution.ofFun_add h1 h2 using 2

theorem cylAxisDelta_sub {h₁ h₂ : ℝ → ℝ}
    (hh₁ : LocallyIntegrable h₁ volume) (hh₂ : LocallyIntegrable h₂ volume) :
    cylAxisDelta (h₁ - h₂) = cylAxisDelta h₁ - cylAxisDelta h₂ := by
  have hsub : h₁ - h₂ = h₁ + (-h₂) := sub_eq_add_neg h₁ h₂
  rw [hsub, cylAxisDelta_add hh₁ hh₂.neg, sub_eq_add_neg]
  congr 1
  rw [cylAxisDelta_def, cylAxisDelta_def, ← smul_neg]
  congr 1
  convert Distribution.ofFun_neg (f := fun r : Euclid3 ↦ h₂ (r 2)) using 2

theorem cylAxisDelta_smul (c : ℝ) (h : ℝ → ℝ) :
    cylAxisDelta (fun z ↦ c * h z) = c • cylAxisDelta h := by
  rw [cylAxisDelta_def, cylAxisDelta_def, smul_comm]
  congr 1
  convert Distribution.ofFun_smul c (f := fun r : Euclid3 ↦ h (r 2)) using 2

/-- Lorentz factor `γ = 1 / √(1 - (v / c)²)`. -/
def lorentzGamma (v c : ℝ) : ℝ :=
  (Real.sqrt (1 - (v / c) ^ 2))⁻¹

/-- Defining formula for `lorentzGamma`. -/
lemma lorentzGamma_def (v c : ℝ) :
    lorentzGamma v c = (Real.sqrt (1 - (v / c) ^ 2))⁻¹ := by
  rw [lorentzGamma]

/-- Lorenz-gauge scalar potential `Φ_L(r, t) = q / √(s²/γ² + (z - vt)²)` of a point charge `q`
moving uniformly along the `z`-axis with velocity `v`. -/
def lorenzScalarPotential (q v c t : ℝ) (r : Euclid3) : ℝ :=
  q / Real.sqrt (cylRadius r ^ 2 / lorentzGamma v c ^ 2 + (r 2 - v * t) ^ 2)

/-- Defining formula for `lorenzScalarPotential`. -/
lemma lorenzScalarPotential_def (q v c t : ℝ) (r : Euclid3) :
    lorenzScalarPotential q v c t r =
      q / Real.sqrt (cylRadius r ^ 2 / lorentzGamma v c ^ 2 + (r 2 - v * t) ^ 2) := by
  rw [lorenzScalarPotential]

/-- Lorenz-gauge vector potential `A_L(r, t) = (v / c) Φ_L(r, t) ẑ` of a uniformly moving
point charge along the `z`-axis. -/
def lorenzVectorPotential (q v c t : ℝ) (r : Euclid3) : Euclid3 :=
  cylPoint 0 0 ((v / c) * lorenzScalarPotential q v c t r)

/-- Defining formula for `lorenzVectorPotential`. -/
lemma lorenzVectorPotential_def (q v c t : ℝ) (r : Euclid3) :
    lorenzVectorPotential q v c t r =
      cylPoint 0 0 ((v / c) * lorenzScalarPotential q v c t r) := by
  rw [lorenzVectorPotential]

/-- Gauge transformation function `χ_C(r, t) = (q / β) [arsinh((z - vt)/s) - arsinh(γ(z - vt)/s)]`
transforming Lorenz-gauge potentials to Coulomb-gauge potentials. -/
def coulombGaugeFunction (q v c t : ℝ) (r : Euclid3) : ℝ :=
  (q / (v / c)) * (arsinhCyl 1 (v * t) r - arsinhCyl (lorentzGamma v c) (v * t) r)

/-- Defining formula for `coulombGaugeFunction`. -/
lemma coulombGaugeFunction_def (q v c t : ℝ) (r : Euclid3) :
    coulombGaugeFunction q v c t r =
      (q / (v / c)) * (arsinhCyl 1 (v * t) r - arsinhCyl (lorentzGamma v c) (v * t) r) := by
  rw [coulombGaugeFunction]

/-- Coulomb-gauge scalar potential `Φ_C = Φ_L - (1/c) ∂_t χ_C`. -/
def coulombScalarPotential (q v c t : ℝ) (r : Euclid3) : ℝ :=
  lorenzScalarPotential q v c t r -
    (1 / c) * deriv (fun τ ↦ coulombGaugeFunction q v c τ r) t

/-- Defining formula for `coulombScalarPotential`. -/
lemma coulombScalarPotential_def (q v c t : ℝ) (r : Euclid3) :
    coulombScalarPotential q v c t r =
      lorenzScalarPotential q v c t r -
        (1 / c) * deriv (fun τ ↦ coulombGaugeFunction q v c τ r) t := by
  rw [coulombScalarPotential]

/-- Coulomb-gauge vector potential `A_C = A_L + ∇χ_C`. -/
def coulombVectorPotential (q v c t : ℝ) (r : Euclid3) : Euclid3 :=
  lorenzVectorPotential q v c t r + gradient (coulombGaugeFunction q v c t) r

/-- Defining formula for `coulombVectorPotential`. -/
lemma coulombVectorPotential_def (q v c t : ℝ) (r : Euclid3) :
    coulombVectorPotential q v c t r =
      lorenzVectorPotential q v c t r + gradient (coulombGaugeFunction q v c t) r := by
  rw [coulombVectorPotential]

/-- Heaviside step function `Θ(x) = 1` for `0 ≤ x` and `0` for `x < 0`. -/
def heaviside (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Defining formula for `heaviside`. -/
lemma heaviside_def (x : ℝ) : heaviside x = if 0 ≤ x then 1 else 0 := by
  rw [heaviside]

/-- Extra distributional term `(q / β)[sgn(x) - sgn(x - vt)] (δ(s)/s) Θ(r - ct)` arising for
a charge set suddenly from rest into uniform motion along the `x`-axis at `t = 0`. -/
def suddenMotionExtraDist (q v c t : ℝ) : 𝓓'((⊤ : Opens Euclid3), ℝ) :=
  cylAxisDelta fun x ↦
    (q / (v / c)) * (Real.sign x - Real.sign (x - v * t)) * heaviside (|x| - c * t)

/-- Defining formula for `suddenMotionExtraDist`. -/
lemma suddenMotionExtraDist_def (q v c t : ℝ) :
    suddenMotionExtraDist q v c t =
      cylAxisDelta fun x ↦
        (q / (v / c)) * (Real.sign x - Real.sign (x - v * t)) * heaviside (|x| - c * t) := by
  rw [suddenMotionExtraDist]

end Papers.arxiv_2509_00282

end
