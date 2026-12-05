module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.SplineLayer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_16999.ElasticityEnergy
public import Papers.arxiv_2508_16999.PerforatedPlate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multi-Material Perforated Plate, DBC Sandwich Substrate, and TGV-Cu Packaging Structures

Formalization of Sections 5.2, 5.3, and 5.4 of Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang,
Fei Qin, and Timon Rabczuk, *Physics-Informed Kolmogorov-Arnold Networks for multi-material
elasticity problems in electronic packaging* (`PIKAN_manuscritp.tex`,
`arXiv:2508.16999`, *Applied Mathematical Modelling* **156** (2026), 116793), verified under
standard Lean axioms:

1. **Section 5.2 (Heterogeneous perforated plate)**: re-exported from
   `Papers.arxiv_2508_16999.PerforatedPlate`.
2. **Section 5.3 (DBC sandwich pure bending, lines 959–1152)**:
   copper (`E_Cu = 128,000`, `ν_Cu = 0.34`) and alumina (`E = 270,000`, `ν = 0.28`) moduli
   admissibility, three-layer half-model partition (`L = 8`, `b = 0.48`, `a = 0.26`, `h = 1.0`),
   KAN parameter (`980`) and grid counts, linear equivalent bending traction `dbcEquivalentForce`,
   flexural rigidity `sandwichFlexuralRigidity`, single-layer `pureBendingDisp` and globally
   continuous piecewise-quadratic `sandwichPureBendingDisp` across `y = ± b / 2`, exact layerwise
   plane-stress Hooke stress tensors (`planeStressTensor_sandwichPureBendingDisp`), cross-sectional
   resultant moment `M` (`sandwichPureBendingDisp_resultant_moment`), and axial interface stress
   jump ratio `135 / 64 > 2` (`dbc_interface_stress_ratio`).
3. **Section 5.4 (TGV-Cu CMP structures, lines 1154–1475)**:
   glass (`E = 77,000`, `ν = 0.24`) and electroplated copper (`E = 150,000`, `ν = 0.30`) moduli
   admissibility, single-via (`tgvSingleDomain`), rough-interface (`tgvRoughCopperRegion`,
   `tgvRoughGlassRegion`, `semicircularProtrusion`), and Fig. 34d dual-via (`tgvDualVia1`,
   `tgvDualVia2`, `tgvDualGlassRegion`, `tgvDual_fig34d_spacing_relations`) partitions, fixed
   bottom edge `tgvBottomEdge` distance and clamping, loaded top edge `tgvTopEdge` with horizontal
   shear traction `tgvTopShearTraction`, KAN parameter count (`1750`), and sampling grid counts.

## Main declarations

- **Section 5.2**: re-exported from `Papers.arxiv_2508_16999.PerforatedPlate`.
- **Section 5.3**: `dbcCopperModuli`, `dbcAluminaModuli`, `dbcHalfDomain`, `dbcCoreDomain`,
  `dbcUpperCopperDomain`, `dbcLowerCopperDomain`, `dbcEquivalentForce`,
  `integral_dbcEquivalentForce_eq_zero`, `integral_mul_dbcEquivalentForce_eq_moment`,
  `sandwichFlexuralRigidity`, `sandwichModulus`, `pureBendingDisp`,
  `planeStressTensor_pureBendingDisp`, `sandwichPureBendingDisp`,
  `sandwichPureBendingDisp_roller_and_pin`, `continuous_sandwichPureBendingDisp`,
  `planeStressTensor_sandwichPureBendingDisp`,
  `sandwichPureBendingDisp_resultant_moment`, `sandwichAxialStress`,
  `integral_sandwichAxialStress_eq_zero`, `integral_mul_sandwichAxialStress_eq_moment`,
  `dbc_interface_stress_ratio`.
- **Section 5.4**: `tgvGlassModuli`, `tgvCopperModuli`, `tgvSingleDomain`, `tgvSingleCopperVia`,
  `tgvSingleGlassRegion`, `semicircularProtrusion`, `tgvRoughCopperRegion`,
  `tgvRoughGlassRegion`, `tgvDualDomain`, `tgvDualVia`, `tgvDualVia1`, `tgvDualVia2`,
  `tgvDualGlassRegion`, `tgvDual_fig34d_spacing_relations`, `tgvBottomEdge`,
  `boundaryDistance_tgvBottomEdge_eq`, `tgvTopEdge`, `tgvTopShearTraction`.

## Formalization notes

- **Section 5.2, line 860 (`arXiv:2508.16999`)**: CENN subdomain MLP parameter count (`4,802` per
  MLP vs. `9,604` across two subdomain MLPs), formalized in `PerforatedPlate`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16999

open MeasureTheory Metric Set
open PaperLib

/-! ### 1. Section 5.3: Direct Bonding Copper (DBC) Sandwich Substrate Pure Bending -/

section DBCSubstrate

/-- Copper face-sheet elastic moduli (`E_Cu = 128,000` MPa, `ν_Cu = 0.34`). -/
def dbcCopperModuli : IsotropicModuli := ⟨128000, 34 / 100⟩

/-- Alumina (`Al₂O₃`) ceramic core elastic moduli (`E = 270,000` MPa, `ν = 0.28`). -/
def dbcAluminaModuli : IsotropicModuli := ⟨270000, 28 / 100⟩

/-- Plane-stress and three-dimensional admissibility of both DBC substrate materials. -/
theorem admissible_dbcMaterials :
    dbcCopperModuli.IsPlaneStressAdmissible ∧ dbcCopperModuli.IsThreeDimAdmissible ∧
      dbcAluminaModuli.IsPlaneStressAdmissible ∧ dbcAluminaModuli.IsThreeDimAdmissible := by
  simp only [IsotropicModuli.isPlaneStressAdmissible_iff,
    IsotropicModuli.isThreeDimAdmissible_iff, dbcCopperModuli, dbcAluminaModuli]
  norm_num

/-- Right half-model domain `[0, 4] × [-1/2, 1/2]` of the DBC sandwich substrate (`L = 8`,
`h = 1.0`, `b = 0.48`, `a = 0.26`). -/
def dbcHalfDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc (-1 / 2) (1 / 2)}

/-- Al₂O₃ ceramic core region `[0, 4] × [-0.24, 0.24]` (`b = 0.48`). -/
def dbcCoreDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Icc (-6 / 25) (6 / 25)}

/-- Upper copper face-sheet region `[0, 4] × (0.24, 0.5]` (`a = 0.26`). -/
def dbcUpperCopperDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Ioc (6 / 25) (1 / 2)}

/-- Lower copper face-sheet region `[0, 4] × [-0.5, -0.24)` (`a = 0.26`). -/
def dbcLowerCopperDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 4 ∧ x 1 ∈ Set.Ico (-1 / 2) (-6 / 25)}

/-- Exact thickness identity `b + 2a = 0.48 + 2 * 0.26 = 1.0`, KAN parameter count `980`
(`[2, 5, 5, 5, 2]` with `G = 10, k = 2`), sample-point totals, and pairwise disjoint decomposition
of `dbcHalfDomain`. -/
theorem dbc_geometry_and_counts :
    (48 / 100 : ℝ) + 2 * (26 / 100) = 1 ∧
      NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 10 2 = 980 ∧
      2 * 83200 = 166400 ∧ 2 * 42453 = 84906 ∧
      dbcLowerCopperDomain ∪ dbcCoreDomain ∪ dbcUpperCopperDomain = dbcHalfDomain ∧
      Disjoint dbcLowerCopperDomain dbcCoreDomain ∧
      Disjoint dbcCoreDomain dbcUpperCopperDomain ∧
      Disjoint dbcLowerCopperDomain dbcUpperCopperDomain := by
  refine ⟨by norm_num, NeuralNetwork.kanChainParams_two_five_ten_two, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, dbcLowerCopperDomain, dbcCoreDomain, dbcUpperCopperDomain,
      dbcHalfDomain, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ((⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩) | ⟨hx, hy1, hy2⟩) <;>
        exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, hy1, hy2⟩
      by_cases h1 : x 1 < -6 / 25
      · exact Or.inl (Or.inl ⟨hx, hy1, h1⟩)
      · by_cases h2 : x 1 ≤ 6 / 25
        · exact Or.inl (Or.inr ⟨hx, not_lt.mp h1, h2⟩)
        · exact Or.inr ⟨hx, not_le.mp h2, hy2⟩
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2.2, h₂.2.1]
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2.2, h₂.2.1]
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2.2, h₂.2.1]

/-- Equivalent linear bending force distribution `f_M(y) = (12 M / h³) y` at the loaded right
cross-section. -/
noncomputable def dbcEquivalentForce (M h y : ℝ) : ℝ :=
  (12 * M / h ^ 3) * y

theorem dbcEquivalentForce_def (M h y : ℝ) :
    dbcEquivalentForce M h y = (12 * M / h ^ 3) * y := rfl

@[simp, grind =] lemma dbcEquivalentForce_apply (M h y : ℝ) :
    dbcEquivalentForce M h y = (12 * M / h ^ 3) * y := rfl

/-- Benchmark evaluation `f_M(y) = 1200 * y` for `M = 100` N·mm and `h = 1.0` mm. -/
theorem dbcEquivalentForce_benchmark (y : ℝ) :
    dbcEquivalentForce 100 1 y = 1200 * y := by
  rw [dbcEquivalentForce_apply]; ring

/-- Zero resultant axial force of `dbcEquivalentForce` across `[-h / 2, h / 2]`. -/
theorem integral_dbcEquivalentForce_eq_zero (M h : ℝ) :
    ∫ y in (-h / 2)..(h / 2), dbcEquivalentForce M h y = 0 := by
  have hfun : (fun y : ℝ ↦ dbcEquivalentForce M h y) = fun y ↦ (12 * M / h ^ 3) * y := rfl
  rw [hfun, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Exact resultant bending moment `∫_{-h/2}^{h/2} y f_M(y) dy = M` for every `h ≠ 0`. -/
theorem integral_mul_dbcEquivalentForce_eq_moment (M : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∫ y in (-h / 2)..(h / 2), y * dbcEquivalentForce M h y = M := by
  have hfun : (fun y : ℝ ↦ y * dbcEquivalentForce M h y) =
      fun y : ℝ ↦ (12 * M / h ^ 3) * y ^ 2 := by
    ext y; simp [dbcEquivalentForce_apply]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
  have hh3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hh
  field_simp [hh3]
  ring

/-- Composite sandwich flexural rigidity
`D = E_core * (b³ / 12) + E_face * ((h³ - b³) / 12)`. -/
noncomputable def sandwichFlexuralRigidity (Ecore Eface b h : ℝ) : ℝ :=
  Ecore * (b ^ 3 / 12) + Eface * ((h ^ 3 - b ^ 3) / 12)

theorem sandwichFlexuralRigidity_def (Ecore Eface b h : ℝ) :
    sandwichFlexuralRigidity Ecore Eface b h =
      Ecore * (b ^ 3 / 12) + Eface * ((h ^ 3 - b ^ 3) / 12) := rfl

/-- Strict positivity of `sandwichFlexuralRigidity` when `0 < Ecore`, `0 ≤ Eface`, `0 < b`, and
`b ≤ h`. -/
theorem sandwichFlexuralRigidity_pos {Ecore Eface b h : ℝ} (hEc : 0 < Ecore) (hEf : 0 ≤ Eface)
    (hb : 0 < b) (hbh : b ≤ h) : 0 < sandwichFlexuralRigidity Ecore Eface b h := by
  rw [sandwichFlexuralRigidity_def]
  have hb3 : b ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ hb.le hbh 3
  have h1 : 0 < Ecore * (b ^ 3 / 12) := mul_pos hEc (by positivity)
  have h2 : 0 ≤ Eface * ((h ^ 3 - b ^ 3) / 12) :=
    mul_nonneg hEf (div_nonneg (sub_nonneg.mpr hb3) (by norm_num))
  linarith

/-- Symmetric piecewise-constant Young's modulus profile `E(y)` of a three-layer sandwich beam. -/
noncomputable def sandwichModulus (Ecore Eface b y : ℝ) : ℝ :=
  if |y| ≤ b / 2 then Ecore else Eface

theorem sandwichModulus_def (Ecore Eface b y : ℝ) :
    sandwichModulus Ecore Eface b y = if |y| ≤ b / 2 then Ecore else Eface := rfl

/-- Two-dimensional plane-stress pure-bending displacement field
`u(x, y) = (-κ x y, (1 / 2) κ (x² + ν y²))`. -/
noncomputable def pureBendingDisp (κ ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-κ * x 0 * x 1, (1 / 2 : ℝ) * κ * (x 0 ^ 2 + ν * x 1 ^ 2)]

theorem pureBendingDisp_def (κ ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pureBendingDisp κ ν x =
      WithLp.toLp 2 ![-κ * x 0 * x 1, (1 / 2 : ℝ) * κ * (x 0 ^ 2 + ν * x 1 ^ 2)] := rfl

/-- Linear horizontal displacement `u_x(x, b / 2) = -(κ b / 2) x` along the upper copper-ceramic
interface `y = b / 2` and symmetry condition `u_x(0, y) = 0` at `x = 0`. -/
theorem pureBendingDisp_upper_interface_ux (κ ν b x y : ℝ) :
    (pureBendingDisp κ ν (WithLp.toLp 2 ![x, b / 2])) 0 = -(κ * b / 2) * x ∧
      (pureBendingDisp κ ν (WithLp.toLp 2 ![0, y])) 0 = 0 := by
  simp only [pureBendingDisp_def]
  exact ⟨by simp; ring, by simp⟩

/-- Quadratic vertical deflection `u_y(x, 0) = (1 / 2) κ x²` along the neutral axis `y = 0`. -/
theorem pureBendingDisp_neutral_axis_uy (κ ν x : ℝ) :
    (pureBendingDisp κ ν (WithLp.toLp 2 ![x, 0])) 1 = (1 / 2 : ℝ) * κ * x ^ 2 := by
  simp [pureBendingDisp_def]

private lemma dispGradMatrix_pureBendingDisp (κ ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dispGradMatrix (pureBendingDisp κ ν) x =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -κ * x 1 else -κ * x 0)
        else (if j = 0 then κ * x 0 else κ * ν * x 1) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp e.toContinuousLinearMap
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp e.toContinuousLinearMap
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hπ₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) π₀ x := π₀.hasFDerivAt
  have hπ₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) π₁ x := π₁.hasFDerivAt
  have hg₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -κ * y 0 * y 1)
      ((-κ * x 1) • π₀ + (-κ * x 0) • π₁) x := by
    refine ((hπ₀.const_mul (-κ)).mul hπ₁).congr_fderiv ?_
    ext v; simp [π₀, π₁, e]; ring
  have hg₁ : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * κ * (y 0 ^ 2 + ν * y 1 ^ 2))
      ((κ * x 0) • π₀ + (κ * ν * x 1) • π₁) x := by
    refine (((hπ₀.pow 2).add ((hπ₁.pow 2).const_mul ν)).const_mul ((1 / 2 : ℝ) * κ)).congr_fderiv
      ?_
    ext v; simp [π₀, π₁, e]; ring
  have hdecomp : pureBendingDisp κ ν = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (-κ * y 0 * y 1) • u₀ + ((1 / 2 : ℝ) * κ * (y 0 ^ 2 + ν * y 1 ^ 2)) • u₁ := by
    ext y i; fin_cases i <;> simp [pureBendingDisp_def, u₀, u₁]
  have hpure : HasFDerivAt (pureBendingDisp κ ν)
      (((-κ * x 1) • π₀ + (-κ * x 0) • π₁).smulRight u₀ +
        ((κ * x 0) • π₀ + (κ * ν * x 1) • π₁).smulRight u₁) x := by
    rw [hdecomp]
    exact (hg₀.smul_const u₀).add (hg₁.smul_const u₁)
  apply Matrix.toEuclideanLin.injective
  ext v i
  rw [dispGradMatrix_toEuclideanLin, hpure.fderiv]
  fin_cases i <;>
    simp [u₀, u₁, π₀, π₁, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- Exact infinitesimal strain tensor `diag(-κ y, κ ν y)` of `pureBendingDisp κ ν` (identically
zero shear strain everywhere on `ℝ²`). -/
theorem dispStrainField_pureBendingDisp (κ ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dispStrainField (pureBendingDisp κ ν) x =
      Matrix.diagonal ![-κ * x 1, κ * ν * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispStrainField_apply, dispGradMatrix_pureBendingDisp] <;> ring

/-- Exact two-dimensional plane-stress Hooke stress tensor of `pureBendingDisp κ m.poissonRatio`
for any plane-stress admissible material `m`: axial stress `σ_xx = -E κ y` and vanishing
transverse and shear stresses `σ_yy = σ_xy = σ_yx = 0`. -/
theorem planeStressTensor_pureBendingDisp {m : IsotropicModuli} (hm : m.IsPlaneStressAdmissible)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeStressTensor m (dispStrainField (pureBendingDisp κ m.poissonRatio) x) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then -m.youngModulus * κ * x 1 else 0 := by
  rcases hm with ⟨_, hν1, hν2⟩
  have h1 : 1 - m.poissonRatio ≠ 0 := by linarith
  have h2 : 1 + m.poissonRatio ≠ 0 := by linarith
  have h12 : 1 - m.poissonRatio ^ 2 ≠ 0 := by
    have hfac : 1 - m.poissonRatio ^ 2 = (1 - m.poissonRatio) * (1 + m.poissonRatio) := by ring
    rw [hfac]; exact mul_ne_zero h1 h2
  rw [dispStrainField_pureBendingDisp, planeStressTensor_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, lameStressTensor_apply, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, IsotropicModuli.planeStressLambda_def, IsotropicModuli.shearModulus_def,
      Matrix.of_apply, and_self, ↓reduceIte]
    field_simp [h2, h12]
    ring
  · simp [lameStressTensor_apply, show (0 : Fin 2) ≠ 1 by decide]
  · simp [lameStressTensor_apply, show (1 : Fin 2) ≠ 0 by decide]
  · simp only [Fin.mk_one, Fin.isValue, lameStressTensor_apply, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, IsotropicModuli.planeStressLambda_def, IsotropicModuli.shearModulus_def,
      Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, false_and, ↓reduceIte]
    field_simp [h2, h12]
    ring

/-- Continuous piecewise-quadratic 2D plane-stress pure-bending displacement field for the
three-layer DBC sandwich substrate: `u_x(x, y) = -κ x y` globally, `u_y(x, y) = (1 / 2) κ (x² +
ν_core y²)` in the ceramic core `|y| ≤ b / 2`, and `u_y(x, y) = (1 / 2) κ (x² + ν_core (b / 2)² +
ν_face (y² - (b / 2)²))` in the copper face sheets `|y| > b / 2`, matching continuously at
`(1 / 2) κ (x² + ν_core (b / 2)²)` along `y = ± b / 2`. -/
noncomputable def sandwichPureBendingDisp (νcore νface b κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-κ * x 0 * x 1,
      (1 / 2 : ℝ) * κ *
        (x 0 ^ 2 +
          if |x 1| ≤ b / 2 then νcore * x 1 ^ 2
          else νcore * (b / 2) ^ 2 + νface * (x 1 ^ 2 - (b / 2) ^ 2))]

theorem sandwichPureBendingDisp_def (νcore νface b κ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sandwichPureBendingDisp νcore νface b κ x =
      WithLp.toLp 2
        ![-κ * x 0 * x 1,
          (1 / 2 : ℝ) * κ *
            (x 0 ^ 2 +
              if |x 1| ≤ b / 2 then νcore * x 1 ^ 2
              else νcore * (b / 2) ^ 2 + νface * (x 1 ^ 2 - (b / 2) ^ 2))] := rfl

/-- Exact interface vertical displacement `(1 / 2) κ (x² + ν_core (b / 2)²)` of
`sandwichPureBendingDisp` along both upper and lower interfaces `y = ± b / 2`. -/
theorem sandwichPureBendingDisp_interface_uy (νcore νface b κ x : ℝ) :
    (sandwichPureBendingDisp νcore νface b κ (WithLp.toLp 2 ![x, b / 2])) 1 =
      (1 / 2 : ℝ) * κ * (x ^ 2 + νcore * (b / 2) ^ 2) ∧
    (sandwichPureBendingDisp νcore νface b κ (WithLp.toLp 2 ![x, -b / 2])) 1 =
      (1 / 2 : ℝ) * κ * (x ^ 2 + νcore * (b / 2) ^ 2) := by
  have hsq : (-b / 2) ^ 2 = (b / 2) ^ 2 := by ring
  exact ⟨by simp [sandwichPureBendingDisp_def], by simp [sandwichPureBendingDisp_def, hsq]⟩

/-- Roller symmetry boundary condition `u_x(0, y) = 0`, neutral-axis pin condition `u(0, 0) = 0`,
and quadratic neutral-axis deflection `u_y(x, 0) = (1 / 2) κ x²` for `sandwichPureBendingDisp`
when `0 ≤ b` (`fig27b_half_model.pdf`). -/
theorem sandwichPureBendingDisp_roller_and_pin (νcore νface : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (κ x y : ℝ) :
    (sandwichPureBendingDisp νcore νface b κ (WithLp.toLp 2 ![0, y])) 0 = 0 ∧
      sandwichPureBendingDisp νcore νface b κ 0 = 0 ∧
      (sandwichPureBendingDisp νcore νface b κ (WithLp.toLp 2 ![x, 0])) 1 =
        (1 / 2 : ℝ) * κ * x ^ 2 := by
  have hb0 : (0 : ℝ) ≤ b / 2 := by linarith
  refine ⟨by simp [sandwichPureBendingDisp_def], ?_, ?_⟩
  · ext i; fin_cases i <;> simp [sandwichPureBendingDisp_def, hb0]
  · simp [sandwichPureBendingDisp_def, hb0]

/-- Global continuity of `sandwichPureBendingDisp νcore νface b κ` across both copper-ceramic
interfaces `y = ± b / 2`. -/
theorem continuous_sandwichPureBendingDisp (νcore νface b κ : ℝ) :
    Continuous (sandwichPureBendingDisp νcore νface b κ) := by
  have hproj₀ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hproj₁ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hc₀ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -κ * x 0 * x 1) :=
    ((continuous_const.mul hproj₀).mul hproj₁)
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ νcore * x 1 ^ 2) :=
    continuous_const.mul (hproj₁.pow 2)
  have hg : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      νcore * (b / 2) ^ 2 + νface * (x 1 ^ 2 - (b / 2) ^ 2)) :=
    continuous_const.add (continuous_const.mul ((hproj₁.pow 2).sub continuous_const))
  have hfront : ∀ x ∈ frontier {z : EuclideanSpace ℝ (Fin 2) | |z 1| ≤ b / 2},
      νcore * x 1 ^ 2 = νcore * (b / 2) ^ 2 + νface * (x 1 ^ 2 - (b / 2) ^ 2) := by
    intro x hx
    have hcl : x ∈ closure {z : EuclideanSpace ℝ (Fin 2) | |z 1| ≤ b / 2} := hx.1
    have hint : x ∉ interior {z : EuclideanSpace ℝ (Fin 2) | |z 1| ≤ b / 2} := hx.2
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) | |z 1| ≤ b / 2} :=
      isClosed_le (continuous_abs.comp hproj₁) continuous_const
    rw [hclosed.closure_eq] at hcl
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | |z 1| < b / 2} :=
      isOpen_lt (continuous_abs.comp hproj₁) continuous_const
    have hnot_lt : ¬ (|x 1| < b / 2) := fun hlt ↦
      hint (mem_interior.mpr
        ⟨{z : EuclideanSpace ℝ (Fin 2) | |z 1| < b / 2},
          fun z (hz : |z 1| < b / 2) ↦ le_of_lt hz, hopen, hlt⟩)
    have habs_eq : |x 1| = b / 2 := le_antisymm hcl (not_lt.mp hnot_lt)
    have hsq_eq : x 1 ^ 2 = (b / 2) ^ 2 := by
      calc x 1 ^ 2 = |x 1| ^ 2 := (sq_abs (x 1)).symm
        _ = (b / 2) ^ 2 := by rw [habs_eq]
    rw [hsq_eq]
    ring
  have hpiece : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      if |x 1| ≤ b / 2 then νcore * x 1 ^ 2
      else νcore * (b / 2) ^ 2 + νface * (x 1 ^ 2 - (b / 2) ^ 2)) :=
    Continuous.if hfront hf hg
  have hc₁ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * κ *
        (x 0 ^ 2 +
          if |x 1| ≤ b / 2 then νcore * x 1 ^ 2
          else νcore * (b / 2) ^ 2 + νface * (x 1 ^ 2 - (b / 2) ^ 2))) :=
    continuous_const.mul ((hproj₀.pow 2).add hpiece)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hc₀
  · exact hc₁

private lemma dispStrainField_sandwichPureBendingDisp_core (νcore νface b κ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : |x 1| < b / 2) :
    dispStrainField (sandwichPureBendingDisp νcore νface b κ) x =
      dispStrainField (pureBendingDisp κ νcore) x := by
  have hproj₁ : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hmem : {z : EuclideanSpace ℝ (Fin 2) | |z 1| < b / 2} ∈ nhds x :=
    (isOpen_lt (continuous_abs.comp hproj₁) continuous_const).mem_nhds hx
  have hev : sandwichPureBendingDisp νcore νface b κ =ᶠ[nhds x] pureBendingDisp κ νcore := by
    refine Filter.eventuallyEq_of_mem hmem fun z hz ↦ ?_
    have hzle : |z 1| ≤ b / 2 := le_of_lt hz
    ext i; fin_cases i <;> simp [sandwichPureBendingDisp_def, pureBendingDisp_def, hzle]
  have hgrad : dispGradMatrix (sandwichPureBendingDisp νcore νface b κ) x =
      dispGradMatrix (pureBendingDisp κ νcore) x := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [dispGradMatrix_toEuclideanLin, dispGradMatrix_toEuclideanLin, hev.fderiv_eq]
  ext i j
  simp [dispStrainField_apply, hgrad]

private lemma dispStrainField_sandwichPureBendingDisp_face (νcore νface b κ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : b / 2 < |x 1|) :
    dispStrainField (sandwichPureBendingDisp νcore νface b κ) x =
      dispStrainField (pureBendingDisp κ νface) x := by
  have hproj₁ : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hmem : {z : EuclideanSpace ℝ (Fin 2) | b / 2 < |z 1|} ∈ nhds x :=
    (isOpen_lt continuous_const (continuous_abs.comp hproj₁)).mem_nhds hx
  let c : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![0, (1 / 2 : ℝ) * κ * (νcore - νface) * (b / 2) ^ 2]
  have hev : sandwichPureBendingDisp νcore νface b κ =ᶠ[nhds x]
      (fun z ↦ pureBendingDisp κ νface z + c) := by
    refine Filter.eventuallyEq_of_mem hmem fun z hz ↦ ?_
    have hznle : ¬ (|z 1| ≤ b / 2) := not_le.mpr hz
    ext i; fin_cases i
    · simp [sandwichPureBendingDisp_def, pureBendingDisp_def, c]
    · simp [sandwichPureBendingDisp_def, pureBendingDisp_def, c, hznle]
      ring
  have hfderiv : fderiv ℝ (sandwichPureBendingDisp νcore νface b κ) x =
      fderiv ℝ (pureBendingDisp κ νface) x := by
    rw [hev.fderiv_eq, fderiv_add_const]
  have hgrad : dispGradMatrix (sandwichPureBendingDisp νcore νface b κ) x =
      dispGradMatrix (pureBendingDisp κ νface) x := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [dispGradMatrix_toEuclideanLin, dispGradMatrix_toEuclideanLin, hfderiv]
  ext i j
  simp [dispStrainField_apply, hgrad]

/-- Exact layerwise 2D plane-stress Hooke stress tensor of `sandwichPureBendingDisp`:
`σ_xx = -E_core κ y` with `σ_yy = σ_xy = 0` inside the ceramic core `|y| < b / 2`, and
`σ_xx = -E_face κ y` with `σ_yy = σ_xy = 0` inside both copper face sheets `b / 2 < |y|`. -/
theorem planeStressTensor_sandwichPureBendingDisp
    {mCore mFace : IsotropicModuli} (hmCore : mCore.IsPlaneStressAdmissible)
    (hmFace : mFace.IsPlaneStressAdmissible) (b κ : ℝ) :
    let u := sandwichPureBendingDisp mCore.poissonRatio mFace.poissonRatio b κ
    (∀ x : EuclideanSpace ℝ (Fin 2), |x 1| < b / 2 →
      planeStressTensor mCore (dispStrainField u x) =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then -mCore.youngModulus * κ * x 1 else 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), b / 2 < |x 1| →
      planeStressTensor mFace (dispStrainField u x) =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then -mFace.youngModulus * κ * x 1 else 0) := by
  intro u
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dispStrainField_sandwichPureBendingDisp_core _ _ _ _ hx]
    exact planeStressTensor_pureBendingDisp hmCore κ x
  · rw [dispStrainField_sandwichPureBendingDisp_face _ _ _ _ hx]
    exact planeStressTensor_pureBendingDisp hmFace κ x

/-- Piecewise-linear composite sandwich axial stress profile `σ(y) = E(y) κ y`. -/
noncomputable def sandwichAxialStress (Ecore Eface b κ y : ℝ) : ℝ :=
  sandwichModulus Ecore Eface b y * κ * y

theorem sandwichAxialStress_def (Ecore Eface b κ y : ℝ) :
    sandwichAxialStress Ecore Eface b κ y = sandwichModulus Ecore Eface b y * κ * y := rfl

/-- Zero resultant axial force `∫_{-h/2}^{h/2} σ(y) dy = 0` for the symmetric sandwich profile. -/
theorem integral_sandwichAxialStress_eq_zero (Ecore Eface b κ h : ℝ) :
    ∫ y in (-h / 2)..(h / 2), sandwichAxialStress Ecore Eface b κ y = 0 := by
  have hodd : ∀ y : ℝ,
      sandwichAxialStress Ecore Eface b κ (-y) = -sandwichAxialStress Ecore Eface b κ y := by
    intro y
    simp only [sandwichAxialStress_def, sandwichModulus_def, abs_neg]
    ring
  have hcomp := intervalIntegral.integral_comp_neg
    (f := sandwichAxialStress Ecore Eface b κ) (a := -h / 2) (b := h / 2)
  have hend : -(-h / 2) = h / 2 ∧ -(h / 2) = -h / 2 := ⟨by ring, by ring⟩
  rw [hend.1, hend.2] at hcomp
  simp_rw [hodd] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

/-- Exact cross-sectional resultant moment `∫_{-h/2}^{h/2} y σ(y) dy = D κ`, recovering `M` when
`κ = M / sandwichFlexuralRigidity Ecore Eface b h`. -/
theorem integral_mul_sandwichAxialStress_eq_moment {Ecore Eface b h : ℝ}
    (hb : 0 ≤ b) (hbh : b ≤ h) (M : ℝ)
    (hD : sandwichFlexuralRigidity Ecore Eface b h ≠ 0) :
    let κ := M / sandwichFlexuralRigidity Ecore Eface b h
    ∫ y in (-h / 2)..(h / 2), y * sandwichAxialStress Ecore Eface b κ y = M := by
  intro κ
  let g₁ : ℝ → ℝ := fun y ↦ Eface * κ * y ^ 2
  let g₂ : ℝ → ℝ :=
    Set.indicator (Set.Icc (-b / 2) (b / 2)) (fun y ↦ (Ecore - Eface) * κ * y ^ 2)
  have hdecomp : (fun y : ℝ ↦ y * sandwichAxialStress Ecore Eface b κ y) = fun y ↦ g₁ y + g₂ y := by
    ext y
    simp only [sandwichAxialStress_def, sandwichModulus_def, g₁, g₂, Set.indicator_apply,
      Set.mem_Icc]
    have habs : |y| ≤ b / 2 ↔ -(b / 2) ≤ y ∧ y ≤ b / 2 := abs_le
    have hneg : -(b / 2) = -b / 2 := by ring
    rw [hneg] at habs
    by_cases hy : |y| ≤ b / 2
    · have hy' : -b / 2 ≤ y ∧ y ≤ b / 2 := habs.mp hy
      simp [hy, hy']; ring
    · have hy' : ¬ (-b / 2 ≤ y ∧ y ≤ b / 2) := fun h ↦ hy (habs.mpr h)
      simp [hy, hy']; ring
  have hg₁_int : IntervalIntegrable g₁ volume (-h / 2) (h / 2) :=
    (((continuous_pow 2).const_mul (Eface * κ))).intervalIntegrable _ _
  have hg₂_glob : Integrable g₂ volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (((continuous_pow 2).const_mul ((Ecore - Eface) * κ))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hg₂_int : ∀ c d : ℝ, IntervalIntegrable g₂ volume c d :=
    fun c d ↦ hg₂_glob.intervalIntegrable
  rw [hdecomp, intervalIntegral.integral_add hg₁_int (hg₂_int _ _)]
  have hI₁ : ∫ y in (-h / 2)..(h / 2), g₁ y = Eface * κ * (h ^ 3 / 12) := by
    simp only [g₁, intervalIntegral.integral_const_mul, integral_pow]; ring
  have hsplit₁ := (intervalIntegral.integral_add_adjacent_intervals
    (hg₂_int (-h / 2) (-b / 2)) (hg₂_int (-b / 2) (h / 2))).symm
  have hsplit₂ := (intervalIntegral.integral_add_adjacent_intervals
    (hg₂_int (-b / 2) (b / 2)) (hg₂_int (b / 2) (h / 2))).symm
  have hleft : ∫ y in (-h / 2)..(-b / 2), g₂ y = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      Set.indicator_of_notMem (s := Set.Icc (-b / 2) (b / 2))
        (fun hm ↦ by linarith [hy.2, hm.1]) _
  have hright : ∫ y in (b / 2)..(h / 2), g₂ y = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      Set.indicator_of_notMem (s := Set.Icc (-b / 2) (b / 2))
        (fun hm ↦ by linarith [hy.1, hm.2]) _
  have hmid : ∫ y in (-b / 2)..(b / 2), g₂ y = (Ecore - Eface) * κ * (b ^ 3 / 12) := by
    have hcongr : ∫ y in (-b / 2)..(b / 2), g₂ y =
        ∫ y in (-b / 2)..(b / 2), (Ecore - Eface) * κ * y ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
        Set.indicator_of_mem (s := Set.Icc (-b / 2) (b / 2)) ⟨hy.1.le, hy.2⟩ _
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
  rw [hI₁, hsplit₁, hsplit₂, hleft, hright, hmid]
  have hcomb : Eface * κ * (h ^ 3 / 12) + (0 + ((Ecore - Eface) * κ * (b ^ 3 / 12) + 0)) =
      sandwichFlexuralRigidity Ecore Eface b h * κ := by
    rw [sandwichFlexuralRigidity_def]; ring
  rw [hcomb]; dsimp only [κ]; exact mul_div_cancel₀ M hD

/-- **Cross-sectional resultant moment `M` and zero resultant axial force of the 2D composite
displacement field `sandwichPureBendingDisp`**: when
`κ = M / sandwichFlexuralRigidity mCore.youngModulus mFace.youngModulus b h`, integrating the 2D
plane-stress axial stress `σ_xx(x₀, y)` across `y ∈ [-h / 2, h / 2]` yields zero net axial force
and exact bending moment `∫_{-h/2}^{h/2} (-y) σ_xx(x₀, y) dy = M`. -/
theorem sandwichPureBendingDisp_resultant_moment
    {mCore mFace : IsotropicModuli} (hmCore : mCore.IsPlaneStressAdmissible)
    (hmFace : mFace.IsPlaneStressAdmissible) {b h : ℝ}
    (hb : 0 ≤ b) (hbh : b ≤ h) (M : ℝ)
    (hD : sandwichFlexuralRigidity mCore.youngModulus mFace.youngModulus b h ≠ 0) (x₀ : ℝ) :
    let κ := M / sandwichFlexuralRigidity mCore.youngModulus mFace.youngModulus b h
    let u := sandwichPureBendingDisp mCore.poissonRatio mFace.poissonRatio b κ
    let σ := fun y : ℝ ↦
      planeStressTensor (if |y| ≤ b / 2 then mCore else mFace)
        (dispStrainField u (WithLp.toLp 2 ![x₀, y]))
    (∫ y in (-h / 2)..(h / 2), σ y 0 0) = 0 ∧
      (∫ y in (-h / 2)..(h / 2), (-y) * σ y 0 0) = M := by
  intro κ u σ
  have hStress := planeStressTensor_sandwichPureBendingDisp hmCore hmFace b κ
  have hae : ∀ᵐ y ∂volume,
      σ y 0 0 = -sandwichAxialStress mCore.youngModulus mFace.youngModulus b κ y := by
    have hne : ∀ᵐ y ∂volume, y ∉ ({-b / 2, b / 2} : Set ℝ) :=
      (Set.Finite.countable (by simp)).ae_notMem volume
    filter_upwards [hne] with y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    rcases lt_trichotomy (|y|) (b / 2) with hlt | heq | hgt
    · have hle : |y| ≤ b / 2 := le_of_lt hlt
      have hy1 : |(WithLp.toLp 2 ![x₀, y] : EuclideanSpace ℝ (Fin 2)) 1| < b / 2 := by
        simpa using hlt
      have hs := hStress.1 (WithLp.toLp 2 ![x₀, y]) hy1
      dsimp only [σ, u]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hs]
      simp [sandwichAxialStress_def, sandwichModulus_def, hle]
    · rcases abs_eq (by linarith [abs_nonneg y]) |>.mp heq with hpos | hneg
      · exact absurd hpos hy.2
      · exact absurd (by linarith) hy.1
    · have hnle : ¬ (|y| ≤ b / 2) := not_le.mpr hgt
      have hy1 : b / 2 < |(WithLp.toLp 2 ![x₀, y] : EuclideanSpace ℝ (Fin 2)) 1| := by
        simpa using hgt
      have hs := hStress.2 (WithLp.toLp 2 ![x₀, y]) hy1
      dsimp only [σ, u]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnle), hs]
      simp [sandwichAxialStress_def, sandwichModulus_def, hnle]
  refine ⟨?_, ?_⟩
  · have hintEq : ∀ᵐ y ∂volume, y ∈ Set.uIoc (-h / 2) (h / 2) →
        σ y 0 0 = -sandwichAxialStress mCore.youngModulus mFace.youngModulus b κ y :=
      hae.mono fun _ hy _ ↦ hy
    rw [intervalIntegral.integral_congr_ae hintEq,
      intervalIntegral.integral_neg, integral_sandwichAxialStress_eq_zero, neg_zero]
  · have hintEq : ∀ᵐ y ∂volume, y ∈ Set.uIoc (-h / 2) (h / 2) →
        (-y) * σ y 0 0 = y * sandwichAxialStress mCore.youngModulus mFace.youngModulus b κ y :=
      hae.mono fun y hy _ ↦ by rw [hy]; ring
    rw [intervalIntegral.integral_congr_ae hintEq]
    exact integral_mul_sandwichAxialStress_eq_moment hb hbh M hD

/-- Explicit axial normal stress jump across the upper/lower DBC material interfaces `y = ± 0.24`:
for every nonzero curvature `κ ≠ 0`, the alumina-to-copper axial stress ratio equals
`270000 / 128000 = 135 / 64 > 2`, and the two interface axial stresses are strictly distinct. -/
theorem dbc_interface_stress_ratio {κ : ℝ} (hκ : κ ≠ 0) :
    let yInt : ℝ := 6 / 25
    let σCore : ℝ := -dbcAluminaModuli.youngModulus * κ * yInt
    let σCu : ℝ := -dbcCopperModuli.youngModulus * κ * yInt
    σCore / σCu = 135 / 64 ∧ (2 : ℝ) < σCore / σCu ∧ σCore ≠ σCu := by
  intro yInt σCore σCu
  have hCu : σCu ≠ 0 := by
    dsimp only [σCu, yInt, dbcCopperModuli]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hκ) (by norm_num)
  have hrat : σCore / σCu = 135 / 64 := by
    dsimp only [σCore, σCu, yInt, dbcAluminaModuli, dbcCopperModuli]
    field_simp [hκ]
    norm_num
  refine ⟨hrat, by rw [hrat]; norm_num, fun heq ↦ ?_⟩
  rw [heq, div_self hCu] at hrat
  norm_num at hrat

end DBCSubstrate

/-! ### 2. Section 5.4: Through-Glass Via (TGV-Cu) CMP Structures and Table 2 -/

section TGVStructures

/-- Borosilicate glass substrate isotropic moduli (`E = 77,000` MPa, `ν = 0.24`). -/
def tgvGlassModuli : IsotropicModuli := ⟨77000, 24 / 100⟩

/-- Electroplated copper pillar isotropic moduli (`E = 150,000` MPa, `ν = 0.30`). -/
def tgvCopperModuli : IsotropicModuli := ⟨150000, 3 / 10⟩

/-- Plane-stress and three-dimensional admissibility of both TGV-Cu packaging materials. -/
theorem admissible_tgvMaterials :
    tgvGlassModuli.IsPlaneStressAdmissible ∧ tgvGlassModuli.IsThreeDimAdmissible ∧
      tgvCopperModuli.IsPlaneStressAdmissible ∧ tgvCopperModuli.IsThreeDimAdmissible := by
  simp only [IsotropicModuli.isPlaneStressAdmissible_iff,
    IsotropicModuli.isThreeDimAdmissible_iff, tgvGlassModuli, tgvCopperModuli]
  norm_num

/-- Baseline single-via TGV-Cu square domain `[0, 1] × [0, 1]` (`L = 1`, `a = 0.4`, `b = 0.3`). -/
def tgvSingleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

/-- Central electroplated copper pillar `[0.3, 0.7] × [0, 1]` (`b = 0.3`, `b + a = 0.7`). -/
def tgvSingleCopperVia : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ tgvSingleDomain | x 0 ∈ Set.Icc (3 / 10) (7 / 10)}

/-- Flanking glass substrate region `{x ∈ tgvSingleDomain | x 0 ∉ [0.3, 0.7]}`. -/
def tgvSingleGlassRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ tgvSingleDomain | x 0 ∉ Set.Icc (3 / 10) (7 / 10)}

/-- Exact partition of `tgvSingleDomain` and verification that the vertical line `x = 0.5` lies in
`tgvSingleCopperVia` while `x = 0.9` lies in `tgvSingleGlassRegion`. -/
theorem tgvSingle_partition_and_analysis_lines :
    tgvSingleCopperVia ∪ tgvSingleGlassRegion = tgvSingleDomain ∧
      Disjoint tgvSingleCopperVia tgvSingleGlassRegion ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        (WithLp.toLp 2 ![1 / 2, y] : EuclideanSpace ℝ (Fin 2)) ∈ tgvSingleCopperVia) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        (WithLp.toLp 2 ![9 / 10, y] : EuclideanSpace ℝ (Fin 2)) ∈ tgvSingleGlassRegion) := by
  refine ⟨?_, Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, tgvSingleCopperVia, tgvSingleGlassRegion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      if h : x 0 ∈ Set.Icc (3 / 10) (7 / 10) then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩⟩
  · intro y hy
    refine ⟨⟨by simp; norm_num, hy⟩, by simp; norm_num⟩
  · intro y hy
    refine ⟨⟨by simp; norm_num, hy⟩, ?_⟩
    simp only [Matrix.cons_val_zero, Set.mem_Icc]
    norm_num

/-- Closed semicircular interface-roughness protrusion of radius `R` centered at `(xInt, yCenter)`
along the vertical interface `x = xInt`. -/
def semicircularProtrusion (xInt yCenter R : ℝ) (intoRight : Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 - xInt) ^ 2 + (x 1 - yCenter) ^ 2 ≤ R ^ 2 ∧
    if intoRight then xInt ≤ x 0 else x 0 ≤ xInt}

/-- Rough-interface copper domain `tgvSingleCopperVia ∪ protrusionSet` for Fig. 34b–c. -/
def tgvRoughCopperRegion (protrusionSet : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  tgvSingleCopperVia ∪ protrusionSet

theorem tgvRoughCopperRegion_def (protrusionSet : Set (EuclideanSpace ℝ (Fin 2))) :
    tgvRoughCopperRegion protrusionSet = tgvSingleCopperVia ∪ protrusionSet := rfl

/-- Rough-interface borosilicate glass domain `tgvSingleDomain \ tgvRoughCopperRegion protrusionSet`
for Fig. 34b–c. -/
def tgvRoughGlassRegion (protrusionSet : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  tgvSingleDomain \ tgvRoughCopperRegion protrusionSet

theorem tgvRoughGlassRegion_def (protrusionSet : Set (EuclideanSpace ℝ (Fin 2))) :
    tgvRoughGlassRegion protrusionSet = tgvSingleDomain \ tgvRoughCopperRegion protrusionSet := rfl

/-- Disjointness and exact domain partition `tgvRoughCopperRegion ∪ tgvRoughGlassRegion =
tgvSingleDomain` whenever `protrusionSet ⊆ tgvSingleDomain`. -/
theorem tgvRoughRegions_partition {protrusionSet : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : protrusionSet ⊆ tgvSingleDomain) :
    Disjoint (tgvRoughCopperRegion protrusionSet) (tgvRoughGlassRegion protrusionSet) ∧
      tgvRoughCopperRegion protrusionSet ∪ tgvRoughGlassRegion protrusionSet = tgvSingleDomain := by
  have hcuSub : tgvRoughCopperRegion protrusionSet ⊆ tgvSingleDomain :=
    Set.union_subset (fun _ hx ↦ hx.1) hsub
  exact ⟨disjoint_sdiff_self_right, Set.union_sdiff_cancel hcuSub⟩

/-- Strict geometric non-overlap and interior containment of semicircular interface roughness
protrusions on `x = 0.3` and `x = 0.7` for every radius `0 ≤ R ≤ 0.1` (covering both Type 1
`R₁ = 0.1` and Type 2 `R₂ = 0.05`). -/
theorem disjoint_tgvRoughness_protrusions {R y₁ y₂ : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 10)
    (hy₁ : R ≤ y₁ ∧ y₁ + R ≤ 1) (hy₂ : R ≤ y₂ ∧ y₂ + R ≤ 1) (b₁ b₂ : Bool) :
    semicircularProtrusion (3 / 10) y₁ R b₁ ⊆ tgvSingleDomain ∧
      semicircularProtrusion (7 / 10) y₂ R b₂ ⊆ tgvSingleDomain ∧
      Disjoint (semicircularProtrusion (3 / 10) y₁ R b₁)
        (semicircularProtrusion (7 / 10) y₂ R b₂) := by
  have hbound : ∀ {x₀ c y₀ yc : ℝ}, (x₀ - c) ^ 2 + (y₀ - yc) ^ 2 ≤ R ^ 2 →
      |x₀ - c| ≤ R ∧ |y₀ - yc| ≤ R := by
    intro x₀ c y₀ yc h
    have hx2 : (x₀ - c) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (y₀ - yc)]
    have hy2 : (y₀ - yc) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (x₀ - c)]
    exact ⟨(sq_le_sq.mp hx2).trans_eq (abs_of_nonneg hR0),
      (sq_le_sq.mp hy2).trans_eq (abs_of_nonneg hR0)⟩
  refine ⟨?_, ?_, Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · intro x hx
    obtain ⟨hdx, hdy⟩ := hbound hx.1
    rw [abs_le] at hdx hdy
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩⟩
  · intro x hx
    obtain ⟨hdx, hdy⟩ := hbound hx.1
    rw [abs_le] at hdx hdy
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩⟩
  · have hdx₁ := (abs_le.mp (hbound hx₁.1).1).2
    have hdx₂ := (abs_le.mp (hbound hx₂.1).1).1
    linarith

/-- Dual-via TGV-Cu rectangular domain `[0, 2] × [0, 1]`. -/
def tgvDualDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 0 1}

/-- Copper pillar of width `a` centered horizontally at `c` across height `[0, 1]`. -/
def tgvDualVia (c a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (c - a / 2) (c + a / 2) ∧ x 1 ∈ Set.Icc 0 1}

/-- Left copper pillar `[0.3, 0.7] × [0, 1]` in the Fig. 34d dual-via configuration (`c₁ = 0.5`,
width `a = 0.4`). -/
def tgvDualVia1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  tgvDualVia (1 / 2) (2 / 5)

/-- Right copper pillar `[1.3, 1.7] × [0, 1]` in the Fig. 34d dual-via configuration (`c₂ = 1.5`,
width `a = 0.4`). -/
def tgvDualVia2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  tgvDualVia (3 / 2) (2 / 5)

/-- Surrounding borosilicate glass substrate `tgvDualDomain \ (tgvDualVia1 ∪ tgvDualVia2)` in the
Fig. 34d dual-via configuration. -/
def tgvDualGlassRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  tgvDualDomain \ (tgvDualVia1 ∪ tgvDualVia2)

/-- Whenever `a < c₂ - c₁` (in particular for via width `a = 0.4` and center-to-center spacing
`c₂ - c₁ = 0.6`, e.g. symmetric centers `c₁ = 0.7`, `c₂ = 1.3`), the two copper vias are strictly
disjoint and contained in `tgvDualDomain`. -/
theorem disjoint_tgvDualVias_of_spacing {c₁ c₂ a : ℝ} (ha : 0 ≤ a) (hc1 : a / 2 ≤ c₁)
    (hc2 : c₂ + a / 2 ≤ 2) (hsep : a < c₂ - c₁) :
    tgvDualVia c₁ a ⊆ tgvDualDomain ∧
      tgvDualVia c₂ a ⊆ tgvDualDomain ∧
      Disjoint (tgvDualVia c₁ a) (tgvDualVia c₂ a) := by
  refine ⟨fun x hx ↦ ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩,
    fun x hx ↦ ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩,
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.1.2, hx₂.1.1]⟩

/-- Coordinate characterizations, pairwise disjointness, and exact union partition of the Fig. 34d
dual-via subdomains `tgvDualVia1`, `tgvDualVia2`, and `tgvDualGlassRegion`. -/
theorem tgvDual_fig34d_partition :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ tgvDualVia1 ↔ x 0 ∈ Set.Icc (3 / 10) (7 / 10) ∧ x 1 ∈ Set.Icc 0 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ tgvDualVia2 ↔ x 0 ∈ Set.Icc (13 / 10) (17 / 10) ∧ x 1 ∈ Set.Icc 0 1) ∧
    Disjoint tgvDualVia1 tgvDualVia2 ∧
    Disjoint tgvDualVia1 tgvDualGlassRegion ∧
    Disjoint tgvDualVia2 tgvDualGlassRegion ∧
    tgvDualVia1 ∪ tgvDualVia2 ∪ tgvDualGlassRegion = tgvDualDomain := by
  have hv1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ tgvDualVia1 ↔ x 0 ∈ Set.Icc (3 / 10) (7 / 10) ∧ x 1 ∈ Set.Icc 0 1 := fun x ↦ by
    simp only [tgvDualVia1, tgvDualVia, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have hv2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ tgvDualVia2 ↔ x 0 ∈ Set.Icc (13 / 10) (17 / 10) ∧ x 1 ∈ Set.Icc 0 1 := fun x ↦ by
    simp only [tgvDualVia2, tgvDualVia, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have hsub1 : tgvDualVia1 ⊆ tgvDualDomain := fun x hx ↦ by
    obtain ⟨⟨h1, h2⟩, hy⟩ := (hv1 x).mp hx; exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have hsub2 : tgvDualVia2 ⊆ tgvDualDomain := fun x hx ↦ by
    obtain ⟨⟨h1, h2⟩, hy⟩ := (hv2 x).mp hx; exact ⟨⟨by linarith, by linarith⟩, hy⟩
  refine ⟨hv1, hv2, Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Or.inl hx₁),
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Or.inr hx₁),
    by rw [tgvDualGlassRegion, Set.union_sdiff_cancel (Set.union_subset hsub1 hsub2)]⟩
  linarith [((hv1 x).mp hx₁).1.2, ((hv2 x).mp hx₂).1.1]

/-- Exact Fig. 34d dual-via horizontal dimension and spacing relations: total width
`0.3 + 0.4 + 2 * 0.3 + 0.4 + 0.3 = 2`, inner edge-to-edge gap `1.3 - 0.7 = 2 * 0.3 = 0.6`, and
center-to-center spacing `1.5 - 0.5 = 1.0 ≠ 0.6`. -/
theorem tgvDual_fig34d_spacing_relations :
    (3 / 10 : ℝ) + (4 / 10) + 2 * (3 / 10) + (4 / 10) + (3 / 10) = 2 ∧
      (13 / 10 : ℝ) - (7 / 10) = 2 * (3 / 10) ∧
      (13 / 10 : ℝ) - (7 / 10) = 6 / 10 ∧
      (3 / 2 : ℝ) - (1 / 2) = 1 ∧
      (3 / 2 : ℝ) - (1 / 2) ≠ (6 / 10 : ℝ) := by
  norm_num

/-- Fixed bottom essential boundary `Γ_u = [0, W] × {0}` during CMP loading. -/
def tgvBottomEdge (W : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 W ∧ x 1 = 0}

theorem tgvBottomEdge_def (W : ℝ) :
    tgvBottomEdge W = {x | x 0 ∈ Set.Icc 0 W ∧ x 1 = 0} := rfl

/-- Loaded top CMP boundary `Γ_σ = [0, W] × {1}`. -/
def tgvTopEdge (W : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 W ∧ x 1 = 1}

theorem tgvTopEdge_def (W : ℝ) :
    tgvTopEdge W = {x | x 0 ∈ Set.Icc 0 W ∧ x 1 = 1} := rfl

/-- Disjointness of the fixed bottom edge `y = 0` and the loaded top edge `y = 1`. -/
theorem disjoint_tgvBottomEdge_tgvTopEdge (W : ℝ) :
    Disjoint (tgvBottomEdge W) (tgvTopEdge W) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.2]

/-- Horizontal CMP shear traction vector `!₂[t, 0]` applied along `tgvTopEdge W` (`t₁ = 200`
N/mm for single-via and `t₂ = 250` N/mm for dual-via). -/
def tgvTopShearTraction (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, 0]

theorem tgvTopShearTraction_def (t : ℝ) :
    tgvTopShearTraction t = WithLp.toLp 2 ![t, 0] := rfl

@[simp, grind =] lemma tgvTopShearTraction_zero (t : ℝ) :
    (tgvTopShearTraction t) 0 = t := rfl

@[simp, grind =] lemma tgvTopShearTraction_one (t : ℝ) :
    (tgvTopShearTraction t) 1 = 0 := rfl

/-- Exact analytical Euclidean distance `boundaryDistance (tgvBottomEdge W) x = x 1` for every
point `x` above `[0, W]` (`x 0 ∈ [0, W]` and `0 ≤ x 1`). -/
theorem boundaryDistance_tgvBottomEdge_eq {W : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Set.Icc 0 W) (hx1 : 0 ≤ x 1) :
    boundaryDistance (tgvBottomEdge W) x = x 1 := by
  rw [boundaryDistance_def]
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
  have hp : p ∈ tgvBottomEdge W := ⟨hx0, rfl⟩
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hp).trans_eq ?_
    rw [dist_eq_norm]
    have hsq : ‖x - p‖ ^ 2 = (x 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p]
    nlinarith [norm_nonneg (x - p)]
  · refine (Metric.le_infDist ⟨p, hp⟩).mpr fun z hz ↦ ?_
    rw [dist_eq_norm]
    have hsq : (x 1) ^ 2 ≤ ‖x - z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hz1 : (x - z) 1 = x 1 := by simp [hz.2]
      rw [hz1]
      nlinarith [sq_nonneg ((x - z) 0)]
    nlinarith [norm_nonneg (x - z)]

/-- Exact homogeneous clamping `u = 0` along the fixed bottom surface `tgvBottomEdge W` for every
trial network `F`. -/
theorem scalarAdmissibleDisp_tgvBottomEdge_eq_zero (W : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tgvBottomEdge W) :
    scalarAdmissibleDisp 0 (boundaryDistance (tgvBottomEdge W)) F x = 0 := by
  simpa using scalarAdmissibleDisp_boundaryDistance_eq_of_mem 0 F hx

/-- TGV-Cu KAN parameter count (`1,750`) and sampling-grid identities (`201² = 40,401` for single
via, `401 * 201 = 80,601` and `2 * 79,200 = 158,400` for dual via). -/
theorem tgv_kan_and_grid_counts :
    NeuralNetwork.kanChainParams 2 2 [5, 5, 5] 20 3 = 1750 ∧
      201 * 201 = 40401 ∧ 401 * 201 = 80601 ∧ 2 * 79200 = 158400 :=
  ⟨NeuralNetwork.kanChainParams_two_five_twenty_three, rfl, rfl, rfl⟩

end TGVStructures

end Papers.arxiv_2508_16999

end
