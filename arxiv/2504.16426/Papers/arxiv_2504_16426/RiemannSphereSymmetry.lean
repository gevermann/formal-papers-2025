module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.RiemannSphere
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Papers.arxiv_2504_16426.RiemannSphere
public import Papers.arxiv_2504_16426.SphereSymplectic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Geometry.Manifold.Instances.OnePoint.VectorField
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.SymmetricPower

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary
import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# SU(2) Möbius Symmetry, Hamiltonian Vector Fields, and Poisson Brackets on ℂP¹

This module formalizes the `SU(2)` Möbius action, Hamiltonian vector fields
`cp1Xi1/2/3`, commutator algebra `\label{COMM}` on `OnePoint ℂ`,
Poisson bracket algebra of `cp1Obs` under `cp1SymplecticForm`, one-parameter subgroups
`su2OneParam`, and explicit counterexamples (`erratum_cp1_xi2_sign_counterexample` and
`erratum_cp1_ops_minus_sign`) from Section 3.1 of `arXiv:2504.16426v1`.
-/

public section

open Complex Matrix Metric Set Filter Function ComplexConjugate TauCeti Polynomial
open scoped Manifold Topology ContDiff EuclideanSpace MatrixGroups Real TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2504_16426

/-! ### 1. Differential of `cp1Obs` and `SU(2)` Möbius action -/

private lemma mvfderiv_cp1Obs_coe (j : Fin 3) (z v : ℂ) :
    let d : ℝ := 1 + z.re ^ 2 + z.im ^ 2
    mvfderiv 𝓘(ℝ, ℂ) (cp1Obs j) (z : OnePoint ℂ) v =
      ![(2 * (1 - z.re ^ 2 + z.im ^ 2) * v.re - 4 * z.re * z.im * v.im) / d ^ 2,
        (-4 * z.re * z.im * v.re + 2 * (1 + z.re ^ 2 - z.im ^ 2) * v.im) / d ^ 2,
        (4 * z.re * v.re + 4 * z.im * v.im) / d ^ 2] j := by
  let projL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  let F : ℂ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    (stereoDiffeomorph (u : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
    show cp1Obs j ∘ (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).symm = projL ∘ F from
      funext fun u ↦ by simp [cp1Obs_def, projL, F, OnePoint.chartAt_coe],
    show extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z by simp [OnePoint.chartAt_coe],
    (projL.hasFDerivAt.comp z (hasFDerivAt_stereoCoord z).differentiableAt.hasFDerivAt).fderiv]
  change projL (fderiv ℝ F z v) = _
  rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul,
    map_smul, map_add, map_smul, map_smul]
  obtain ⟨h1, hI⟩ := fderiv_stereoCoord_one_and_I z
  dsimp only [F]; rw [h1, hI]; fin_cases j <;> simp [projL] <;> ring

private lemma mvfderiv_cp1Obs_infty (j : Fin 3) (a : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) (cp1Obs j) (OnePoint.infty : OnePoint ℂ) a =
      ![2 * a.re, -2 * a.im, 0] j := by
  let d : ℂ → ℝ := fun w ↦ 1 + w.re ^ 2 + w.im ^ 2
  have hdd : HasFDerivAt d (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) :=
    (((hasFDerivAt_const (1 : ℝ) (0 : ℂ)).add
        ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).pow 2)).add
      ((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).pow 2)).congr_fderiv (by ext v; simp)
  have hinv : HasFDerivAt (fun w : ℂ ↦ (d w)⁻¹) (0 : ℂ →L[ℝ] ℝ) (0 : ℂ) :=
    ((hasDerivAt_inv (by simp [d] : d 0 ≠ 0)).hasFDerivAt.comp (0 : ℂ) hdd).congr_fderiv
      (by ext v; simp)
  have hd_inv (w : ℂ) (hw : w ≠ 0) : d w ≠ 0 := by dsimp [d]; positivity
  have hw_sq (w : ℂ) (hw : w ≠ 0) : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    have h := Complex.normSq_pos.mpr hw
    rw [Complex.normSq_apply, ← pow_two, ← pow_two] at h; exact h.ne'
  have hmain {F : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ}
      (hF : ∀ w : ℂ, cp1Obs j (OnePoint.invChart.symm w) = F w) (hL : HasFDerivAt F L (0 : ℂ)) :
      mvfderiv 𝓘(ℝ, ℂ) (cp1Obs j) (OnePoint.infty : OnePoint ℂ) a = L a := by
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
      show cp1Obs j ∘ (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm = F from
        funext fun w ↦ by simp [OnePoint.chartAt_infty, ← hF w],
      show extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) = 0 by
        simp [OnePoint.chartAt_infty, OnePoint.invChart_infty], hL.fderiv]; rfl
  fin_cases j
  · refine (hmain (F := fun w ↦ (2 * w.re) * (d w)⁻¹) (L := (2 : ℝ) • Complex.reCLM)
      (fun w ↦ by
        rcases eq_or_ne w 0 with rfl | hw
        · simp [OnePoint.invChart_symm_zero]
        · have hnw := hw_sq w hw; have hdw := hd_inv w hw
          rw [OnePoint.invChart_symm_of_ne_zero hw, cp1Obs_coe]
          simp [d, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]; field_simp; ring)
      ((((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).const_mul (2 : ℝ)).mul hinv).congr_fderiv
        (by ext v; simp [d, Complex.reCLM_apply]))).trans ?_
    change ((2 : ℝ) • Complex.reCLM) a = 2 * a.re; simp [Complex.reCLM_apply]
  · refine (hmain (F := fun w ↦ (-2 * w.im) * (d w)⁻¹) (L := (-2 : ℝ) • Complex.imCLM)
      (fun w ↦ by
        rcases eq_or_ne w 0 with rfl | hw
        · simp [OnePoint.invChart_symm_zero]
        · have hnw := hw_sq w hw; have hdw := hd_inv w hw
          rw [OnePoint.invChart_symm_of_ne_zero hw, cp1Obs_coe]
          simp [d, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]; field_simp; ring)
      ((((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).const_mul (-2 : ℝ)).mul hinv).congr_fderiv
        (by ext v; simp [d, Complex.imCLM_apply]))).trans ?_
    change ((-2 : ℝ) • Complex.imCLM) a = -2 * a.im; simp [Complex.imCLM_apply]
  · refine (hmain (F := fun w ↦ 2 * (d w)⁻¹ - 1) (L := 0)
      (fun w ↦ by
        rcases eq_or_ne w 0 with rfl | hw
        · simp [d, OnePoint.invChart_symm_zero]; norm_num
        · have hnw := hw_sq w hw; have hdw := hd_inv w hw
          rw [OnePoint.invChart_symm_of_ne_zero hw, cp1Obs_coe]
          simp [d, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]; field_simp; ring)
      (((hinv.const_mul 2).sub (hasFDerivAt_const (1 : ℝ) (0 : ℂ))).congr_fderiv
        (by ext v; simp))).trans ?_
    simp

/-- Every matrix in `TauCeti.SU2` has the canonical form `Complex.su2Matrix (g 0 0) (g 0 1)`. -/
theorem su2_eq_su2Matrix (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) = Complex.su2Matrix (g.1 0 0) (g.1 0 1) := by
  have hstar := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    have h := congrFun (congrFun hstar 0) 1; simp [Matrix.adjugate_fin_two] at h
    simpa using congrArg conj h
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    have h := congrFun (congrFun hstar 0) 0; simp [Matrix.adjugate_fin_two] at h; exact h.symm
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.su2Matrix_def, h10, h11]

/-- Left `SU(2)` Möbius action `\label{FLTAction}` on `OnePoint ℂ`. -/
def su2MobiusAction (g : TauCeti.SU2) (x : OnePoint ℂ) : OnePoint ℂ := TauCeti.SU2.toGL g • x

/-- Definitional formula for `su2MobiusAction`. -/
theorem su2MobiusAction_def (g : TauCeti.SU2) (x : OnePoint ℂ) :
    su2MobiusAction g x = TauCeti.SU2.toGL g • x := by rfl

/-- Explicit fractional linear formula `\label{FLTAction}` at finite points `z`. -/
@[simp]
theorem su2MobiusAction_coe (g : TauCeti.SU2) (z : ℂ) :
    su2MobiusAction g (z : OnePoint ℂ) =
      if -conj (g.1 0 1) * z + conj (g.1 0 0) = 0 then OnePoint.infty
      else (((g.1 0 0 * z + g.1 0 1) / (-conj (g.1 0 1) * z + conj (g.1 0 0)) : ℂ) :
        OnePoint ℂ) := by
  rw [su2MobiusAction_def, OnePoint.smul_some_eq_ite]
  have hmat := su2_eq_su2Matrix g
  rw [TauCeti.SU2.coe_toGL,
    show (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj (g.1 0 1) by
      rw [hmat, Complex.su2Matrix_def]; rfl,
    show (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj (g.1 0 0) by
      rw [hmat, Complex.su2Matrix_def]; rfl]

/-- Action of `su2MobiusAction` at `∞`. -/
@[simp]
theorem su2MobiusAction_infty (g : TauCeti.SU2) :
    su2MobiusAction g (OnePoint.infty : OnePoint ℂ) =
      if -conj (g.1 0 1) = 0 then OnePoint.infty
      else ((g.1 0 0 / (-conj (g.1 0 1)) : ℂ) : OnePoint ℂ) := by
  rw [su2MobiusAction_def, OnePoint.smul_infty_eq_ite, TauCeti.SU2.coe_toGL,
    show (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj (g.1 0 1) by
      rw [su2_eq_su2Matrix g, Complex.su2Matrix_def]; rfl]

/-- `su2MobiusAction g` is smooth on `OnePoint ℂ`. -/
theorem contMDiff_su2MobiusAction (g : TauCeti.SU2) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (su2MobiusAction g) :=
  contMDiff_const_smul (TauCeti.SU2.toGL g)

/-- The `SU(2)` Möbius action preserves `cp1SymplecticForm`. -/
theorem mpullback_su2MobiusAction_cp1SymplecticForm (g : TauCeti.SU2) :
    SmoothForm.mpullback (su2MobiusAction g) (contMDiff_su2MobiusAction g) cp1SymplecticForm =
      cp1SymplecticForm := by
  let A : SL(2, ℂ) := Matrix.specialUnitaryGroup.toSL g
  have hFS := (OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_mem_unitaryGroup A).mpr
    (Matrix.specialUnitaryGroup_le_unitaryGroup
      (by rw [Matrix.specialUnitaryGroup.coe_toSL]; exact g.2))
  have hact : su2MobiusAction g = ((A : GL (Fin 2) ℂ) • · : OnePoint ℂ → OnePoint ℂ) :=
    funext fun x ↦ by simp [su2MobiusAction_def, A, ← TauCeti.SU2.toGL_comp_toSL]
  have hmp : SmoothForm.mpullback (su2MobiusAction g) (contMDiff_su2MobiusAction g)
      OnePoint.fubiniStudyForm = OnePoint.fubiniStudyForm := by convert hFS
  rw [cp1SymplecticForm_def, map_smul, hmp]

/-! ### 2. Hamiltonian vector fields, commutators, and Poisson brackets on `OnePoint ℂ` -/

/-- Vector field `ξ₁ = (i/2)(1 - z²) ∂_z`. -/
def cp1Xi1 (x : OnePoint ℂ) : ℂ :=
  OnePoint.polynomialVectorField (Polynomial.C (Complex.I / 2) * (1 - Polynomial.X ^ 2)) x

/-- Vector field `ξ₂ = (1/2)(1 + z²) ∂_z`. -/
def cp1Xi2 (x : OnePoint ℂ) : ℂ :=
  OnePoint.polynomialVectorField (Polynomial.C (1 / 2 : ℂ) * (1 + Polynomial.X ^ 2)) x

/-- Vector field `ξ₃ = i z ∂_z`. -/
def cp1Xi3 (x : OnePoint ℂ) : ℂ :=
  OnePoint.polynomialVectorField (Polynomial.C Complex.I * Polynomial.X) x

/-- Indexed family of the three vector fields `\label{HamiltonianVFldCP1}` on `OnePoint ℂ`. -/
def cp1Xi (j : Fin 3) (x : OnePoint ℂ) : ℂ := ![cp1Xi1, cp1Xi2, cp1Xi3] j x

/-- Definitional formula for `cp1Xi1`. -/
theorem cp1Xi1_def (x : OnePoint ℂ) :
    cp1Xi1 x =
      OnePoint.polynomialVectorField (Polynomial.C (Complex.I / 2) * (1 - Polynomial.X ^ 2)) x := by
  rw [cp1Xi1]

/-- Definitional formula for `cp1Xi2`. -/
theorem cp1Xi2_def (x : OnePoint ℂ) : cp1Xi2 x =
    OnePoint.polynomialVectorField (Polynomial.C (1 / 2 : ℂ) * (1 + Polynomial.X ^ 2)) x := by
  rw [cp1Xi2]

/-- Definitional formula for `cp1Xi3`. -/
theorem cp1Xi3_def (x : OnePoint ℂ) :
    cp1Xi3 x = OnePoint.polynomialVectorField (Polynomial.C Complex.I * Polynomial.X) x := by
  rw [cp1Xi3]

/-- Definitional formula for `cp1Xi`. -/
theorem cp1Xi_def (j : Fin 3) (x : OnePoint ℂ) : cp1Xi j x = ![cp1Xi1, cp1Xi2, cp1Xi3] j x := by
  rw [cp1Xi]

@[simp] theorem cp1Xi1_coe (z : ℂ) : cp1Xi1 (z : OnePoint ℂ) = (Complex.I / 2) * (1 - z ^ 2) := by
  simp [cp1Xi1_def]
@[simp] theorem cp1Xi1_infty : cp1Xi1 (OnePoint.infty : OnePoint ℂ) = Complex.I / 2 := by
  simp [cp1Xi1_def, mul_sub]
@[simp] theorem cp1Xi2_coe (z : ℂ) : cp1Xi2 (z : OnePoint ℂ) = (1 / 2 : ℂ) * (1 + z ^ 2) := by
  simp [cp1Xi2_def]
@[simp] theorem cp1Xi2_infty : cp1Xi2 (OnePoint.infty : OnePoint ℂ) = -(1 / 2 : ℂ) := by
  simp [cp1Xi2_def, mul_add]
@[simp] theorem cp1Xi3_coe (z : ℂ) : cp1Xi3 (z : OnePoint ℂ) = Complex.I * z := by
  simp [cp1Xi3_def]
@[simp] theorem cp1Xi3_infty : cp1Xi3 (OnePoint.infty : OnePoint ℂ) = 0 := by simp [cp1Xi3_def]

private lemma trivializationAt_real_coe_apply_coe (z₀ z v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (z₀ : OnePoint ℂ) ⟨(z : OnePoint ℂ), v⟩).2 = v := by
  have h : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘
      OnePoint.affineChart.symm = id := funext fun _ ↦ by simp
  simp [TangentBundle.trivializationAt_apply, OnePoint.chartAt_coe, h]

private lemma trivializationAt_real_infty_apply_infty (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (OnePoint.infty : OnePoint ℂ)
      ⟨OnePoint.infty, v⟩).2 = v := by
  have h : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘
      OnePoint.invChart.symm = id := funext fun _ ↦ OnePoint.invChart.right_inv (by simp)
  simp [TangentBundle.trivializationAt_apply, OnePoint.chartAt_infty, h]

private lemma trivializationAt_real_infty_apply_coe {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (OnePoint.infty : OnePoint ℂ)
      ⟨(z : OnePoint ℂ), v⟩).2 = -(z ^ 2)⁻¹ * v := by
  have h : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘
      OnePoint.affineChart.symm = fun w ↦ w⁻¹ := funext fun _ ↦ by simp
  simp [TangentBundle.trivializationAt_apply, OnePoint.chartAt_coe, OnePoint.chartAt_infty, h,
    ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv, mul_comm]

private lemma mdifferentiable_polynomialVectorField_real {p : ℂ[X]}
    (hp : p ∈ Polynomial.degreeLT ℂ 3) :
    MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun x ↦ (⟨x, OnePoint.polynomialVectorField p x⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ))) := by
  intro x; refine (mdifferentiableAt_section (IB := 𝓘(ℝ, ℂ)) (F := ℂ) (E := TangentSpace 𝓘(ℝ, ℂ))
    (OnePoint.polynomialVectorField p)).mpr ?_
  induction x using OnePoint.rec with
  | coe z₀ =>
    have hmem : (z₀ : OnePoint ℂ) ∈
        (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.affineChart_source]; simp
    refine (((p.differentiable _).restrictScalars ℝ).comp_mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.subset_maximalAtlas (Or.inl rfl))
        hmem).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [OnePoint.affineChart.open_source.mem_nhds hmem] with y hy
    induction y using OnePoint.rec with
    | infty => rw [OnePoint.affineChart_source] at hy; exact absurd rfl hy
    | coe w => simp [trivializationAt_real_coe_apply_coe, OnePoint.affineChart_coe]
  | infty =>
    have hmem : (OnePoint.infty : OnePoint ℂ) ∈
        (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.invChart_source]; simp
    let q : ℂ → ℂ := fun w ↦ -(p.coeff 0 * w ^ 2 + p.coeff 1 * w + p.coeff 2)
    refine (((by fun_prop : Differentiable ℂ q) _).restrictScalars ℝ |>.comp_mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.subset_maximalAtlas (Or.inr rfl))
        hmem).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [OnePoint.invChart.open_source.mem_nhds hmem] with y hy
    induction y using OnePoint.rec with
    | infty => simp [q, trivializationAt_real_infty_apply_infty, OnePoint.invChart_infty]
    | coe w =>
      have hw : w ≠ 0 := by rw [OnePoint.invChart_source] at hy; simpa using hy
      rw [trivializationAt_real_infty_apply_coe hw, OnePoint.polynomialVectorField_coe,
        Polynomial.eval_eq_sum_degreeLTEquiv hp]
      simp [q, OnePoint.invChart_coe, Fin.sum_univ_three, Polynomial.degreeLTEquiv]
      field_simp; ring

private lemma mlieBracket_polynomialVectorField {p q : ℂ[X]}
    (hp : p ∈ Polynomial.degreeLT ℂ 3) (hq : q ∈ Polynomial.degreeLT ℂ 3) :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) (OnePoint.polynomialVectorField p)
        (OnePoint.polynomialVectorField q) =
      OnePoint.polynomialVectorField (p * q.derivative - q * p.derivative) := by
  funext x; symm
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiable_polynomialVectorField_real hp x)
    (mdifferentiable_polynomialVectorField_real hq x) ?_
  induction x using OnePoint.rec with
  | coe z =>
    have hmem : (z : OnePoint ℂ) ∈
        (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.affineChart_source]; simp
    have hid (u v : ℂ) :
        mvfderiv 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) (u : OnePoint ℂ) v = v := by
      rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
        show (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ) ∘ (extChartAt 𝓘(ℝ, ℂ) (u : OnePoint ℂ)).symm :
          ℂ → ℂ) = id from funext fun t ↦ by simp [OnePoint.chartAt_coe], fderiv_id]; rfl
    have hdrv (r : ℂ[X]) (v : ℂ) :
        mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ mvfderiv 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) y
            (OnePoint.polynomialVectorField r y)) (z : OnePoint ℂ) v = r.derivative.eval z * v := by
      have hev : (fun y ↦ mvfderiv 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) y
          (OnePoint.polynomialVectorField r y)) =ᶠ[𝓝 (z : OnePoint ℂ)]
          fun y ↦ r.eval (OnePoint.affineChart y) := by
        filter_upwards [OnePoint.affineChart.open_source.mem_nhds hmem] with y hy
        induction y using OnePoint.rec with
        | infty => rw [OnePoint.affineChart_source] at hy; exact absurd rfl hy
        | coe u => rw [hid u]; simp [OnePoint.affineChart_coe]
      rw [Filter.EventuallyEq.mvfderiv_eq hev, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
        show ((fun y ↦ r.eval (OnePoint.affineChart y)) ∘
          (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).symm : ℂ → ℂ) = fun u ↦ r.eval u from
          funext fun u ↦ by simp [OnePoint.chartAt_coe],
        show extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z by
          simp [OnePoint.chartAt_coe],
        ((r.hasDerivAt z).hasFDerivAt.restrictScalars ℝ).fderiv]
      change (ContinuousLinearMap.toSpanSingleton ℂ (r.derivative.eval z)) v = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rw [hid z, hdrv q, hdrv p]; simp; ring
  | infty =>
    have hmem : (OnePoint.infty : OnePoint ℂ) ∈
        (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.invChart_source]; simp
    have hcomp_id : (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) ∘
        (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm : ℂ → ℂ) = id :=
      funext fun t ↦ by simp [OnePoint.chartAt_infty, OnePoint.invChart.right_inv
        (by rw [OnePoint.invChart_target (𝕜 := ℂ)]; trivial)]
    have h0_pt : extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)
        (OnePoint.infty : OnePoint ℂ) = 0 := by
      simp [OnePoint.chartAt_infty, OnePoint.invChart_infty]
    have hdrv (r : ℂ[X]) (hr : r ∈ Polynomial.degreeLT ℂ 3) (v : ℂ) :
        mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ mvfderiv 𝓘(ℝ, ℂ)
            (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)) y
            (OnePoint.polynomialVectorField r y)) (OnePoint.infty : OnePoint ℂ) v =
          -r.coeff 1 * v := by
      let g : ℂ → ℂ := fun w ↦ -(r.coeff 0 * w ^ 2 + r.coeff 1 * w + r.coeff 2)
      have hev : (fun y ↦ mvfderiv 𝓘(ℝ, ℂ)
          (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)) y
          (OnePoint.polynomialVectorField r y)) =ᶠ[𝓝 (OnePoint.infty : OnePoint ℂ)]
          fun y ↦ g (OnePoint.invChart y) := by
        filter_upwards [OnePoint.invChart.open_source.mem_nhds hmem] with y hy
        induction y using OnePoint.rec with
        | infty =>
          rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hcomp_id, h0_pt, fderiv_id]
          change (ContinuousLinearMap.id ℝ ℂ)
              (OnePoint.polynomialVectorField r OnePoint.infty) =
            g (OnePoint.invChart OnePoint.infty)
          simp [g, OnePoint.invChart_infty, OnePoint.polynomialVectorField_infty]
        | coe u =>
          have hu : u ≠ 0 := by rw [OnePoint.invChart_source] at hy; simpa using hy
          rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
            show (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) ∘
              (extChartAt 𝓘(ℝ, ℂ) (u : OnePoint ℂ)).symm : ℂ → ℂ) = fun t ↦ t⁻¹ from
              funext fun t ↦ by simp [OnePoint.chartAt_infty, OnePoint.chartAt_coe],
            show extChartAt 𝓘(ℝ, ℂ) (u : OnePoint ℂ) (u : OnePoint ℂ) = u by
              simp [OnePoint.chartAt_coe],
            ((hasDerivAt_inv hu).hasFDerivAt.restrictScalars ℝ).fderiv]
          change (ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹))
              (OnePoint.polynomialVectorField r (u : OnePoint ℂ)) =
            g (OnePoint.invChart (u : OnePoint ℂ))
          rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
            OnePoint.polynomialVectorField_coe, OnePoint.invChart_coe,
            Polynomial.eval_eq_sum_degreeLTEquiv hr]
          simp [g, Fin.sum_univ_three, Polynomial.degreeLTEquiv]; field_simp; ring
      have hg : HasDerivAt g (-r.coeff 1) 0 := by
        have h := (((((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (r.coeff 0)).add
          ((hasDerivAt_id (0 : ℂ)).const_mul (r.coeff 1))).add_const (r.coeff 2)).neg
        convert h using 1 <;> [ext w; simp]; simp [g]
      rw [Filter.EventuallyEq.mvfderiv_eq hev, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm,
        show ((fun y ↦ g (OnePoint.invChart y)) ∘
          (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm : ℂ → ℂ) = g from
          funext fun t ↦ by simp [OnePoint.chartAt_infty, OnePoint.invChart.right_inv
            (by rw [OnePoint.invChart_target (𝕜 := ℂ)]; trivial)],
        h0_pt, (hg.hasFDerivAt.restrictScalars ℝ).fderiv]
      change (ContinuousLinearMap.toSpanSingleton ℂ (-r.coeff 1)) v = _
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hinf_ext (v : ℂ) : mvfderiv 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ))
        (OnePoint.infty : OnePoint ℂ) v = v := by
      rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hcomp_id, fderiv_id]; rfl
    have hdeg (r : ℂ[X]) (hr : r ∈ Polynomial.degreeLT ℂ 3) : r.coeff 3 = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hr) (by norm_cast))
    rw [hinf_ext, hdrv q hq, hdrv p hp]
    simp only [OnePoint.polynomialVectorField_infty, Polynomial.coeff_sub, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_derivative, hdeg p hp, hdeg q hq]
    norm_num; ring

private lemma mlieBracket_cp1Xi_of_poly {X Y Z : OnePoint ℂ → ℂ} {p q r : ℂ[X]}
    (hX : X = OnePoint.polynomialVectorField p) (hY : Y = OnePoint.polynomialVectorField q)
    (hZ : Z = OnePoint.polynomialVectorField r) (hp : p ∈ Polynomial.degreeLT ℂ 3)
    (hq : q ∈ Polynomial.degreeLT ℂ 3) (hrel : p * q.derivative - q * p.derivative = r) :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) X Y = Z := by
  rw [hX, hY, hZ, mlieBracket_polynomialVectorField hp hq, hrel]

/-- Commutator `\label{COMM}`: `[ξ₁, ξ₂] = ξ₃`. -/
theorem mlieBracket_cp1Xi1_cp1Xi2 :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) cp1Xi1 cp1Xi2 = cp1Xi3 :=
  mlieBracket_cp1Xi_of_poly (funext cp1Xi1_def) (funext cp1Xi2_def) (funext cp1Xi3_def)
    (by rw [Polynomial.mem_degreeLT]; compute_degree!)
    (by rw [Polynomial.mem_degreeLT]; compute_degree!)
    (Polynomial.funext fun z ↦ by
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_add]; ring)

/-- Commutator `\label{COMM}`: `[ξ₂, ξ₃] = ξ₁`. -/
theorem mlieBracket_cp1Xi2_cp1Xi3 :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) cp1Xi2 cp1Xi3 = cp1Xi1 :=
  mlieBracket_cp1Xi_of_poly (funext cp1Xi2_def) (funext cp1Xi3_def) (funext cp1Xi1_def)
    (by rw [Polynomial.mem_degreeLT]; compute_degree!)
    (by rw [Polynomial.mem_degreeLT]; compute_degree!)
    (Polynomial.funext fun z ↦ by
      simp [Polynomial.derivative_mul, Polynomial.derivative_add]; ring)

/-- Commutator `\label{COMM}`: `[ξ₃, ξ₁] = ξ₂`. -/
theorem mlieBracket_cp1Xi3_cp1Xi1 :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) cp1Xi3 cp1Xi1 = cp1Xi2 :=
  mlieBracket_cp1Xi_of_poly (funext cp1Xi3_def) (funext cp1Xi1_def) (funext cp1Xi2_def)
    (by rw [Polynomial.mem_degreeLT]; compute_degree!)
    (by rw [Polynomial.mem_degreeLT]; compute_degree!)
    (Polynomial.funext fun z ↦ by
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub]
      linear_combination (-(z ^ 2 + 1) / 2) * Complex.I_sq)

/-- Indexed Lie bracket algebra `[ξ_j, ξ_k] = ∑_l ε_{jkl} ξ_l` on `OnePoint ℂ`. -/
theorem mlieBracket_cp1Xi (j k : Fin 3) (x : OnePoint ℂ) :
    VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi j) (cp1Xi k) x =
      ∑ l : Fin 3, leviCivita3 j k l • cp1Xi l x := by
  have h12 : VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 0) (cp1Xi 1) x = cp1Xi 2 x := by
    rw [show cp1Xi 0 = (cp1Xi1 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y) from
          funext (cp1Xi_def 0),
        show cp1Xi 1 = (cp1Xi2 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y) from
          funext (cp1Xi_def 1)]
    exact (congrFun mlieBracket_cp1Xi1_cp1Xi2 x).trans (cp1Xi_def 2 x).symm
  have h23 : VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 1) (cp1Xi 2) x = cp1Xi 0 x := by
    rw [show cp1Xi 1 = (cp1Xi2 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y) from
          funext (cp1Xi_def 1),
        show cp1Xi 2 = (cp1Xi3 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y) from
          funext (cp1Xi_def 2)]
    exact (congrFun mlieBracket_cp1Xi2_cp1Xi3 x).trans (cp1Xi_def 0 x).symm
  have h31 : VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 2) (cp1Xi 0) x = cp1Xi 1 x := by
    rw [show cp1Xi 2 = (cp1Xi3 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y) from
          funext (cp1Xi_def 2),
        show cp1Xi 0 = (cp1Xi1 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y) from
          funext (cp1Xi_def 0)]
    exact (congrFun mlieBracket_cp1Xi3_cp1Xi1 x).trans (cp1Xi_def 1 x).symm
  have hself (i : Fin 3) : VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi i) (cp1Xi i) x = 0 := by
    let Xi : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi i y
    change VectorField.mlieBracket 𝓘(ℝ, ℂ) Xi Xi x = 0
    rw [VectorField.mlieBracket_self]; rfl
  fin_cases j <;> fin_cases k
  · rw [hself]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · change VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 0) (cp1Xi 1) x = _
    rw [h12]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · let X0 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi 0 y
    let X2 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi 2 y
    change VectorField.mlieBracket 𝓘(ℝ, ℂ) X0 X2 x = _
    rw [VectorField.mlieBracket_swap]
    change -(VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 2) (cp1Xi 0) x) = _
    rw [h31]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · let X0 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi 0 y
    let X1 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi 1 y
    change VectorField.mlieBracket 𝓘(ℝ, ℂ) X1 X0 x = _
    rw [VectorField.mlieBracket_swap]
    change -(VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 0) (cp1Xi 1) x) = _
    rw [h12]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · rw [hself]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · change VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 1) (cp1Xi 2) x = _
    rw [h23]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · change VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 2) (cp1Xi 0) x = _
    rw [h31]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · let X1 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi 1 y
    let X2 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦ cp1Xi 2 y
    change VectorField.mlieBracket 𝓘(ℝ, ℂ) X2 X1 x = _
    rw [VectorField.mlieBracket_swap]
    change -(VectorField.mlieBracket 𝓘(ℝ, ℂ) (cp1Xi 1) (cp1Xi 2) x) = _
    rw [h23]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl
  · rw [hself]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]; rfl

private lemma eval₂_cp1SymplecticForm_cp1Xi (j : Fin 3) (x : OnePoint ℂ) (v : ℂ) :
    SmoothBundleForm.eval₂ cp1SymplecticForm x (cp1Xi j x) v =
      ![-mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 0) x v, mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 1) x v,
        -mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 2) x v] j := by
  induction x using OnePoint.rec with
  | infty =>
    rw [eval₂_cp1SymplecticForm_infty]
    fin_cases j <;> simp [cp1Xi_def, mvfderiv_cp1Obs_infty, Complex.mul_im, Complex.conj_ofNat]
    all_goals ring
  | coe z =>
    have hpos : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    fin_cases j <;>
    · simp [cp1Xi_def, eval₂_cp1SymplecticForm_coe, mvfderiv_cp1Obs_coe, hnorm,
        Complex.mul_im, Complex.mul_re, Complex.conj_ofNat, sq]
      field_simp; ring

/-- `ξ₁` is the Hamiltonian vector field of `-u₁`, matching `ξ₁ ⌟ Ω = -du₁`. -/
theorem isHamiltonian_cp1Xi1 :
    cp1SymplecticForm.IsHamiltonianVectorField (-cp1Obs 0) cp1Xi1 := by
  refine TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_
  have h := eval₂_cp1SymplecticForm_cp1Xi 0 x v
  simp only [cp1Xi_def, Matrix.cons_val_zero] at h
  exact h.trans (by rw [mvfderiv_neg]; rfl)

/-- `ξ₁` satisfies the paper's Hamiltonian convention `ξ₁ ⌟ Ω = -du₁`. -/
theorem isPaperHamVF_cp1Xi1 : IsPaperHamVF cp1SymplecticForm (cp1Obs 0) cp1Xi1 :=
  (isPaperHamVF_iff_isHamiltonianVectorField_neg cp1SymplecticForm (cp1Obs 0) cp1Xi1).mpr
    isHamiltonian_cp1Xi1

/-- `ξ₂` satisfies `ξ₂ ⌟ Ω = +du₂` (`-ξ₂` is the Hamiltonian vector field of `u₂` under
`\label{e:hamvec}`). -/
theorem isHamiltonian_cp1Xi2_pos :
    cp1SymplecticForm.IsHamiltonianVectorField (cp1Obs 1) cp1Xi2 := by
  refine TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_
  simpa [cp1Xi_def] using eval₂_cp1SymplecticForm_cp1Xi 1 x v

/-- `-ξ₂` satisfies the paper's Hamiltonian convention `(-ξ₂) ⌟ Ω = -du₂`. -/
theorem isPaperHamVF_neg_cp1Xi2 :
    IsPaperHamVF cp1SymplecticForm (cp1Obs 1) (fun x ↦ -(cp1Xi2 x : TangentSpace 𝓘(ℝ, ℂ) x)) := by
  rw [show IsPaperHamVF cp1SymplecticForm (cp1Obs 1)
      (fun x ↦ -(cp1Xi2 x : TangentSpace 𝓘(ℝ, ℂ) x)) ↔
      ∀ x v, SmoothBundleForm.eval₂ cp1SymplecticForm x
        (-(cp1Xi2 x : TangentSpace 𝓘(ℝ, ℂ) x)) v = -mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 1) x v from
    isPaperHamVF_iff _ _ _]
  intro x v
  let w : TangentSpace 𝓘(ℝ, ℂ) x := cp1Xi2 x
  change SmoothBundleForm.eval₂ cp1SymplecticForm x (-w) v = -mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 1) x v
  rw [SmoothBundleForm.eval₂_neg_left]
  exact congrArg Neg.neg
    (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp isHamiltonian_cp1Xi2_pos x v)

/-- `ξ₃` is the Hamiltonian vector field of `-u₃`, matching `ξ₃ ⌟ Ω = -du₃`. -/
theorem isHamiltonian_cp1Xi3 :
    cp1SymplecticForm.IsHamiltonianVectorField (-cp1Obs 2) cp1Xi3 := by
  refine TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_
  have h := eval₂_cp1SymplecticForm_cp1Xi 2 x v
  simp only [cp1Xi_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  exact h.trans (by rw [mvfderiv_neg]; rfl)

/-- `ξ₃` satisfies the paper's Hamiltonian convention `ξ₃ ⌟ Ω = -du₃`. -/
theorem isPaperHamVF_cp1Xi3 : IsPaperHamVF cp1SymplecticForm (cp1Obs 2) cp1Xi3 :=
  (isPaperHamVF_iff_isHamiltonianVectorField_neg cp1SymplecticForm (cp1Obs 2) cp1Xi3).mpr
    isHamiltonian_cp1Xi3

/-- Erratum witness for `\label{HamiltonianVFldCP1}`: at `z = 0, v = i`, `ξ₂ ⌟ Ω` evaluates to
`+2` whereas `-du₂` evaluates to `-2`, so `ξ₂ ⌟ Ω ≠ -du₂` (the true Hamiltonian vector field of
`u₂` under `\label{e:hamvec}` is `-ξ₂`). -/
theorem erratum_cp1_xi2_sign_counterexample :
    SmoothBundleForm.eval₂ cp1SymplecticForm ((0 : ℂ) : OnePoint ℂ)
        (cp1Xi2 ((0 : ℂ) : OnePoint ℂ)) Complex.I ≠
      -mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 1) ((0 : ℂ) : OnePoint ℂ) Complex.I := by
  have h : SmoothBundleForm.eval₂ cp1SymplecticForm ((0 : ℂ) : OnePoint ℂ)
      (cp1Xi2 ((0 : ℂ) : OnePoint ℂ)) Complex.I =
      mvfderiv 𝓘(ℝ, ℂ) (cp1Obs 1) ((0 : ℂ) : OnePoint ℂ) Complex.I := by
    simpa [cp1Xi_def] using eval₂_cp1SymplecticForm_cp1Xi 1 ((0 : ℂ) : OnePoint ℂ) Complex.I
  rw [h, mvfderiv_cp1Obs_coe]; norm_num

/-- Poisson bracket algebra of the complex canonical observables `cp1Obs` under `cp1SymplecticForm`:
`{u_j, u_k}_Ω = -∑_l ε_{jkl} u_l` (sign flips relative to `{x_j, x_k}_ω = +ε_{jkl} x_l` on `S²`
because north-pole stereographic projection pulls back `ω` to `-Ω`). -/
theorem paperPoissonBracket_cp1Obs (j k : Fin 3) (x : OnePoint ℂ) :
    paperPoissonBracket cp1SymplecticForm (cp1Obs j) (cp1Obs k) x =
      -∑ l : Fin 3, leviCivita3 j k l * cp1Obs l x := by
  have hnd := isSymplectic_cp1SymplecticForm.isNondegenerate
  let negXi2 : (y : OnePoint ℂ) → TangentSpace 𝓘(ℝ, ℂ) y :=
    fun y ↦ -(cp1Xi2 y : TangentSpace 𝓘(ℝ, ℂ) y)
  have hham0 : paperHamVF cp1SymplecticForm (cp1Obs 0) = cp1Xi1 :=
    ((isPaperHamVF_iff_eq_paperHamVF hnd (cp1Obs 0) cp1Xi1).mp isPaperHamVF_cp1Xi1).symm
  have hham1 : paperHamVF cp1SymplecticForm (cp1Obs 1) = negXi2 :=
    ((isPaperHamVF_iff_eq_paperHamVF hnd (cp1Obs 1) negXi2).mp isPaperHamVF_neg_cp1Xi2).symm
  have hham2 : paperHamVF cp1SymplecticForm (cp1Obs 2) = cp1Xi3 :=
    ((isPaperHamVF_iff_eq_paperHamVF hnd (cp1Obs 2) cp1Xi3).mp isPaperHamVF_cp1Xi3).symm
  have h01 (y : OnePoint ℂ) :
      paperPoissonBracket cp1SymplecticForm (cp1Obs 0) (cp1Obs 1) y = -cp1Obs 2 y := by
    rw [paperPoissonBracket_apply, hham0, hham1]
    let w0 : TangentSpace 𝓘(ℝ, ℂ) y := cp1Xi1 y
    let w1 : TangentSpace 𝓘(ℝ, ℂ) y := cp1Xi2 y
    change SmoothBundleForm.eval₂ cp1SymplecticForm y w0 (-w1) = -cp1Obs 2 y
    rw [SmoothBundleForm.eval₂_neg_right]
    dsimp only [w0, w1]
    rw [show cp1Xi1 y = cp1Xi 0 y from (cp1Xi_def 0 y).symm,
      eval₂_cp1SymplecticForm_cp1Xi 0 y (cp1Xi2 y)]
    dsimp only [Matrix.cons_val_zero]; rw [neg_neg]
    induction y using OnePoint.rec with
    | infty => simp [mvfderiv_cp1Obs_infty]
    | coe z =>
      have hpos : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
      simp [mvfderiv_cp1Obs_coe, cp1Obs_coe, Complex.mul_re, Complex.mul_im, sq]
      field_simp; ring
  have h12 (y : OnePoint ℂ) :
      paperPoissonBracket cp1SymplecticForm (cp1Obs 1) (cp1Obs 2) y = -cp1Obs 0 y := by
    rw [paperPoissonBracket_apply, hham1, hham2]
    let w1 : TangentSpace 𝓘(ℝ, ℂ) y := cp1Xi2 y
    let w2 : TangentSpace 𝓘(ℝ, ℂ) y := cp1Xi3 y
    change SmoothBundleForm.eval₂ cp1SymplecticForm y (-w1) w2 = -cp1Obs 0 y
    rw [SmoothBundleForm.eval₂_neg_left]
    dsimp only [w1, w2]
    rw [show cp1Xi2 y = cp1Xi 1 y from (cp1Xi_def 1 y).symm,
      eval₂_cp1SymplecticForm_cp1Xi 1 y (cp1Xi3 y)]
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    induction y using OnePoint.rec with
    | infty => simp [mvfderiv_cp1Obs_infty]
    | coe z =>
      have hpos : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
      simp [mvfderiv_cp1Obs_coe, cp1Obs_coe]; field_simp; ring
  have h20 (y : OnePoint ℂ) :
      paperPoissonBracket cp1SymplecticForm (cp1Obs 2) (cp1Obs 0) y = -cp1Obs 1 y := by
    rw [paperPoissonBracket_apply, hham2, hham0, show cp1Xi3 y = cp1Xi 2 y from rfl,
      eval₂_cp1SymplecticForm_cp1Xi 2 y (cp1Xi1 y)]
    induction y using OnePoint.rec with
    | infty => simp [mvfderiv_cp1Obs_infty]
    | coe z =>
      have hpos : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
      simp [mvfderiv_cp1Obs_coe, cp1Obs_coe, Complex.mul_re, Complex.mul_im, sq]
      field_simp; ring
  have hself (i : Fin 3) :
      paperPoissonBracket cp1SymplecticForm (cp1Obs i) (cp1Obs i) x = 0 := by
    rw [paperPoissonBracket_eq_poissonBracket, TauCeti.SmoothTwoForm.poissonBracket_self]
  have h01' : paperPoissonBracket cp1SymplecticForm (cp1Obs 0) (cp1Obs 1) x = -cp1Obs 2 x := h01 x
  have h12' : paperPoissonBracket cp1SymplecticForm (cp1Obs 1) (cp1Obs 2) x = -cp1Obs 0 x := h12 x
  have h20' : paperPoissonBracket cp1SymplecticForm (cp1Obs 2) (cp1Obs 0) x = -cp1Obs 1 x := h20 x
  fin_cases j <;> fin_cases k
  · rw [hself]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · change paperPoissonBracket cp1SymplecticForm (cp1Obs 0) (cp1Obs 1) x = _
    rw [h01']; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · change paperPoissonBracket cp1SymplecticForm (cp1Obs 0) (cp1Obs 2) x = _
    rw [paperPoissonBracket_antisymm, h20']
    simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · change paperPoissonBracket cp1SymplecticForm (cp1Obs 1) (cp1Obs 0) x = _
    rw [paperPoissonBracket_antisymm, h01']
    simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · rw [hself]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · change paperPoissonBracket cp1SymplecticForm (cp1Obs 1) (cp1Obs 2) x = _
    rw [h12']; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · change paperPoissonBracket cp1SymplecticForm (cp1Obs 2) (cp1Obs 0) x = _
    rw [h20']; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · change paperPoissonBracket cp1SymplecticForm (cp1Obs 2) (cp1Obs 1) x = _
    rw [paperPoissonBracket_antisymm, h12']
    simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]
  · rw [hself]; simp [leviCivita3_apply, crossProduct, Fin.sum_univ_three]

/-- Pushforward compatibility of `cp1Xi` with `TauCeti.sphereAreaForm` along `stereoDiffeomorph`.
-/
theorem isHamiltonian_pushforward_cp1Xi :
    let Y (j : Fin 3) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : TangentSpace (𝓡 2) p :=
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph (stereoDiffeomorph.symm p)
        (cp1Xi j (stereoDiffeomorph.symm p))
    TauCeti.sphereAreaForm.IsHamiltonianVectorField
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0)
        (Y 0) ∧
      TauCeti.sphereAreaForm.IsHamiltonianVectorField
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ -(p : EuclideanSpace ℝ (Fin 3)) 1)
        (Y 1) ∧
      TauCeti.sphereAreaForm.IsHamiltonianVectorField
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p : EuclideanSpace ℝ (Fin 3)) 2)
        (Y 2) := by
  intro Y
  have hcheck (j : Fin 3) (c : ℝ)
      (hξ : cp1SymplecticForm.IsHamiltonianVectorField (fun x ↦ c * cp1Obs j x) (cp1Xi j)) :
      TauCeti.sphereAreaForm.IsHamiltonianVectorField
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ -c * (p : EuclideanSpace ℝ (Fin 3)) j)
        (Y j) := by
    refine TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun p w ↦ ?_
    obtain ⟨x, hx⟩ := stereoDiffeomorph.surjective p
    change stereoDiffeomorph x = p at hx; subst hx
    have hσ := stereoDiffeomorph.mdifferentiable (by simp) x
    have hσs := stereoDiffeomorph.symm.mdifferentiable (by simp) (stereoDiffeomorph x)
    let v : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) stereoDiffeomorph.symm (stereoDiffeomorph x) w
    have hvw : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph x v = w := by
      have hσ' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph
          (stereoDiffeomorph.symm (stereoDiffeomorph x)) := by
        simpa [Diffeomorph.coe_toEquiv, stereoDiffeomorph.symm_apply_apply] using hσ
      have hc := congrArg (· w) (mfderiv_comp (stereoDiffeomorph x) hσ' hσs).symm
      rw [show (⇑stereoDiffeomorph ∘ ⇑stereoDiffeomorph.symm) = id from
        funext stereoDiffeomorph.apply_symm_apply, mfderiv_id, ContinuousLinearMap.id_apply] at hc
      have hmf_y (y : OnePoint ℂ) (hy : y = x) :
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph y v : EuclideanSpace ℝ (Fin 2)) =
            mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph x v := by subst hy; rfl
      exact (hmf_y _ (stereoDiffeomorph.symm_apply_apply x)).symm.trans hc
    have hpb := congrArg (fun φ : SmoothForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2 ↦
      SmoothBundleForm.eval₂ φ x (cp1Xi j x) v) mpullback_stereoDiffeomorph_sphereAreaForm
    rw [SmoothForm.eval₂_mpullback stereoDiffeomorph (stereoDiffeomorph.contMDiff.of_le le_top)
      TauCeti.sphereAreaForm x (cp1Xi j x) v,
      SmoothBundleForm.eval₂_neg cp1SymplecticForm x (cp1Xi j x) v, hvw] at hpb
    let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun q ↦ c * (q : EuclideanSpace ℝ (Fin 3)) j
    have hmd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f (stereoDiffeomorph x) := by
      let proj := (ContinuousLinearMap.proj (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
      have hc0 : ContDiff ℝ 1 (fun x ↦ c * proj x) := contDiff_const.mul proj.contDiff
      exact (hc0.contMDiff.comp (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3))
        (n := 2) (m := 1))).mdifferentiableAt one_ne_zero
    have hY : Y j (stereoDiffeomorph x) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph x (cp1Xi j x) := by
      dsimp only [Y]; rw [stereoDiffeomorph.symm_apply_apply x]
    have hcomp_f : f ∘ ⇑stereoDiffeomorph = fun y ↦ c * cp1Obs j y :=
      funext fun y ↦ by simp [f, cp1Obs_def]
    have hrhs : mvfderiv (𝓡 2) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        -c * (q : EuclideanSpace ℝ (Fin 3)) j) (stereoDiffeomorph x) w =
        -mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ c * cp1Obs j y) x v := by
      rw [show (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          -c * (q : EuclideanSpace ℝ (Fin 3)) j) = -f from funext fun _ ↦ by simp [f, neg_mul],
        mvfderiv_neg]
      change -(mvfderiv (𝓡 2) f (stereoDiffeomorph x) w) = _
      rw [← hvw, ← mvfderiv_comp_apply x hmd hσ v, hcomp_f]
    rw [hY, hpb, (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp hξ) x v]; exact hrhs.symm
  have hobs0 :
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0) =
        fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          -(-1 : ℝ) * (p : EuclideanSpace ℝ (Fin 3)) 0 := funext fun p ↦ by ring
  have hobs1 :
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ -(p : EuclideanSpace ℝ (Fin 3)) 1) =
        fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          -(1 : ℝ) * (p : EuclideanSpace ℝ (Fin 3)) 1 := funext fun p ↦ by ring
  have hobs2 :
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p : EuclideanSpace ℝ (Fin 3)) 2) =
        fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          -(-1 : ℝ) * (p : EuclideanSpace ℝ (Fin 3)) 2 := funext fun p ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hobs0]
    refine hcheck 0 (-1) (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_)
    have h := TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp isHamiltonian_cp1Xi1 x v
    exact h.trans (congrArg (fun g : OnePoint ℂ → ℝ ↦ mvfderiv 𝓘(ℝ, ℂ) g x v)
      (funext fun y ↦ by simp))
  · rw [hobs1]
    refine hcheck 1 1 (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_)
    have h := TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp isHamiltonian_cp1Xi2_pos x v
    exact h.trans (congrArg (fun g : OnePoint ℂ → ℝ ↦ mvfderiv 𝓘(ℝ, ℂ) g x v)
      (funext fun y ↦ by simp))
  · rw [hobs2]
    refine hcheck 2 (-1) (TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ ?_)
    have h := TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mp isHamiltonian_cp1Xi3 x v
    exact h.trans (congrArg (fun g : OnePoint ℂ → ℝ ↦ mvfderiv 𝓘(ℝ, ℂ) g x v)
      (funext fun y ↦ by simp))

/-! ### 3. One-parameter subgroups generating `cp1Xi` -/

/-- One-parameter subgroup `exp(+i t σ_j / 2)` (`j = 0, 1, 2`) in `TauCeti.SU2`. -/
def su2OneParam (j : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I / 2) • TauCeti.pauli (Pi.single j 1)
  ⟨NormedSpace.exp (t • A),
    (Matrix.forall_exp_smul_mem_specialUnitaryGroup_iff_conjTranspose_eq_neg_and_trace_eq_zero A).2
      ⟨by dsimp [A]; rw [Matrix.conjTranspose_smul, TauCeti.isHermitian_pauli _,
          show star (Complex.I / 2) = -(Complex.I / 2) by simp [div_eq_mul_inv], neg_smul],
        by dsimp [A]; rw [Matrix.trace_smul, TauCeti.trace_pauli, smul_zero]⟩ t⟩

/-- Definitional formula for `su2OneParam`. -/
theorem su2OneParam_def (j : Fin 3) (t : ℝ) :
    (su2OneParam j t : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp (t • ((Complex.I / 2) • TauCeti.pauli (Pi.single j 1))) := by rfl

private lemma exp_conj_diag_fin2 {U V A : Matrix (Fin 2) (Fin 2) ℂ} {a : ℂ}
    (hUV : U * V = 1) (hVU : V * U = 1) (hconj : A = U * Matrix.diagonal ![a, -a] * V) :
    NormedSpace.exp A = U * Matrix.diagonal ![Complex.exp a, Complex.exp (-a)] * V := by
  have hU : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  rw [hconj, ← Matrix.inv_eq_right_inv hUV, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal,
    Matrix.inv_eq_right_inv hUV]
  refine congrArg (fun D ↦ U * D * V) (congrArg Matrix.diagonal ?_)
  ext i; fin_cases i <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- Explicit `2 × 2` trigonometric/exponential formulas for `su2OneParam j t`. -/
theorem su2OneParam_formula (j : Fin 3) (t : ℝ) :
    (su2OneParam j t : Matrix (Fin 2) (Fin 2) ℂ) =
      ![!![(Complex.cos (t / 2 : ℝ) : ℂ), Complex.I * Complex.sin (t / 2 : ℝ);
           Complex.I * Complex.sin (t / 2 : ℝ), Complex.cos (t / 2 : ℝ)],
        !![(Complex.cos (t / 2 : ℝ) : ℂ), (Complex.sin (t / 2 : ℝ) : ℂ);
           -(Complex.sin (t / 2 : ℝ) : ℂ), Complex.cos (t / 2 : ℝ)],
        !![Complex.exp ((t / 2 : ℝ) * Complex.I), 0;
           0, Complex.exp (-(t / 2 : ℝ) * Complex.I)]] j := by
  let a : ℂ := ((t / 2 : ℝ) : ℂ) * Complex.I
  have hcos : Complex.cos (t / 2 : ℝ) = (Complex.exp a + Complex.exp (-a)) / 2 := by
    rw [Complex.cos]; simp [a]
  have hsin : Complex.I * Complex.sin (t / 2 : ℝ) = (Complex.exp a - Complex.exp (-a)) / 2 := by
    rw [Complex.sin]; simp [a]; ring_nf; simp [Complex.I_sq]; ring
  have hsinR : (Complex.sin (t / 2 : ℝ) : ℂ) = (Complex.exp (-a) - Complex.exp a) * Complex.I / 2 :=
    by rw [Complex.sin]; simp [a]
  fin_cases j
  · dsimp only
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    let V : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • U
    have hUV : U * V = 1 := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hVU : V * U = 1 := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [su2OneParam_def, exp_conj_diag_fin2 hUV hVU (a := a) (by
      ext i k; simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;>
        simp [U, V, a, TauCeti.pauli_apply, Complex.real_smul] <;> ring), hcos, hsin]
    ext i k; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [U, V] <;> ring
  · dsimp only
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -Complex.I / 2; 1 / 2, Complex.I / 2]
    have hUV : U * V = 1 := by
      ext i k; apply Complex.ext <;> fin_cases i <;> fin_cases k <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hVU : V * U = 1 := by
      ext i k; apply Complex.ext <;> fin_cases i <;> fin_cases k <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [su2OneParam_def, exp_conj_diag_fin2 hUV hVU (a := a) (by
      ext i k; apply Complex.ext <;> fin_cases i <;> fin_cases k <;>
        simp [U, V, a, TauCeti.pauli_apply, Complex.real_smul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring), hcos, hsinR]
    change U * Matrix.diagonal ![Complex.exp a, Complex.exp (-a)] * V =
      !![(Complex.exp a + Complex.exp (-a)) / 2,
          (Complex.exp (-a) - Complex.exp a) * Complex.I / 2;
        -((Complex.exp (-a) - Complex.exp a) * Complex.I / 2),
          (Complex.exp a + Complex.exp (-a)) / 2]
    ext i k; apply Complex.ext <;> fin_cases i <;> fin_cases k <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring
  · dsimp only
    change NormedSpace.exp (t • ((Complex.I / 2) • TauCeti.pauli (Pi.single 2 1))) = _
    rw [show t • ((Complex.I / 2) • TauCeti.pauli (Pi.single 2 1)) =
        Matrix.diagonal ![a, -a] from by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [a, TauCeti.pauli_apply, Complex.real_smul] <;> ring, Matrix.exp_diagonal]
    ext i k; fin_cases i <;> fin_cases k <;> simp [a, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

private lemma hasMFDerivAt_su2OneParam (j : Fin 3) (x : OnePoint ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ su2MobiusAction (su2OneParam j t) x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (cp1Xi j x)) := by
  let α (t : ℝ) : ℂ := (su2OneParam j t : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let β (t : ℝ) : ℂ := (su2OneParam j t : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hcont : Continuous α ∧ Continuous β := by
    fin_cases j
    · simp only [α, β, su2OneParam_formula]; exact ⟨by fun_prop, by fun_prop⟩
    · simp only [α, β, su2OneParam_formula]; exact ⟨by fun_prop, by fun_prop⟩
    · simp only [α, β, su2OneParam_formula]; exact ⟨by fun_prop, by fun_prop⟩
  have hα0 : α 0 = 1 := by fin_cases j <;> simp [α, su2OneParam_formula]
  have hβ0 : β 0 = 0 := by fin_cases j <;> simp [β, su2OneParam_formula]
  have hd_coe : HasDerivAt α (![0, 0, Complex.I / 2] j) 0 ∧
      HasDerivAt β (![Complex.I / 2, 1 / 2, 0] j) 0 := by
    have hhalfR : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ)) 0 0 := by
      simpa using ((Real.hasDerivAt_cos 0).comp_of_eq 0 hhalfR (by simp)).ofReal_comp
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ)) ((1 / 2 : ℝ) : ℂ) 0 := by
      simpa using ((Real.hasDerivAt_sin 0).comp_of_eq 0 hhalfR (by simp)).ofReal_comp
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t / 2 : ℝ) * Complex.I))
        (Complex.I / 2) 0 :=
      ((Complex.hasDerivAt_exp 0).comp_of_eq 0
        (hhalfR.ofReal_comp.mul_const Complex.I) (by simp)).congr_deriv (by simp; ring)
    fin_cases j
    · refine ⟨by simpa [α, su2OneParam_formula] using hcos, ?_⟩
      simpa [β, su2OneParam_formula] using
        (hsin.const_mul Complex.I).congr_deriv (by push_cast; ring)
    · refine ⟨by simpa [α, su2OneParam_formula] using hcos, ?_⟩
      simpa [β, su2OneParam_formula] using hsin.congr_deriv (by push_cast; ring)
    · exact ⟨by simpa [α, su2OneParam_formula] using hexp,
        by simpa [β, su2OneParam_formula] using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
  induction x using OnePoint.rec with
  | coe z =>
    let den (t : ℝ) : ℂ := -conj (β t) * z + conj (α t)
    let f (t : ℝ) : ℂ := (α t * z + β t) / den t
    have hden0 : den 0 = 1 := by simp [den, hα0, hβ0]
    have hden_cont : Continuous den :=
      (Complex.continuous_conj.comp hcont.2).neg.mul continuous_const |>.add
        (Complex.continuous_conj.comp hcont.1)
    have hev : (fun t : ℝ ↦ su2MobiusAction (su2OneParam j t) (z : OnePoint ℂ)) =ᶠ[𝓝 0]
        fun t ↦ (f t : OnePoint ℂ) := by
      filter_upwards [(hden_cont.continuousAt (x := 0)).eventually_ne
        (by rw [hden0]; exact one_ne_zero)] with t ht
      rw [su2MobiusAction_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    have hf : HasDerivAt f (cp1Xi j (z : OnePoint ℂ)) 0 := by
      refine (((hd_coe.1.mul_const z).add hd_coe.2).div
        (((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd_coe.2).neg.mul_const z).add
          (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd_coe.1))
        (by simp [hα0, hβ0])).congr_deriv ?_
      change ((![0, 0, I / 2] j * z + ![I / 2, 1 / 2, 0] j) * (-conj (β 0) * z + conj (α 0)) -
        (α 0 * z + β 0) * (-conj (![I / 2, 1 / 2, 0] j) * z + conj (![0, 0, I / 2] j))) /
        (-conj (β 0) * z + conj (α 0)) ^ 2 = _
      rw [hα0, hβ0]; fin_cases j <;> simp [cp1Xi_def, Complex.conj_ofNat] <;> ring
    have hmd := contMDiff_onePoint_coe_real.mdifferentiable (by simp) (f 0)
    have hmf_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (f 0) =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [hmd.mfderiv_eq_fderiv_extChartAt_conj rfl,
        show (extChartAt 𝓘(ℝ, ℂ) ((f 0 : ℂ) : OnePoint ℂ) ∘ ((↑) : ℂ → OnePoint ℂ) ∘
          (extChartAt 𝓘(ℝ, ℂ) (f 0)).symm : ℂ → ℂ) = id from
          funext fun u ↦ by simp [OnePoint.chartAt_coe, OnePoint.affineChart_coe], fderiv_id]
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (((↑) : ℂ → OnePoint ℂ) ∘ f) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (cp1Xi j (z : OnePoint ℂ))) := by
      refine (hmd.hasMFDerivAt.comp 0 hf.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
      rw [hmf_id]
      change (ContinuousLinearMap.id ℝ ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (cp1Xi j (z : OnePoint ℂ))) = _
      rw [ContinuousLinearMap.id_comp]; apply ContinuousLinearMap.ext; intro a
      change a • cp1Xi j (z : OnePoint ℂ) = a • cp1Xi j (z : OnePoint ℂ)
      rfl
    exact hc.congr_of_eventuallyEq_abuse hev
  | infty =>
    let g (t : ℝ) : ℂ := (-conj (β t)) / α t
    have hev : (fun t : ℝ ↦ su2MobiusAction (su2OneParam j t)
        (OnePoint.infty : OnePoint ℂ)) =ᶠ[𝓝 0] fun t ↦ OnePoint.invChart.symm (g t) := by
      filter_upwards [(hcont.1.continuousAt (x := 0)).eventually_ne
        (by rw [hα0]; exact one_ne_zero)] with t ht
      rw [su2MobiusAction_infty]
      by_cases hb : -conj (β t) = 0
      · simp [g, α, β, hb, OnePoint.invChart_symm_zero]
      · simp [g, α, β, hb, OnePoint.invChart_symm_of_ne_zero (div_ne_zero hb ht), inv_div]
    have hg : HasDerivAt g (cp1Xi j (OnePoint.infty : OnePoint ℂ)) 0 := by
      refine ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd_coe.2).neg.div hd_coe.1
        (by rw [hα0]; exact one_ne_zero)).congr_deriv ?_
      change (-(starRingEnd ℂ) (![I / 2, 1 / 2, 0] j) * α 0 - -(starRingEnd ℂ) (β 0) *
          (![0, 0, I / 2] j)) / α 0 ^ 2 = _
      rw [hα0, hβ0]; fin_cases j <;> simp [cp1Xi_def, Complex.conj_ofNat]; ring
    have hmd := contMDiff_onePoint_invChart_symm_real.mdifferentiable (by simp) (g 0)
    have hmf_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) 0 =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [(contMDiff_onePoint_invChart_symm_real.mdifferentiable
            (by simp) 0).mfderiv_eq_fderiv_extChartAt_conj OnePoint.invChart_symm_zero,
        show (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ) ∘
          (OnePoint.invChart.symm : ℂ → OnePoint ℂ) ∘ (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).symm :
          ℂ → ℂ) = id from funext fun u ↦ by
          simp [OnePoint.chartAt_infty, OnePoint.invChart.right_inv], fderiv_id]
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((OnePoint.invChart.symm : ℂ → OnePoint ℂ) ∘ g) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (cp1Xi j (OnePoint.infty : OnePoint ℂ))) := by
      refine (hmd.hasMFDerivAt.comp 0 hg.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
      rw [show g 0 = 0 by simp [g, hα0, hβ0], hmf_id]
      change (ContinuousLinearMap.id ℝ ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (cp1Xi j (OnePoint.infty : OnePoint ℂ))) = _
      rw [ContinuousLinearMap.id_comp]; apply ContinuousLinearMap.ext; intro a
      change a • cp1Xi j (OnePoint.infty : OnePoint ℂ) = a • cp1Xi j (OnePoint.infty : OnePoint ℂ)
      rfl
    exact hc.congr_of_eventuallyEq_abuse hev

/-- Infinitesimal generator of `su2OneParam j t` at `t = 0` on `OnePoint ℂ` equals `cp1Xi j`. -/
theorem curveVelocity_su2OneParam (j : Fin 3) (x : OnePoint ℂ) :
    TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) (fun t : ℝ ↦ su2MobiusAction (su2OneParam j t) x) 0 =
      cp1Xi j x := by
  rw [TauCeti.Manifold.curveVelocity_apply, (hasMFDerivAt_su2OneParam j x).mfderiv]
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (cp1Xi j x)) (1 : ℝ) = cp1Xi j x; simp

/-- Erratum witness for `main.tex:356`: the negative-sign OPS `exp(-i t σ_j / 2)`
(`= su2OneParam j (-t)`) generates `-cp1Xi j`, which is opposite to `cp1Xi j`. -/
theorem erratum_cp1_ops_minus_sign :
    (∀ j : Fin 3, ∀ x : OnePoint ℂ,
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
          (fun t : ℝ ↦ su2MobiusAction (su2OneParam j (-t)) x) 0 = -cp1Xi j x) ∧
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
          (fun t : ℝ ↦ su2MobiusAction (su2OneParam 0 (-t)) ((0 : ℂ) : OnePoint ℂ)) 0 ≠
        cp1Xi 0 ((0 : ℂ) : OnePoint ℂ) ∧
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
          (fun t : ℝ ↦ su2MobiusAction (su2OneParam 1 (-t)) ((0 : ℂ) : OnePoint ℂ)) 0 ≠
        cp1Xi 1 ((0 : ℂ) : OnePoint ℂ) ∧
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
          (fun t : ℝ ↦ su2MobiusAction (su2OneParam 2 (-t)) ((1 : ℂ) : OnePoint ℂ)) 0 ≠
        cp1Xi 2 ((1 : ℂ) : OnePoint ℂ) := by
  have hvel (j : Fin 3) (x : OnePoint ℂ) :
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
          (fun t : ℝ ↦ su2MobiusAction (su2OneParam j (-t)) x) 0 = -cp1Xi j x := by
    have hcomp := TauCeti.Manifold.curveVelocity_comp (I := 𝓘(ℝ, ℂ))
      (γ := fun t : ℝ ↦ su2MobiusAction (su2OneParam j t) x) (hasDerivAt_neg (0 : ℝ))
      (by simpa using (hasMFDerivAt_su2OneParam j x).mdifferentiableAt)
    rw [Function.comp_def, neg_zero, curveVelocity_su2OneParam] at hcomp
    change TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ)
        (fun t : ℝ ↦ su2MobiusAction (su2OneParam j (-t)) x) 0 = (-1 : ℝ) • cp1Xi j x at hcomp
    rwa [neg_one_smul] at hcomp
  refine ⟨hvel, ?_, ?_, ?_⟩
  · rw [hvel]; simp only [cp1Xi_def, Matrix.cons_val_zero, cp1Xi1_coe]
    intro h; exact absurd (congrArg Complex.im h) (by norm_num)
  · rw [hvel]; simp only [cp1Xi_def, Matrix.cons_val_one, Matrix.cons_val_zero, cp1Xi2_coe]
    intro h; exact absurd (congrArg Complex.re h) (by norm_num)
  · rw [hvel]; simp only [cp1Xi_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      cp1Xi3_coe]
    intro h; exact absurd (congrArg Complex.im h) (by norm_num)

end Papers.arxiv_2504_16426
