module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2504_07617.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel

/-!
# Möbius Endofunctions and Boundary Measure Transformation

This module formalizes the Möbius geometry of endofunctions of $\mathbb{C}_+$ in Lean with standard
axioms: endomatrices $\mathrm{GL}_+(2, \mathbb{C})$ and $\mathrm{SL}_+(2, \mathbb{C})$, the Schwarz
classification of $\mathrm{Aut}(\mathbb{C}_+)$, the double cover $\mathrm{SL}(2, \mathbb{R}) \to
\mathrm{Aut}(\mathbb{C}_+)$, extreme points of normalized endofunctions, and transformation of
Herglotz–Nevanlinna representing measures under $\mathrm{GL}_+(2, \mathbb{R})$ and
$\mathrm{SL}(2, \mathbb{R})$.

## Main declarations

* `Papers.«arxiv-2504.07617».moebiusMap`, `Papers.«arxiv-2504.07617».IsEndomatrix`,
  `Papers.«arxiv-2504.07617».EndomatrixSubmonoid`, `Papers.«arxiv-2504.07617».SLPlusSubmonoid`,
  `Papers.«arxiv-2504.07617».GLPlusReal`: Möbius action and endomatrix submonoids/subgroups.
* `Papers.«arxiv-2504.07617».sl2RealToAutofunction`, `Papers.«arxiv-2504.07617».IsAutomatrix`,
  `Papers.«arxiv-2504.07617».extremePoints_normalizedEndofunction_set`: Schwarz classification,
  double cover, automatrices, affine subgroup $\mathbb{R} \rtimes \mathbb{R}_+$, and extreme points.
* `Papers.«arxiv-2504.07617».realMoebiusWeight`,
  `Papers.«arxiv-2504.07617».realMoebiusTransformedMeasure`,
  `Papers.«arxiv-2504.07617».endofunction_comp_sl2Real_eq_nevanlinnaIntegral`: transformed boundary
  measures and Herglotz–Nevanlinna integral representation under $\mathrm{GL}_+(2, \mathbb{R})$.

## Source correspondence

* Section 2 (lines 399–563, 622–645): endomatrices, $\mathrm{Aut}(\mathbb{C}_+)$, extreme points,
  atomic matrices, and boundary measure transformation (Theorem 2.1 and Remark 1).
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped BoundedContinuousFunction ComplexConjugate MatrixGroups NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Möbius transforms, endomatrices, and subgroups -/
private def mkGL2 {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]])
    (by rwa [Matrix.det_fin_two_of])
@[simp] private lemma mkGL2_val {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) :
    (mkGL2 a b c d h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a, b], ![c, d]] := rfl
/-- Complex-plane evaluation $M.z = (az + b)/(cz + d)$ of $M \in \mathrm{GL}(2, \mathbb{C})$. -/
def moebiusMap (M : GL (Fin 2) ℂ) (z : ℂ) : ℂ := (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)
/-- Unfolding lemma for `moebiusMap`. -/
theorem moebiusMap_def (M : GL (Fin 2) ℂ) (z : ℂ) :
    moebiusMap M z = (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1) := by rw [moebiusMap]
/-- Away from $cz + d = 0$, the action on $\overline{\mathbb{C}}$ agrees with `moebiusMap`. -/
theorem smul_coe_eq_moebiusMap {M : GL (Fin 2) ℂ} {z : ℂ} (h : M 1 0 * z + M 1 1 ≠ 0) : M • (z :
    OnePoint ℂ) = (moebiusMap M z : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, ite_eq_right h, moebiusMap_def]
@[simp] theorem moebiusMap_one (z : ℂ) : moebiusMap 1 z = z := by simp [moebiusMap_def]
/-- Nonzero complex scalar multiples of $M$ define the same `moebiusMap` on $\mathbb{C}$. -/
@[simp] theorem moebiusMap_scalar_mul (c : ℂˣ) (M : GL (Fin 2) ℂ) (z : ℂ) : moebiusMap
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * M) z = moebiusMap M z := by
  rw [moebiusMap_def, moebiusMap_def]
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul]
  rw [show (c : ℂ) * M 0 0 * z + (c : ℂ) * M 0 1 = (c : ℂ) * (M 0 0 * z + M 0 1) by ring,
    show (c : ℂ) * M 1 0 * z + (c : ℂ) * M 1 1 = (c : ℂ) * (M 1 0 * z + M 1 1) by ring,
    mul_div_mul_left _ _ c.ne_zero]
/-- Composition formula for `moebiusMap` when intermediate denominators are nonzero. -/
theorem moebiusMap_mul {M₁ M₂ : GL (Fin 2) ℂ} {z : ℂ} (h₂ : M₂ 1 0 * z + M₂ 1 1 ≠ 0) (h₁ : M₁ 1 0
    * moebiusMap M₂ z + M₁ 1 1 ≠ 0) : moebiusMap (M₁ * M₂) z = moebiusMap M₁ (moebiusMap M₂ z) :=
    by
  have hsmul : (M₁ * M₂) • (z : OnePoint ℂ) = (moebiusMap M₁ (moebiusMap M₂ z) : OnePoint ℂ) := by
    rw [mul_smul, smul_coe_eq_moebiusMap h₂, smul_coe_eq_moebiusMap h₁]
  have h12 : (M₁ * M₂) 1 0 * z + (M₁ * M₂) 1 1 ≠ 0 := fun h0 ↦
    OnePoint.infty_ne_coe _ ((OnePoint.smul_some_eq_infty_iff.mpr h0).symm.trans hsmul)
  exact OnePoint.coe_injective ((smul_coe_eq_moebiusMap h12).symm.trans hsmul)
/-- An invertible complex matrix $M \in \mathrm{GL}(2, \mathbb{C})$ is an endomatrix if its Möbius
action on $\overline{\mathbb{C}}$ maps $\mathbb{C}_+$ into $\mathbb{C}_+$. -/
def IsEndomatrix (M : GL (Fin 2) ℂ) : Prop :=
  ∀ z ∈ upperHalfPlaneSet, M • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet
/-- Unfolding lemma for `IsEndomatrix`. -/
theorem isEndomatrix_def (M : GL (Fin 2) ℂ) :
    IsEndomatrix M ↔ ∀ z ∈ upperHalfPlaneSet,
      M • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet := by rw [IsEndomatrix]
/-- Plane-coordinate characterization of `IsEndomatrix`: the denominator never vanishes on
$\mathbb{C}_+$ and `moebiusMap M` maps $\mathbb{C}_+$ into $\mathbb{C}_+$. -/
theorem isEndomatrix_iff {M : GL (Fin 2) ℂ} : IsEndomatrix M ↔ ∀ z ∈ upperHalfPlaneSet, M 1 0 * z
    + M 1 1 ≠ 0 ∧ moebiusMap M z ∈ upperHalfPlaneSet := by
  rw [isEndomatrix_def]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ⟨_, (h z hz).2, (smul_coe_eq_moebiusMap (h z hz).1).symm⟩⟩
  obtain ⟨w, hw, hw_eq⟩ := h z hz
  have hne : M 1 0 * z + M 1 1 ≠ 0 := fun h0 ↦
    OnePoint.coe_ne_infty w (hw_eq.trans (OnePoint.smul_some_eq_infty_iff.mpr h0))
  rw [smul_coe_eq_moebiusMap hne, OnePoint.coe_eq_coe] at hw_eq; exact ⟨hne, hw_eq ▸ hw⟩
/-- Every endomatrix induces an endofunction of $\mathbb{C}_+$ via `moebiusMap`. -/
theorem IsEndomatrix.isEndofunction_moebiusMap {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M) :
    IsEndofunction (moebiusMap M) := by
  rw [isEndofunction_def]; have hiff := isEndomatrix_iff.mp hM
  refine ⟨?_, fun z hz ↦ (hiff z hz).2⟩
  rw [funext (moebiusMap_def M)]
  exact ((differentiableOn_id.const_mul (M 0 0)).add_const (M 0 1)).div
    ((differentiableOn_id.const_mul (M 1 0)).add_const (M 1 1)) fun z hz ↦ (hiff z hz).1
/-- Multiplying by a nonzero complex scalar preserves `IsEndomatrix`. -/
@[simp] theorem isEndomatrix_scalar_mul_iff (c : ℂˣ) (M : GL (Fin 2) ℂ) : IsEndomatrix
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * M) ↔ IsEndomatrix M := by
  simp only [isEndomatrix_def, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]
/-- Submonoid $\mathrm{GL}_+(2, \mathbb{C})$ of endomatrices in $\mathrm{GL}(2, \mathbb{C})$. -/
def EndomatrixSubmonoid : Submonoid (GL (Fin 2) ℂ) where
  carrier := {M | IsEndomatrix M}
  one_mem' z hz := ⟨z, hz, by simp⟩
  mul_mem' h₁ h₂ z hz := by obtain ⟨w, hw, hw_eq⟩ := h₂ z hz; rw [mul_smul, ← hw_eq]; exact h₁ w hw
@[simp] theorem mem_endomatrixSubmonoid_iff {M : GL (Fin 2) ℂ} :
    M ∈ EndomatrixSubmonoid ↔ IsEndomatrix M := by rw [EndomatrixSubmonoid]; rfl
@[simp] theorem mapGL_complex_eq_toGL (S : SL(2, ℂ)) : Matrix.SpecialLinearGroup.mapGL ℂ S =
    Matrix.SpecialLinearGroup.toGL S := by
  ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
/-- Submonoid $\mathrm{SL}_+(2, \mathbb{C})$ of endomatrices in $\mathrm{SL}(2, \mathbb{C})$. -/
def SLPlusSubmonoid : Submonoid SL(2, ℂ) :=
  EndomatrixSubmonoid.comap (Matrix.SpecialLinearGroup.mapGL ℂ)
@[simp] theorem mem_slPlusSubmonoid_iff {S : SL(2, ℂ)} : S ∈ SLPlusSubmonoid ↔ IsEndomatrix
    (Matrix.SpecialLinearGroup.mapGL ℂ S) := by
  rw [SLPlusSubmonoid]; rfl
theorem mem_slPlusSubmonoid_iff_toGL {S : SL(2, ℂ)} : S ∈ SLPlusSubmonoid ↔ IsEndomatrix
    (Matrix.SpecialLinearGroup.toGL S) := by
  rw [mem_slPlusSubmonoid_iff, mapGL_complex_eq_toGL]
/-- Factorization of $M \in \mathrm{GL}(2, \mathbb{C})$ up to complex scalar in $\mathrm{SL}_2$. -/
theorem exists_eq_scalar_mul_sl2Complex (M : GL (Fin 2) ℂ) : ∃ (c : ℂˣ) (S : SL(2, ℂ)), M =
    Matrix.GeneralLinearGroup.scalar (Fin 2) c * Matrix.SpecialLinearGroup.mapGL ℂ S := by
  let d : ℂ := (M : Matrix (Fin 2) (Fin 2) ℂ).det; have hd : d ≠ 0 := M.det_ne_zero
  let r : ℂ := d ^ ((2 : ℕ)⁻¹ : ℂ); have hr2 : r ^ 2 = d := Complex.cpow_nat_inv_pow d two_ne_zero
  have hr : r ≠ 0 := fun h0 ↦ hd (by rw [← hr2, h0, zero_pow two_ne_zero])
  let S : SL(2, ℂ) := ⟨(r⁻¹ : ℂ) • (M : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hr2, inv_mul_cancel₀ hd]⟩
  refine ⟨Units.mk0 r hr, S, Units.ext ?_⟩
  ext i j
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul, Units.val_mk0]
  change (M : Matrix (Fin 2) (Fin 2) ℂ) i j = r * (r⁻¹ * (M : Matrix (Fin 2) (Fin 2) ℂ) i j)
  rw [mul_inv_cancel_left₀ hr]
/-- Subgroup $\mathrm{GL}_+(2, \mathbb{R})$ of positive-determinant real $2 \times 2$ matrices. -/
def GLPlusReal : Subgroup (GL (Fin 2) ℝ) where
  carrier := {A | 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change 0 < ((A * B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [Units.val_mul, Matrix.det_mul]; exact mul_pos hA hB
  inv_mem' {A} hA := by
    change 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det at hA
    change 0 < ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det
    have hmul : ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det *
        (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    nlinarith
@[simp] theorem mem_glPlusReal_iff {A : GL (Fin 2) ℝ} :
    A ∈ GLPlusReal ↔ 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [GLPlusReal]; rfl
/-- Canonical embedding $\mathrm{GL}(2, \mathbb{R}) \hookrightarrow \mathrm{GL}(2, \mathbb{C})$. -/
def glRealToComplex : GL (Fin 2) ℝ →* GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.map Complex.ofRealHom
/-- Unfolding lemma for `glRealToComplex`. -/
theorem glRealToComplex_def :
    glRealToComplex = Matrix.GeneralLinearGroup.map Complex.ofRealHom := by rw [glRealToComplex]
@[simp] theorem glRealToComplex_apply (A : GL (Fin 2) ℝ) (i j : Fin 2) : (glRealToComplex A :
    Matrix (Fin 2) (Fin 2) ℂ) i j = ((A i j : ℝ) : ℂ) := by
  rw [glRealToComplex_def]; rfl
@[simp] theorem det_glRealToComplex (A : GL (Fin 2) ℝ) :
    (glRealToComplex A : Matrix (Fin 2) (Fin 2) ℂ).det =
      (((A : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) := by simp [Matrix.det_fin_two]
theorem glRealToComplex_toGL (S : SL(2, ℝ)) : glRealToComplex (Matrix.SpecialLinearGroup.toGL S) =
    Matrix.SpecialLinearGroup.mapGL ℂ (Matrix.SpecialLinearGroup.map Complex.ofRealHom S) := by
  ext i j; simp
/-- $A \in \mathrm{GL}(2, \mathbb{R})$ defines an endomatrix if and only if $\det A > 0$. -/
theorem isEndomatrix_glRealToComplex_iff {A : GL (Fin 2) ℝ} : IsEndomatrix (glRealToComplex A) ↔ A
    ∈ GLPlusReal := by
  rw [isEndomatrix_iff, mem_glPlusReal_iff]
  have hden : ∀ z ∈ upperHalfPlaneSet,
      (glRealToComplex A) 1 0 * z + (glRealToComplex A) 1 1 ≠ 0 := fun z hz ↦ by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero_of_im A (ne_of_gt hz)
  have him_eq : ∀ z : ℂ, (moebiusMap (glRealToComplex A) z).im = (A : Matrix (Fin 2) (Fin 2)
      ℝ).det * z.im / Complex.normSq (UpperHalfPlane.denom A z) :=
    fun z ↦ by simpa [moebiusMap_def, UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.val_det_apply] using UpperHalfPlane.moebius_im A z
  refine ⟨fun h ↦ ?_, fun hpos z hz ↦ ⟨hden z hz, ?_⟩⟩
  · have hI : 0 < (moebiusMap (glRealToComplex A) I).im := (h I (by simp [upperHalfPlaneSet])).2
    rw [him_eq I, I_im, mul_one] at hI
    exact (div_pos_iff_of_pos_right (UpperHalfPlane.normSq_denom_pos A (by simp))).mp hI
  · change 0 < (moebiusMap (glRealToComplex A) z).im; rw [him_eq z]
    exact div_pos (mul_pos hpos hz) (UpperHalfPlane.normSq_denom_pos A (ne_of_gt hz))
/-- Bundled endofunction $\phi_M \in \mathrm{End}(\mathbb{C}_+)$ of an endomatrix $M$. -/
def moebiusEndofunction (M : EndomatrixSubmonoid) : Endofunction :=
  Endofunction.ofIsEndofunction (mem_endomatrixSubmonoid_iff.mp M.2).isEndofunction_moebiusMap
/-- Unfolding lemma for `moebiusEndofunction`. -/
theorem moebiusEndofunction_def (M : EndomatrixSubmonoid) : moebiusEndofunction M =
    Endofunction.ofIsEndofunction (mem_endomatrixSubmonoid_iff.mp M.2).isEndofunction_moebiusMap
    := by
  rw [moebiusEndofunction]
@[simp] theorem coe_moebiusEndofunction_apply (M : EndomatrixSubmonoid) (z : ℍ) :
    ((moebiusEndofunction M z : ℍ) : ℂ) = moebiusMap M.1 z := by
  rw [moebiusEndofunction_def, Endofunction.coe_ofIsEndofunction_apply]
@[simp] theorem moebiusEndofunction_one : moebiusEndofunction 1 = 1 := by
  ext z : 1; apply UpperHalfPlane.ext; simp
theorem moebiusEndofunction_mul (M N : EndomatrixSubmonoid) : moebiusEndofunction (M * N) =
    moebiusEndofunction M * moebiusEndofunction N := by
  ext z : 1; apply UpperHalfPlane.ext
  have hN := isEndomatrix_iff.mp (mem_endomatrixSubmonoid_iff.mp N.2) z.1 z.im_pos
  have hM := isEndomatrix_iff.mp (mem_endomatrixSubmonoid_iff.mp M.2) (moebiusMap N.1 z.1) hN.2
  simp [moebiusMap_mul hN.1 hM.1]
/-- Canonical representing Radon measure $\mu_M$ on $\overline{\mathbb{R}}$ of $\phi_M$. -/
def moebiusMeasure (M : EndomatrixSubmonoid) : Measure (OnePoint ℝ) :=
  representingMeasure (moebiusMap M.1)
/-- Unfolding lemma for `moebiusMeasure`. -/
theorem moebiusMeasure_def (M : EndomatrixSubmonoid) :
    moebiusMeasure M = representingMeasure (moebiusMap M.1) := by rw [moebiusMeasure]
instance instIsFiniteMeasureMoebiusMeasure (M : EndomatrixSubmonoid) :
    IsFiniteMeasure (moebiusMeasure M) := by rw [moebiusMeasure_def]; infer_instance
/-- Scalar invariance of `moebiusEndofunction` under nonzero complex scalar multiplication. -/
theorem moebiusEndofunction_scalar_mul (c : ℂˣ) (M : EndomatrixSubmonoid) : moebiusEndofunction
    ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c * M.1, mem_endomatrixSubmonoid_iff.mpr
    ((isEndomatrix_scalar_mul_iff c M.1).mpr (mem_endomatrixSubmonoid_iff.mp M.2))⟩ =
    moebiusEndofunction M := by
  ext z : 1; apply UpperHalfPlane.ext; simp
/-- Scalar invariance of `moebiusMeasure` under nonzero complex scalar multiplication. -/
theorem moebiusMeasure_scalar_mul (c : ℂˣ) (M : EndomatrixSubmonoid) : moebiusMeasure
    ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c * M.1, mem_endomatrixSubmonoid_iff.mpr
    ((isEndomatrix_scalar_mul_iff c M.1).mpr (mem_endomatrixSubmonoid_iff.mp M.2))⟩ =
    moebiusMeasure M := by
  rw [moebiusMeasure_def, moebiusMeasure_def]; congr 1; ext z; exact moebiusMap_scalar_mul c M.1 z
/-- Normalized $\mathrm{SL}(2, \mathbb{R})$ matrix $\frac{1}{\sqrt{1 + s^2}} \begin{pmatrix} s & 1
\\ -1 & s \end{pmatrix}$ realizing the atomic autofunction $\phi_s$ for finite $s \in \mathbb{R}$.
-/
def atomicSLMatrix (s : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![s / √(1 + s ^ 2), 1 / √(1 + s ^ 2)], ![-1 / √(1 + s ^ 2), s / √(1 + s ^ 2)]], by
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [Matrix.det_fin_two_of]; field_simp [Real.sqrt_ne_zero'.mpr hpos]
    rw [Real.sq_sqrt hpos.le]; ring⟩
/-- Unfolding lemma for the entries of `atomicSLMatrix`. -/
theorem coe_atomicSLMatrix (s : ℝ) :
    (atomicSLMatrix s : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![s / √(1 + s ^ 2), 1 / √(1 + s ^ 2)],
        ![-1 / √(1 + s ^ 2), s / √(1 + s ^ 2)]] := by rw [atomicSLMatrix]
/-- `atomicSLMatrix s` acts on $\mathbb{C}$ by the atomic Nevanlinna kernel $\phi_s$. -/
@[simp] theorem moebiusMap_atomicSLMatrix (s : ℝ) (z : ℂ) : moebiusMap (glRealToComplex
    (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix s))) z = atomicKernel (s : OnePoint ℝ) z := by
  have hne : (√(1 + s ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [moebiusMap_def, atomicKernel_coe]
  simp only [glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    coe_atomicSLMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg]
  rw [show (s : ℂ) / ↑√(1 + s ^ 2) * z + 1 / ↑√(1 + s ^ 2) =
      (1 + (s : ℂ) * z) / ↑√(1 + s ^ 2) by ring,
    show (-1 : ℂ) / ↑√(1 + s ^ 2) * z + (s : ℂ) / ↑√(1 + s ^ 2) =
      ((s : ℂ) - z) / ↑√(1 + s ^ 2) by ring,
    div_div_div_cancel_right₀ hne]
/-- Trigonometric form of `atomicSLMatrix s` with $\theta = \arctan s \in [-\pi/2, \pi/2]$. -/
theorem coe_atomicSLMatrix_eq_arctan (s : ℝ) : -(Real.pi / 2) ≤ Real.arctan s ∧ Real.arctan s ≤
    Real.pi / 2 ∧ (atomicSLMatrix s : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![Real.sin
    (Real.arctan s), Real.cos (Real.arctan s)], ![-Real.cos (Real.arctan s), Real.sin (Real.arctan
    s)]] := by
  refine ⟨(Real.neg_pi_div_two_lt_arctan s).le, (Real.arctan_lt_pi_div_two s).le, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_atomicSLMatrix, Real.sin_arctan, Real.cos_arctan, neg_div]

/-! ### Schwarz classification of $\mathrm{Aut}(\mathbb{C}_+)$, double cover, and automatrices -/
/-- Every unbundled autofunction $f \in \mathrm{Aut}(\mathbb{C}_+)$ is realized on $\mathbb{C}_+$
by `moebiusMap (glRealToComplex (Matrix.SpecialLinearGroup.toGL S))` for some $S \in
\mathrm{SL}(2, \mathbb{R})$. -/
theorem IsAutofunction.exists_sl2Real_eqOn {f : ℂ → ℂ} (hf : IsAutofunction f) : ∃ S : SL(2, ℝ), ∀
    z ∈ upperHalfPlaneSet, f z = moebiusMap (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) z
    := by
  obtain ⟨hf_diff, hf_bij⟩ := isAutofunction_iff.mp hf
  obtain ⟨hg_diff, hg_bij⟩ := isAutofunction_iff.mp hf.invFunOn
  let F : ℂ → ℂ := cayleyToDisk ∘ f ∘ diskToUpperHalfPlane
  let G : ℂ → ℂ := cayleyToDisk ∘ Function.invFunOn f upperHalfPlaneSet ∘ diskToUpperHalfPlane
  have h1z : ∀ w ∈ ball (0 : ℂ) 1, 1 + w ≠ 0 := fun w hw h0 ↦ by
    have hw1 : w = -1 := by linear_combination h0
    subst hw1; simp at hw
  have hIw : ∀ z ∈ upperHalfPlaneSet, I + z ≠ 0 := fun z hz h0 ↦ by
    have hzim : 0 < z.im := hz; have := congrArg Complex.im h0
    simp only [add_im, I_im, zero_im] at this; linarith
  have hF_maps : MapsTo F (ball 0 1) (ball 0 1) :=
    bijOn_cayleyToDisk_upperHalfPlaneSet.mapsTo.comp
      (hf_bij.mapsTo.comp bijOn_diskToUpperHalfPlane_ball.mapsTo)
  have hG_maps : MapsTo G (ball 0 1) (ball 0 1) :=
    bijOn_cayleyToDisk_upperHalfPlaneSet.mapsTo.comp
      (hg_bij.mapsTo.comp bijOn_diskToUpperHalfPlane_ball.mapsTo)
  obtain ⟨u, a, -, hFa⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (differentiableOn_cayleyToDisk_upperHalfPlaneSet.comp
      (hf_diff.comp differentiableOn_diskToUpperHalfPlane_ball
        bijOn_diskToUpperHalfPlane_ball.mapsTo)
      (hf_bij.mapsTo.comp bijOn_diskToUpperHalfPlane_ball.mapsTo))
    (differentiableOn_cayleyToDisk_upperHalfPlaneSet.comp
      (hg_diff.comp differentiableOn_diskToUpperHalfPlane_ball
        bijOn_diskToUpperHalfPlane_ball.mapsTo)
      (hg_bij.mapsTo.comp bijOn_diskToUpperHalfPlane_ball.mapsTo))
    hF_maps hG_maps
    (fun w hw ↦ by
      have hz := bijOn_diskToUpperHalfPlane_ball.mapsTo hw
      simp only [Function.comp_apply, diskToUpperHalfPlane_cayleyToDisk (hIw _ (hf_bij.mapsTo hz)),
        hf_bij.invOn_invFunOn.1 hz, cayleyToDisk_diskToUpperHalfPlane (h1z w hw)])
    (fun w hw ↦ by
      have hz := bijOn_diskToUpperHalfPlane_ball.mapsTo hw
      simp only [Function.comp_apply, diskToUpperHalfPlane_cayleyToDisk (hIw _ (hg_bij.mapsTo hz)),
        hf_bij.invOn_invFunOn.2 hz, cayleyToDisk_diskToUpperHalfPlane (h1z w hw)])
  let θ : ℝ := (u : ℂ).arg; let α : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
  let β : ℂ := -α * (a : ℂ)
  have hα_conj : conj α = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_conj]; congr 1; simp only [map_mul, conj_ofReal, conj_I, mul_neg]
  have hα_ne : conj α ≠ 0 := hα_conj ▸ Complex.exp_ne_zero _
  have hα_div : α / conj α = (u : ℂ) := by
    rw [hα_conj, ← Complex.exp_sub, sub_neg_eq_add,
      show ((θ / 2 : ℝ) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * I = (θ : ℂ) * I by push_cast; ring]
    simpa [θ, Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  have hα_nsq : Complex.normSq α = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hβ_nsq : Complex.normSq β = Complex.normSq (a : ℂ) := by simp [β, map_mul, hα_nsq]
  have hdet_pos : 0 < 1 - Complex.normSq (a : ℂ) := sub_pos.mpr (Complex.normSq_eq_norm_sq (a : ℂ) ▸
    pow_lt_one₀ (norm_nonneg _) a.norm_lt_one two_ne_zero)
  let r : ℝ := √(1 - Complex.normSq (a : ℂ)); have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
  let S : SL(2, ℝ) := ⟨Matrix.of ![![(α - β).re / r, (α + β).im / r],
      ![-(α - β).im / r, (α + β).re / r]], by
    rw [Matrix.det_fin_two_of]; field_simp [hr_ne]
    rw [Real.sq_sqrt hdet_pos.le, ← hβ_nsq, ← hα_nsq]
    simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im]; ring⟩
  let Qmat := mkGL2 (-1 : ℂ) 1 (-I) (-I) (fun h0 ↦ by have := congrArg Complex.im h0; simp at this)
  let Rmat := mkGL2 (-1 : ℂ) I 1 I (fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; norm_num at this)
  let Dmat := mkGL2 α β (conj β) (conj α) (by
    rw [Complex.mul_conj, Complex.mul_conj, hα_nsq, hβ_nsq]; exact_mod_cast hdet_pos.ne')
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  let sc : ℂˣ := Units.mk0 (2 * (r : ℂ)) (mul_ne_zero two_ne_zero hrC)
  have hmat : Matrix.GeneralLinearGroup.scalar (Fin 2) sc *
      glRealToComplex (Matrix.SpecialLinearGroup.toGL S) = Qmat * Dmat * Rmat := by
    have hS_ij : ∀ i j, (Matrix.SpecialLinearGroup.toGL S : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (S : Matrix (Fin 2) (Fin 2) ℝ) i j := fun _ _ ↦ rfl
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> {
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        glRealToComplex_apply, hS_ij, S, Qmat, Rmat, Dmat, mkGL2_val, Matrix.mul_apply,
        Fin.sum_univ_two, sc, Units.val_mk0, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp [sub_re, sub_im, add_re, add_im] <;> field_simp [hr_ne] <;> ring }
  refine ⟨S, fun z hz ↦ ?_⟩
  have hRz_ball : cayleyToDisk z ∈ ball (0 : ℂ) 1 := bijOn_cayleyToDisk_upperHalfPlaneSet.mapsTo hz
  let wD : Complex.UnitDisc := ⟨cayleyToDisk z, by simpa [mem_ball_zero_iff] using hRz_ball⟩
  have hR_smul : Rmat • (z : OnePoint ℂ) = ((wD : ℂ) : OnePoint ℂ) := by
    rw [smul_coe_eq_moebiusMap (by simpa [Rmat, add_comm] using hIw z hz)]
    congr 1; rw [moebiusMap_def]
    change ((-1 : ℂ) * z + I) / (1 * z + I) = cayleyToDisk z
    rw [cayleyToDisk_def]; congr 1 <;> ring
  have hD_den : conj β * (wD : ℂ) + conj α ≠ 0 := by
    rw [show conj β * (wD : ℂ) + conj α = conj α * (1 - conj (a : ℂ) * (wD : ℂ)) by
      simp [β]; ring]
    refine mul_ne_zero hα_ne fun h0 ↦ ?_
    have hlt : ‖conj (a : ℂ) * (wD : ℂ)‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖(a : ℂ)‖ * ‖(wD : ℂ)‖ ≤ 1 * ‖(wD : ℂ)‖ :=
          mul_le_mul_of_nonneg_right a.norm_lt_one.le (norm_nonneg _)
        _ < 1 := by simpa using wD.norm_lt_one
    exact hlt.ne ((sub_eq_zero.mp h0).symm ▸ norm_one)
  have hD_map : moebiusMap Dmat (wD : ℂ) = F (wD : ℂ) := by
    dsimp only [F]
    rw [hFa wD, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, moebiusMap_def]
    change (α * (wD : ℂ) + β) / (conj β * (wD : ℂ) + conj α) = _
    rw [show α * (wD : ℂ) + β = α * ((wD : ℂ) - (a : ℂ)) by simp [β]; ring,
      show conj β * (wD : ℂ) + conj α = conj α * (1 - conj (a : ℂ) * (wD : ℂ)) by simp [β]; ring,
      mul_div_mul_comm, hα_div]
  have hFz_ball : F (wD : ℂ) ∈ ball (0 : ℂ) 1 := hF_maps hRz_ball
  have hQ_den : -I * F (wD : ℂ) + -I ≠ 0 := by
    rw [show -I * F (wD : ℂ) + -I = -I * (1 + F (wD : ℂ)) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (h1z _ hFz_ball)
  have hQ_map : moebiusMap Qmat (F (wD : ℂ)) = f z := by
    have hdisk : diskToUpperHalfPlane (F (wD : ℂ)) = f z := by
      change diskToUpperHalfPlane (cayleyToDisk (f (diskToUpperHalfPlane (cayleyToDisk z)))) = f z
      rw [diskToUpperHalfPlane_cayleyToDisk (hIw z hz),
        diskToUpperHalfPlane_cayleyToDisk (hIw _ (hf_bij.mapsTo hz))]
    rw [← hdisk, moebiusMap_def, diskToUpperHalfPlane_def]
    change ((-1 : ℂ) * F (wD : ℂ) + 1) / (-I * F (wD : ℂ) + -I) = _
    rw [div_eq_div_iff hQ_den (h1z _ hFz_ball)]
    linear_combination (1 - F (wD : ℂ) ^ 2) * I_sq
  have hS_den : (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) 1 0 * z + (glRealToComplex
      (Matrix.SpecialLinearGroup.toGL S)) 1 1 ≠ 0 :=
    (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr
      (by simp [mem_glPlusReal_iff])) z hz).1
  have hsmul_eq : (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) • (z : OnePoint ℂ) =
      (f z : OnePoint ℂ) := by
    have hsc := TauCeti.scalar_smul_onePoint_eq_self sc
      ((glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) • (z : OnePoint ℂ))
    rw [← mul_smul, hmat, mul_smul, mul_smul, hR_smul, smul_coe_eq_moebiusMap hD_den, hD_map,
      smul_coe_eq_moebiusMap hQ_den, hQ_map] at hsc
    exact hsc.symm
  exact OnePoint.coe_injective (hsmul_eq.symm.trans (smul_coe_eq_moebiusMap hS_den))
/-- Realization of any unbundled autofunction by some $A \in \mathrm{GL}_+(2, \mathbb{R})$. -/
theorem IsAutofunction.exists_glPlusReal_eqOn {f : ℂ → ℂ} (hf : IsAutofunction f) : ∃ A ∈
    GLPlusReal, ∀ z ∈ upperHalfPlaneSet, f z = moebiusMap (glRealToComplex A) z := by
  obtain ⟨S, hS⟩ := hf.exists_sl2Real_eqOn
  exact ⟨Matrix.SpecialLinearGroup.toGL S, by simp [mem_glPlusReal_iff], hS⟩
/-- Group homomorphism $\mathrm{SL}(2, \mathbb{R}) \to \mathrm{Aut}(\mathbb{C}_+)$ induced by
Möbius transformation on $\mathbb{H}$. -/
def sl2RealToAutofunction : SL(2, ℝ) →* Autofunction where
  toFun S :=
    { toFun := fun z ↦ S • z
      invFun := fun z ↦ S⁻¹ • z
      left_inv := fun z ↦ inv_smul_smul S z
      right_inv := fun z ↦ smul_inv_smul S z
      differentiableOn' := by
        have hS : IsEndomatrix (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) :=
          isEndomatrix_glRealToComplex_iff.mpr (by simp [mem_glPlusReal_iff])
        refine (isEndofunction_def _ |>.mp hS.isEndofunction_moebiusMap).1.congr fun z hz ↦ ?_
        have hz' : 0 < z.im := hz; split_ifs
        simpa [moebiusMap_def] using UpperHalfPlane.coe_specialLinearGroup_apply S ⟨z, hz'⟩ }
  map_one' := Autofunction.ext fun z ↦ one_smul SL(2, ℝ) z
  map_mul' S₁ S₂ := Autofunction.ext fun z ↦ mul_smul S₁ S₂ z
@[simp] theorem sl2RealToAutofunction_apply (S : SL(2, ℝ)) (z : ℍ) :
    sl2RealToAutofunction S z = S • z := by rw [sl2RealToAutofunction]; rfl
theorem coe_sl2RealToAutofunction_apply (S : SL(2, ℝ)) (z : ℍ) : ((sl2RealToAutofunction S z : ℍ)
    : ℂ) = moebiusMap (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) z := by
  rw [sl2RealToAutofunction_apply]
  simpa [moebiusMap_def] using UpperHalfPlane.coe_specialLinearGroup_apply S z
/-- `sl2RealToAutofunction` is surjective onto $\mathrm{Aut}(\mathbb{C}_+)$. -/
theorem sl2RealToAutofunction_surjective : Function.Surjective sl2RealToAutofunction := by
  intro φ; obtain ⟨S, hS⟩ := φ.isAutofunction_extend.exists_sl2Real_eqOn
  refine ⟨S, Autofunction.ext fun z ↦ UpperHalfPlane.ext ?_⟩
  rw [coe_sl2RealToAutofunction_apply, ← hS z.1 z.im_pos, Endofunction.extend_coe,
    Autofunction.toEndofunction_apply]
/-- Every bundled `Autofunction` is realized by some $A \in \mathrm{GL}_+(2, \mathbb{R})$ and by
some $S \in \mathrm{SL}(2, \mathbb{R})$. -/
theorem exists_glPlusReal_and_sl2Real_of_autofunction (φ : Autofunction) : (∃ A ∈ GLPlusReal, ∀ z
    : ℍ, (φ z : ℂ) = moebiusMap (glRealToComplex A) z) ∧ (∃ S : SL(2, ℝ), sl2RealToAutofunction S
    = φ) := by
  obtain ⟨S, rfl⟩ := sl2RealToAutofunction_surjective φ
  exact ⟨⟨Matrix.SpecialLinearGroup.toGL S, by simp [mem_glPlusReal_iff],
    coe_sl2RealToAutofunction_apply S⟩, ⟨S, rfl⟩⟩
/-- Kernel of `sl2RealToAutofunction` in $\mathrm{SL}(2, \mathbb{R})$ is $\{1, -1\}$. -/
theorem mem_ker_sl2RealToAutofunction_iff {S : SL(2, ℝ)} : S ∈ sl2RealToAutofunction.ker ↔ S = 1 ∨
    S = -1 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfix : ∀ y : ℝ, 0 < y →
        -(S 1 0 * y ^ 2) - S 0 1 + (S 1 1 - S 0 0) * y * I = 0 := fun y hy ↦ by
      let z : ℍ := ⟨(y : ℂ) * I, by simpa using hy⟩
      have hz := congrArg UpperHalfPlane.coe (DFunLike.congr_fun h z)
      have hden : (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) 1 0 * (z : ℂ) +
          (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) 1 1 ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero S z
      rw [coe_sl2RealToAutofunction_apply, Autofunction.one_apply, moebiusMap_def,
        div_eq_iff hden] at hz
      simp only [glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, z] at hz
      linear_combination -hz - (S 1 0 : ℂ) * (y : ℂ) ^ 2 * I_sq
    have h1_im := congrArg Complex.im (hfix 1 one_pos)
    have h1_re := congrArg Complex.re (hfix 1 one_pos)
    have h2_re := congrArg Complex.re (hfix 2 two_pos)
    simp only [add_re, add_im, sub_re, sub_im, neg_re, neg_im, mul_re, mul_im, pow_two,
      ofReal_re, ofReal_im, I_re, I_im, zero_re, zero_im] at h1_im h1_re h2_re
    have hd : S 1 1 = S 0 0 := by linarith
    have hc : S 1 0 = 0 := by linarith
    have hb : S 0 1 = 0 := by linarith
    have hdet := S.det_coe; rw [Matrix.det_fin_two, hc, hb, hd, mul_zero, sub_zero, ← sq] at hdet
    rcases sq_eq_one_iff.mp hdet with ha | ha
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hc, hb, hd, ha]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hc, hb, hd, ha]
  · rintro (rfl | rfl)
    · exact map_one _
    · refine Autofunction.ext fun z ↦ ?_
      rw [sl2RealToAutofunction_apply, Autofunction.one_apply,
        ← Matrix.SpecialLinearGroup.mapGL_smul, Matrix.SpecialLinearGroup.mapGL_neg_one,
        UpperHalfPlane.neg_smul, one_smul]
/-- `sl2RealToAutofunction` has kernel $\{1, -1\} = \langle -1 \rangle$. -/
theorem ker_sl2RealToAutofunction_eq_zpowers : sl2RealToAutofunction.ker = Subgroup.zpowers (-1 :
    SL(2, ℝ)) ∧ (sl2RealToAutofunction.ker : Set SL(2, ℝ)) = {1, -1} := by
  refine ⟨le_antisymm (fun S hS ↦ ?_) (Subgroup.zpowers_le.mpr
      (mem_ker_sl2RealToAutofunction_iff.mpr (Or.inr rfl))),
    Set.ext fun _ ↦ mem_ker_sl2RealToAutofunction_iff⟩
  rcases mem_ker_sl2RealToAutofunction_iff.mp hS with rfl | rfl
  · exact ⟨0, zpow_zero _⟩
  · exact ⟨1, zpow_one _⟩
/-- Left scalar multiplication $(A \cdot \varphi)(z) = A.\varphi(z)$ of $\mathrm{SL}(2,
\mathbb{R})$ on $\mathrm{End}(\mathbb{C}_+)$. -/
instance instSMulSL2RealEndofunction : SMul SL(2, ℝ) Endofunction where
  smul A φ := (sl2RealToAutofunction A).toEndofunction * φ
@[simp] theorem sl2Real_smul_endofunction_apply (A : SL(2, ℝ)) (φ : Endofunction) (z : ℍ) : (A •
    φ) z = A • φ z := by
  change (instSMulSL2RealEndofunction.smul A φ) z = A • φ z; rw [instSMulSL2RealEndofunction]; simp
/-- Left action of $\mathrm{SL}(2, \mathbb{R})$ on $\mathrm{End}(\mathbb{C}_+)$. -/
instance instMulActionSL2RealEndofunction : MulAction SL(2, ℝ) Endofunction where
  one_smul φ := by ext z : 1; simp
  mul_smul A B φ := by ext z : 1; simp [mul_smul]
/-- Right action $(\varphi \cdot A)(z) = \varphi(A.z)$ on $\mathrm{End}(\mathbb{C}_+)$. -/
def sl2RightAction (φ : Endofunction) (A : SL(2, ℝ)) : Endofunction :=
  φ * (sl2RealToAutofunction A).toEndofunction
/-- Unfolding lemma for `sl2RightAction`. -/
theorem sl2RightAction_def (φ : Endofunction) (A : SL(2, ℝ)) :
    sl2RightAction φ A = φ * (sl2RealToAutofunction A).toEndofunction := by rw [sl2RightAction]
@[simp] theorem sl2RightAction_apply (φ : Endofunction) (A : SL(2, ℝ)) (z : ℍ) :
    sl2RightAction φ A z = φ (A • z) := by rw [sl2RightAction_def]; simp
@[simp] theorem sl2RightAction_one (φ : Endofunction) : sl2RightAction φ 1 = φ := by
  ext z : 1; simp
theorem sl2RightAction_mul (φ : Endofunction) (A B : SL(2, ℝ)) : sl2RightAction φ (A * B) =
    sl2RightAction (sl2RightAction φ A) B := by
  ext z : 1; simp [mul_smul]
/-- Associativity of left and right $\mathrm{SL}(2, \mathbb{R})$ actions. -/
theorem sl2Real_smul_sl2RightAction (A B : SL(2, ℝ)) (φ : Endofunction) :
    A • sl2RightAction φ B = sl2RightAction (A • φ) B := by ext z : 1; simp
/-- A matrix $M \in \mathrm{GL}(2, \mathbb{C})$ is an automatrix if its Möbius map has no pole on
$\mathbb{C}_+$ and defines an autofunction of $\mathbb{C}_+$. -/
def IsAutomatrix (M : GL (Fin 2) ℂ) : Prop :=
  IsAutofunction (moebiusMap M) ∧ ∀ z ∈ upperHalfPlaneSet, M 1 0 * z + M 1 1 ≠ 0
/-- Unfolding lemma for `IsAutomatrix`. -/
theorem isAutomatrix_def (M : GL (Fin 2) ℂ) : IsAutomatrix M ↔ IsAutofunction (moebiusMap M) ∧ ∀ z
    ∈ upperHalfPlaneSet, M 1 0 * z + M 1 1 ≠ 0 := by
  rw [IsAutomatrix]
/-- `IsAutomatrix M` iff `IsEndomatrix M` and `BijOn (moebiusMap M)` on $\mathbb{C}_+$. -/
theorem isAutomatrix_iff_isEndomatrix_and_bijOn {M : GL (Fin 2) ℂ} : IsAutomatrix M ↔ IsEndomatrix
    M ∧ BijOn (moebiusMap M) upperHalfPlaneSet upperHalfPlaneSet := by
  rw [isAutomatrix_def, isAutofunction_def, isEndomatrix_iff]
  refine ⟨fun ⟨⟨hendo, hbij⟩, hne⟩ ↦ ⟨fun z hz ↦
      ⟨hne z hz, (isEndofunction_def _ |>.mp hendo).2 hz⟩, hbij⟩,
    fun ⟨hM, hbij⟩ ↦ ⟨⟨(isEndomatrix_iff.mpr hM).isEndofunction_moebiusMap, hbij⟩,
      fun z hz ↦ (hM z hz).1⟩⟩
/-- `IsAutomatrix M` holds iff the projective action of $M$ on $\overline{\mathbb{C}}$ maps
$\mathbb{C}_+$ onto $\mathbb{C}_+$ as a subset of $\overline{\mathbb{C}}$. -/
theorem isAutomatrix_iff_image_upperHalfPlaneSet_eq {M : GL (Fin 2) ℂ} : IsAutomatrix M ↔ (M • ·)
    '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) = ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet
    := by
  rw [isAutomatrix_iff_isEndomatrix_and_bijOn, isEndomatrix_def]
  refine ⟨fun ⟨hM, hbij⟩ ↦ Subset.antisymm ?_ ?_, fun heq ↦ ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hM z hz
  · rintro _ ⟨w, hw, rfl⟩; obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩,
      smul_coe_eq_moebiusMap (isEndomatrix_iff.mp (isEndomatrix_def M |>.mpr hM) z hz).1⟩
  · have hM : IsEndomatrix M := isEndomatrix_def M |>.mpr fun z hz ↦
      heq ▸ mem_image_of_mem (M • ·) ⟨z, hz, rfl⟩
    refine ⟨hM, ⟨fun z hz ↦ (isEndomatrix_iff.mp hM z hz).2, fun z₁ hz₁ z₂ hz₂ h12 ↦ ?_,
      fun w hw ↦ ?_⟩⟩
    · have hsmul : M • (z₁ : OnePoint ℂ) = M • (z₂ : OnePoint ℂ) := by
        rw [smul_coe_eq_moebiusMap (isEndomatrix_iff.mp hM z₁ hz₁).1,
          smul_coe_eq_moebiusMap (isEndomatrix_iff.mp hM z₂ hz₂).1, h12]
      exact OnePoint.coe_injective (MulAction.injective M hsmul)
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := (heq.symm ▸ ⟨w, hw, rfl⟩ :
        (w : OnePoint ℂ) ∈ (M • ·) '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet))
      dsimp only at hzw
      rw [smul_coe_eq_moebiusMap (isEndomatrix_iff.mp hM z hz).1, OnePoint.coe_eq_coe] at hzw
      exact ⟨z, hz, hzw⟩
/-- Automatrices are closed under inversion and multiplication. -/
theorem IsAutomatrix.inv {M : GL (Fin 2) ℂ} (hM : IsAutomatrix M) : IsAutomatrix M⁻¹ := by
  rw [isAutomatrix_iff_image_upperHalfPlaneSet_eq] at hM ⊢; nth_rw 1 [← hM]; rw [← image_comp]; simp
theorem IsAutomatrix.mul {M₁ M₂ : GL (Fin 2) ℂ} (h₁ : IsAutomatrix M₁) (h₂ : IsAutomatrix M₂) :
    IsAutomatrix (M₁ * M₂) := by
  rw [isAutomatrix_iff_image_upperHalfPlaneSet_eq] at h₁ h₂ ⊢
  rw [show (fun x : OnePoint ℂ ↦ (M₁ * M₂) • x) = (M₁ • ·) ∘ (M₂ • ·) by
    ext x; exact mul_smul M₁ M₂ x, image_comp, h₂, h₁]
@[simp] theorem isAutomatrix_scalar_mul_iff (c : ℂˣ) (M : GL (Fin 2) ℂ) : IsAutomatrix
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * M) ↔ IsAutomatrix M := by
  simp only [isAutomatrix_iff_image_upperHalfPlaneSet_eq]
  congr! 2 with x; rw [mul_smul, TauCeti.scalar_smul_onePoint_eq_self]
theorem isAutomatrix_glRealToComplex_of_mem_glPlusReal {A : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal) :
    IsAutomatrix (glRealToComplex A) := by
  rw [isAutomatrix_iff_image_upperHalfPlaneSet_eq]
  have h1 := isEndomatrix_def _ |>.mp (isEndomatrix_glRealToComplex_iff.mpr hA)
  have h2 := isEndomatrix_def _ |>.mp (isEndomatrix_glRealToComplex_iff.mpr (GLPlusReal.inv_mem hA))
  refine Subset.antisymm (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact h1 z hz) ?_
  rintro _ ⟨w, hw, rfl⟩; obtain ⟨z, hz, hzw⟩ := h2 w hw
  exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, by dsimp only; rw [hzw, map_inv, smul_inv_smul]⟩
private lemma eq_scalar_of_smul_eq_on_upperHalfPlaneSet {g : GL (Fin 2) ℂ} (hg : ∀ z ∈
    upperHalfPlaneSet, g • (z : OnePoint ℂ) = (z : OnePoint ℂ)) : ∃ c : ℂˣ, g =
    Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  have hquad : ∀ z ∈ upperHalfPlaneSet,
      g 1 0 * z ^ 2 + (g 1 1 - g 0 0) * z - g 0 1 = 0 := fun z hz ↦ by
    have hgz := hg z hz
    have hne : g 1 0 * z + g 1 1 ≠ 0 := fun h0 ↦
      OnePoint.infty_ne_coe z ((OnePoint.smul_some_eq_infty_iff.mpr h0).symm.trans hgz)
    rw [smul_coe_eq_moebiusMap hne, OnePoint.coe_eq_coe, moebiusMap_def, div_eq_iff hne] at hgz
    linear_combination -hgz
  have e1 := hquad I (by simp [upperHalfPlaneSet])
  have e2 := hquad (2 * I) (by simp [upperHalfPlaneSet])
  have e3 := hquad (3 * I) (by simp [upperHalfPlaneSet])
  have hc0 : -2 * g 1 0 = 0 := by linear_combination e3 - 2 * e2 + e1 - 2 * g 1 0 * I_sq
  have hc : g 1 0 = 0 := (mul_eq_zero.mp hc0).resolve_left (by norm_num)
  rw [hc, zero_mul, zero_add] at e1 e2
  have hd0 : (g 1 1 - g 0 0) * I = 0 := by linear_combination e2 - e1
  have hd : g 1 1 = g 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_right I_ne_zero)
  have hb : g 0 1 = 0 := neg_eq_zero.mp (by rw [hd] at e1; simpa using e1)
  have ha_ne : g 0 0 ≠ 0 := fun ha ↦ g.det_ne_zero (by simp [Matrix.det_fin_two, ha, hb, hc, hd])
  refine ⟨Units.mk0 (g 0 0) ha_ne, Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hb, hc, hd]
/-- Complete characterization of automatrices in $\mathrm{GL}(2, \mathbb{C})$: $M$ is an
automatrix if and only if $M \in \mathbb{C}^\times \cdot \mathrm{GL}_+(2, \mathbb{R})$. -/
theorem isAutomatrix_iff_exists_scalar_glPlusReal {M : GL (Fin 2) ℂ} : IsAutomatrix M ↔ ∃ (c : ℂˣ)
    (A : GL (Fin 2) ℝ), A ∈ GLPlusReal ∧ M = Matrix.GeneralLinearGroup.scalar (Fin 2) c *
    glRealToComplex A := by
  refine ⟨fun hM ↦ ?_, fun ⟨c, A, hA, hMA⟩ ↦
    hMA ▸ (isAutomatrix_scalar_mul_iff c _).mpr (isAutomatrix_glRealToComplex_of_mem_glPlusReal hA)⟩
  obtain ⟨hauto, hne⟩ := isAutomatrix_def M |>.mp hM
  obtain ⟨A, hA, hMA⟩ := hauto.exists_glPlusReal_eqOn
  have hA_ne := (isAutomatrix_def _ |>.mp (isAutomatrix_glRealToComplex_of_mem_glPlusReal hA)).2
  let g : GL (Fin 2) ℂ := (glRealToComplex A)⁻¹ * M
  obtain ⟨c, hc⟩ := eq_scalar_of_smul_eq_on_upperHalfPlaneSet (g := g) fun z hz ↦ by
    dsimp only [g]; rw [mul_smul, smul_coe_eq_moebiusMap (hne z hz), hMA z hz,
      ← smul_coe_eq_moebiusMap (hA_ne z hz), inv_smul_smul]
  refine ⟨c, A, hA, ?_⟩
  calc
    M = glRealToComplex A * Matrix.GeneralLinearGroup.scalar (Fin 2) c := by simp [g, ← hc]
    _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * glRealToComplex A := by
      apply Units.ext; ext i j
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm]
/-- A matrix in $\mathrm{SL}(2, \mathbb{C})$ is an automatrix iff it lies in
$\mathrm{SL}(2, \mathbb{R})$. -/
theorem isAutomatrix_mapGL_iff {S : SL(2, ℂ)} : IsAutomatrix (Matrix.SpecialLinearGroup.mapGL ℂ S)
    ↔ S ∈ (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range := by
  refine ⟨fun hS ↦ ?_, fun ⟨S₀, hS₀⟩ ↦ hS₀ ▸ glRealToComplex_toGL S₀ ▸
    isAutomatrix_glRealToComplex_of_mem_glPlusReal (by simp [mem_glPlusReal_iff])⟩
  obtain ⟨hauto, hne⟩ := isAutomatrix_def _ |>.mp hS
  obtain ⟨S₀, hS₀⟩ := hauto.exists_sl2Real_eqOn
  have hS₀_ne := (isAutomatrix_def _ |>.mp (isAutomatrix_glRealToComplex_of_mem_glPlusReal
    (A := Matrix.SpecialLinearGroup.toGL S₀) (by simp [mem_glPlusReal_iff]))).2
  obtain ⟨c, hc⟩ := eq_scalar_of_smul_eq_on_upperHalfPlaneSet
    (g := (glRealToComplex (Matrix.SpecialLinearGroup.toGL S₀))⁻¹ *
      Matrix.SpecialLinearGroup.mapGL ℂ S) fun z hz ↦ by
      rw [mul_smul, smul_coe_eq_moebiusMap (hne z hz), hS₀ z hz,
        ← smul_coe_eq_moebiusMap (hS₀_ne z hz), inv_smul_smul]
  have heq : Matrix.SpecialLinearGroup.mapGL ℂ S = glRealToComplex
      (Matrix.SpecialLinearGroup.toGL S₀) * Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    rwa [inv_mul_eq_iff_eq_mul] at hc
  have hc2 : (c : ℂ) ^ 2 = 1 := by
    have hd := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).det) heq
    simpa [Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.det_diagonal, Fin.prod_univ_two, sq] using hd.symm
  rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
  · refine ⟨S₀, ?_⟩; ext i j
    have hij := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) i j) heq
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hc1] using hij.symm
  · refine ⟨-S₀, ?_⟩; ext i j
    have hij := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) i j) heq
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hc1] using hij.symm
/-- Counterexample to identifying automatrices in $\mathrm{GL}_+(2, \mathbb{C})$ with
$\mathrm{GL}_+(2, \mathbb{R})$: the imaginary scalar matrix $i I_2$ is an endomatrix and an
automatrix (inducing $z \mapsto z$), yet lies outside `glRealToComplex '' Set.univ`. -/
theorem automatrix_not_mem_glPlusReal_counterexample :
    let M : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 I I_ne_zero)
    IsEndomatrix M ∧ IsAutomatrix M ∧ (∀ z : ℂ, moebiusMap M z = z) ∧
      M ∉ glRealToComplex '' (Set.univ : Set (GL (Fin 2) ℝ)) := by
  intro M
  have hauto : IsAutomatrix M := by
    simpa [M] using (isAutomatrix_scalar_mul_iff (Units.mk0 I I_ne_zero) 1).mpr
      (by simpa using isAutomatrix_glRealToComplex_of_mem_glPlusReal GLPlusReal.one_mem)
  refine ⟨(isAutomatrix_iff_isEndomatrix_and_bijOn.mp hauto).1, hauto,
    fun z ↦ by simpa [M] using moebiusMap_scalar_mul (Units.mk0 I I_ne_zero) 1 z, ?_⟩
  rintro ⟨A, -, hAM⟩
  have h00 := congrArg (fun g : GL (Fin 2) ℂ ↦ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im) hAM
  simp [M, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h00

/-! ### Affine subgroup $\mathbb{R} \rtimes \mathbb{R}_+$, normalized endofunctions $K$, and
extreme points -/
private def affineSLMatrix (a : {r : ℝ // 0 < r}) (b : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![√a.1, b / √a.1], ![0, 1 / √a.1]], by
    rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr a.2)]⟩
/-- Real affine autofunction $z \mapsto a z + b$ ($a > 0$, $b \in \mathbb{R}$). -/
def affineAutofunction (a : {r : ℝ // 0 < r}) (b : ℝ) : Autofunction :=
  sl2RealToAutofunction (affineSLMatrix a b)
@[simp] theorem coe_affineAutofunction_apply (a : {r : ℝ // 0 < r}) (b : ℝ) (z : ℍ) :
    ((affineAutofunction a b z : ℍ) : ℂ) = (a.1 : ℂ) * z + b := by
  have h10 : affineSLMatrix a b 1 0 = 0 := rfl; have h00 : affineSLMatrix a b 0 0 = √a.1 := rfl
  have h01 : affineSLMatrix a b 0 1 = b / √a.1 := rfl
  rw [affineAutofunction, sl2RealToAutofunction_apply,
    UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero h10, h00, h01]
  have hmul : √a.1 * (b / √a.1) = b := mul_div_cancel₀ b (Real.sqrt_ne_zero'.mpr a.2)
  have hsq : √a.1 ^ 2 = a.1 := Real.sq_sqrt a.2.le
  rw [← Complex.ofReal_mul, hmul, ← Complex.ofReal_pow, hsq]
/-- Semidirect product law $(\mathbb{R} \rtimes \mathbb{R}_+)$ for affine autofunctions. -/
theorem affineAutofunction_mul (a₁ a₂ : {r : ℝ // 0 < r}) (b₁ b₂ : ℝ) : affineAutofunction a₁ b₁ *
    affineAutofunction a₂ b₂ = affineAutofunction (a₁ * a₂) (a₁.1 * b₂ + b₁) := by
  ext z : 1; apply UpperHalfPlane.ext; simp [Autofunction.mul_apply, coe_affineAutofunction_apply]
  ring
/-- Subgroup of $\mathrm{Aut}(\mathbb{C}_+)$ formed by upper-triangular matrices in
$\mathrm{SL}(2, \mathbb{R})$, consisting of real affine transformations $z \mapsto az + b$ ($a >
0$, $b \in \mathbb{R}$). -/
def AffineAutofunctionSubgroup : Subgroup Autofunction :=
  (TauCeti.SL2Borel ℝ).map sl2RealToAutofunction
/-- Membership in `AffineAutofunctionSubgroup` iff equal to `affineAutofunction a b`. -/
theorem mem_affineAutofunctionSubgroup_iff {φ : Autofunction} : φ ∈ AffineAutofunctionSubgroup ↔ ∃
    (a : {r : ℝ // 0 < r}) (b : ℝ), φ = affineAutofunction a b := by
  rw [AffineAutofunctionSubgroup, Subgroup.mem_map]
  refine ⟨fun ⟨S, hS, hSφ⟩ ↦ ?_, fun ⟨a, b, hφ⟩ ↦
    hφ ▸ ⟨affineSLMatrix a b, TauCeti.SL2Borel.mem_iff.mpr rfl, by rw [affineAutofunction]⟩⟩
  subst hSφ; have h10 : S 1 0 = 0 := TauCeti.SL2Borel.mem_iff.mp hS
  have h00_ne : S 0 0 ≠ 0 := fun h0 ↦ by
    have hd := S.det_coe; rw [Matrix.det_fin_two, h10, h0] at hd; simp at hd
  refine ⟨⟨S 0 0 ^ 2, sq_pos_of_ne_zero h00_ne⟩, S 0 0 * S 0 1, ?_⟩
  ext z : 1; apply UpperHalfPlane.ext
  rw [sl2RealToAutofunction_apply, UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero h10,
    coe_affineAutofunction_apply]; push_cast; ring
theorem affineAutofunction_injective : Function.Injective (fun p : {r : ℝ // 0 < r} × ℝ ↦
    affineAutofunction p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hI := congrArg UpperHalfPlane.coe (DFunLike.congr_fun h ⟨I, by simp⟩)
  simp only [coe_affineAutofunction_apply] at hI
  have ha : a₁.1 = a₂.1 := by simpa using congrArg Complex.im hI
  have hb : b₁ = b₂ := by simpa [ha] using congrArg Complex.re hI
  ext; exacts [ha, hb]
/-- `AffineAutofunctionSubgroup` acts freely and transitively on $\mathbb{H}$. -/
theorem existsUnique_affineAutofunctionSubgroup_apply_eq (z w : ℍ) : ∃! g :
    AffineAutofunctionSubgroup, g.1 z = w := by
  let a : {r : ℝ // 0 < r} := ⟨w.im / z.im, div_pos w.im_pos z.im_pos⟩
  let b : ℝ := w.re - a.1 * z.re
  refine ⟨⟨affineAutofunction a b, mem_affineAutofunctionSubgroup_iff.mpr ⟨a, b, rfl⟩⟩, ?_,
    fun ⟨φ, hφ⟩ hφz ↦ Subtype.ext ?_⟩
  · apply UpperHalfPlane.ext; rw [coe_affineAutofunction_apply]
    refine Complex.ext (by simp [b]) ?_
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im, a]
    exact div_mul_cancel₀ w.im z.im_ne_zero
  · obtain ⟨a', b', rfl⟩ := mem_affineAutofunctionSubgroup_iff.mp hφ
    have hzw := congrArg UpperHalfPlane.coe hφz; rw [coe_affineAutofunction_apply] at hzw
    have ha' : a' = a := Subtype.ext <| (eq_div_iff z.im_ne_zero).mpr <| by
      simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        UpperHalfPlane.coe_im] using congrArg Complex.im hzw
    have hb' : b' = b := by
      have hre := congrArg Complex.re hzw
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        UpperHalfPlane.coe_re] at hre
      rw [ha'] at hre; dsimp only [b]; linarith
    subst ha'; subst hb'; rfl
/-- Left scalar multiplication of `AffineAutofunctionSubgroup` on $\mathrm{End}(\mathbb{C}_+)$. -/
instance instSMulAffineSubgroupEndofunction : SMul AffineAutofunctionSubgroup Endofunction where
  smul g φ := g.1.toEndofunction * φ
@[simp] theorem affineSubgroup_smul_endofunction_apply (g : AffineAutofunctionSubgroup) (φ :
    Endofunction) (z : ℍ) : (g • φ) z = g.1 (φ z) := by
  change (instSMulAffineSubgroupEndofunction.smul g φ) z = g.1 (φ z)
  rw [instSMulAffineSubgroupEndofunction]; simp
/-- Left action of `AffineAutofunctionSubgroup` on $\mathrm{End}(\mathbb{C}_+)$. -/
instance instMulActionAffineSubgroupEndofunction : MulAction AffineAutofunctionSubgroup
    Endofunction where
  one_smul φ := by ext z : 1; simp
  mul_smul g₁ g₂ φ := by ext z : 1; simp
/-- Set $K = \{\varphi \in \mathrm{End}(\mathbb{C}_+) \mid \varphi(i) = i\}$ of normalized
endofunctions. -/
def normalizedEndofunctions : Set Endofunction :=
  {φ : Endofunction | φ ⟨I, by simp⟩ = ⟨I, by simp⟩}
/-- Unfolding lemma for `normalizedEndofunctions`. -/
theorem mem_normalizedEndofunctions_iff {φ : Endofunction} : φ ∈ normalizedEndofunctions ↔ φ ⟨I,
    by simp⟩ = ⟨I, by simp⟩ := by
  rw [normalizedEndofunctions]; rfl
/-- Every left `AffineAutofunctionSubgroup`-orbit on $\mathrm{End}(\mathbb{C}_+)$ contains a
unique representative in `normalizedEndofunctions`. -/
theorem existsUnique_affineOrbit_mem_normalizedEndofunctions (φ : Endofunction) : (∃! g :
    AffineAutofunctionSubgroup, g • φ ∈ normalizedEndofunctions) ∧ (∃! ψ : Endofunction, ψ ∈
    normalizedEndofunctions ∧ ∃ g : AffineAutofunctionSubgroup, ψ = g • φ) := by
  have hg_uniq : ∃! g : AffineAutofunctionSubgroup, g • φ ∈ normalizedEndofunctions := by
    simpa [mem_normalizedEndofunctions_iff] using
      existsUnique_affineAutofunctionSubgroup_apply_eq (φ ⟨I, by simp⟩) ⟨I, by simp⟩
  obtain ⟨g₀, hg₀, huniq⟩ := hg_uniq
  exact ⟨⟨g₀, hg₀, huniq⟩, g₀ • φ, ⟨hg₀, ⟨g₀, rfl⟩⟩,
    fun ψ ⟨hψ, ⟨g, hgψ⟩⟩ ↦ by subst hgψ; rw [huniq g hψ]⟩
/-- Convexity of normalized endofunctions on $\mathbb{C}_+$ (zero outside $\mathbb{C}_+$). -/
theorem convex_normalizedEndofunction_set : Convex ℝ {φ : ℂ → ℂ | IsEndofunction φ ∧ φ I = I ∧ ∀ z
    ∉ upperHalfPlaneSet, φ z = 0} := by
  rintro φ₁ ⟨hφ₁, hI₁, h0₁⟩ φ₂ ⟨hφ₂, hI₂, h0₂⟩ a b ha hb hab
  refine ⟨isEndofunction_iff.mpr ⟨((isEndofunction_iff.mp hφ₁).1.const_smul (a : ℂ)).add
      ((isEndofunction_iff.mp hφ₂).1.const_smul (b : ℂ)), fun z hz ↦ ?_⟩,
    by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hI₁, hI₂, ← add_smul, hab, one_smul],
    fun z hz ↦ by simp [h0₁ z hz, h0₂ z hz]⟩
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_im, mul_im, ofReal_re,
    ofReal_im, zero_mul, add_zero]
  have him₁ := (isEndofunction_iff.mp hφ₁).2 z hz; have him₂ := (isEndofunction_iff.mp hφ₂).2 z hz
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos him₁) (mul_nonneg hb him₂.le)
private lemma eq_dirac_of_measure_compl_eq_zero {μ : Measure (OnePoint ℝ)} [IsProbabilityMeasure
    μ] {s : OnePoint ℝ} (hcompl : μ {s}ᶜ = 0) : μ = Measure.dirac s := by
  have hs_one : μ {s} = 1 := by
    have hsum := measure_add_measure_compl (measurableSet_singleton s) (μ := μ)
    rwa [hcompl, add_zero, measure_univ] at hsum
  refine Measure.ext fun E hE ↦ ?_
  have hμE : μ E = μ (E ∩ {s}) := by
    conv_lhs => rw [← inter_union_compl E {s}]
    rw [measure_union ((disjoint_compl_right.inter_left' E).inter_right' E)
      (hE.inter (measurableSet_singleton s).compl),
      measure_mono_null inter_subset_right hcompl, add_zero]
  rw [hμE, Measure.dirac_apply' s hE]
  by_cases hmem : s ∈ E
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hmem), hs_one, Set.indicator_of_mem hmem,
      Pi.one_apply]
  · rw [inter_singleton_eq_empty.mpr hmem, measure_empty, Set.indicator_of_notMem hmem]
private lemma eq_dirac_of_zero_or_one_of_isProbabilityMeasure {μ : Measure (OnePoint ℝ)}
    [IsProbabilityMeasure μ] (h01 : ∀ E : Set (OnePoint ℝ), MeasurableSet E → μ E = 0 ∨ μ E = 1) :
    ∃ s : OnePoint ℝ, μ = Measure.dirac s := by
  let e := onePointRealHomeomorphCircle
  have hexists : ∃ s₀ : OnePoint ℝ, ∀ r : ℝ, 0 < r → μ (e ⁻¹' ball (e s₀) r) = 1 := by
    by_contra hno; push Not at hno
    choose r hr_pos hr_ne using fun s ↦ hno s
    have hzero : ∀ s : OnePoint ℝ, μ (e ⁻¹' ball (e s) (r s)) = 0 := fun s ↦
      (h01 _ (isOpen_ball.preimage e.continuous).measurableSet).resolve_right (hr_ne s)
    obtain ⟨t, hcov⟩ := isCompact_univ.elim_finite_subcover
      (fun s : OnePoint ℝ ↦ e ⁻¹' ball (e s) (r s))
      (fun s ↦ isOpen_ball.preimage e.continuous)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hr_pos x)⟩)
    have hle : μ univ ≤ ∑ s ∈ t, μ (e ⁻¹' ball (e s) (r s)) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le t _)
    simp only [hzero, Finset.sum_const_zero, nonpos_iff_eq_zero, measure_univ] at hle
    exact one_ne_zero hle
  obtain ⟨s₀, hs₀⟩ := hexists
  let U : ℕ → Set (OnePoint ℝ) := fun n ↦ e ⁻¹' ball (e s₀) ((n + 1 : ℝ)⁻¹)
  have hU_inter : (⋂ n : ℕ, U n) = {s₀} := by
    ext x; simp only [mem_iInter, U, mem_preimage, mem_ball, mem_singleton_iff]
    refine ⟨fun hx ↦ e.injective (dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)),
      fun h ↦ by subst h; intro n; rw [dist_self]; positivity⟩
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      fun n ↦ (hx n).le
  have hU_anti : Antitone U := fun m n hmn x hx ↦ mem_ball.mpr ((mem_ball.mp hx).trans_le
    (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)))
  have hs₀_one : μ {s₀} = 1 := by
    rw [← hU_inter, hU_anti.directed_ge.measure_iInter
      (fun _ ↦ (isOpen_ball.preimage e.continuous).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩]
    have hUn : ∀ n, μ (U n) = 1 := fun n ↦ hs₀ _ (by positivity); rw [iInf_congr hUn, iInf_const]
  exact ⟨s₀, eq_dirac_of_measure_compl_eq_zero ((ENNReal.add_right_inj ENNReal.one_ne_top).mp <| by
    have hsum := measure_add_measure_compl (measurableSet_singleton s₀) (μ := μ)
    rw [hs₀_one, measure_univ] at hsum; simpa using hsum)⟩
/-- The extreme points of the convex set $K$ of normalized endofunctions ($\varphi(i) = i$,
extended by $0$ outside $\mathbb{C}_+$) are precisely the atomic endofunctions $\phi_s$ ($s \in
\overline{\mathbb{R}}$). -/
theorem extremePoints_normalizedEndofunction_set : Set.extremePoints ℝ {φ : ℂ → ℂ | IsEndofunction
    φ ∧ φ I = I ∧ ∀ z ∉ upperHalfPlaneSet, φ z = 0} = {φ | ∃ s : OnePoint ℝ, ∀ z, φ z = if z ∈
    upperHalfPlaneSet then atomicKernel s z else 0} := by
  classical
  let K₀ : Set (ℂ → ℂ) :=
    {φ : ℂ → ℂ | IsEndofunction φ ∧ φ I = I ∧ ∀ z ∉ upperHalfPlaneSet, φ z = 0}
  let cut : Measure (OnePoint ℝ) → (ℂ → ℂ) := fun μ z ↦
    if z ∈ upperHalfPlaneSet then nevanlinnaIntegral 0 μ z else 0
  have hcut_mem : ∀ μ : Measure (OnePoint ℝ), IsProbabilityMeasure μ → cut μ ∈ K₀ :=
    fun μ hprob ↦ by
      let _ := hprob
      have hne : μ ≠ 0 := fun h0 ↦ by simpa [h0] using measure_univ (μ := μ)
      obtain ⟨hdiff₀, hmaps₀⟩ :=
        isEndofunction_def _ |>.mp (isEndofunction_nevanlinnaIntegral_iff.mpr hne)
      refine ⟨isEndofunction_def _ |>.mpr
        ⟨hdiff₀.congr fun z hz ↦ ite_eq_left hz,
          fun z hz ↦ by simpa only [cut, ite_eq_left hz] using hmaps₀ hz⟩,
        by simp [cut, upperHalfPlaneSet, nevanlinnaIntegral_I], fun z hz ↦ ite_eq_right hz⟩
  have hcut_rep : ∀ μ : Measure (OnePoint ℝ), [IsFiniteMeasure μ] →
      representingMeasure (cut μ) = μ := fun μ _ ↦
    eq_representingMeasure_of_eq (α := 0) fun z hz ↦
      (ite_eq_left hz : cut μ z = nevanlinnaIntegral 0 μ z)
  have hmem_to_prob : ∀ {φ : ℂ → ℂ}, φ ∈ K₀ →
      IsProbabilityMeasure (representingMeasure φ) ∧ φ = cut (representingMeasure φ) := by
    rintro φ ⟨hφ, hI, h0⟩
    obtain ⟨hdiff, him⟩ := isEndofunction_iff.mp hφ
    have hspec : ∀ z ∈ upperHalfPlaneSet,
        φ z = nevanlinnaIntegral 0 (representingMeasure φ) z := fun z hz ↦ by
      simpa [hI] using representingMeasure_spec hdiff (fun w hw ↦ (him w hw).le) hz
    have huniv_real : (representingMeasure φ).real univ = 1 := by
      have hI_eq := congrArg Complex.im (hspec I (by simp [upperHalfPlaneSet]))
      rw [hI, I_im, nevanlinnaIntegral_I_im] at hI_eq; exact hI_eq.symm
    refine ⟨⟨by rw [← ofReal_measureReal (measure_ne_top _ _), huniv_real, ENNReal.ofReal_one]⟩,
      funext fun z ↦ ?_⟩
    by_cases hz : z ∈ upperHalfPlaneSet
    · dsimp only [cut]; rw [hspec z hz, ite_eq_left hz]
    · dsimp only [cut]; rw [h0 z hz, ite_eq_right hz]
  have hcut_comb : ∀ (μ₁ μ₂ : Measure (OnePoint ℝ)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
      {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      cut (a.toNNReal • μ₁ + b.toNNReal • μ₂) = a • cut μ₁ + b • cut μ₂ := by
    intro μ₁ μ₂ _ _ a b ha hb; ext z
    by_cases hz : z ∈ upperHalfPlaneSet
    · have hcont := continuous_atomicKernel_left (ne_of_gt hz)
      have hint₁ : Integrable (fun s ↦ atomicKernel s z) (a.toNNReal • μ₁) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint₂ : Integrable (fun s ↦ atomicKernel s z) (b.toNNReal • μ₂) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [cut, ite_eq_left hz, Pi.add_apply, Pi.smul_apply, nevanlinnaIntegral_def,
        ofReal_zero, zero_add, integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
        NNReal.smul_def, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb]
    · simp only [cut, ite_eq_right hz, Pi.add_apply, Pi.smul_apply, smul_zero, add_zero]
  ext φ; rw [Set.extremePoints]
  refine ⟨fun ⟨hφK, hext⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨hprob, hφ_eq⟩ := hmem_to_prob hφK
    let μ := representingMeasure φ; let _ : IsProbabilityMeasure μ := hprob
    by_cases h01 : ∀ E : Set (OnePoint ℝ), MeasurableSet E → μ E = 0 ∨ μ E = 1
    · obtain ⟨s, hs_dirac⟩ := eq_dirac_of_zero_or_one_of_isProbabilityMeasure h01
      refine ⟨s, fun z ↦ ?_⟩
      rw [hφ_eq]; change cut μ z = _; rw [hs_dirac]; dsimp only [cut]
      by_cases hz : z ∈ upperHalfPlaneSet
      · rw [ite_eq_left hz, ite_eq_left hz, nevanlinnaIntegral_def]; simp
      · rw [ite_eq_right hz, ite_eq_right hz]
    · exfalso; push Not at h01
      obtain ⟨E, hE, hE0, hE1⟩ := h01
      have hE_lt : μ E < 1 :=
        lt_of_le_of_ne ((measure_mono (subset_univ E)).trans_eq measure_univ) hE1
      have hEc0 : μ Eᶜ ≠ 0 := fun hc0 ↦ hE1 <| by
        have hsum := measure_add_measure_compl hE (μ := μ)
        rwa [hc0, add_zero, measure_univ] at hsum
      have hE_top : μ E ≠ ⊤ := measure_ne_top μ E; have hEc_top : μ Eᶜ ≠ ⊤ := measure_ne_top μ Eᶜ
      let μ₁ : Measure (OnePoint ℝ) := (μ E)⁻¹ • μ.restrict E
      let μ₂ : Measure (OnePoint ℝ) := (μ Eᶜ)⁻¹ • μ.restrict Eᶜ
      have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, ENNReal.inv_mul_cancel hE0 hE_top]⟩
      have hprob₂ : IsProbabilityMeasure μ₂ := ⟨by simp [μ₂, ENNReal.inv_mul_cancel hEc0 hEc_top]⟩
      let _ := hprob₁; let _ := hprob₂; let t : ℝ := (μ E).toReal
      have ht_pos : 0 < t := ENNReal.toReal_pos hE0 hE_top
      have ht_lt : t < 1 := (ENNReal.toReal_lt_toReal hE_top ENNReal.one_ne_top).mpr hE_lt
      have hμ_comb : t.toNNReal • μ₁ + (1 - t).toNNReal • μ₂ = μ := by
        have h1t : ((1 - t).toNNReal : ENNReal) = μ Eᶜ := by
          change ENNReal.ofReal (1 - t) = μ Eᶜ
          rw [ENNReal.ofReal_sub 1 ht_pos.le, ENNReal.ofReal_one, ENNReal.ofReal_toReal hE_top]
          have hsum := measure_add_measure_compl hE (μ := μ); rw [measure_univ, add_comm] at hsum
          exact ENNReal.sub_eq_of_eq_add hE_top hsum.symm
        have ht_coe : (t.toNNReal : ENNReal) = μ E := by
          change ENNReal.ofReal t = μ E; exact ENNReal.ofReal_toReal hE_top
        refine (Measure.ext fun A _ ↦ ?_).trans (Measure.restrict_add_restrict_compl hE)
        simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, ht_coe, h1t, μ₁, μ₂,
          ← mul_assoc, ENNReal.mul_inv_cancel hE0 hE_top, ENNReal.mul_inv_cancel hEc0 hEc_top,
          one_mul]
      have heq₁ : cut μ₁ = φ := hext (hcut_mem μ₁ hprob₁) (hcut_mem μ₂ hprob₂)
        ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt, by ring,
          (hcut_comb μ₁ μ₂ ht_pos.le (sub_pos.mpr ht_lt).le).symm.trans
            (by rw [hμ_comb]; exact hφ_eq.symm)⟩
      have hμ₁_eq : μ₁ = μ := by
        have := congrArg representingMeasure heq₁; rwa [hcut_rep μ₁] at this
      have hE_eval : μ₁ E = 1 := by
        simp [μ₁, Measure.restrict_apply hE, ENNReal.inv_mul_cancel hE0 hE_top]
      exact hE1 (hμ₁_eq ▸ hE_eval)
  · have hφ_cut : φ = cut (Measure.dirac s) := by
      ext z; rw [hs z]; dsimp only [cut]
      by_cases hz : z ∈ upperHalfPlaneSet
      · rw [ite_eq_left hz, ite_eq_left hz, nevanlinnaIntegral_def]; simp
      · rw [ite_eq_right hz, ite_eq_right hz]
    rw [hφ_cut]
    refine ⟨hcut_mem (Measure.dirac s) inferInstance, fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, _, hcomb⟩ := hseg; obtain ⟨hprob₁, hφ₁_eq⟩ := hmem_to_prob hφ₁
    obtain ⟨hprob₂, hφ₂_eq⟩ := hmem_to_prob hφ₂
    let μ₁ := representingMeasure φ₁; let μ₂ := representingMeasure φ₂
    let _ := hprob₁; let _ := hprob₂; rw [hφ₁_eq, hφ₂_eq, ← hcut_comb μ₁ μ₂ ha.le hb.le] at hcomb
    have hmeas_eq := congrArg representingMeasure hcomb; rw [hcut_rep, hcut_rep] at hmeas_eq
    have hcompl : (a.toNNReal • μ₁ + b.toNNReal • μ₂) {s}ᶜ = 0 := by
      rw [hmeas_eq, Measure.dirac_apply' s (measurableSet_singleton s).compl]; simp
    have ha_ne : (a.toNNReal : ENNReal) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr ha).ne'
    simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at hcompl
    rw [hφ₁_eq, show representingMeasure φ₁ = Measure.dirac s from
      eq_dirac_of_measure_compl_eq_zero (hcompl.1.resolve_left ha_ne)]
/-- An autofunction $\varphi \in \mathrm{Aut}(\mathbb{C}_+)$ is atomic ($\varphi = \phi_s$ for
some $s \in \overline{\mathbb{R}}$) if and only if $\varphi(i) = i$. -/
theorem exists_eq_atomicAutofunction_iff {φ : Autofunction} : (∃ s : OnePoint ℝ, φ =
    atomicAutofunction s) ↔ φ ⟨I, by simp⟩ = ⟨I, by simp⟩ := by
  refine ⟨fun ⟨s, hs⟩ ↦ by subst hs; exact UpperHalfPlane.ext (by simp), fun hI ↦ ?_⟩
  obtain ⟨S, rfl⟩ := sl2RealToAutofunction_surjective φ
  have hI_coe := congrArg UpperHalfPlane.coe hI
  have hden : (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) 1 0 * I +
      (glRealToComplex (Matrix.SpecialLinearGroup.toGL S)) 1 1 ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero S ⟨I, by simp⟩
  rw [coe_sl2RealToAutofunction_apply, moebiusMap_def, div_eq_iff hden] at hI_coe
  simp only [glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hI_coe
  have hre := congrArg Complex.re hI_coe; have him := congrArg Complex.im hI_coe
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
    zero_mul, sub_zero, zero_sub, add_zero] at hre him
  have hc : S 1 0 = -S 0 1 := by linarith
  have hd : S 1 1 = S 0 0 := by linarith
  by_cases hb : S 0 1 = 0
  · refine ⟨∞, Autofunction.ext fun z ↦ UpperHalfPlane.ext ?_⟩
    have hdet := S.det_coe
    rw [Matrix.det_fin_two, hc, hd, hb, neg_zero, mul_zero, sub_zero] at hdet
    have ha_ne : (S 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet
    rw [coe_sl2RealToAutofunction_apply, coe_atomicAutofunction_apply, atomicKernel_infty,
      moebiusMap_def]
    simp only [glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hc, hd, hb,
      neg_zero, ofReal_zero, add_zero, zero_mul, zero_add]
    exact mul_div_cancel_left₀ (z : ℂ) ha_ne
  · refine ⟨((S 0 0 / S 0 1 : ℝ) : OnePoint ℝ), Autofunction.ext fun z ↦ UpperHalfPlane.ext ?_⟩
    have hbC : (S 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    rw [coe_sl2RealToAutofunction_apply, coe_atomicAutofunction_apply, atomicKernel_coe,
      moebiusMap_def]
    simp only [glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hc, hd,
      ofReal_neg, ofReal_div]
    have hsz : ((S 0 0 : ℂ) / S 0 1) - (z : ℂ) ≠ 0 := fun h0 ↦ z.im_ne_zero <| by
      have him_z := congrArg Complex.im h0
      have : ((S 0 0 : ℂ) / S 0 1).im = 0 := by exact_mod_cast Complex.ofReal_im (S 0 0 / S 0 1)
      simpa [this] using him_z
    have hden' : -(S 0 1 : ℂ) * z + S 0 0 ≠ 0 := fun h0 ↦ hsz <| by
      field_simp [hbC]; linear_combination h0
    field_simp [hbC, hsz, hden']; ring

/-! ### Transformation of boundary representing measures (Theorem 2.1 and Remark 1) -/
/-- Boundary weight $w_A(t)$ on $\overline{\mathbb{R}}$ for $A \in \mathrm{GL}(2, \mathbb{R})$,
given by $\frac{(a t + b)^2 + (c t + d)^2}{(\det A)(1 + t^2)}$ for $t \in \mathbb{R}$ and
$\frac{a^2 + c^2}{\det A}$ at $t = \infty$. -/
def realMoebiusWeight (A : GL (Fin 2) ℝ) (t : OnePoint ℝ) : ℝ :=
  OnePoint.rec
    ((A 0 0 ^ 2 + A 1 0 ^ 2) / (A : Matrix (Fin 2) (Fin 2) ℝ).det)
    (fun x : ℝ ↦ ((A 0 0 * x + A 0 1) ^ 2 + (A 1 0 * x + A 1 1) ^ 2) /
      ((A : Matrix (Fin 2) (Fin 2) ℝ).det * (1 + x ^ 2)))
    t
/-- Unfolding lemma for `realMoebiusWeight`. -/
theorem realMoebiusWeight_def (A : GL (Fin 2) ℝ) (t : OnePoint ℝ) : realMoebiusWeight A t =
    OnePoint.rec ((A 0 0 ^ 2 + A 1 0 ^ 2) / (A : Matrix (Fin 2) (Fin 2) ℝ).det) (fun x : ℝ ↦
      ((A 0 0 * x + A 0 1) ^ 2 + (A 1 0 * x + A 1 1) ^ 2) /
        ((A : Matrix (Fin 2) (Fin 2) ℝ).det * (1 + x ^ 2))) t := by rw [realMoebiusWeight]
@[simp] theorem realMoebiusWeight_infty (A : GL (Fin 2) ℝ) : realMoebiusWeight A ∞ = (A 0 0 ^ 2 +
    A 1 0 ^ 2) / (A : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [realMoebiusWeight_def]; rfl
@[simp] theorem realMoebiusWeight_coe (A : GL (Fin 2) ℝ) (x : ℝ) : realMoebiusWeight A (x :
    OnePoint ℝ) = ((A 0 0 * x + A 0 1) ^ 2 + (A 1 0 * x + A 1 1) ^ 2) / ((A : Matrix (Fin 2) (Fin
    2) ℝ).det * (1 + x ^ 2)) := by
  rw [realMoebiusWeight_def]; rfl
/-- Away from $ct + d = 0$, `realMoebiusWeight A t` equals the source expression $\frac{1 +
(A.t)^2}{1 + t^2} \frac{(ct + d)^2}{ad - bc}$. -/
theorem realMoebiusWeight_coe_eq_of_denom_ne_zero (A : GL (Fin 2) ℝ) {t : ℝ} (ht : A 1 0 * t + A 1
    1 ≠ 0) : realMoebiusWeight A (t : OnePoint ℝ) = (1 + ((A 0 0 * t + A 0 1) / (A 1 0 * t + A 1
    1)) ^ 2) / (1 + t ^ 2) * ((A 1 0 * t + A 1 1) ^ 2 / (A : Matrix (Fin 2) (Fin 2) ℝ).det) := by
  have hdet := A.det_ne_zero
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have hsq : 1 + ((A 0 0 * t + A 0 1) / (A 1 0 * t + A 1 1)) ^ 2 =
      ((A 1 0 * t + A 1 1) ^ 2 + (A 0 0 * t + A 0 1) ^ 2) / (A 1 0 * t + A 1 1) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 ht), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
    ring
  rw [realMoebiusWeight_coe, hsq, div_div, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hdet h1t)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht) h1t) hdet)]; ring
@[simp] theorem realMoebiusWeight_one (t : OnePoint ℝ) : realMoebiusWeight 1 t = 1 := by
  induction t using OnePoint.rec with
  | infty => simp
  | coe x =>
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    rw [realMoebiusWeight_coe]; simp [add_comm (x ^ 2) 1, div_self hx]
private lemma glReal_inv_smul_eq (A : GL (Fin 2) ℝ) (s : OnePoint ℝ) : ∃ hadj : A 1 1 * A 0 0 - -A
    0 1 * -A 1 0 ≠ 0, A⁻¹ • s = mkGL2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) hadj • s := by
  have hd : (A : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := A.det_ne_zero
  have hadj : A 1 1 * A 0 0 - -A 0 1 * -A 1 0 ≠ 0 := by
    rw [Matrix.det_fin_two] at hd; intro h0; apply hd; linarith
  refine ⟨hadj, ?_⟩
  have heq : A⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 _ hd)⁻¹ *
      mkGL2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) hadj := by
    apply inv_eq_of_mul_eq_one_left; apply Units.ext; ext i j
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (A : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply, mkGL2_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0,
        Units.val_one, Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;>
      field_simp <;> linarith
  rw [heq, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]
private lemma glReal_inv_smul_infty (A : GL (Fin 2) ℝ) : A⁻¹ • (∞ : OnePoint ℝ) = if A 1 0 = 0
    then ∞ else ((-A 1 1 / A 1 0 : ℝ) : OnePoint ℝ) := by
  obtain ⟨hadj, h⟩ := glReal_inv_smul_eq A ∞
  rw [h, OnePoint.smul_infty_eq_ite]; simp [mkGL2_val, div_neg, neg_div]
private lemma glReal_inv_smul_coe (A : GL (Fin 2) ℝ) (x : ℝ) : A⁻¹ • (x : OnePoint ℝ) = if A 0 0 -
    A 1 0 * x = 0 then ∞ else (((A 1 1 * x - A 0 1) / (A 0 0 - A 1 0 * x) : ℝ) : OnePoint ℝ) := by
  obtain ⟨hadj, h⟩ := glReal_inv_smul_eq A x; rw [h, OnePoint.smul_some_eq_ite]
  simp only [mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (if -A 1 0 * x + A 0 0 = 0 then (∞ : OnePoint ℝ)
    else (((A 1 1 * x + -A 0 1) / (-A 1 0 * x + A 0 0) : ℝ) : OnePoint ℝ)) = _
  by_cases h1 : -A 1 0 * x + A 0 0 = 0
  · have h2 : A 0 0 - A 1 0 * x = 0 := by linarith
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : A 0 0 - A 1 0 * x ≠ 0 := fun h0 ↦ h1 (by linarith)
    rw [ite_eq_right h1, ite_eq_right h2]; congr 1; congr 1; ring
private lemma exists_infty_moebiusMap (A : GL (Fin 2) ℝ) : ∃ α : ℝ, ∀ z ∈ upperHalfPlaneSet,
    moebiusMap (glRealToComplex A) z = (α : ℂ) + (realMoebiusWeight A (A⁻¹ • ∞) : ℂ) *
    atomicKernel (A⁻¹ • ∞) z := by
  have hden : ∀ z ∈ upperHalfPlaneSet, (A 1 0 : ℂ) * z + (A 1 1 : ℂ) ≠ 0 := fun z hz ↦ by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero_of_im A (ne_of_gt hz)
  have hdet_eq : (A : Matrix (Fin 2) (Fin 2) ℝ).det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
    Matrix.det_fin_two _
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := hdet_eq ▸ A.det_ne_zero
  rw [glReal_inv_smul_infty]; set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  by_cases hc : c = 0
  · have had : a * d ≠ 0 := by simpa [hc] using hdet
    have hadC : (a : ℂ) * d ≠ 0 := by exact_mod_cast had
    have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul had)
    refine ⟨b / d, fun z _ ↦ ?_⟩
    rw [ite_eq_left hc, atomicKernel_infty, realMoebiusWeight_infty, hdet_eq, moebiusMap_def]
    simp only [glRealToComplex_apply]
    change ((a : ℂ) * z + b) / ((c : ℂ) * z + d) =
      ((b / d : ℝ) : ℂ) + (((a ^ 2 + c ^ 2) / (a * d - b * c) : ℝ) : ℂ) * z
    rw [hc]; push_cast
    rw [zero_mul, zero_add, zero_pow two_ne_zero, add_zero, mul_zero, sub_zero,
      div_mul_eq_mul_div, div_add_div _ _ hdC hadC,
      div_eq_div_iff hdC (mul_ne_zero hdC hadC)]; ring
  · have hcd : c ^ 2 + d ^ 2 ≠ 0 := fun h0 ↦ hc (by nlinarith)
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hcdC : (c : ℂ) ^ 2 + d ^ 2 ≠ 0 := by exact_mod_cast hcd
    refine ⟨(a * c + b * d) / (c ^ 2 + d ^ 2), fun z hz ↦ ?_⟩
    have hzim0 : z.im ≠ 0 := ne_of_gt hz
    have hdz_num : -(d : ℂ) - (c : ℂ) * z ≠ 0 := fun h0 ↦ hzim0 <| by
      have hzim : z = ((-d / c : ℝ) : ℂ) := by
        push_cast; rw [eq_div_iff hcC]; linear_combination -h0
      rw [hzim]; exact Complex.ofReal_im _
    have hdenz : (c : ℂ) * z + d ≠ 0 := hden z hz
    have hw_inf : ((a * (-d / c) + b) ^ 2 + (c * (-d / c) + d) ^ 2) /
        ((a * d - b * c) * (1 + (-d / c) ^ 2)) = (a * d - b * c) / (c ^ 2 + d ^ 2) := by
      have h1 : a * (-d / c) + b = -(a * d - b * c) / c := by
        rw [eq_div_iff hc, add_mul, mul_div_assoc', div_mul_cancel₀ _ hc]; ring
      have h2 : c * (-d / c) + d = 0 := by rw [mul_div_cancel₀ _ hc]; ring
      have h3 : 1 + (-d / c) ^ 2 = (c ^ 2 + d ^ 2) / c ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hc), add_mul,
          div_mul_cancel₀ _ (pow_ne_zero 2 hc)]; ring
      rw [h1, h2, h3, zero_pow two_ne_zero, add_zero, div_pow, mul_div_assoc',
        div_div_div_cancel_right₀ (pow_ne_zero 2 hc),
        div_eq_div_iff (mul_ne_zero hdet hcd) hcd]; ring
    have hker_inf : (1 + ((-d / c : ℝ) : ℂ) * z) / (((-d / c : ℝ) : ℂ) - z) =
        ((c : ℂ) - d * z) / (-(d : ℂ) - c * z) := by
      push_cast
      rw [show (1 : ℂ) + -(d : ℂ) / c * z = ((c : ℂ) - d * z) / c by
          rw [eq_div_iff hcC, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hcC]; ring,
        show -(d : ℂ) / c - z = (-(d : ℂ) - c * z) / c by
          rw [eq_div_iff hcC, sub_mul, div_mul_cancel₀ _ hcC]; ring,
        div_div_div_cancel_right₀ hcC]
    rw [ite_eq_right hc, realMoebiusWeight_coe, atomicKernel_coe, hdet_eq, moebiusMap_def]
    simp only [glRealToComplex_apply]
    change ((a : ℂ) * z + b) / ((c : ℂ) * z + d) =
      (((a * c + b * d) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) +
        ((((a * (-d / c) + b) ^ 2 + (c * (-d / c) + d) ^ 2) /
          ((a * d - b * c) * (1 + (-d / c) ^ 2)) : ℝ) : ℂ) *
          ((1 + ((-d / c : ℝ) : ℂ) * z) / (((-d / c : ℝ) : ℂ) - z))
    rw [hw_inf, hker_inf]; push_cast
    rw [div_mul_div_comm, div_add_div _ _ hcdC (mul_ne_zero hcdC hdz_num),
      div_eq_div_iff hdenz (mul_ne_zero hcdC (mul_ne_zero hcdC hdz_num))]; ring

private lemma exists_real_atomicKernel_moebiusMap (A : GL (Fin 2) ℝ) (s : OnePoint ℝ) : ∃ α : ℝ, ∀
    z ∈ upperHalfPlaneSet, atomicKernel s (moebiusMap (glRealToComplex A) z) = (α : ℂ) +
    (realMoebiusWeight A (A⁻¹ • s) : ℂ) * atomicKernel (A⁻¹ • s) z := by
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨α, hα⟩ := exists_infty_moebiusMap A
    exact ⟨α, fun z hz ↦ by rw [atomicKernel_infty]; exact hα z hz⟩
  | coe x =>
    let S : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)
    let r : ℝ := √(1 + x ^ 2)
    have hr_pos : 0 < 1 + x ^ 2 := by positivity
    have hr_ne : r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    have hS_inv : S⁻¹ • (∞ : OnePoint ℝ) = (x : OnePoint ℝ) := by
      rw [glReal_inv_smul_infty]; have h10 : S 1 0 = -1 / r := rfl
      have h11 : S 1 1 = x / r := rfl
      have h10_ne : S 1 0 ≠ 0 := by rw [h10]; exact div_ne_zero (by norm_num) hr_ne
      rw [ite_eq_right h10_ne, h10, h11]; congr 1; field_simp
    have hB_inv : (S * A)⁻¹ • (∞ : OnePoint ℝ) = A⁻¹ • (x : OnePoint ℝ) := by
      rw [mul_inv_rev, mul_smul, hS_inv]
    have hortho : ∀ u v : ℝ, (S 0 0 * u + S 0 1 * v) ^ 2 + (S 1 0 * u + S 1 1 * v) ^ 2 =
        u ^ 2 + v ^ 2 := fun u v ↦ by
      change (x / r * u + 1 / r * v) ^ 2 + (-1 / r * u + x / r * v) ^ 2 = u ^ 2 + v ^ 2
      field_simp [hr_ne]; rw [Real.sq_sqrt hr_pos.le]; ring
    have hdetSA : ((S * A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det =
        (A : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [Units.val_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        (atomicSLMatrix x).det_coe, one_mul]
    have hwSA : ∀ t : OnePoint ℝ, realMoebiusWeight (S * A) t = realMoebiusWeight A t := fun t ↦ by
      have hmul : ∀ i j : Fin 2, (S * A) i j = S i 0 * A 0 j + S i 1 * A 1 j := fun i j ↦ by
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      induction t using OnePoint.rec with
      | infty =>
        rw [realMoebiusWeight_infty, realMoebiusWeight_infty, hdetSA, hmul 0 0, hmul 1 0, hortho]
      | coe y =>
        rw [realMoebiusWeight_coe, realMoebiusWeight_coe, hdetSA, hmul 0 0, hmul 0 1, hmul 1 0,
          hmul 1 1, show (S 0 0 * A 0 0 + S 0 1 * A 1 0) * y + (S 0 0 * A 0 1 + S 0 1 * A 1 1) =
            S 0 0 * (A 0 0 * y + A 0 1) + S 0 1 * (A 1 0 * y + A 1 1) by ring,
          show (S 1 0 * A 0 0 + S 1 1 * A 1 0) * y + (S 1 0 * A 0 1 + S 1 1 * A 1 1) =
            S 1 0 * (A 0 0 * y + A 0 1) + S 1 1 * (A 1 0 * y + A 1 1) by ring, hortho]
    obtain ⟨α, hα⟩ := exists_infty_moebiusMap (S * A)
    refine ⟨α, fun z hz ↦ ?_⟩
    have hdenA : (glRealToComplex A) 1 0 * z + (glRealToComplex A) 1 1 ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero_of_im A (ne_of_gt hz)
    have himAz : (moebiusMap (glRealToComplex A) z).im ≠ 0 := by
      have heq : (moebiusMap (glRealToComplex A) z).im = (A : Matrix (Fin 2) (Fin 2) ℝ).det * z.im
          / Complex.normSq (UpperHalfPlane.denom A z) :=
        by simpa [moebiusMap_def, UpperHalfPlane.num, UpperHalfPlane.denom,
          Matrix.GeneralLinearGroup.val_det_apply] using UpperHalfPlane.moebius_im A z
      rw [heq]
      exact div_ne_zero (mul_ne_zero A.det_ne_zero (ne_of_gt hz))
        (UpperHalfPlane.normSq_denom_pos A (ne_of_gt hz)).ne'
    have hdenS : (glRealToComplex S) 1 0 * moebiusMap (glRealToComplex A) z +
        (glRealToComplex S) 1 1 ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero_of_im S himAz
    rw [← moebiusMap_atomicSLMatrix, ← moebiusMap_mul hdenA hdenS, ← map_mul, hα z hz, hB_inv, hwSA]
/-- Pullback formula for `realMoebiusWeight` along $A^{-1}$: $w_A(A^{-1}.s) =
\mathrm{Im}\,\phi_s(A.i)$, together with the single-kernel Möbius decomposition. -/
theorem realMoebiusWeight_inv_smul_eq_im (A : GL (Fin 2) ℝ) (s : OnePoint ℝ) : realMoebiusWeight A
    (A⁻¹ • s) = (atomicKernel s (moebiusMap (glRealToComplex A) I)).im ∧ ∀ z ∈ upperHalfPlaneSet,
    atomicKernel s (moebiusMap (glRealToComplex A) z) = ((atomicKernel s (moebiusMap
    (glRealToComplex A) I)).re : ℂ) + (realMoebiusWeight A (A⁻¹ • s) : ℂ) * atomicKernel (A⁻¹ • s)
    z := by
  obtain ⟨α, hα⟩ := exists_real_atomicKernel_moebiusMap A s
  have hI := hα I (by simp [upperHalfPlaneSet]); rw [atomicKernel_I] at hI
  have hre : (atomicKernel s (moebiusMap (glRealToComplex A) I)).re = α := by
    simpa using congrArg Complex.re hI
  have him : (atomicKernel s (moebiusMap (glRealToComplex A) I)).im =
      realMoebiusWeight A (A⁻¹ • s) := by simpa using congrArg Complex.im hI
  exact ⟨him.symm, fun z hz ↦ by rw [hre, hα z hz]⟩
/-- Explicit rational formula for $w_A(A^{-1}.s)$ away from $a - cs = 0$. -/
theorem realMoebiusWeight_inv_smul_coe_of_ne_zero (A : GL (Fin 2) ℝ) {s : ℝ} (hs : A 0 0 - A 1 0 *
    s ≠ 0) : realMoebiusWeight A (A⁻¹ • (s : OnePoint ℝ)) = (1 + s ^ 2) / (1 + ((A 1 1 * s - A 0
    1) / (A 0 0 - A 1 0 * s)) ^ 2) * ((A : Matrix (Fin 2) (Fin 2) ℝ).det / (A 0 0 - A 1 0 * s) ^
    2) := by
  rw [glReal_inv_smul_coe, ite_eq_right hs, realMoebiusWeight_coe, Matrix.det_fin_two]
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdet : a * d - b * c ≠ 0 := Matrix.det_fin_two (A : Matrix _ _ ℝ) ▸ A.det_ne_zero
  have hsq : (a - c * s) ^ 2 + (d * s - b) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)).ne'
  have hatb : a * ((d * s - b) / (a - c * s)) + b = (a * d - b * c) * s / (a - c * s) := by
    rw [eq_div_iff hs, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs]; ring
  have hctd : c * ((d * s - b) / (a - c * s)) + d = (a * d - b * c) / (a - c * s) := by
    rw [eq_div_iff hs, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs]; ring
  have h1t : 1 + ((d * s - b) / (a - c * s)) ^ 2 =
      ((a - c * s) ^ 2 + (d * s - b) ^ 2) / (a - c * s) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hs), add_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hs)]; ring
  rw [hatb, hctd, h1t, div_pow, div_pow, ← add_div, mul_div_assoc',
    div_div_div_cancel_right₀ (pow_ne_zero 2 hs), div_div_eq_mul_div, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hdet hsq) (mul_ne_zero hsq (pow_ne_zero 2 hs))]; ring
/-- Positivity of `realMoebiusWeight A` for $A \in \mathrm{GL}_+(2, \mathbb{R})$. -/
theorem realMoebiusWeight_pos {A : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal) (t : OnePoint ℝ) : 0 <
    realMoebiusWeight A t := by
  rw [← inv_smul_smul A t, (realMoebiusWeight_inv_smul_eq_im A (A • t)).1]
  exact atomicKernel_im_pos (A • t)
    ((isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hA) I
      (by simp [upperHalfPlaneSet])).2)

private lemma continuous_glReal_smul_upper {g : GL (Fin 2) ℝ} (h10 : g 1 0 = 0) :
    Continuous (fun s : OnePoint ℝ ↦ g • s) := by
  have hd : g 0 0 * g 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, h10] using g.det_ne_zero
  let h : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (g 0 0 / g 1 1)
    (div_ne_zero (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd))).trans
    (Homeomorph.addRight (g 0 1 / g 1 1))
  refine h.onePointCongr.continuous.congr fun s ↦ ?_
  induction s using OnePoint.rec with
  | infty => simp [Homeomorph.onePointCongr_apply, OnePoint.smul_infty_eq_ite, h10]
  | coe x =>
    simp only [Homeomorph.onePointCongr_apply, OnePoint.map_some, OnePoint.smul_some_eq_ite, h10,
      zero_mul, zero_add, ite_eq_right (right_ne_zero_of_mul hd), OnePoint.coe_eq_coe]
    change g 0 0 / g 1 1 * x + g 0 1 / g 1 1 = (g 0 0 * x + g 0 1) / g 1 1
    ring
private lemma continuous_glReal_smul_onePoint (g : GL (Fin 2) ℝ) :
    Continuous (fun s : OnePoint ℝ ↦ g • s) := by
  by_cases h10 : g 1 0 = 0
  · exact continuous_glReal_smul_upper h10
  · let J := mkGL2 (0 : ℝ) (-1) 1 0 (by norm_num)
    have hJ : Continuous (fun s : OnePoint ℝ ↦ J • s) := by
      let e := onePointRealHomeomorphCircle
      have hval : ∀ s : OnePoint ℝ, ((e (J • s) : Circle) : ℂ) = -(e s : ℂ) := fun s ↦ by
        induction s using OnePoint.rec with
        | infty =>
          simp [e, J, OnePoint.smul_infty_eq_ite, TauCeti.coe_boundaryCayley]
        | coe x =>
          dsimp only [e]
          rw [OnePoint.smul_some_eq_ite, onePointRealHomeomorphCircle_coe,
            TauCeti.coe_boundaryCayley]
          have hxi : (x : ℂ) + I ≠ 0 := fun h0 ↦ one_ne_zero <| by
            simpa only [add_im, Complex.ofReal_im, I_im, zero_add, zero_im] using
              congrArg Complex.im h0
          by_cases hx0 : x = 0
          · subst hx0; simp [J]
          · have hJden : J 1 0 * x + J 1 1 ≠ 0 := by simp [J, hx0]
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
            have hinv_i : ((-x⁻¹ : ℝ) : ℂ) + I ≠ 0 := fun h0 ↦ one_ne_zero <| by
              simpa only [add_im, Complex.ofReal_im, I_im, zero_add, zero_im] using
                congrArg Complex.im h0
            have hJx : (J 0 0 * x + J 0 1) / (J 1 0 * x + J 1 1) = -x⁻¹ := by
              simp [J, neg_div]
            rw [ite_eq_right hJden, hJx, onePointRealHomeomorphCircle_coe,
              TauCeti.coe_boundaryCayley, ← neg_div, div_eq_div_iff hinv_i hxi]
            push_cast; field_simp [hxC]; ring_nf; rw [I_sq]; ring
      have hsub : Continuous (fun s : OnePoint ℝ ↦ e (J • s)) :=
        Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
          (continuous_neg.comp (continuous_subtype_val.comp e.continuous)).congr
            fun s ↦ (hval s).symm
      exact (e.symm.continuous.comp hsub).congr fun s ↦ e.symm_apply_apply _
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 :=
      Matrix.det_fin_two (g : Matrix _ _ ℝ) ▸ g.det_ne_zero
    let U₁ := mkGL2 ((g 0 0 * g 1 1 - g 0 1 * g 1 0) / g 1 0) (g 0 0) 0 (g 1 0)
      (by rw [mul_zero, sub_zero, div_mul_cancel₀ _ h10]; exact hdet)
    let U₂ := mkGL2 (1 : ℝ) (g 1 1 / g 1 0) 0 1 (by norm_num)
    have hfact : g = U₁ * J * U₂ := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> {
        simp only [Units.val_mul, U₁, U₂, J, mkGL2_val, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
        field_simp [h10]; ring }
    have hcomp := (continuous_glReal_smul_upper (g := U₁) rfl).comp
      (hJ.comp (continuous_glReal_smul_upper (g := U₂) rfl))
    exact hcomp.congr fun s ↦ by dsimp only [Function.comp_apply]; rw [hfact, mul_smul, mul_smul]
/-- Boundary Möbius homeomorphism $s \mapsto A.s$ for $A \in \mathrm{GL}(2, \mathbb{R})$. -/
def realMoebiusHomeomorph (A : GL (Fin 2) ℝ) : OnePoint ℝ ≃ₜ OnePoint ℝ where
  toEquiv := MulAction.toPerm A
  continuous_toFun := continuous_glReal_smul_onePoint A
  continuous_invFun := continuous_glReal_smul_onePoint A⁻¹
@[simp] theorem realMoebiusHomeomorph_apply (A : GL (Fin 2) ℝ) (s : OnePoint ℝ) :
    realMoebiusHomeomorph A s = A • s := by rw [realMoebiusHomeomorph]; rfl
@[simp] theorem realMoebiusHomeomorph_symm (A : GL (Fin 2) ℝ) :
    (realMoebiusHomeomorph A).symm = realMoebiusHomeomorph A⁻¹ := by ext s; rfl
/-- Continuity of `realMoebiusWeight A` for $A \in \mathrm{GL}(2, \mathbb{R})$. -/
theorem continuous_realMoebiusWeight (A : GL (Fin 2) ℝ) : Continuous (realMoebiusWeight A) := by
  have him_ne : (moebiusMap (glRealToComplex A) I).im ≠ 0 := by
    have heq : (moebiusMap (glRealToComplex A) I).im =
        (A : Matrix (Fin 2) (Fin 2) ℝ).det * I.im / Complex.normSq (UpperHalfPlane.denom A I) := by
      simpa [moebiusMap_def, UpperHalfPlane.num, UpperHalfPlane.denom,
        Matrix.GeneralLinearGroup.val_det_apply] using UpperHalfPlane.moebius_im A I
    rw [heq, I_im, mul_one]
    exact div_ne_zero A.det_ne_zero (UpperHalfPlane.normSq_denom_pos A (by simp)).ne'
  refine (Complex.continuous_im.comp ((continuous_atomicKernel_left him_ne).comp
    (continuous_glReal_smul_onePoint A))).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← (realMoebiusWeight_inv_smul_eq_im A (A • t)).1, inv_smul_smul]
/-- Transformed boundary measure $\lambda^A$ on $\overline{\mathbb{R}}$ under $A \in
\mathrm{GL}_+(2, \mathbb{R})$: pushforward of $\lambda$ along $s \mapsto A^{-1}.s$ weighted by
`realMoebiusWeight A`. -/
def realMoebiusTransformedMeasure (A : GL (Fin 2) ℝ) (μ : Measure (OnePoint ℝ)) : Measure
    (OnePoint ℝ) :=
  (μ.map (realMoebiusHomeomorph A⁻¹)).withDensity (fun t ↦ ENNReal.ofReal (realMoebiusWeight A t))
/-- Unfolding lemma for `realMoebiusTransformedMeasure`. -/
theorem realMoebiusTransformedMeasure_def (A : GL (Fin 2) ℝ) (μ : Measure (OnePoint ℝ)) :
    realMoebiusTransformedMeasure A μ = (μ.map (realMoebiusHomeomorph A⁻¹)).withDensity (fun t ↦
    ENNReal.ofReal (realMoebiusWeight A t)) := by
  rw [realMoebiusTransformedMeasure]
instance instIsFiniteMeasureRealMoebiusTransformedMeasure (A : GL (Fin 2) ℝ) (μ : Measure
    (OnePoint ℝ)) [IsFiniteMeasure μ] : IsFiniteMeasure (realMoebiusTransformedMeasure A μ) := by
  rw [realMoebiusTransformedMeasure_def]
  let _ : IsFiniteMeasure (μ.map (realMoebiusHomeomorph A⁻¹)) :=
    Measure.isFiniteMeasure_map μ (realMoebiusHomeomorph A⁻¹)
  exact isFiniteMeasure_withDensity_ofReal
    ((continuous_realMoebiusWeight A).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
/-- Change-of-variables integration formula: for any $A \in \mathrm{GL}_+(2, \mathbb{R})$ and any
$f : \overline{\mathbb{R}} \to E$ into a normed real vector space, integrating $f$ against
$\lambda^A$ equals $\int_{\overline{\mathbb{R}}} w_A(A^{-1}.s) \cdot f(A^{-1}.s)\,\lambda(ds)$. -/
theorem integral_realMoebiusTransformedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
    E] {A : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal) (μ : Measure (OnePoint ℝ)) (f : OnePoint ℝ → E) :
    ∫ t, f t ∂realMoebiusTransformedMeasure A μ = ∫ s, realMoebiusWeight A (A⁻¹ • s) • f (A⁻¹ • s)
    ∂μ := by
  let wNN : OnePoint ℝ → NNReal := fun t ↦ (realMoebiusWeight A t).toNNReal
  have hw_meas : Measurable wNN := (continuous_realMoebiusWeight A).measurable.real_toNNReal
  rw [realMoebiusTransformedMeasure_def]
  change ∫ t, f t
    ∂(μ.map (realMoebiusHomeomorph A⁻¹)).withDensity (fun t ↦ (wNN t : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul hw_meas,
    (realMoebiusHomeomorph A⁻¹).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [realMoebiusHomeomorph_apply, wNN, NNReal.smul_def,
    Real.coe_toNNReal _ (realMoebiusWeight_pos hA _).le]
/-- Boundary measure transformation for $\mathrm{GL}_+(2, \mathbb{R})$: for $A \in
\mathrm{GL}_+(2, \mathbb{R})$ and any unbundled endofunction $\varphi$ on $\mathbb{C}_+$,
$\varphi(A.z) = \mathrm{Re}\,\varphi(A.i) + \int_{\overline{\mathbb{R}}} \phi_t(z)\,\lambda^A(dt)$
for all $z \in \mathbb{C}_+$, where $\lambda = \mathrm{representingMeasure}\,\varphi$. -/
theorem isEndofunction_comp_glPlusReal_eq_nevanlinnaIntegral {φ : ℂ → ℂ} (hφ : IsEndofunction φ)
    {A : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : φ (moebiusMap
    (glRealToComplex A) z) = nevanlinnaIntegral (φ (moebiusMap (glRealToComplex A) I)).re
    (realMoebiusTransformedMeasure A (representingMeasure φ)) z := by
  let μ := representingMeasure φ; obtain ⟨hdiff, him⟩ := isEndofunction_iff.mp hφ
  have hAz : moebiusMap (glRealToComplex A) z ∈ upperHalfPlaneSet :=
    (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hA) z hz).2
  have hAI : moebiusMap (glRealToComplex A) I ∈ upperHalfPlaneSet :=
    (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hA) I
      (by simp [upperHalfPlaneSet])).2
  have hφAz := representingMeasure_spec hdiff (fun w hw ↦ (him w hw).le) hAz
  have hφAI := representingMeasure_spec hdiff (fun w hw ↦ (him w hw).le) hAI
  have hint_AI : Integrable (fun s ↦ atomicKernel s (moebiusMap (glRealToComplex A) I)) μ :=
    (continuous_atomicKernel_left (ne_of_gt hAI)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_Az : Integrable (fun s ↦ atomicKernel s (moebiusMap (glRealToComplex A) z)) μ :=
    (continuous_atomicKernel_left (ne_of_gt hAz)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_AI : (φ (moebiusMap (glRealToComplex A) I)).re =
      (φ I).re + ∫ s, (atomicKernel s (moebiusMap (glRealToComplex A) I)).re ∂μ := by
    rw [hφAI, nevanlinnaIntegral_def, add_re, ofReal_re]
    exact congrArg ((φ I).re + ·) (Complex.reCLM.integral_comp_comm hint_AI).symm
  have hint_re : Integrable (fun s ↦ ((atomicKernel s (moebiusMap (glRealToComplex A) I)).re : ℂ))
      μ :=
    Complex.ofRealCLM.integrable_comp (Complex.reCLM.integrable_comp hint_AI)
  have hofR : (((∫ s, (atomicKernel s (moebiusMap (glRealToComplex A) I)).re ∂μ : ℝ) : ℂ)) = ∫ s,
      ((atomicKernel s (moebiusMap (glRealToComplex A) I)).re : ℂ) ∂μ :=
    (Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint_AI)).symm
  rw [nevanlinnaIntegral_def,
    integral_realMoebiusTransformedMeasure hA μ (fun t ↦ atomicKernel t z)]
  have hker : (fun s ↦ realMoebiusWeight A (A⁻¹ • s) • atomicKernel (A⁻¹ • s) z) =
      fun s ↦ atomicKernel s (moebiusMap (glRealToComplex A) z) -
        ((atomicKernel s (moebiusMap (glRealToComplex A) I)).re : ℂ) := by
    ext s; rw [(realMoebiusWeight_inv_smul_eq_im A s).2 z hz, Complex.real_smul]; ring
  rw [hker, integral_sub hint_Az hint_re, hre_AI, Complex.ofReal_add, hofR, hφAz,
    nevanlinnaIntegral_def]; ring
/-- For $A \in \mathrm{SL}(2, \mathbb{R})$ and a bundled endofunction $\varphi \in
\mathrm{End}(\mathbb{C}_+)$ with boundary representing measure $\lambda =
\mathrm{representingMeasure}\,\varphi.\mathrm{extend}$, $\varphi(A.z) = \mathrm{Re}\,\varphi(A.i)
+ \int_{\overline{\mathbb{R}}} \frac{1 + tz}{t - z}\,\lambda^A(dt)$ for every $z \in \mathbb{H}$.
-/
theorem endofunction_comp_sl2Real_eq_nevanlinnaIntegral (φ : Endofunction) (A : SL(2, ℝ)) (z : ℍ)
    : ((φ (A • z) : ℍ) : ℂ) = nevanlinnaIntegral ((φ (A • ⟨I, by simp⟩) : ℍ) : ℂ).re
    (realMoebiusTransformedMeasure (Matrix.SpecialLinearGroup.toGL A) (representingMeasure
    φ.extend)) z := by
  have hA : Matrix.SpecialLinearGroup.toGL A ∈ GLPlusReal := by simp [mem_glPlusReal_iff]
  have h := isEndofunction_comp_glPlusReal_eq_nevanlinnaIntegral φ.isEndofunction_extend hA z.im_pos
  have hz_eq : moebiusMap (glRealToComplex (Matrix.SpecialLinearGroup.toGL A)) z =
      ((A • z : ℍ) : ℂ) := (coe_sl2RealToAutofunction_apply A z).symm
  have hI_eq : moebiusMap (glRealToComplex (Matrix.SpecialLinearGroup.toGL A)) I = ((A • (⟨I, by
      simp⟩ : ℍ) : ℍ) : ℂ) :=
    (coe_sl2RealToAutofunction_apply A ⟨I, by simp⟩).symm
  rwa [hz_eq, hI_eq, Endofunction.extend_coe, Endofunction.extend_coe] at h
/-- Representing measure of $\varphi \circ A$ equals `realMoebiusTransformedMeasure A`. -/
theorem representingMeasure_comp_glPlusReal {φ : ℂ → ℂ} (hφ : IsEndofunction φ) {A : GL (Fin 2) ℝ}
    (hA : A ∈ GLPlusReal) : representingMeasure (φ ∘ moebiusMap (glRealToComplex A)) =
    realMoebiusTransformedMeasure A (representingMeasure φ) :=
  eq_representingMeasure_of_eq fun _ hz ↦
    isEndofunction_comp_glPlusReal_eq_nevanlinnaIntegral hφ hA hz
/-- Right-action functoriality $(\mu^A)^B = \mu^{A B}$ on $\mathrm{GL}_+(2, \mathbb{R})$. -/
theorem realMoebiusTransformedMeasure_mul {A B : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal) (hB : B ∈
    GLPlusReal) (μ : Measure (OnePoint ℝ)) [IsFiniteMeasure μ] : realMoebiusTransformedMeasure (A
    * B) μ = realMoebiusTransformedMeasure B (realMoebiusTransformedMeasure A μ) := by
  by_cases hμ : μ = 0
  · subst hμ; simp [realMoebiusTransformedMeasure_def]
  · let f := nevanlinnaIntegral 0 μ
    have hf : IsEndofunction f := isEndofunction_nevanlinnaIntegral_iff.mpr hμ
    have hrep : representingMeasure f = μ := eq_representingMeasure_of_eq fun _ _ ↦ rfl
    have heq : ∀ z ∈ upperHalfPlaneSet,
        ((f ∘ moebiusMap (glRealToComplex A)) ∘ moebiusMap (glRealToComplex B)) z =
          (f ∘ moebiusMap (glRealToComplex (A * B))) z := fun z hz ↦ by
      simp only [Function.comp_apply, map_mul]
      have hBz := isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hB) z hz
      have hABz := isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hA) _ hBz.2
      rw [moebiusMap_mul hBz.1 hABz.1]
    have hfA : IsEndofunction (f ∘ moebiusMap (glRealToComplex A)) := by
      obtain ⟨hdf, hmf⟩ := isEndofunction_def _ |>.mp hf
      obtain ⟨hdA, hmA⟩ := isEndofunction_def _ |>.mp
        (isEndomatrix_glRealToComplex_iff.mpr hA).isEndofunction_moebiusMap
      exact isEndofunction_def _ |>.mpr ⟨hdf.comp hdA hmA, hmf.comp hmA⟩
    have hspecB : ∀ z ∈ upperHalfPlaneSet, (f ∘ moebiusMap (glRealToComplex (A * B))) z =
        nevanlinnaIntegral ((f ∘ moebiusMap (glRealToComplex A)) (moebiusMap (glRealToComplex B)
        I)).re (realMoebiusTransformedMeasure B (realMoebiusTransformedMeasure A μ)) z :=
      fun z hz ↦ by
        rw [← heq z hz, Function.comp_apply,
          isEndofunction_comp_glPlusReal_eq_nevanlinnaIntegral hfA hB hz,
          representingMeasure_comp_glPlusReal hf hA, hrep]
    calc
      realMoebiusTransformedMeasure (A * B) μ
          = representingMeasure (f ∘ moebiusMap (glRealToComplex (A * B))) := by
            rw [← hrep, representingMeasure_comp_glPlusReal hf (GLPlusReal.mul_mem hA hB)]
      _ = realMoebiusTransformedMeasure B (realMoebiusTransformedMeasure A μ) :=
            eq_representingMeasure_of_eq hspecB
@[simp] theorem realMoebiusTransformedMeasure_one (μ : Measure (OnePoint ℝ)) :
    realMoebiusTransformedMeasure 1 μ = μ := by
  have heq : ⇑(realMoebiusHomeomorph (1 : GL (Fin 2) ℝ)) = id := by ext s; simp
  rw [realMoebiusTransformedMeasure_def, inv_one, heq]; simp
@[simp] theorem realMoebiusTransformedMeasure_neg_one (μ : Measure (OnePoint ℝ)) :
    realMoebiusTransformedMeasure (-1 : GL (Fin 2) ℝ) μ = μ := by
  have hneg_inv : (-1 : GL (Fin 2) ℝ)⁻¹ = -1 := by
    apply inv_eq_of_mul_eq_one_left; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  have heq : ⇑(realMoebiusHomeomorph (-1 : GL (Fin 2) ℝ)) = id := by
    ext s; rw [realMoebiusHomeomorph_apply]
    have hsc : (-1 : GL (Fin 2) ℝ) = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℝˣ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    rw [hsc, TauCeti.scalar_smul_onePoint_eq_self, id_eq]
  have hw : ∀ t, realMoebiusWeight (-1 : GL (Fin 2) ℝ) t = 1 := fun t ↦ by
    have hdet : ((-1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      simp [Matrix.det_fin_two]
    induction t using OnePoint.rec with
    | infty => rw [realMoebiusWeight_infty, hdet]; simp
    | coe x =>
      have hx : 1 + x ^ 2 ≠ 0 := by positivity
      rw [realMoebiusWeight_coe, hdet, one_mul]; simp [add_comm (x ^ 2) 1, div_self hx]
  rw [realMoebiusTransformedMeasure_def, hneg_inv, heq]; simp [hw]

end Papers.arxiv_2504_07617

end

end
