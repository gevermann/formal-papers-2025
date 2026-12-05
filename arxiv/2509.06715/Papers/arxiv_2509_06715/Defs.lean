module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.LinearAlgebra.Matrix.Substochastic
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Core Definitions and Preliminary Properties for `arXiv:2509.06715`

This module defines the complex spectral radius `spectralRadiusC` bridging Mathlib's
`spectralRadius` with `Matrix.realSpectralRadius` and `Matrix.perronRoot`, the parametric image
reconstruction operators `opP` and `opR` (with complex extensions `opPC` and `opRC`), entrywise
vector/matrix predicates, the normalized left Perron eigenvector `leftPerronVec`, the preliminary
observations in Remarks 1.1–1.3 (including divergence of `ϱ(P(t))` as `t → ∞` when `W * B` is
not nilpotent), and the universe-polymorphic statement of Conjecture 1.1
(`SchurStabilityConjecture`) from Banerjee and Chaudhury (`arXiv:2509.06715`, Section 1).
It also provides spectral-radius and Schur-stability bridges (`norm_le_realSpectralRadius`,
`isSchurStable_iff_forall_mem_spectrum`) and the row-stochastic spectral radius identity
`realSpectralRadius_rowStochastic` (Remark 1.2).
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex Filter Topology Polynomial
open scoped ENNReal NNReal

universe u

public section

/-- Real-valued spectral radius `ϱ(M) = max { ‖λ‖ : λ ∈ σ(M) }` of a finite complex square
matrix `M`, defined via Mathlib's `spectralRadius ℂ M`. -/
noncomputable def spectralRadiusC {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) : ℝ :=
  (spectralRadius ℂ M).toReal

/-- The all-ones vector `e ∈ ℝ^ι`. -/
def allOnesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

/-- The all-ones matrix `E ∈ ℝ^{ι × ι}`. -/
def allOnesMat (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1

/-- Componentwise modulus `|v|` of a complex vector `v`. -/
noncomputable def entrywiseAbsVec {ι : Type*} (v : ι → ℂ) : ι → ℝ := fun i ↦ ‖v i‖

/-- Componentwise modulus `|M|` of a complex matrix `M`. -/
noncomputable def entrywiseAbsMat {ι : Type*} (M : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ‖M i j‖

/-- Entrywise nonnegativity `v ≥ 0` for a real vector. -/
def VecNonneg {ι : Type*} (v : ι → ℝ) : Prop := ∀ i, 0 ≤ v i

/-- Entrywise strict positivity `v > 0` for a real vector. -/
def VecPos {ι : Type*} (v : ι → ℝ) : Prop := ∀ i, 0 < v i

/-- Entrywise nonnegativity `M ≥ 0` for a real matrix. -/
def MatNonneg {ι : Type*} (M : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ M i j

/-- The plug-and-play proximal gradient operator `P(t) = W (I - t B)` for real `t`. -/
noncomputable def opP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  W * (1 - t • B)

/-- The plug-and-play ADMM/Douglas–Rachford operator `R(t) = I - W + (I + t B)⁻¹ (2 W - I)`. -/
noncomputable def opR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  1 - W + (1 + t • B)⁻¹ * (2 • W - 1)

/-- Complex extension `P(z) = W (I - z B)` of `opP` to `z ∈ ℂ`. -/
noncomputable def opPC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W B : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  W.map Complex.ofRealHom * (1 - z • B.map Complex.ofRealHom)

/-- Complex extension `R(z) = I - W + (I + z B)⁻¹ (2 W - I)` of `opR` to `z ∈ ℂ`. -/
noncomputable def opRC {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W B : Matrix ι ι ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  1 - W.map Complex.ofRealHom +
    (1 + z • B.map Complex.ofRealHom)⁻¹ * (2 • W.map Complex.ofRealHom - 1)

@[simp]
lemma allOnesVec_apply {ι : Type*} (i : ι) : allOnesVec ι i = 1 := by
  rw [allOnesVec]

lemma allOnesVec_eq_one {ι : Type*} : allOnesVec ι = 1 := by
  ext i
  rw [allOnesVec_apply, Pi.one_apply]

@[simp]
lemma allOnesMat_apply {ι : Type*} (i j : ι) : allOnesMat ι i j = 1 := by
  rw [allOnesMat]; rfl

@[simp]
lemma entrywiseAbsVec_apply {ι : Type*} (v : ι → ℂ) (i : ι) : entrywiseAbsVec v i = ‖v i‖ := by
  rw [entrywiseAbsVec]

@[simp]
lemma entrywiseAbsMat_apply {ι : Type*} (M : Matrix ι ι ℂ) (i j : ι) :
    entrywiseAbsMat M i j = ‖M i j‖ := by
  rw [entrywiseAbsMat]; rfl

lemma vecNonneg_def {ι : Type*} (v : ι → ℝ) : VecNonneg v = ∀ i, 0 ≤ v i := by
  rw [VecNonneg]

@[simp]
lemma vecNonneg_iff {ι : Type*} {v : ι → ℝ} : VecNonneg v ↔ ∀ i, 0 ≤ v i := by
  rw [VecNonneg]

lemma vecPos_def {ι : Type*} (v : ι → ℝ) : VecPos v = ∀ i, 0 < v i := by
  rw [VecPos]

@[simp]
lemma vecPos_iff {ι : Type*} {v : ι → ℝ} : VecPos v ↔ ∀ i, 0 < v i := by
  rw [VecPos]

lemma matNonneg_def {ι : Type*} (M : Matrix ι ι ℝ) : MatNonneg M = ∀ i j, 0 ≤ M i j := by
  rw [MatNonneg]

@[simp]
lemma matNonneg_iff {ι : Type*} {M : Matrix ι ι ℝ} : MatNonneg M ↔ ∀ i j, 0 ≤ M i j := by
  rw [MatNonneg]

section BasicAPI

variable {ι : Type*} [Fintype ι]

lemma spectralRadiusC_def (M : Matrix ι ι ℂ) :
    spectralRadiusC M = (spectralRadius ℂ M).toReal := by
  rw [spectralRadiusC]

@[simp]
lemma spectralRadiusC_map_ofReal (M : Matrix ι ι ℝ) :
    spectralRadiusC (M.map Complex.ofRealHom) = M.realSpectralRadius := by
  rw [spectralRadiusC, Matrix.realSpectralRadius_def]

lemma perronRoot_eq_realSpectralRadius (M : Matrix ι ι ℝ) :
    M.perronRoot = M.realSpectralRadius := by
  rw [Matrix.perronRoot_def, Matrix.realSpectralRadius_def]
  rfl

lemma spectralRadiusC_nonneg (M : Matrix ι ι ℂ) : 0 ≤ spectralRadiusC M :=
  ENNReal.toReal_nonneg

lemma spectralRadius_ne_top_complex (M : Matrix ι ι ℂ) : spectralRadius ℂ M ≠ ⊤ := by
  classical
  open scoped Matrix.Norms.L2Operator in
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm M)

lemma ofReal_spectralRadiusC_eq (M : Matrix ι ι ℂ) :
    ENNReal.ofReal (spectralRadiusC M) = spectralRadius ℂ M := by
  rw [spectralRadiusC_def]
  exact ENNReal.ofReal_toReal (spectralRadius_ne_top_complex M)

variable [DecidableEq ι]

lemma norm_le_spectralRadiusC {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    ‖μ‖ ≤ spectralRadiusC M := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ
  have htr := ENNReal.toReal_mono (spectralRadius_ne_top_complex M) hle
  simpa [spectralRadiusC_def] using htr

lemma norm_le_realSpectralRadius {M : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofRealHom)) :
    ‖μ‖ ≤ M.realSpectralRadius := by
  simpa using norm_le_spectralRadiusC hμ

lemma spectralRadiusC_le_of_forall_mem_spectrum {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ r) : spectralRadiusC M ≤ r := by
  rw [spectralRadiusC_def]
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [spectralRadius_eq_of_unital]
  exact iSup₂_le fun μ hμ ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (h μ hμ)

lemma realSpectralRadius_le_of_forall_mem_spectrum {M : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), ‖μ‖ ≤ r) :
    M.realSpectralRadius ≤ r :=
  spectralRadiusC_le_of_forall_mem_spectrum hr h

lemma exists_mem_spectrum_norm_eq_spectralRadiusC [Nonempty ι] (M : Matrix ι ι ℂ) :
    ∃ μ ∈ spectrum ℂ M, ‖μ‖ = spectralRadiusC M := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨μ, hμ, heq⟩ := spectrum.exists_nnNorm_eq_spectralRadius M
  refine ⟨μ, hμ, ?_⟩
  rw [spectralRadiusC_def, ← heq, ENNReal.coe_toReal, coe_nnNorm]

lemma isSchurStable_iff_realSpectralRadius_lt_one (M : Matrix ι ι ℝ) :
    M.IsSchurStable ↔ M.realSpectralRadius < 1 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · exact ⟨fun _ ↦ by rw [Matrix.realSpectralRadius_isEmpty]; norm_num,
      fun _ ↦ Matrix.isSchurStable_of_isEmpty M⟩
  · rw [Matrix.isSchurStable_iff_spectralRadius_lt_one, ← M.ofReal_realSpectralRadius_eq,
      ENNReal.ofReal_lt_one]

lemma isSchurStable_iff_forall_mem_spectrum (M : Matrix ι ι ℝ) :
    M.IsSchurStable ↔ ∀ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), ‖μ‖ < 1 :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one

lemma opP_def (W B : Matrix ι ι ℝ) (t : ℝ) : opP W B t = W * (1 - t • B) := by
  rw [opP]

lemma opR_def (W B : Matrix ι ι ℝ) (t : ℝ) :
    opR W B t = 1 - W + (1 + t • B)⁻¹ * (2 • W - 1) := by
  rw [opR]

lemma opPC_def (W B : Matrix ι ι ℝ) (z : ℂ) :
    opPC W B z = W.map Complex.ofRealHom * (1 - z • B.map Complex.ofRealHom) := by
  rw [opPC]

lemma opRC_def (W B : Matrix ι ι ℝ) (z : ℂ) :
    opRC W B z =
      1 - W.map Complex.ofRealHom +
        (1 + z • B.map Complex.ofRealHom)⁻¹ * (2 • W.map Complex.ofRealHom - 1) := by
  rw [opRC]

omit [DecidableEq ι] in
private lemma map_ofReal_mul (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_nonsing_inv (A : Matrix ι ι ℝ) :
    A⁻¹.map Complex.ofRealHom = (A.map Complex.ofRealHom)⁻¹ := by
  simp only [Matrix.inv_def]
  have hdet : (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det :=
    (Complex.ofRealHom.map_det A).symm
  have hadj : (Complex.ofRealHom.mapMatrix A).adjugate = Complex.ofRealHom.mapMatrix A.adjugate :=
    (Complex.ofRealHom.map_adjugate A).symm
  have hinv : Ring.inverse (Complex.ofRealHom A.det) = Complex.ofRealHom (Ring.inverse A.det) := by
    by_cases hd : A.det = 0 <;> simp [hd]
  change (Ring.inverse A.det • A.adjugate).map Complex.ofRealHom =
    Ring.inverse (Complex.ofRealHom.mapMatrix A).det • (Complex.ofRealHom.mapMatrix A).adjugate
  rw [hdet, hadj, hinv]
  ext i j
  simp

@[simp]
lemma opPC_ofReal (W B : Matrix ι ι ℝ) (t : ℝ) :
    opPC W B t = (opP W B t).map Complex.ofRealHom := by
  have hsub : (1 - (t : ℂ) • B.map Complex.ofRealHom) = (1 - t • B).map Complex.ofRealHom := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    split_ifs <;> simp
  rw [opPC_def, opP_def, hsub, ← map_ofReal_mul]

@[simp]
lemma opRC_ofReal (W B : Matrix ι ι ℝ) (t : ℝ) :
    opRC W B t = (opR W B t).map Complex.ofRealHom := by
  have h1 : (1 + (t : ℂ) • B.map Complex.ofRealHom) = (1 + t • B).map Complex.ofRealHom := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    split_ifs <;> simp
  have h2W : (2 • W.map Complex.ofRealHom - 1) = (2 • W - 1).map Complex.ofRealHom := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, nsmul_eq_mul, Nat.cast_ofNat,
      two_mul, Matrix.add_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_add]
    split_ifs <;> simp
  rw [opRC_def, opR_def, h1, ← map_ofReal_nonsing_inv, h2W, ← map_ofReal_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_sub]
  split_ifs <;> simp

@[simp]
lemma opP_zero (W B : Matrix ι ι ℝ) : opP W B 0 = W := by
  simp [opP_def]

@[simp]
lemma opR_zero (W B : Matrix ι ι ℝ) : opR W B 0 = W := by
  ext i j
  simp only [opR_def, zero_smul, add_zero, inv_one, one_mul, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, nsmul_eq_mul, Nat.cast_ofNat, two_mul]
  split_ifs <;> ring

@[simp]
lemma opPC_zero (W B : Matrix ι ι ℝ) : opPC W B 0 = W.map Complex.ofRealHom := by
  simp [opPC_def]

@[simp]
lemma opRC_zero (W B : Matrix ι ι ℝ) : opRC W B 0 = W.map Complex.ofRealHom := by
  have h : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
  rw [h, opRC_ofReal, opR_zero]

lemma mem_spectrum_of_mulVec_eq_smul {M : Matrix ι ι ℂ} {v : ι → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (hMv : M *ᵥ v = μ • v) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hker : (algebraMap ℂ (Matrix ι ι ℂ) μ - M) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, hMv]
    ext i
    simp [Matrix.mulVec_diagonal]
  have h0 : v = 0 := by
    have h1 := congrArg (fun w ↦ hunit.unit⁻¹.val *ᵥ w) hker
    have hinv : hunit.unit⁻¹.val * (algebraMap ℂ (Matrix ι ι ℂ) μ - M) = 1 := hunit.unit.inv_mul
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  exact hv h0

lemma exists_mulVec_eq_smul_of_mem_spectrum {M : Matrix ι ι ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff] at hμ
  have hdet : (algebraMap ℂ (Matrix ι ι ℂ) μ - M).det = 0 := by
    by_contra hne
    exact hμ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, sub_eq_zero] at hker
  ext i
  have hi := congrFun hker i
  simp only [Matrix.mulVec_diagonal] at hi
  simpa using hi.symm

lemma exists_transpose_mulVec_eq_smul_of_mem_spectrum {M : Matrix ι ι ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : ι → ℂ, v ≠ 0 ∧ Mᵀ *ᵥ v = μ • v := by
  have hμT : μ ∈ spectrum ℂ Mᵀ := by
    rw [spectrum.mem_iff] at hμ ⊢
    intro hunit
    apply hμ
    rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
    have hEq : (algebraMap ℂ (Matrix ι ι ℂ) μ - Mᵀ).det =
        (algebraMap ℂ (Matrix ι ι ℂ) μ - M).det := by
      rw [← Matrix.det_transpose]
      simp [Matrix.algebraMap_eq_diagonal]
    rwa [hEq] at hunit
  exact exists_mulVec_eq_smul_of_mem_spectrum hμT

private lemma nonsing_inv_neg_of_isUnit {M : Matrix ι ι ℝ} (hM : IsUnit M) :
    (-M)⁻¹ = -M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  refine Matrix.inv_eq_left_inv ?_
  rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hdet]

/-- Algebraic reformulations in Remark 1.1 (`rmk:relatedwork`). -/
lemma opP_eq_neg_mul_inv {W B : Matrix ι ι ℝ} {t : ℝ} (hB : IsUnit (1 - t • B)) :
    opP W B t = -W * (-(1 - t • B)⁻¹)⁻¹ := by
  have hdet : IsUnit (1 - t • B).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hinvUnit : IsUnit (1 - t • B)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_nonsing_inv]; exact hdet.ringInverse)
  rw [nonsing_inv_neg_of_isUnit hinvUnit, Matrix.nonsing_inv_nonsing_inv _ hdet,
    opP_def, neg_mul, mul_neg, neg_neg]

lemma opR_transpose_eq_neg_mul_inv {W B : Matrix ι ι ℝ} {t : ℝ} (hB : IsUnit (1 + t • B)) :
    (opR W B t)ᵀ =
      -((1 - Wᵀ) * (1 + t • Bᵀ) + (2 • Wᵀ - 1)) * (-(1 + t • Bᵀ))⁻¹ := by
  have hBT : IsUnit (1 + t • Bᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : IsUnit (1 + t • B).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
    have hEq : (1 + t • Bᵀ).det = (1 + t • B).det := by
      rw [← Matrix.det_transpose]
      simp [Matrix.transpose_add, Matrix.transpose_smul]
    rwa [hEq]
  have hBT_det : IsUnit (1 + t • Bᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hBT
  rw [nonsing_inv_neg_of_isUnit hBT, neg_mul, mul_neg, neg_neg, add_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ hBT_det, mul_one]
  have hBinvT : ((1 + t • B)⁻¹)ᵀ = (1 + t • Bᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simp [Matrix.transpose_add, Matrix.transpose_smul]
  simp only [opR_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_smul, hBinvT]

/-- Remark 1.2: the real spectral radius of any row-stochastic matrix on a nonempty finite type is
`1`. -/
lemma realSpectralRadius_rowStochastic [Nonempty ι] {W : Matrix ι ι ℝ}
    (hStoch : W ∈ Matrix.rowStochastic ℝ ι) : W.realSpectralRadius = 1 := by
  rw [← perronRoot_eq_realSpectralRadius, Matrix.perronRoot_eq_one_of_mem_rowStochastic hStoch]

omit [DecidableEq ι] in
lemma realSpectralRadius_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    (c • M).realSpectralRadius = |c| * M.realSpectralRadius := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Matrix.realSpectralRadius_zero]
  · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hmap : (c • M).map Complex.ofRealHom = (c : ℂ) • M.map Complex.ofRealHom := by
      ext i j
      simp
    have hspec : ∀ μ : ℂ,
        μ ∈ spectrum ℂ ((c • M).map Complex.ofRealHom) ↔
          ((c : ℂ)⁻¹ * μ) ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
      intro μ
      rw [hmap, spectrum.mem_iff, spectrum.mem_iff]
      have hrew : algebraMap ℂ (Matrix ι ι ℂ) μ - (c : ℂ) • M.map Complex.ofRealHom =
          (Units.mk0 (c : ℂ) hcC) •
            (algebraMap ℂ (Matrix ι ι ℂ) ((c : ℂ)⁻¹ * μ) - M.map Complex.ofRealHom) := by
        rw [Units.smul_def, Units.val_mk0, smul_sub, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel_left₀ hcC]
      rw [hrew, isUnit_smul_iff]
    apply le_antisymm
    · refine realSpectralRadius_le_of_forall_mem_spectrum
        (mul_nonneg (abs_nonneg c) M.realSpectralRadius_nonneg) fun μ hμ ↦ ?_
      have hμ' := (hspec μ).mp hμ
      have hle := norm_le_realSpectralRadius hμ'
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (abs_pos.mpr hc).le
      rwa [← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hc).ne', one_mul] at hmul
    · rcases isEmpty_or_nonempty ι with hEmpty | hNe
      · simp [Matrix.realSpectralRadius_isEmpty]
      · obtain ⟨ν, hν, hEq⟩ := exists_mem_spectrum_norm_eq_spectralRadiusC (M.map Complex.ofRealHom)
        have hmem : ((c : ℂ) * ν) ∈ spectrum ℂ ((c • M).map Complex.ofRealHom) := by
          rw [hspec, inv_mul_cancel_left₀ hcC]
          exact hν
        have hle := norm_le_realSpectralRadius hmem
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hEq] at hle
        simpa using hle

/-- Remark 1.2 scaling identity: for `t > 0`, `ϱ(P(t)) = t * ϱ(t⁻¹ W - W B)`. -/
lemma realSpectralRadius_opP_eq_mul (W B : Matrix ι ι ℝ) {t : ℝ} (ht : 0 < t) :
    (opP W B t).realSpectralRadius = t * (t⁻¹ • W - W * B).realSpectralRadius := by
  have hP : opP W B t = t • (t⁻¹ • W - W * B) := by
    rw [opP_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_sub, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul]
  rw [hP, realSpectralRadius_smul, abs_of_pos ht]

private lemma exists_nonzero_charpoly_root_of_not_isNilpotent {A : Matrix ι ι ℝ}
    (hNil : ¬ IsNilpotent A) :
    ∃ μ₀ : ℂ, (A.map Complex.ofRealHom).charpoly.IsRoot μ₀ ∧ μ₀ ≠ 0 := by
  let Aℂ : Matrix ι ι ℂ := A.map Complex.ofRealHom
  have hNilℂ : ¬ IsNilpotent Aℂ := by
    rintro ⟨k, hk⟩
    apply hNil
    refine ⟨k, ?_⟩
    have hmap : Aℂ ^ k = (A ^ k).map Complex.ofRealHom :=
      ((RingHom.mapMatrix (m := ι) Complex.ofRealHom).map_pow A k).symm
    rw [hmap] at hk
    ext i j
    exact Complex.ofReal_eq_zero.mp (by simpa using congrFun (congrFun hk i) j)
  by_contra hall
  push Not at hall
  have hsplit : Aℂ.charpoly.Splits := IsAlgClosed.splits _
  have hprod := hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic Aℂ)
  have hroots : ∀ μ ∈ Aℂ.charpoly.roots, μ = 0 := fun μ hμ ↦
    hall μ ((Polynomial.mem_roots (Matrix.charpoly_monic Aℂ).ne_zero).mp hμ)
  have hcard : Aℂ.charpoly.roots.card = Fintype.card ι :=
    hsplit.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim Aℂ)
  have hrep : Aℂ.charpoly.roots = Multiset.replicate (Fintype.card ι) (0 : ℂ) :=
    Multiset.eq_replicate.mpr ⟨hcard, hroots⟩
  have hchar : Aℂ.charpoly = Polynomial.X ^ Fintype.card ι := by
    rw [hprod, hrep]
    simp
  have hCH := Matrix.aeval_self_charpoly Aℂ
  rw [hchar, map_pow, Polynomial.aeval_X] at hCH
  exact hNilℂ ⟨Fintype.card ι, hCH⟩

private lemma continuousAt_finset_sum_real {α κ : Type*} [TopologicalSpace α] {x₀ : α}
    (s : Finset κ) {f : κ → α → ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_finset_sum_poly {κ : Type*} (u : Finset κ) (g : κ → ℂ[X]) (m : ℕ) :
    (∑ i ∈ u, g i).coeff m = ∑ i ∈ u, (g i).coeff m := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma continuousAt_finset_prod_coeff_real {κ : Type*} (u : Finset κ)
    {f : κ → ℝ → ℂ[X]} (hf : ∀ i ∈ u, ∀ m : ℕ, ContinuousAt (fun s ↦ (f i s).coeff m) 0)
    (m : ℕ) :
    ContinuousAt (fun s ↦ (∏ i ∈ u, f i s).coeff m) 0 := by
  classical
  induction u using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact continuousAt_const
  | @insert a u ha ih =>
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine continuousAt_finset_sum_real _ fun pq _ ↦ ?_
    exact (hf a (Finset.mem_insert_self a u) pq.1).mul
      (ih (fun i hi r ↦ hf i (Finset.mem_insert_of_mem hi) r) pq.2)

private lemma continuousAt_charpoly_eval_smul_sub (W A : Matrix ι ι ℝ) (w : ℂ) :
    ContinuousAt
      (fun s : ℝ ↦ ((s • W - A).map Complex.ofRealHom).charpoly.eval w) 0 := by
  let p : ℝ → ℂ[X] := fun s ↦ ((s • W - A).map Complex.ofRealHom).charpoly
  have hev : (fun s : ℝ ↦ (p s).eval w) =
      fun s ↦ ∑ k ∈ Finset.range (Fintype.card ι + 1), (p s).coeff k * w ^ k := by
    ext s
    exact Polynomial.eval_eq_sum_range' (by rw [Matrix.charpoly_natDegree_eq_dim]; omega) w
  rw [hev]
  refine continuousAt_finset_sum_real _ fun k _ ↦ ContinuousAt.mul ?_ continuousAt_const
  have hentry_cont : ∀ i j : ι,
      ContinuousAt (fun s : ℝ ↦ ((s • W - A).map Complex.ofRealHom) i j) 0 := by
    intro i j
    have heq : (fun s : ℝ ↦ ((s • W - A).map Complex.ofRealHom) i j) =
        fun s : ℝ ↦ (s : ℂ) * (W i j : ℂ) - (A i j : ℂ) := by
      ext s
      simp
    rw [heq]
    exact ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).sub continuousAt_const)
  have hcharm_cont : ∀ i j : ι, ∀ m : ℕ,
      ContinuousAt (fun s : ℝ ↦ (((s • W - A).map Complex.ofRealHom).charmatrix i j).coeff m)
        0 := by
    intro i j m
    simp only [Matrix.charmatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C]
      refine continuousAt_const.sub ?_
      split_ifs
      · exact hentry_cont i i
      · exact continuousAt_const
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, Polynomial.coeff_neg,
        Polynomial.coeff_C]
      refine ContinuousAt.neg ?_
      split_ifs
      · exact hentry_cont i j
      · exact continuousAt_const
  have hdet_eq : ∀ s : ℝ, (p s).coeff k =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        (∏ i : ι, ((s • W - A).map Complex.ofRealHom).charmatrix (σ i) i).coeff k := by
    intro s
    change (((s • W - A).map Complex.ofRealHom).charpoly).coeff k = _
    rw [Matrix.charpoly, Matrix.det_apply, coeff_finset_sum_poly]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  simp_rw [hdet_eq]
  refine continuousAt_finset_sum_real _ fun σ _ ↦ continuousAt_const.mul ?_
  exact continuousAt_finset_prod_coeff_real Finset.univ (fun i _ m ↦ hcharm_cont (σ i) i m) k

private lemma pow_le_norm_multiset_prod_sub {δ : ℝ} (hδ : 0 ≤ δ) (w : ℂ) (m : Multiset ℂ)
    (hm : ∀ a ∈ m, δ ≤ ‖w - a‖) :
    δ ^ m.card ≤ ‖(m.map fun a ↦ w - a).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    have ha : δ ≤ ‖w - a‖ := hm a (Multiset.mem_cons_self a m)
    have ihm : δ ^ m.card ≤ ‖(m.map fun b ↦ w - b).prod‖ :=
      ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    exact mul_le_mul ha ihm (pow_nonneg hδ _) (norm_nonneg _)

/-- Remark 1.2 (`manuscript.tex:162-165`): if `W * B` is not nilpotent, then
`ϱ(P(t)) → ∞` as `t → ∞`. -/
theorem tendsto_realSpectralRadius_opP_atTop {W B : Matrix ι ι ℝ}
    (hNil : ¬ IsNilpotent (W * B)) :
    Tendsto (fun t : ℝ ↦ (opP W B t).realSpectralRadius) atTop atTop := by
  set A : Matrix ι ι ℝ := W * B
  obtain ⟨μ₀, hμ₀_root, hμ₀_ne⟩ := exists_nonzero_charpoly_root_of_not_isNilpotent hNil
  have hμ₀_pos : 0 < ‖μ₀‖ := norm_pos_iff.mpr hμ₀_ne
  set n : ℕ := Fintype.card ι
  have hneg_root : ((-A).map Complex.ofRealHom).charpoly.IsRoot (-μ₀) := by
    have hmem : μ₀ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not]
      exact hμ₀_root
    have hmap_neg : (-A).map Complex.ofRealHom = -(A.map Complex.ofRealHom) := by
      ext i j
      simp
    have hmem_neg : -μ₀ ∈ spectrum ℂ ((-A).map Complex.ofRealHom) := by
      rw [hmap_neg, spectrum.mem_iff]
      rw [spectrum.mem_iff] at hmem
      intro hunit
      apply hmem
      have hrew : algebraMap ℂ (Matrix ι ι ℂ) μ₀ - A.map Complex.ofRealHom =
          -(algebraMap ℂ (Matrix ι ι ℂ) (-μ₀) - (-A.map Complex.ofRealHom)) := by
        rw [map_neg]
        abel
      rw [hrew]
      exact hunit.neg
    rwa [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not] at hmem_neg
  have hcont := continuousAt_charpoly_eval_smul_sub W A (-μ₀)
  have hev0 : ((0 : ℝ) • W - A) = -A := by simp
  have hlim0 : ‖(((0 : ℝ) • W - A).map Complex.ofRealHom).charpoly.eval (-μ₀)‖ = 0 := by
    rw [hev0]
    exact norm_eq_zero.mpr hneg_root
  have hdelta_pos : 0 < (‖μ₀‖ / 2) ^ n := pow_pos (by linarith) n
  have hnhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      ‖((s • W - A).map Complex.ofRealHom).charpoly.eval (-μ₀)‖ < (‖μ₀‖ / 2) ^ n := by
    have htend : Tendsto
        (fun s : ℝ ↦ ‖((s • W - A).map Complex.ofRealHom).charpoly.eval (-μ₀)‖)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [hlim0] using hcont.norm.tendsto
    exact htend.eventually (gt_mem_nhds hdelta_pos)
  obtain ⟨s₀, hs₀_pos, hs₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hbound : ∀ t : ℝ, max 1 (2 * s₀⁻¹) ≤ t →
      t * (‖μ₀‖ / 2) ≤ (opP W B t).realSpectralRadius := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
    have ht_inv_lt : t⁻¹ < s₀ := by
      have h1 : 2 * s₀⁻¹ ≤ t := le_trans (le_max_right _ _) ht
      have hs₀_inv_pos : 0 < s₀⁻¹ := inv_pos.mpr hs₀_pos
      have h2 : s₀⁻¹ < t := by linarith
      exact inv_lt_of_inv_lt₀ hs₀_pos h2
    have hball : t⁻¹ ∈ Metric.ball (0 : ℝ) s₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr ht_pos)]
      exact ht_inv_lt
    have heval_lt :
        ‖((t⁻¹ • W - A).map Complex.ofRealHom).charpoly.eval (-μ₀)‖ < (‖μ₀‖ / 2) ^ n :=
      hs₀_ball hball
    set p : ℂ[X] := ((t⁻¹ • W - A).map Complex.ofRealHom).charpoly
    have hsplit : p.Splits := IsAlgClosed.splits p
    have hmon : p.Monic := Matrix.charpoly_monic _
    have hcard : p.roots.card = n :=
      hsplit.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim _)
    have hprod : p = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      hsplit.eq_prod_roots_of_monic hmon
    have hex_root : ∃ r ∈ p.roots, ‖-μ₀ - r‖ < ‖μ₀‖ / 2 := by
      by_contra hall
      push Not at hall
      have heval_prod :
          p.eval (-μ₀) = (p.roots.map fun a ↦ -μ₀ - a).prod := by
        conv_lhs => rw [hprod, Polynomial.eval_multiset_prod, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ ↦ ?_
        simp
      have hprod_ge : (‖μ₀‖ / 2) ^ n ≤ ‖p.eval (-μ₀)‖ := by
        rw [heval_prod, ← hcard]
        exact pow_le_norm_multiset_prod_sub (by linarith) (-μ₀) p.roots hall
      linarith
    obtain ⟨r, hr_mem, hr_close⟩ := hex_root
    have hr_spec : r ∈ spectrum ℂ ((t⁻¹ • W - A).map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not]
      exact (Polynomial.mem_roots hmon.ne_zero).mp hr_mem
    have hr_norm : ‖μ₀‖ / 2 ≤ ‖r‖ := by
      have htri : ‖-μ₀‖ ≤ ‖-μ₀ - r‖ + ‖r‖ := by
        calc
          ‖-μ₀‖ = ‖(-μ₀ - r) + r‖ := by ring_nf
          _ ≤ ‖-μ₀ - r‖ + ‖r‖ := norm_add_le _ _
      rw [norm_neg] at htri
      linarith
    have hrad_ge : ‖μ₀‖ / 2 ≤ (t⁻¹ • W - A).realSpectralRadius :=
      le_trans hr_norm (norm_le_realSpectralRadius hr_spec)
    rw [realSpectralRadius_opP_eq_mul W B ht_pos]
    exact mul_le_mul_of_nonneg_left hrad_ge ht_pos.le
  have hlin : Tendsto (fun t : ℝ ↦ t * (‖μ₀‖ / 2)) atTop atTop :=
    Tendsto.atTop_mul_const (by linarith : 0 < ‖μ₀‖ / 2) tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (max 1 (2 * s₀⁻¹))] with t ht
  exact hbound t ht

/-- Remark 1.2 consequence: if `W * B` is not nilpotent, then `P(t)` is not Schur stable for all
sufficiently large `t`. -/
theorem not_isSchurStable_opP_eventually_of_not_isNilpotent {W B : Matrix ι ι ℝ}
    (hNil : ¬ IsNilpotent (W * B)) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ¬ (opP W B t).IsSchurStable := by
  have hev := (tendsto_realSpectralRadius_opP_atTop hNil).eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨T, fun t ht hstab ↦ ?_⟩
  have hlt := (isSchurStable_iff_realSpectralRadius_lt_one (opP W B t)).mp hstab
  linarith [hT t ht]

/-- Remark 1.3 (`rmk:necessary`): if `W e = e` and `B e = 0`, then `P(t) e = e`. -/
lemma opP_mulVec_one_of_mulVec_one_eq_zero {W B : Matrix ι ι ℝ}
    (hWe : W *ᵥ (1 : ι → ℝ) = 1) (hBe : B *ᵥ (1 : ι → ℝ) = 0) (t : ℝ) :
    opP W B t *ᵥ (1 : ι → ℝ) = 1 := by
  rw [opP_def, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hBe, smul_zero, sub_zero, hWe]

/-- Remark 1.3 (`rmk:necessary`): if `W e = e` and `B e = 0` on a nonempty index type, then
`ϱ(P(t)) ≥ 1` and `P(t)` is not Schur stable for any `t`. -/
lemma not_isSchurStable_opP_of_mulVec_one_eq_zero [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hWe : W *ᵥ (1 : ι → ℝ) = 1) (hBe : B *ᵥ (1 : ι → ℝ) = 0) (t : ℝ) :
    1 ≤ (opP W B t).realSpectralRadius ∧ ¬ (opP W B t).IsSchurStable := by
  have h1 : (opP W B t *ᵥ (1 : ι → ℝ)) = (1 : ℝ) • (1 : ι → ℝ) := by
    rw [opP_mulVec_one_of_mulVec_one_eq_zero hWe hBe t, one_smul]
  have hne : (1 : ι → ℝ) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun h0 i
    simp at this
  have hle : 1 ≤ (opP W B t).realSpectralRadius := by
    simpa using Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hne h1
  refine ⟨hle, fun hstab ↦ ?_⟩
  have hlt := (isSchurStable_iff_realSpectralRadius_lt_one (opP W B t)).mp hstab
  linarith

/-- Remark 1.3 (`rmk:necessary`): if `W e = e`, `B e = 0`, and `I + t B` is invertible, then
`(I + t B)⁻¹ e = e` and `R(t) e = e`. -/
lemma opR_mulVec_one_of_mulVec_one_eq_zero {W B : Matrix ι ι ℝ} {t : ℝ}
    (hWe : W *ᵥ (1 : ι → ℝ) = 1) (hBe : B *ᵥ (1 : ι → ℝ) = 0)
    (hUnit : IsUnit (1 + t • B)) :
    (1 + t • B)⁻¹ *ᵥ (1 : ι → ℝ) = 1 ∧ opR W B t *ᵥ (1 : ι → ℝ) = 1 := by
  have h1B : (1 + t • B) *ᵥ (1 : ι → ℝ) = 1 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hBe, smul_zero, add_zero]
  have hdet : IsUnit (1 + t • B).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hinv : (1 + t • B)⁻¹ *ᵥ (1 : ι → ℝ) = 1 := by
    calc
      (1 + t • B)⁻¹ *ᵥ (1 : ι → ℝ) = (1 + t • B)⁻¹ *ᵥ ((1 + t • B) *ᵥ 1) := by rw [h1B]
      _ = ((1 + t • B)⁻¹ * (1 + t • B)) *ᵥ 1 := Matrix.mulVec_mulVec _ _ _
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  refine ⟨hinv, ?_⟩
  have h2W : (2 • W - 1) *ᵥ (1 : ι → ℝ) = 1 := by
    ext i
    have hi := congrFun hWe i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.one_apply, nsmul_eq_mul,
      Nat.cast_ofNat, two_mul, Matrix.add_mulVec, Pi.add_apply] at hi ⊢
    rw [hi]
    ring
  rw [opR_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hWe,
    ← Matrix.mulVec_mulVec, h2W, hinv]
  ext i
  simp

/-- Remark 1.3 (`rmk:necessary`): if `W e = e`, `B e = 0`, and `I + t B` is invertible on a
nonempty index type, then `ϱ(R(t)) ≥ 1` and `R(t)` is not Schur stable. -/
lemma not_isSchurStable_opR_of_mulVec_one_eq_zero [Nonempty ι] {W B : Matrix ι ι ℝ} {t : ℝ}
    (hWe : W *ᵥ (1 : ι → ℝ) = 1) (hBe : B *ᵥ (1 : ι → ℝ) = 0)
    (hUnit : IsUnit (1 + t • B)) :
    1 ≤ (opR W B t).realSpectralRadius ∧ ¬ (opR W B t).IsSchurStable := by
  have h1 : (opR W B t *ᵥ (1 : ι → ℝ)) = (1 : ℝ) • (1 : ι → ℝ) := by
    rw [(opR_mulVec_one_of_mulVec_one_eq_zero hWe hBe hUnit).2, one_smul]
  have hne : (1 : ι → ℝ) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun h0 i
    simp at this
  have hle : 1 ≤ (opR W B t).realSpectralRadius := by
    simpa using Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hne h1
  refine ⟨hle, fun hstab ↦ ?_⟩
  have hlt := (isSchurStable_iff_realSpectralRadius_lt_one (opR W B t)).mp hstab
  linarith

/-- The normalized left Perron eigenvector `π` of an irreducible row-stochastic matrix `W` on a
nonempty finite index type (`π > 0`, `πᵀ W = πᵀ`, `πᵀ e = 1`). -/
noncomputable def leftPerronVec [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) : ι → ℝ :=
  (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hStoch hIrr).choose

lemma leftPerronVec_pos [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) (i : ι) :
    0 < leftPerronVec hIrr hStoch i := by
  rw [leftPerronVec]
  exact (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    hStoch hIrr).choose_spec.1.1 i

lemma sum_leftPerronVec [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) :
    ∑ i : ι, leftPerronVec hIrr hStoch i = 1 := by
  rw [leftPerronVec]
  exact (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    hStoch hIrr).choose_spec.1.2.1

lemma dotProduct_leftPerronVec_one [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) :
    leftPerronVec hIrr hStoch ⬝ᵥ (1 : ι → ℝ) = 1 := by
  simpa [dotProduct] using sum_leftPerronVec hIrr hStoch

lemma vecMul_leftPerronVec [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) :
    leftPerronVec hIrr hStoch ᵥ* W = leftPerronVec hIrr hStoch := by
  rw [leftPerronVec]
  exact (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    hStoch hIrr).choose_spec.1.2.2

lemma transpose_mulVec_leftPerronVec [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) :
    Wᵀ *ᵥ leftPerronVec hIrr hStoch = leftPerronVec hIrr hStoch := by
  rw [Matrix.mulVec_transpose]
  exact vecMul_leftPerronVec hIrr hStoch

lemma leftPerronVec_unique [Nonempty ι] {W : Matrix ι ι ℝ}
    (hIrr : W.IsIrreducible) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_eig : Wᵀ *ᵥ π = π) (hπ_sum : π ⬝ᵥ (1 : ι → ℝ) = 1) :
    π = leftPerronVec hIrr hStoch := by
  rw [leftPerronVec]
  refine (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    hStoch hIrr).choose_spec.2 π ⟨hπ_pos, ?_, ?_⟩
  · simpa [dotProduct] using hπ_sum
  · simpa [Matrix.mulVec_transpose] using hπ_eig

end BasicAPI

/-- Conjecture 1.1 (`conjecture`, `arXiv:2509.06715`): if `W` is primitive and row-stochastic,
and `B` is positive semidefinite with `B e ≤ ϱ(B) e` and `πᵀ B e > 0` where `π` is the normalized
left Perron eigenvector of `W`, then `P(t)` and `R(t)` are Schur stable for all
`0 < t < 2 / ϱ(B)`. -/
def SchurStabilityConjecture : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W B : Matrix ι ι ℝ) (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι),
    B.PosSemidef →
    (∀ i, (B *ᵥ (1 : ι → ℝ)) i ≤ B.realSpectralRadius) →
    0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) →
    ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
      IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable

lemma schurStabilityConjecture_def :
    SchurStabilityConjecture.{u} =
      (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (W B : Matrix ι ι ℝ) (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι),
        B.PosSemidef →
        (∀ i, (B *ᵥ (1 : ι → ℝ)) i ≤ B.realSpectralRadius) →
        0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) →
        ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
          IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable) := by
  rw [SchurStabilityConjecture]

@[simp]
lemma schurStabilityConjecture_iff :
    SchurStabilityConjecture.{u} ↔
      (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (W B : Matrix ι ι ℝ) (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι),
        B.PosSemidef →
        (∀ i, (B *ᵥ (1 : ι → ℝ)) i ≤ B.realSpectralRadius) →
        0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (B *ᵥ (1 : ι → ℝ)) →
        ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
          IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable) := by
  rw [SchurStabilityConjecture]

end

end Papers.arxiv_2509_06715
