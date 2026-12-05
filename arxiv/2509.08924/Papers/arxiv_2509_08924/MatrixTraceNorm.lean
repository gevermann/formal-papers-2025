module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Hilbert–Schmidt Inner Product, Trace-Norm Bounds, and Jordan Decomposition

Establishes the Hilbert–Schmidt inner product $\langle A, B \rangle = \mathrm{Tr}(A^\dagger B)$,
quadratic-form positivity characterizations, matrix-unit trace-norm estimates, Loewner dominance
bounds by trace norm, and positive/negative spectral Jordan decompositions on
$\mathbb{M}_D = M_D(\mathbb{C})$ used throughout Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».hsInner`: Hilbert–Schmidt inner product
  $\langle A, B \rangle = \mathrm{Tr}(A^\dagger B)$.
* `Papers.«arxiv-2509.08924».outerProductMatrix`: rank-one outer product $x x^\dagger$.
* `Papers.«arxiv-2509.08924».hsInner_nonneg_of_posSemidef`,
  `re_hsInner_pos_of_posSemidef_of_posDef`: self-duality and strict pairing of positive cones.
* `Papers.«arxiv-2509.08924».norm_entry_le_traceNorm`, `traceNorm_single_one_le`,
  `traceNorm_le_sum_norm_entry`, `le_traceNorm_smul_one_of_isHermitian`,
  `norm_trace_mul_le_traceNorm_of_isHermitian_of_posSemidef`: entrywise and variational bounds.
* `Papers.«arxiv-2509.08924».exists_posSemidef_jordan_decomposition`: orthogonal positive/negative
  part decomposition $H = H_+ - H_-$ with $\|H_+\|_1 + \|H_-\|_1 = \|H\|_1$.

## Source correspondence

Corresponds to matrix analysis background in `Sections/2_prelim.tex`,
Section `\label{section:q_operations}`, Equations (2.2)–(2.4).

-/

public section

open Matrix Unitary
open scoped ComplexOrder

namespace Papers.arxiv_2509_08924

/-- Hilbert–Schmidt inner product `⟪A, B⟫ = Tr(Aᴴ * B)` on `D × D` complex matrices. -/
def hsInner {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) : ℂ :=
  (Aᴴ * B).trace

lemma hsInner_def {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner A B = (Aᴴ * B).trace := by rfl

@[simp, grind =]
lemma hsInner_conj_symm {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    starRingEnd ℂ (hsInner B A) = hsInner A B := by
  rw [hsInner_def, hsInner_def]
  change star (Bᴴ * A).trace = (Aᴴ * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma hsInner_add_left {D : ℕ} (A₁ A₂ B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  rw [hsInner_def, hsInner_def, hsInner_def, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.trace_add]

lemma hsInner_add_right {D : ℕ} (A B₁ B₂ : Matrix (Fin D) (Fin D) ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  rw [hsInner_def, hsInner_def, hsInner_def, Matrix.mul_add, Matrix.trace_add]

lemma hsInner_smul_left {D : ℕ} (c : ℂ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner (c • A) B = starRingEnd ℂ c * hsInner A B := by
  rw [hsInner_def, hsInner_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    Complex.star_def, smul_eq_mul]

lemma hsInner_smul_right {D : ℕ} (c : ℂ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  rw [hsInner_def, hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

@[simp]
lemma hsInner_one_left {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner (1 : Matrix (Fin D) (Fin D) ℂ) B = B.trace := by
  rw [hsInner_def, Matrix.conjTranspose_one, Matrix.one_mul]

@[simp]
lemma hsInner_one_right {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    hsInner A (1 : Matrix (Fin D) (Fin D) ℂ) = Aᴴ.trace := by
  rw [hsInner_def, Matrix.mul_one]

/-- Rank-one outer product matrix `x * xᴴ` with entries `x i * star (x j)`. -/
def outerProductMatrix {D : ℕ} (x : Fin D → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ x i * star (x j)

lemma outerProductMatrix_def {D : ℕ} (x : Fin D → ℂ) :
    outerProductMatrix x = Matrix.of fun i j ↦ x i * star (x j) := by rfl

@[simp]
lemma outerProductMatrix_apply {D : ℕ} (x : Fin D → ℂ) (i j : Fin D) :
    outerProductMatrix x i j = x i * star (x j) := by rfl

lemma outerProductMatrix_posSemidef {D : ℕ} (x : Fin D → ℂ) :
    (outerProductMatrix x).PosSemidef := by
  have hherm : (outerProductMatrix x).IsHermitian := by
    ext i j
    simp [outerProductMatrix_def, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun y ↦ ?_
  have hval : star y ⬝ᵥ outerProductMatrix x *ᵥ y =
      (∑ i : Fin D, star (y i) * x i) * star (∑ j : Fin D, star (y j) * x j) := by
    simp only [outerProductMatrix_def, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

lemma outerProductMatrix_ne_zero {D : ℕ} {x : Fin D → ℂ} (hx : x ≠ 0) :
    outerProductMatrix x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  intro h0
  have hii := congrFun (congrFun h0 i) i
  rw [outerProductMatrix_apply, Matrix.zero_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow] at hii
  exact hi (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hii)))

lemma hsInner_outerProductMatrix_left {D : ℕ} (x : Fin D → ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    hsInner (outerProductMatrix x) M = star x ⬝ᵥ M *ᵥ x := by
  rw [hsInner_def, (outerProductMatrix_posSemidef x).isHermitian.eq]
  simp only [outerProductMatrix_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Imaginary part of a Hermitian quadratic form vanishes identically. -/
lemma im_dotProduct_mulVec_of_isHermitian {D : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.IsHermitian) (x : Fin D → ℂ) :
    Complex.im (star x ⬝ᵥ M *ᵥ x) = 0 := by
  have hconj : starRingEnd ℂ (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    rw [← hsInner_outerProductMatrix_left, hsInner_conj_symm, hsInner_def, hsInner_def, hM.eq,
      (outerProductMatrix_posSemidef x).isHermitian.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma dotProduct_single_mulVec_single {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ)
    (a b : Fin D) (c₁ c₂ : ℂ) :
    star (Pi.single a c₁) ⬝ᵥ M *ᵥ Pi.single b c₂ = star c₁ * M a b * c₂ := by
  rw [dotProduct, Fintype.sum_eq_single a]
  · simp only [Pi.star_apply, Pi.single_eq_same, mulVec, dotProduct]
    rw [Fintype.sum_eq_single b]
    · simp [mul_assoc]
    · intro k hk; simp [Pi.single_eq_of_ne hk]
  · intro k hk; simp [Pi.single_eq_of_ne hk]

/-- Polarization criterion: if `Im (yᴴ M y) = 0` for all `y`, then `M` is Hermitian. -/
lemma isHermitian_of_dotProduct_mulVec_im_zero {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℂ)
    (him : ∀ y : Fin D → ℂ, Complex.im (star y ⬝ᵥ M *ᵥ y) = 0) :
    M.IsHermitian := by
  have hquad : ∀ a b : Fin D, ∀ c : ℂ,
      star (Pi.single a (1 : ℂ) + Pi.single b c) ⬝ᵥ M *ᵥ (Pi.single a (1 : ℂ) + Pi.single b c) =
      M a a + c * M a b + star c * M b a + (star c * c) * M b b := by
    intro a b c
    rw [star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
      dotProduct_single_mulVec_single, dotProduct_single_mulVec_single,
      dotProduct_single_mulVec_single, dotProduct_single_mulVec_single]
    simp only [star_one]
    ring
  have hdiag : ∀ a : Fin D, Complex.im (M a a) = 0 := by
    intro a
    have h := him (Pi.single a 1)
    rw [dotProduct_single_mulVec_single] at h
    simpa using h
  ext i j
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  have h1 := him (Pi.single i 1 + Pi.single j 1)
  rw [hquad i j 1] at h1
  simp only [star_one, one_mul, Complex.add_im, hdiag i, hdiag j] at h1
  have h2 := him (Pi.single i 1 + Pi.single j Complex.I)
  rw [hquad i j Complex.I] at h2
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI] at h2
  have hII : -Complex.I * Complex.I = (1 : ℂ) := by simp
  rw [hII] at h2
  simp only [one_mul, neg_mul, Complex.add_im, Complex.neg_im, Complex.I_mul_im,
    hdiag i, hdiag j] at h2
  apply Complex.ext
  · simp [Complex.conj_re]; linarith
  · simp [Complex.conj_im]; linarith

/-- Two-sided real quadratic form criterion for positive semidefiniteness. -/
lemma posSemidef_of_dotProduct_mulVec_real_nonneg {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℂ)
    (hreal : ∀ y : Fin D → ℂ,
      0 ≤ Complex.re (star y ⬝ᵥ M *ᵥ y) ∧ Complex.im (star y ⬝ᵥ M *ᵥ y) = 0) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_dotProduct_mulVec_im_zero M fun y ↦ (hreal y).2) fun y ↦ ?_
  rw [Complex.nonneg_iff]
  exact ⟨(hreal y).1, (hreal y).2.symm⟩

/-- Two-sided real quadratic form criterion for positive definiteness. -/
lemma posDef_of_dotProduct_mulVec_real_pos {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℂ)
    (him : ∀ y : Fin D → ℂ, Complex.im (star y ⬝ᵥ M *ᵥ y) = 0)
    (hpos : ∀ y : Fin D → ℂ, y ≠ 0 → 0 < Complex.re (star y ⬝ᵥ M *ᵥ y)) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_dotProduct_mulVec_im_zero M him) fun y hy ↦ ?_
  rw [Complex.pos_iff]
  exact ⟨hpos y hy, (him y).symm⟩

private lemma hsInner_eq_sum_eigenvalues {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner A B = ∑ i : Fin D, (hA.eigenvalues i : ℂ) *
      ((hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ * B *
        (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)) i i := by
  rw [hsInner_def, hA.eq]
  conv_lhs => rw [hA.spectral_theorem]
  let U : Matrix (Fin D) (Fin D) ℂ := hA.eigenvectorUnitary.1
  let Dmat : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  change (U * Dmat * Uᴴ * B).trace = ∑ i : Fin D, (hA.eigenvalues i : ℂ) * (Uᴴ * B * U) i i
  have hassoc : U * Dmat * Uᴴ * B = U * (Dmat * (Uᴴ * B)) := by simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm U]
  simp [Dmat, Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

private lemma posDef_conjTranspose_mul_mul_unitary {D : ℕ} {B U : Matrix (Fin D) (Fin D) ℂ}
    (hB : B.PosDef) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    (Uᴴ * B * U).PosDef := by
  have hherm : (Uᴴ * B * U).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.mul_assoc, hB.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hUx : U *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have h1 := congrArg (Uᴴ *ᵥ ·) h0
    rw [mulVec_mulVec, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, one_mulVec,
      mulVec_zero] at h1
    exact h1
  have hquad : star x ⬝ᵥ (Uᴴ * B * U) *ᵥ x = star (U *ᵥ x) ⬝ᵥ B *ᵥ (U *ᵥ x) := by
    simp [Matrix.mul_assoc, dotProduct_mulVec, star_mulVec]
  rw [hquad]
  exact hB.dotProduct_mulVec_pos hUx

/-- For two positive semidefinite matrices `A` and `B`, `0 ≤ Re Tr(Aᴴ * B)` and
`Im Tr(Aᴴ * B) = 0`. -/
lemma hsInner_nonneg_of_posSemidef {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (hsInner A B) ∧ Complex.im (hsInner A B) = 0 := by
  have him : Complex.im (hsInner A B) = 0 := by
    have hconj : starRingEnd ℂ (hsInner A B) = hsInner A B := by
      rw [hsInner_conj_symm, hsInner_def, hsInner_def, hA.isHermitian.eq, hB.isHermitian.eq,
        Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  refine ⟨?_, him⟩
  let U : Matrix (Fin D) (Fin D) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  rw [hsInner_eq_sum_eigenvalues hA.isHermitian B, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hUHU : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hd := hUHU.diag_nonneg (i := i)
  have hii : 0 ≤ Complex.re ((Uᴴ * B * U) i i) := (Complex.nonneg_iff.mp hd).1
  have him' : Complex.im ((Uᴴ * B * U) i i) = 0 := (Complex.nonneg_iff.mp hd).2.symm
  simp [U, Complex.mul_re, him', mul_nonneg (hA.eigenvalues_nonneg i) hii]

lemma re_hsInner_nonneg_of_posSemidef {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Complex.re (hsInner A B) :=
  (hsInner_nonneg_of_posSemidef hA hB).1

/-- If `A` is positive semidefinite and `B` is positive definite with `A ≠ 0`, then
`0 < Re Tr(Aᴴ * B)`. -/
lemma re_hsInner_pos_of_posSemidef_of_posDef {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.PosSemidef) (hA0 : A ≠ 0) (hB : B.PosDef) :
    0 < Complex.re (hsInner A B) := by
  let U : Matrix (Fin D) (Fin D) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  rw [hsInner_eq_sum_eigenvalues hA.isHermitian B, Complex.re_sum]
  have hUHU : (Uᴴ * B * U).PosDef :=
    posDef_conjTranspose_mul_mul_unitary hB hA.isHermitian.eigenvectorUnitary.2
  have hex : ∃ i₀ : Fin D, 0 < hA.isHermitian.eigenvalues i₀ := by
    by_contra! hle
    apply hA0
    rw [hA.isHermitian.spectral_theorem]
    have hdiag0 :
        Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) =
        (0 : Matrix (Fin D) (Fin D) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [le_antisymm (hle i) (hA.eigenvalues_nonneg i)]
      · simp [hij]
    rw [Unitary.conjStarAlgAut_apply, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm_nonneg : ∀ i ∈ Finset.univ,
      0 ≤ Complex.re ((hA.isHermitian.eigenvalues i : ℂ) * (Uᴴ * B * U) i i) := fun i _ ↦ by
    have hd := hUHU.posSemidef.diag_nonneg (i := i)
    have hii : 0 ≤ Complex.re ((Uᴴ * B * U) i i) := (Complex.nonneg_iff.mp hd).1
    have him : Complex.im ((Uᴴ * B * U) i i) = 0 := (Complex.nonneg_iff.mp hd).2.symm
    simp [U, Complex.mul_re, him, mul_nonneg (hA.eigenvalues_nonneg i) hii]
  have hi₀_pos :
      0 < Complex.re ((hA.isHermitian.eigenvalues i₀ : ℂ) * (Uᴴ * B * U) i₀ i₀) := by
    have hd0 := hUHU.diag_pos (i := i₀)
    have hii : 0 < Complex.re ((Uᴴ * B * U) i₀ i₀) := (Complex.pos_iff.mp hd0).1
    have him : Complex.im ((Uᴴ * B * U) i₀ i₀) = 0 := (Complex.pos_iff.mp hd0).2.symm
    simp [U, Complex.mul_re, him, mul_pos hi₀ hii]
  exact Finset.sum_pos' hterm_nonneg ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩

private lemma unitary_row_sq_sum {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (i : Fin D) :
    ∑ l : Fin D, ‖U i l‖ ^ 2 = 1 := by
  have hii : (U * Uᴴ) i i = 1 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, Matrix.one_apply_eq]
  have hre := congrArg Complex.re hii
  rw [Complex.one_re, Matrix.mul_apply, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

private lemma unitary_col_sq_sum {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (i : Fin D) :
    ∑ k : Fin D, ‖U k i‖ ^ 2 = 1 := by
  have hii : (Uᴴ * U) i i = 1 := by
    rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.one_apply_eq]
  have hre := congrArg Complex.re hii
  rw [Complex.one_re, Matrix.mul_apply, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma unitary_entry_norm_le_one {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (i j : Fin D) : ‖U i j‖ ≤ 1 := by
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← unitary_row_sq_sum hU i]
    exact Finset.single_le_sum (f := fun l : Fin D ↦ ‖U i l‖ ^ 2)
      (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

/-- Entrywise norm bound by trace norm: `‖A i j‖ ≤ A.traceNorm`. -/
lemma norm_entry_le_traceNorm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    ‖A i j‖ ≤ A.traceNorm := by
  classical
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let Um : Matrix (Fin D) (Fin D) ℂ := U
  let Vm : Matrix (Fin D) (Fin D) ℂ := V
  have hAij : A i j = ∑ k : Fin D, Um i k *
      ((Matrix.toEuclideanLin A).singularValues k : ℂ) * Vm k j := by
    have h := congrFun (congrFun hA i) j
    simpa [Um, Vm, Matrix.mul_apply, Matrix.diagonal] using h
  rw [hAij, Matrix.traceNorm_eq_sum_singularValues_fin]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hσ := (Matrix.toEuclideanLin A).singularValues_nonneg k
  have hnorm_σ : ‖((Matrix.toEuclideanLin A).singularValues k : ℂ)‖ =
      (Matrix.toEuclideanLin A).singularValues k := by
    rw [Complex.norm_real, Real.norm_of_nonneg hσ]
  rw [norm_mul, norm_mul, hnorm_σ]
  calc ‖Um i k‖ * (Matrix.toEuclideanLin A).singularValues k * ‖Vm k j‖
      ≤ 1 * (Matrix.toEuclideanLin A).singularValues k * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (unitary_entry_norm_le_one U.2 i k) hσ)
          (unitary_entry_norm_le_one V.2 k j) (norm_nonneg _) (mul_nonneg zero_le_one hσ)
    _ = (Matrix.toEuclideanLin A).singularValues k := by ring

/-- Trace norm of `Matrix.single i j (1 : ℂ)` is at most `1`. -/
lemma traceNorm_single_one_le {D : ℕ} (i j : Fin D) :
    (Matrix.single i j (1 : ℂ)).traceNorm ≤ 1 := by
  classical
  let E := Matrix.single i j (1 : ℂ)
  obtain ⟨U, V, hE⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary E
  let Um : Matrix (Fin D) (Fin D) ℂ := U
  let Vm : Matrix (Fin D) (Fin D) ℂ := V
  let Dmat : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.diagonal fun k : Fin D ↦ ((Matrix.toEuclideanLin E).singularValues k : ℂ)
  have hE' : E = Um * Dmat * Vm := hE
  have hdiag : Dmat = Umᴴ * E * Vmᴴ := by
    calc Dmat
        = (Umᴴ * Um) * Dmat * (Vm * Vmᴴ) := by
          rw [← star_eq_conjTranspose, ← star_eq_conjTranspose,
            Unitary.star_mul_self_of_mem U.2, Unitary.mul_star_self_of_mem V.2,
            Matrix.one_mul, Matrix.mul_one]
      _ = Umᴴ * (Um * Dmat * Vm) * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = Umᴴ * E * Vmᴴ := by rw [← hE']
  rw [Matrix.traceNorm_eq_sum_singularValues_fin]
  have hsum_re :
      ∑ k : Fin D, (Matrix.toEuclideanLin E).singularValues k =
      Complex.re (Umᴴ * E * Vmᴴ).trace := by
    rw [← hdiag]
    simp [Dmat, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [hsum_re]
  have hprod : (Umᴴ * E * Vmᴴ).trace = ∑ k : Fin D, Umᴴ k i * Vmᴴ j k := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_eq_single j]
    · congr 1
      rw [Fintype.sum_eq_single i]
      · simp [E, Matrix.single]
      · intro a ha
        have hEa : E a j = 0 := by simp [E, Matrix.single, ha.symm]
        rw [hEa, mul_zero]
    · intro b hb
      have h0 : ∑ x : Fin D, Umᴴ k x * E x b = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hEb : E x b = 0 := by simp [E, Matrix.single, hb.symm]
          rw [hEb, mul_zero]
      rw [h0, zero_mul]
  rw [hprod]
  have hUcol : ∑ k : Fin D, ‖Umᴴ k i‖ ^ 2 = 1 := by
    have h1 := unitary_row_sq_sum U.2 i
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [Um]
  have hVrow : ∑ k : Fin D, ‖Vmᴴ j k‖ ^ 2 = 1 := by
    have h1 := unitary_col_sq_sum V.2 j
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [Vm]
  calc Complex.re (∑ k : Fin D, Umᴴ k i * Vmᴴ j k)
      ≤ ‖∑ k : Fin D, Umᴴ k i * Vmᴴ j k‖ := Complex.re_le_norm _
    _ ≤ ∑ k : Fin D, ‖Umᴴ k i‖ * ‖Vmᴴ j k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
    _ ≤ (∑ k : Fin D, ‖Umᴴ k i‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∑ k : Fin D, ‖Vmᴴ j k‖ ^ 2) ^ (1 / 2 : ℝ) := by
        have hcs := Real.inner_le_Lp_mul_Lq Finset.univ
          (fun k ↦ ‖Umᴴ k i‖) (fun k ↦ ‖Vmᴴ j k‖) Real.HolderConjugate.two_two
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.rpow_two] using hcs
    _ = 1 := by rw [hUcol, hVrow]; norm_num

/-- Subadditivity of matrix trace norm over finite sums. -/
lemma traceNorm_sum_le {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin D) (Fin D) ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep := Matrix.traceNorm_add_le (f a) (∑ i ∈ s, f i)
    linarith

/-- Expansion of a matrix in the standard matrix-unit basis `Matrix.single i j 1`. -/
lemma matrix_eq_sum_single {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    X = ∑ i : Fin D, ∑ j : Fin D, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · simp [Matrix.single]
    · intro k hk
      have h0 : Matrix.single a k (1 : ℂ) a b = 0 := by simp [Matrix.single, hk]
      rw [h0, mul_zero]
  · intro k hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : Matrix.single k l (1 : ℂ) a b = 0 := by simp [Matrix.single, hk]
    rw [h0, mul_zero]

/-- Hilbert–Schmidt inner product with a matrix unit extracts the corresponding matrix entry. -/
lemma hsInner_single_one_left {D : ℕ} (i j : Fin D) (A : Matrix (Fin D) (Fin D) ℂ) :
    hsInner (Matrix.single i j (1 : ℂ)) A = A i j := by
  rw [hsInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_eq_single j]
  · rw [Fintype.sum_eq_single i]
    · simp [Matrix.single]
    · intro k hk
      have h0 : Matrix.single i j (1 : ℂ) k j = 0 := by simp [Matrix.single, hk.symm]
      rw [h0, star_zero, zero_mul]
  · intro k hk
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : Matrix.single i j (1 : ℂ) l k = 0 := by simp [Matrix.single, hk.symm]
    rw [h0, star_zero, zero_mul]

/-- Trace norm is bounded by the $\ell^1$ sum of matrix entry norms. -/
lemma traceNorm_le_sum_norm_entry {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    A.traceNorm ≤ ∑ i : Fin D, ∑ j : Fin D, ‖A i j‖ := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Matrix.traceNorm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (traceNorm_single_one_le i j)

/-- Quadratic form bound: `|Re (star x ⬝ᵥ A *ᵥ x)| ≤ A.traceNorm * ‖x‖₂^2` for Hermitian `A`. -/
lemma abs_re_dotProduct_mulVec_le_traceNorm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) (x : Fin D → ℂ) :
    |Complex.re (star x ⬝ᵥ A *ᵥ x)| ≤ A.traceNorm * ∑ i : Fin D, ‖x i‖ ^ 2 := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hA.eigenvectorUnitary.1
  let y : Fin D → ℂ := Uᴴ *ᵥ x
  have hdiag :
      star x ⬝ᵥ A *ᵥ x = ∑ i : Fin D, (hA.eigenvalues i : ℂ) * ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    have hy :
        star x ⬝ᵥ (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) *ᵥ x =
        star y ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ y := by
      simp [y, U, Matrix.mul_assoc, dotProduct_mulVec, star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [hy]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (y i) * ((hA.eigenvalues i : ℂ) * y i) =
      (hA.eigenvalues i : ℂ) * ((‖y i‖ ^ 2 : ℝ) : ℂ)
    rw [mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) (y i)) (y i), Complex.mul_conj',
      ← Complex.ofReal_pow]
  have hnormy : ∑ i : Fin D, ‖y i‖ ^ 2 = ∑ i : Fin D, ‖x i‖ ^ 2 := by
    have hyy : star y ⬝ᵥ y = star x ⬝ᵥ x := by
      calc star y ⬝ᵥ y = star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) := rfl
        _ = star x ⬝ᵥ (U * Uᴴ) *ᵥ x := by
            simp [star_mulVec, dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star x ⬝ᵥ x := by
            rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2,
              one_mulVec]
    have hre := congrArg Complex.re hyy
    rw [dotProduct, dotProduct, Complex.re_sum, Complex.re_sum] at hre
    have hterm : ∀ v : Fin D → ℂ, ∀ i : Fin D,
        Complex.re (star v i * v i) = ‖v i‖ ^ 2 := fun v i ↦ by
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simp_rw [hterm] at hre
    exact hre
  rw [hdiag, Complex.re_sum, hA.traceNorm_eq_sum_abs_eigenvalues, ← hnormy, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hre_term :
      Complex.re ((hA.eigenvalues i : ℂ) * ((‖y i‖ ^ 2 : ℝ) : ℂ)) =
        hA.eigenvalues i * ‖y i‖ ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_term, abs_mul, abs_of_nonneg (sq_nonneg (‖y i‖))]
  have hle_sum : |hA.eigenvalues i| ≤ ∑ j : Fin D, |hA.eigenvalues j| :=
    Finset.single_le_sum (f := fun j : Fin D ↦ |hA.eigenvalues j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right hle_sum (sq_nonneg (‖y i‖))

/-- For a Hermitian matrix `A` with `A.traceNorm ≤ R`, `A ≤ R • 1` in Loewner order. -/
lemma le_traceNorm_smul_one_of_isHermitian {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) {R : ℝ} (hR : A.traceNorm ≤ R) :
    ((R : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A).PosSemidef := by
  have hherm : ((R : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hA.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hxA : Complex.re (star x ⬝ᵥ A *ᵥ x) ≤ A.traceNorm * ∑ i : Fin D, ‖x i‖ ^ 2 :=
    (le_abs_self _).trans (abs_re_dotProduct_mulVec_le_traceNorm hA x)
  have hxR : star x ⬝ᵥ ((R : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A) *ᵥ x =
      ((R : ℂ) * ∑ i : Fin D, ((‖x i‖ ^ 2 : ℝ) : ℂ)) - star x ⬝ᵥ A *ᵥ x := by
    have h1mul : ((R : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) *ᵥ x = (R : ℂ) • x := by
      rw [smul_mulVec, one_mulVec]
    rw [sub_mulVec, dotProduct_sub, h1mul, dotProduct_smul, smul_eq_mul]
    congr 2
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, mul_comm (star (x i)) (x i), Complex.star_def, Complex.mul_conj',
      Complex.ofReal_pow]
  have him0 :
      Complex.im (star x ⬝ᵥ ((R : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A) *ᵥ x) = 0 :=
    im_dotProduct_mulVec_of_isHermitian hherm x
  rw [Complex.nonneg_iff]
  refine ⟨?_, him0.symm⟩
  rw [hxR, Complex.sub_re]
  have h1 : Complex.re ((R : ℂ) * ∑ i : Fin D, ((‖x i‖ ^ 2 : ℝ) : ℂ)) =
      R * ∑ i : Fin D, ‖x i‖ ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1]
  have h2 : A.traceNorm * ∑ i : Fin D, ‖x i‖ ^ 2 ≤ R * ∑ i : Fin D, ‖x i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Variational trace bound `‖Tr(A * B)‖ ≤ A.traceNorm` for Hermitian `A` and PSD `B` with
`Tr(B) = 1`. -/
lemma norm_trace_mul_le_traceNorm_of_isHermitian_of_posSemidef {D : ℕ}
    {A B : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hBtr : B.trace = 1) :
    ‖(A * B).trace‖ ≤ A.traceNorm := by
  have hle : ((A.traceNorm : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A).PosSemidef :=
    le_traceNorm_smul_one_of_isHermitian hA le_rfl
  have hge : ((A.traceNorm : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) + A).PosSemidef := by
    have hnegA : (-A).IsHermitian := hA.neg
    have hnorm : (-A).traceNorm ≤ A.traceNorm := by rw [Matrix.traceNorm_neg]
    simpa [sub_eq_add_neg] using le_traceNorm_smul_one_of_isHermitian hnegA hnorm
  have h1 : 0 ≤ Complex.re (hsInner B ((A.traceNorm : ℂ) • 1 - A)) :=
    re_hsInner_nonneg_of_posSemidef hB hle
  have h2 : 0 ≤ Complex.re (hsInner B ((A.traceNorm : ℂ) • 1 + A)) :=
    re_hsInner_nonneg_of_posSemidef hB hge
  have him : Complex.im (A * B).trace = 0 := by
    have hconj : starRingEnd ℂ (A * B).trace = (A * B).trace := by
      change star (A * B).trace = (A * B).trace
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
        hB.isHermitian.eq, Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  have hre_le : |Complex.re (A * B).trace| ≤ A.traceNorm := by
    have hB1 : hsInner B (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
      rw [hsInner_one_right, hB.isHermitian.eq, hBtr]
    have hBA : hsInner B A = (A * B).trace := by
      rw [hsInner_def, hB.isHermitian.eq, Matrix.trace_mul_comm]
    rw [hsInner_add_right, hsInner_smul_right, hB1, hBA, mul_one] at h2
    have hsub : hsInner B ((A.traceNorm : ℂ) • 1 - A) = (A.traceNorm : ℂ) - (A * B).trace := by
      rw [sub_eq_add_neg, hsInner_add_right, hsInner_smul_right, hB1, mul_one,
        ← neg_one_smul ℂ A, hsInner_smul_right, hBA]
      ring
    rw [hsub] at h1
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm_eq : ‖(A * B).trace‖ = |Complex.re (A * B).trace| := by
    calc ‖(A * B).trace‖
        = ‖(Complex.re (A * B).trace : ℂ)‖ := by
            conv_lhs => rw [← Complex.re_add_im (A * B).trace, him, Complex.ofReal_zero,
              zero_mul, add_zero]
      _ = |Complex.re (A * B).trace| := by simp
  rw [hnorm_eq]
  exact hre_le

/-- Jordan decomposition of a Hermitian matrix `H = H⁺ - H⁻` into positive semidefinite parts
with `P⁺ * H⁺ = H⁺`, `P⁺ * H⁻ = 0`, and `H⁺.traceNorm + H⁻.traceNorm = H.traceNorm`. -/
lemma exists_posSemidef_jordan_decomposition {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) :
    ∃ Hpos Hneg Ppos : Matrix (Fin D) (Fin D) ℂ,
      Hpos.PosSemidef ∧ Hneg.PosSemidef ∧ Ppos.PosSemidef ∧
      ((1 : Matrix (Fin D) (Fin D) ℂ) - Ppos).PosSemidef ∧
      H = Hpos - Hneg ∧
      Ppos * Hpos = Hpos ∧ Ppos * Hneg = 0 ∧
      Hpos.traceNorm + Hneg.traceNorm = H.traceNorm := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := hH.eigenvectorUnitary.1
  let ev := hH.eigenvalues
  let dpos : Fin D → ℂ := fun i ↦ (max (ev i) 0 : ℝ)
  let dneg : Fin D → ℂ := fun i ↦ (max (-ev i) 0 : ℝ)
  let dp : Fin D → ℂ := fun i ↦ if 0 < ev i then 1 else 0
  let Hpos := U * Matrix.diagonal dpos * Uᴴ
  let Hneg := U * Matrix.diagonal dneg * Uᴴ
  let Ppos := U * Matrix.diagonal dp * Uᴴ
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2]
  have hUU' : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]
  have hpos_psd : Hpos.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦
      RCLike.ofReal_nonneg.mpr (le_max_right _ _)).mul_mul_conjTranspose_same U
  have hneg_psd : Hneg.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦
      RCLike.ofReal_nonneg.mpr (le_max_right _ _)).mul_mul_conjTranspose_same U
  have hp_psd : Ppos.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ by
      by_cases hi : 0 < ev i <;> simp [dp, hi]).mul_mul_conjTranspose_same U
  have hp_comp_eq : (1 : Matrix (Fin D) (Fin D) ℂ) - Ppos =
      U * Matrix.diagonal (fun i ↦ (1 : ℂ) - dp i) * Uᴴ := by
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) = U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hp_comp_psd : ((1 : Matrix (Fin D) (Fin D) ℂ) - Ppos).PosSemidef := by
    rw [hp_comp_eq]
    exact (Matrix.PosSemidef.diagonal fun i ↦ by
      by_cases hi : 0 < ev i <;> simp [dp, hi]).mul_mul_conjTranspose_same U
  have hH_eq : H = Hpos - Hneg := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    change U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ = Hpos - Hneg
    simp only [Hpos, Hneg, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Function.comp_apply,
        dpos, dneg, ← Complex.ofReal_sub]
      have hreal : ev i = max (ev i) 0 - max (-ev i) 0 := by
        rcases le_or_gt (ev i) 0 with hle | hgt
        · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
        · rw [max_eq_left hgt.le, max_eq_right (neg_nonpos.mpr hgt.le)]; ring
      exact congrArg Complex.ofReal hreal
    · simp [hij]
  have hdp_dpos : (fun i ↦ dp i * dpos i) = dpos := by
    ext i
    dsimp [dp, dpos]
    split_ifs with hi
    · rw [one_mul]
    · have hle : ev i ≤ 0 := not_lt.mp hi
      rw [zero_mul, max_eq_right hle, Complex.ofReal_zero]
  have hdp_dneg : (fun i ↦ dp i * dneg i) = 0 := by
    ext i
    rw [Pi.zero_apply]
    dsimp [dp, dneg]
    split_ifs with hi
    · rw [one_mul, max_eq_right (neg_nonpos.mpr hi.le), Complex.ofReal_zero]
    · rw [zero_mul]
  have hP_Hpos : Ppos * Hpos = Hpos := by
    calc Ppos * Hpos
        = U * Matrix.diagonal dp * (Uᴴ * U) * Matrix.diagonal dpos * Uᴴ := by
            simp only [Ppos, Hpos, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dp * Matrix.diagonal dpos) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Hpos := by rw [Matrix.diagonal_mul_diagonal, hdp_dpos]
  have hP_Hneg : Ppos * Hneg = 0 := by
    calc Ppos * Hneg
        = U * Matrix.diagonal dp * (Uᴴ * U) * Matrix.diagonal dneg * Uᴴ := by
            simp only [Ppos, Hneg, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dp * Matrix.diagonal dneg) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.diagonal_mul_diagonal, hdp_dneg]; simp
  have htr_pos : Hpos.traceNorm = ∑ i : Fin D, max (ev i) 0 := by
    rw [hpos_psd.traceNorm_eq_re_trace]
    have htr : Hpos.trace = ∑ i : Fin D, dpos i := by
      dsimp [Hpos]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, RCLike.re_eq_complex_re, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [dpos]
  have htr_neg : Hneg.traceNorm = ∑ i : Fin D, max (-ev i) 0 := by
    rw [hneg_psd.traceNorm_eq_re_trace]
    have htr : Hneg.trace = ∑ i : Fin D, dneg i := by
      dsimp [Hneg]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, RCLike.re_eq_complex_re, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [dneg]
  have htr_sum : Hpos.traceNorm + Hneg.traceNorm = H.traceNorm := by
    rw [htr_pos, htr_neg, hH.traceNorm_eq_sum_abs_eigenvalues, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_or_gt (ev i) 0 with hle | hgt
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle, zero_add]
    · rw [max_eq_left hgt.le, max_eq_right (neg_nonpos.mpr hgt.le), abs_of_pos hgt, add_zero]
  exact ⟨Hpos, Hneg, Ppos, hpos_psd, hneg_psd, hp_psd, hp_comp_psd,
    hH_eq, hP_Hpos, hP_Hneg, htr_sum⟩

end Papers.arxiv_2509_08924
