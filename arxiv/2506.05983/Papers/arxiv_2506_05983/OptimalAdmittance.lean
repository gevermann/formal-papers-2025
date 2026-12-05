module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)", arXiv:2506.05983 (v1),
   https://arxiv.org/abs/2506.05983v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05983.DigitalComparison
public import Papers.arxiv_2506_05983.OptimalScattering
public import Papers.arxiv_2506_05983.RateUpperBound
public import Papers.arxiv_2506_05983.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Optimal Admittance Matrices and Global Optimality Theorems

Formalizes Section V-C and the unified global optimality and digital equivalence theorems of
Sections V and VI of Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave
Linear Analog Computers (MiLACs)* (`arXiv:2506.05983v1`), under standard Lean axioms.

## Main declarations

- `realPartMat`, `imagPartMat`, `isSymm_imagPartMat_inv_mul_realPartMat`,
  `isSymm_realPartMat_mul_imagPartMat_inv`: real/imaginary matrix parts and symmetry of
  $\Im\{\mathbf{V}\}^{-1}\Re\{\mathbf{V}\}$ and $\Re\{\mathbf{V}\}\Im\{\mathbf{V}\}^{-1}$.
- `optimalTxSusceptance`, `optimalRxSusceptance`, `isSymm_optimalTxSusceptance`,
  `isSymm_optimalRxSusceptance`, `optimalTxAdmittance`, `optimalRxAdmittance`,
  `isLosslessReciprocalAdmittance_optimalTxAdmittance`,
  `isLosslessReciprocalAdmittance_optimalRxAdmittance`: closed-form optimal susceptances
  $\mathbf{B}_F^\star, \mathbf{B}_G^\star$ and lossless reciprocal admittances
  $\mathbf{Y}_F^\star = j\mathbf{B}_F^\star, \mathbf{Y}_G^\star = j\mathbf{B}_G^\star$.
- `optimalTxScattering_add_one_mul_resolvent`, `det_optimalTxScattering_add_one_ne_zero`,
  `admittanceOfScattering_optimalTxScattering_eq`, `txPrecoderOfAdmittance_optimalTxAdmittance`,
  `optimalRxScattering_add_one_mul_resolvent`, `det_optimalRxScattering_add_one_ne_zero`,
  `admittanceOfScattering_optimalRxScattering_eq`, `rxCombinerOfAdmittance_optimalRxAdmittance`:
  exact Cayley inversions mapping $\boldsymbol{\Theta}_F^\star, \boldsymbol{\Theta}_G^\star$ to
  $\mathbf{Y}_F^\star, \mathbf{Y}_G^\star$ and $\mathbf{F}^\star = \bar{\mathbf{V}}/2$,
  $\mathbf{G}^\star = \bar{\mathbf{U}}^H/2$.
- `globalOptimal_scatteringRateMaximization`, `globalOptimal_milacRateMaximization`,
  `globalOptimal_digitalRateMaximization`, `milacCapacity_eq_maxDigitalRate`,
  `exists_nondegenerate_milac_witness`: global optimality in scattering and admittance domains,
  capacity equivalence with digital beamforming, and a concrete $2 \times 2$ witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.05983v1`):
- Section V-B, line 646: `globalOptimal_scatteringRateMaximization`.
- Section V-C, Eqs. (70)–(93), lines 648–852: `realPartMat`, `imagPartMat`,
  `isSymm_imagPartMat_inv_mul_realPartMat`, `isSymm_realPartMat_mul_imagPartMat_inv`,
  `optimalTxSusceptance`, `optimalRxSusceptance`, `optimalTxAdmittance`, `optimalRxAdmittance`,
  `optimalTxScattering_add_one_mul_resolvent`, `optimalRxScattering_add_one_mul_resolvent`,
  `admittanceOfScattering_optimalTxScattering_eq`, `admittanceOfScattering_optimalRxScattering_eq`,
  `txPrecoderOfAdmittance_optimalTxAdmittance`, `rxCombinerOfAdmittance_optimalRxAdmittance`,
  `globalOptimal_milacRateMaximization`.
- Section VI, Eqs. (98)–(99), lines 902–911:
  `globalOptimal_digitalRateMaximization`, `milacCapacity_eq_maxDigitalRate`.

## References

- Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave Linear Analog
  Computers (MiLACs)*, `arXiv:2506.05983v1` (2025).
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2506_05983

/-! ### Real and Imaginary Matrix Parts and Unitary Symmetry Identities -/

section RealImagParts

/-- Entrywise real part `Re(V)` of a complex matrix `V`. -/
@[expose] def realPartMat {m n : Type*} (V : Matrix m n ℂ) : Matrix m n ℝ := V.map Complex.re

@[simp] lemma realPartMat_apply {m n : Type*} (V : Matrix m n ℂ) (i : m) (k : n) :
    realPartMat V i k = (V i k).re := rfl

/-- Entrywise imaginary part `Im(V)` of a complex matrix `V`. -/
@[expose] def imagPartMat {m n : Type*} (V : Matrix m n ℂ) : Matrix m n ℝ := V.map Complex.im

@[simp] lemma imagPartMat_apply {m n : Type*} (V : Matrix m n ℂ) (i : m) (k : n) :
    imagPartMat V i k = (V i k).im := rfl

private lemma imagPartMat_transpose_mul_realPartMat {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (imagPartMat V)ᵀ * realPartMat V = (realPartMat V)ᵀ * imagPartMat V := by
  have hVH : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  ext i k; have him := congr_arg Complex.im (congr_fun (congr_fun hVH i) k)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.im_sum,
    Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul,
    apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at him
  simp only [Matrix.mul_apply, Matrix.transpose_apply, imagPartMat_apply, realPartMat_apply]
  linarith

private lemma realPartMat_mul_imagPartMat_transpose {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    realPartMat V * (imagPartMat V)ᵀ = imagPartMat V * (realPartMat V)ᵀ := by
  have hVH : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  ext i k; have him := congr_arg Complex.im (congr_fun (congr_fun hVH i) k)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.im_sum,
    Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg,
    apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at him
  simp only [Matrix.mul_apply, Matrix.transpose_apply, imagPartMat_apply, realPartMat_apply]
  linarith

/-- For unitary `V` with invertible `M = Im(V)`, `M⁻¹ * Re(V)` is symmetric (line 761). -/
theorem isSymm_imagPartMat_inv_mul_realPartMat {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) : ((imagPartMat V)⁻¹ * realPartMat V).IsSymm := by
  set R := realPartMat V; set M := imagPartMat V; have hM : IsUnit M.det := Ne.isUnit hdet
  have hMT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hM
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc Rᵀ * Mᵀ⁻¹ = M⁻¹ * ((M * Rᵀ) * Mᵀ⁻¹) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM, Matrix.one_mul]
    _ = M⁻¹ * R := by
        rw [← realPartMat_mul_imagPartMat_transpose hV, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Mᵀ hMT, Matrix.mul_one]

/-- For unitary `V` with invertible `M = Im(V)`, `Re(V) * M⁻¹` is symmetric (line 761). -/
theorem isSymm_realPartMat_mul_imagPartMat_inv {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) : (realPartMat V * (imagPartMat V)⁻¹).IsSymm := by
  set R := realPartMat V; set M := imagPartMat V; have hM : IsUnit M.det := Ne.isUnit hdet
  have hMT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hM
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc Mᵀ⁻¹ * Rᵀ = Mᵀ⁻¹ * (Rᵀ * (M * M⁻¹)) := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]
    _ = R * M⁻¹ := by
        rw [← Matrix.mul_assoc Rᵀ M M⁻¹, ← imagPartMat_transpose_mul_realPartMat hV,
          ← Matrix.mul_assoc Mᵀ⁻¹ (Mᵀ * R) M⁻¹, ← Matrix.mul_assoc Mᵀ⁻¹ Mᵀ R,
          Matrix.nonsing_inv_mul Mᵀ hMT, Matrix.one_mul]

end RealImagParts

/-! ### Closed-Form Optimal Susceptance and Admittance Matrices (Eqs. (81) and (93)) -/

section OptimalAdmittanceMatrices

/-- Closed-form optimal transmitter susceptance matrix `B_F⋆` in terms of `Re(V)` and `Im(V)`
(Eq. (81)). -/
@[expose] noncomputable def optimalTxSusceptance {N_S N_T : ℕ} (Y₀ : ℝ) (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ :=
  let R := realPartMat V; let Minv := (imagPartMat V)⁻¹
  let B11 : Matrix (Fin N_S) (Fin N_S) ℝ := Matrix.of fun s s' ↦
    (Minv * R) ⟨s.1, lt_of_lt_of_le s.2 hST⟩ ⟨s'.1, lt_of_lt_of_le s'.2 hST⟩
  let B12 : Matrix (Fin N_S) (Fin N_T) ℝ := -(Matrix.of fun (s : Fin N_S) (t : Fin N_T) ↦
    Minv ⟨s.1, lt_of_lt_of_le s.2 hST⟩ t)
  Y₀ • Matrix.fromBlocks B11 B12 B12ᵀ (R * Minv)

/-- Closed-form optimal receiver susceptance matrix `B_G⋆` in terms of `Re(U)` and `Im(U)`
(Eq. (93)). -/
@[expose] noncomputable def optimalRxSusceptance {N_S N_R : ℕ} (Y₀ : ℝ) (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ :=
  let R := realPartMat U; let Minv := (imagPartMat U)⁻¹
  let G21 : Matrix (Fin N_S) (Fin N_R) ℝ := Matrix.of fun (s : Fin N_S) (r : Fin N_R) ↦
    Minv ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ r
  let G22 : Matrix (Fin N_S) (Fin N_S) ℝ := -(Matrix.of fun s s' ↦
    (Minv * R) ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ ⟨s'.1, lt_of_lt_of_le s'.2 hSR⟩)
  Y₀ • Matrix.fromBlocks (-(R * Minv)) G21ᵀ G21 G22

/-- Symmetry of the closed-form optimal transmitter susceptance matrix `B_F⋆` (line 761). -/
theorem isSymm_optimalTxSusceptance {N_S N_T : ℕ} (Y₀ : ℝ) (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) : (optimalTxSusceptance Y₀ hST V).IsSymm := by
  have h1 := isSymm_imagPartMat_inv_mul_realPartMat hV hdet
  have h2 := isSymm_realPartMat_mul_imagPartMat_inv hV hdet
  rw [Matrix.IsSymm, optimalTxSusceptance, Matrix.transpose_smul, Matrix.fromBlocks_transpose]
  congr 1; rw [Matrix.fromBlocks_inj]; refine ⟨?_, rfl, Matrix.transpose_transpose _, h2⟩
  ext s s'; exact (h1.apply ⟨s'.1, lt_of_lt_of_le s'.2 hST⟩ ⟨s.1, lt_of_lt_of_le s.2 hST⟩).symm

/-- Symmetry of the closed-form optimal receiver susceptance matrix `B_G⋆`. -/
theorem isSymm_optimalRxSusceptance {N_S N_R : ℕ} (Y₀ : ℝ) (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hdet : (imagPartMat U).det ≠ 0) : (optimalRxSusceptance Y₀ hSR U).IsSymm := by
  have h1 := isSymm_imagPartMat_inv_mul_realPartMat hU hdet
  have h2 := isSymm_realPartMat_mul_imagPartMat_inv hU hdet
  rw [Matrix.IsSymm, optimalRxSusceptance, Matrix.transpose_smul, Matrix.fromBlocks_transpose]
  congr 1; rw [Matrix.fromBlocks_inj]
  refine ⟨by rw [Matrix.transpose_neg, h2], Matrix.transpose_transpose _, rfl, ?_⟩
  ext s s'; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  exact congr_arg Neg.neg
    (h1.apply ⟨s'.1, lt_of_lt_of_le s'.2 hSR⟩ ⟨s.1, lt_of_lt_of_le s.2 hSR⟩).symm

/-- Closed-form optimal transmitter admittance matrix `Y_F⋆ = j B_F⋆`. -/
@[expose] noncomputable def optimalTxAdmittance {N_S N_T : ℕ} (Y₀ : ℝ) (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ :=
  Complex.I • (optimalTxSusceptance Y₀ hST V).map Complex.ofReal

/-- Closed-form optimal receiver admittance matrix `Y_G⋆ = j B_G⋆`. -/
@[expose] noncomputable def optimalRxAdmittance {N_S N_R : ℕ} (Y₀ : ℝ) (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ :=
  Complex.I • (optimalRxSusceptance Y₀ hSR U).map Complex.ofReal

/-- The closed-form transmitter admittance matrix `Y_F⋆` is lossless and reciprocal. -/
theorem isLosslessReciprocalAdmittance_optimalTxAdmittance
    {N_S N_T : ℕ} (Y₀ : ℝ) (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) :
    isLosslessReciprocalAdmittance (optimalTxAdmittance Y₀ hST V) :=
  ⟨optimalTxSusceptance Y₀ hST V, rfl, isSymm_optimalTxSusceptance Y₀ hST hV hdet⟩

/-- The closed-form receiver admittance matrix `Y_G⋆` is lossless and reciprocal. -/
theorem isLosslessReciprocalAdmittance_optimalRxAdmittance
    {N_S N_R : ℕ} (Y₀ : ℝ) (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hdet : (imagPartMat U).det ≠ 0) :
    isLosslessReciprocalAdmittance (optimalRxAdmittance Y₀ hSR U) :=
  ⟨optimalRxSusceptance Y₀ hSR U, rfl, isSymm_optimalRxSusceptance Y₀ hSR hU hdet⟩

end OptimalAdmittanceMatrices

/-! ### Exact Cayley Inversion and Block Resolvent Identities (Eqs. (70)–(92)) -/

section CayleyInversion

private lemma map_ofReal_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma map_ofReal_transpose {m n : Type*} (A : Matrix m n ℝ) :
    Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := rfl

private lemma map_ofReal_smul {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp

private def selectProj {N_S N : ℕ} (hSN : N_S ≤ N) : Matrix (Fin N_S) (Fin N) ℂ :=
  Matrix.of fun s i ↦ if (⟨s.1, lt_of_lt_of_le s.2 hSN⟩ : Fin N) = i then 1 else 0

private lemma selectProj_mul_apply {N_S N P : ℕ} (hSN : N_S ≤ N)
    (A : Matrix (Fin N) (Fin P) ℂ) (s : Fin N_S) (p : Fin P) :
    (selectProj hSN * A) s p = A ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ p := by
  simp only [selectProj, Matrix.mul_apply, Matrix.of_apply]
  exact (Finset.sum_eq_single ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hs ↦ absurd (Finset.mem_univ _) hs)).trans (by simp)

private lemma mul_selectProj_transpose_apply {M N_S N : ℕ} (hSN : N_S ≤ N)
    (A : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) (s : Fin N_S) :
    (A * (selectProj hSN)ᵀ) m s = A m ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ := by
  simp only [selectProj, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact (Finset.sum_eq_single ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hs ↦ absurd (Finset.mem_univ _) hs)).trans (by simp)

private lemma selectProj_mul_transpose {N_S N : ℕ} (hSN : N_S ≤ N) :
    selectProj hSN * (selectProj hSN)ᵀ = 1 := by
  ext s s'; rw [selectProj_mul_apply, Matrix.transpose_apply, selectProj, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hss : s = s'
  · subst hss; simp
  · simp [hss, show (⟨s'.1, lt_of_lt_of_le s'.2 hSN⟩ : Fin N) ≠ ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ from
      fun h ↦ hss (Fin.ext (Fin.mk.inj h).symm)]

private lemma selectProj_mul_ofReal {N_S N : ℕ} (hSN : N_S ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    (Matrix.of fun (s : Fin N_S) (i : Fin N) ↦ A ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ i).map
        Complex.ofReal = selectProj hSN * A.map Complex.ofReal := by
  ext s i; rw [selectProj_mul_apply]; simp

private lemma halfI_selectProj_imInv {N_S N : ℕ} (hSN : N_S ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    ((1 / 2 : ℂ)) • (Complex.I • (Matrix.of fun (s : Fin N_S) (i : Fin N) ↦
      A ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ i).map Complex.ofReal) =
      ((Complex.I / 2 : ℂ)) • (selectProj hSN * A.map Complex.ofReal) := by
  rw [selectProj_mul_ofReal hSN A, smul_smul]; congr 1; ring

private lemma selectProj_quad_ofReal {N_S N : ℕ} (hSN : N_S ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    (Matrix.of fun s s' : Fin N_S ↦
        A ⟨s.1, lt_of_lt_of_le s.2 hSN⟩ ⟨s'.1, lt_of_lt_of_le s'.2 hSN⟩).map Complex.ofReal =
      selectProj hSN * A.map Complex.ofReal * (selectProj hSN)ᵀ := by
  ext s s'; rw [mul_selectProj_transpose_apply, selectProj_mul_apply]; simp

private lemma leftCols_eq_mul_selectProj_transpose {N_S N : ℕ} (hSN : N_S ≤ N)
    (W : Matrix (Fin N) (Fin N) ℂ) : (Matrix.of fun i (s : Fin N_S) ↦
      W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) = W * (selectProj hSN)ᵀ := by
  ext i s; rw [mul_selectProj_transpose_apply]; rfl

private lemma real_add_I_imag_eq {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) :
    (realPartMat V).map Complex.ofReal + Complex.I • (imagPartMat V).map Complex.ofReal = V := by
  ext i j; apply Complex.ext <;> simp

private lemma real_sub_I_imag_eq {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) :
    (realPartMat V).map Complex.ofReal - Complex.I • (imagPartMat V).map Complex.ofReal =
      V.map star := by ext i j; apply Complex.ext <;> simp

private lemma imagMat_mul_inv {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hdet : (imagPartMat W).det ≠ 0) :
    (imagPartMat W).map Complex.ofReal * (imagPartMat W)⁻¹.map Complex.ofReal = 1 := by
  rw [← map_ofReal_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), map_ofReal_one]

private lemma imagMatInv_mul {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hdet : (imagPartMat W).det ≠ 0) :
    (imagPartMat W)⁻¹.map Complex.ofReal * (imagPartMat W).map Complex.ofReal = 1 := by
  rw [← map_ofReal_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), map_ofReal_one]

private lemma re_transpose_mul_imInv_transpose {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hdet : (imagPartMat W).det ≠ 0) :
    ((realPartMat W).map Complex.ofReal)ᵀ * ((imagPartMat W)⁻¹.map Complex.ofReal)ᵀ =
      (imagPartMat W)⁻¹.map Complex.ofReal * (realPartMat W).map Complex.ofReal := by
  rw [← map_ofReal_transpose, ← map_ofReal_transpose, ← map_ofReal_mul, ← Matrix.transpose_mul,
    (isSymm_imagPartMat_inv_mul_realPartMat hW hdet).eq, map_ofReal_mul]

private lemma im_transpose_mul_imInv_transpose {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hdet : (imagPartMat W).det ≠ 0) :
    ((imagPartMat W).map Complex.ofReal)ᵀ * ((imagPartMat W)⁻¹.map Complex.ofReal)ᵀ = 1 := by
  rw [← map_ofReal_transpose, ← map_ofReal_transpose, ← map_ofReal_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), Matrix.transpose_one, map_ofReal_one]

private lemma unitary_transpose_mul_map_star {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    Vᵀ * V.map star = 1 := by
  have hT := congr_arg Matrix.transpose (Matrix.mem_unitaryGroup_iff'.mp hV)
  rwa [Matrix.transpose_mul, Matrix.transpose_one] at hT

private lemma unitary_transpose_mul_imagInv_transpose {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) :
    Vᵀ * ((imagPartMat V)⁻¹.map Complex.ofReal)ᵀ =
      (imagPartMat V)⁻¹.map Complex.ofReal * (realPartMat V).map Complex.ofReal +
        Complex.I • 1 := by
  have hVT : Vᵀ = ((realPartMat V).map Complex.ofReal)ᵀ +
      Complex.I • ((imagPartMat V).map Complex.ofReal)ᵀ := by ext i j; simp [Complex.ext_iff]
  rw [hVT, Matrix.add_mul, Matrix.smul_mul, re_transpose_mul_imInv_transpose hV hdet,
    im_transpose_mul_imInv_transpose hdet]

private lemma unitary_conjTranspose_mul_imagInv_transpose {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hdet : (imagPartMat U).det ≠ 0) :
    Uᴴ * ((imagPartMat U)⁻¹.map Complex.ofReal)ᵀ =
      (imagPartMat U)⁻¹.map Complex.ofReal * (realPartMat U).map Complex.ofReal -
        Complex.I • 1 := by
  have hUH : Uᴴ = ((realPartMat U).map Complex.ofReal)ᵀ -
      Complex.I • ((imagPartMat U).map Complex.ofReal)ᵀ := by ext i j; simp [Complex.ext_iff]
  rw [hUH, Matrix.sub_mul, Matrix.smul_mul, re_transpose_mul_imInv_transpose hU hdet,
    im_transpose_mul_imInv_transpose hdet]

private lemma one_sub_unitary_mul_transpose {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (1 : Matrix (Fin N) (Fin N) ℂ) - V * Vᵀ =
      ((-2 : ℂ) * Complex.I) • ((imagPartMat V).map Complex.ofReal * Vᵀ) := by
  have hdiff : V.map star - V = ((-2 : ℂ) * Complex.I) • (imagPartMat V).map Complex.ofReal := by
    ext i j; apply Complex.ext <;> simp; ring
  have hstarV : V.map star * Vᵀ = 1 := by
    have hT := congr_arg Matrix.transpose (Matrix.mem_unitaryGroup_iff.mp hV)
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at hT
  rw [← hstarV, ← Matrix.sub_mul, hdiff, Matrix.smul_mul]

private lemma one_sub_unitary_map_star_mul_conjTranspose {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (1 : Matrix (Fin N) (Fin N) ℂ) - U.map star * Uᴴ =
      ((2 : ℂ) * Complex.I) • ((imagPartMat U).map Complex.ofReal * Uᴴ) := by
  have hdiff : U - U.map star = ((2 : ℂ) * Complex.I) • (imagPartMat U).map Complex.ofReal := by
    ext i j; apply Complex.ext <;> simp; ring
  have hUUH : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [← hUUH, ← Matrix.sub_mul, hdiff, Matrix.smul_mul]

private lemma one_add_I_smul_eq {n : Type*} [DecidableEq n] (X : Matrix n n ℂ) :
    (1 : Matrix n n ℂ) + Complex.I • X = Complex.I • (X - Complex.I • 1) := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  linear_combination ((1 : Matrix n n ℂ) i j) * Complex.I_mul_I

private lemma one_sub_I_smul_eq {n : Type*} [DecidableEq n] (X : Matrix n n ℂ) :
    (1 : Matrix n n ℂ) - Complex.I • X = (-Complex.I) • (X + Complex.I • 1) := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, neg_mul]
  linear_combination ((1 : Matrix n n ℂ) i j) * Complex.I_mul_I

private lemma proj_halfI_sub_eq_one {N_S N : ℕ} {P : Matrix (Fin N_S) (Fin N) ℂ}
    (hPPT : P * Pᵀ = 1) {A B : Matrix (Fin N) (Fin N) ℂ}
    (hdiff : A - B = ((-2 : ℂ) * Complex.I) • 1) :
    ((Complex.I / 2 : ℂ)) • (P * A * Pᵀ) + ((-Complex.I / 2 : ℂ)) • (P * B * Pᵀ) = 1 := by
  have hp : P * A * Pᵀ - P * B * Pᵀ = ((-2 : ℂ) * Complex.I) • 1 := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hPPT]
  have h1 : ((Complex.I / 2 : ℂ)) * ((-2 : ℂ) * Complex.I) = 1 := by
    linear_combination -Complex.I_mul_I
  ext s s'; have hd := congr_fun (congr_fun hp s) s'
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hd ⊢
  linear_combination (Complex.I / 2) * hd + h1 * (1 : Matrix (Fin N_S) (Fin N_S) ℂ) s s'

private lemma proj_halfI_offdiag_cancel {M N_S N : ℕ} {P : Matrix (Fin N_S) (Fin N) ℂ}
    (hPPT : P * Pᵀ = 1) (X : Matrix (Fin M) (Fin N) ℂ) {A B : Matrix (Fin N) (Fin N) ℂ}
    (hdiff : A - B = ((-2 : ℂ) * Complex.I) • 1) :
    ((Complex.I / 2 : ℂ)) • ((X * Pᵀ * P) * A * Pᵀ) +
      ((-Complex.I / 2 : ℂ)) • ((X * Pᵀ * P) * B * Pᵀ) = X * Pᵀ := by
  have hp : (X * Pᵀ * P) * A * Pᵀ - (X * Pᵀ * P) * B * Pᵀ = ((-2 : ℂ) * Complex.I) • (X * Pᵀ) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show X * Pᵀ * P * Pᵀ = X * Pᵀ * (P * Pᵀ) by simp [Matrix.mul_assoc], hPPT, Matrix.mul_one]
  have h1 : ((Complex.I / 2 : ℂ)) * ((-2 : ℂ) * Complex.I) = 1 := by
    linear_combination -Complex.I_mul_I
  ext m s; have hd := congr_fun (congr_fun hp m) s
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hd ⊢
  linear_combination (Complex.I / 2) * hd + h1 * (X * Pᵀ) m s

private lemma halfI_diag_cancel {n : Type*} [DecidableEq n] (s t c : ℂ)
    (htc : t * c = 1) (hst : s + t = 0) (Y : Matrix n n ℂ) :
    s • Y + t • (c • (1 : Matrix n n ℂ) + Y) = 1 := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix n n ℂ) i j * htc + Y i j * hst

private lemma halfI_proj_quad {N_S N : ℕ} {P : Matrix (Fin N_S) (Fin N) ℂ}
    (hPPT : P * Pᵀ = 1) {A B : Matrix (Fin N) (Fin N) ℂ} (s : ℂ)
    (hinner : (1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • A = s • B) :
    ((1 / 2 : ℂ)) • ((1 : Matrix (Fin N_S) (Fin N_S) ℂ) + Complex.I • (P * A * Pᵀ)) =
      (s / 2) • (P * B * Pᵀ) := by
  rw [← hPPT, show P * Pᵀ = P * ((1 : Matrix (Fin N) (Fin N) ℂ) * Pᵀ) by rw [Matrix.one_mul],
    ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc P (Complex.I • A) Pᵀ,
    ← Matrix.mul_add, ← Matrix.add_mul, hinner, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_assoc P B Pᵀ]; congr 1; ring

private lemma halfI_proj_block_diag {N_S N : ℕ} {P : Matrix (Fin N_S) (Fin N) ℂ}
    (hPPT : P * Pᵀ = 1) {X A B C : Matrix (Fin N) (Fin N) ℂ}
    (hXB : X * B = C) (hdiff : A - C = ((-2 : ℂ) * Complex.I) • 1) :
    (1 : Matrix (Fin N_S) (Fin N_S) ℂ) * (((Complex.I / 2 : ℂ)) • (P * A * Pᵀ)) +
      (P * X) * (((-Complex.I / 2 : ℂ)) • (B * Pᵀ)) = 1 := by
  rw [Matrix.one_mul, Matrix.mul_smul,
    show P * X * (B * Pᵀ) = P * (X * B) * Pᵀ by simp [Matrix.mul_assoc], hXB]
  exact proj_halfI_sub_eq_one hPPT hdiff

private lemma halfI_proj_block_zero {N_S N : ℕ} (P : Matrix (Fin N_S) (Fin N) ℂ)
    {X Y McInv : Matrix (Fin N) (Fin N) ℂ} (hXY : X * Y = 1) :
    (1 : Matrix (Fin N_S) (Fin N_S) ℂ) * (((-Complex.I / 2 : ℂ)) • (P * McInv)) +
      (P * X) * (((Complex.I / 2 : ℂ)) • (Y * McInv)) = 0 := by
  rw [Matrix.one_mul, Matrix.mul_smul,
    show P * X * (Y * McInv) = P * (X * Y) * McInv by simp [Matrix.mul_assoc],
    hXY, Matrix.mul_one]; ext; simp; ring

/-- Exact Cayley resolvent inversion for the transmitter MiLAC:
`(Θ_F⋆ + I) * ((1 / 2) (I + j B_F⋆(Y₀=1))) = I` (Eqs. (70)–(81)). -/
theorem optimalTxScattering_add_one_mul_resolvent {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) :
    (optimalTxScattering hST V + 1) *
      (((1 / 2 : ℂ)) • (1 + Complex.I • (optimalTxSusceptance 1 hST V).map Complex.ofReal)) =
      1 := by
  set Mc := (imagPartMat V).map Complex.ofReal
  set McInv := (imagPartMat V)⁻¹.map Complex.ofReal; set P := selectProj hST
  have hPPT : P * Pᵀ = 1 := selectProj_mul_transpose hST
  have hVbar : txLeftSingularBlock hST V = V * Pᵀ := leftCols_eq_mul_selectProj_transpose hST V
  have hA22 : -(txNullSingularBlock hST V * (txNullSingularBlock hST V)ᵀ) + 1 =
      (1 - V * Vᵀ) + V * Pᵀ * P * Vᵀ := by
    have hcomp := txLeftSingularBlock_mul_transpose_add_null hST V
    rw [hVbar, Matrix.transpose_mul, Matrix.transpose_transpose] at hcomp
    rw [eq_sub_of_add_eq' hcomp]; simp only [Matrix.mul_assoc, sub_eq_add_neg]; abel
  have hK11 : ((1 / 2 : ℂ)) • ((1 : Matrix (Fin N_S) (Fin N_S) ℂ) + Complex.I •
      (Matrix.of fun s s' : Fin N_S ↦ ((imagPartMat V)⁻¹ * realPartMat V)
        ⟨s.1, lt_of_lt_of_le s.2 hST⟩ ⟨s'.1, lt_of_lt_of_le s'.2 hST⟩).map Complex.ofReal) =
      ((Complex.I / 2 : ℂ)) • (P * (McInv * V.map star) * Pᵀ) := by
    rw [selectProj_quad_ofReal, map_ofReal_mul]
    exact halfI_proj_quad hPPT Complex.I (by
      rw [← real_sub_I_imag_eq V, Matrix.mul_sub, Matrix.mul_smul, imagMatInv_mul hdet,
        one_add_I_smul_eq])
  have hK12 : ((1 / 2 : ℂ)) • (Complex.I • (-(Matrix.of fun (s : Fin N_S) (t : Fin N_T) ↦
      (imagPartMat V)⁻¹ ⟨s.1, lt_of_lt_of_le s.2 hST⟩ t)).map Complex.ofReal) =
      ((-Complex.I / 2 : ℂ)) • (P * McInv) := by
    rw [Matrix.map_neg _ Complex.ofReal_neg, smul_neg, smul_neg, halfI_selectProj_imInv hST,
      ← neg_smul]
    congr 1; ring
  have hK21 : ((1 / 2 : ℂ)) • (Complex.I • (-(Matrix.of fun (s : Fin N_S) (t : Fin N_T) ↦
      (imagPartMat V)⁻¹ ⟨s.1, lt_of_lt_of_le s.2 hST⟩ t))ᵀ.map Complex.ofReal) =
      ((-Complex.I / 2 : ℂ)) • (McInvᵀ * Pᵀ) := by
    rw [Matrix.transpose_neg, Matrix.map_neg _ Complex.ofReal_neg, map_ofReal_transpose,
      smul_neg, smul_neg, selectProj_mul_ofReal hST, Matrix.transpose_mul]; ext; simp; ring
  have hK22 : ((1 / 2 : ℂ)) • ((1 : Matrix (Fin N_T) (Fin N_T) ℂ) + Complex.I •
      (realPartMat V * (imagPartMat V)⁻¹).map Complex.ofReal) =
      ((Complex.I / 2 : ℂ)) • (V.map star * McInv) := by
    rw [map_ofReal_mul, ← real_sub_I_imag_eq V, Matrix.sub_mul, Matrix.smul_mul,
      imagMat_mul_inv hdet, one_add_I_smul_eq, smul_smul]; congr 1; ring
  have hdiff_inv : McInv * V.map star - Vᵀ * McInvᵀ = ((-2 : ℂ) * Complex.I) • 1 := by
    rw [unitary_transpose_mul_imagInv_transpose hV hdet, ← real_sub_I_imag_eq V,
      Matrix.mul_sub, Matrix.mul_smul, imagMatInv_mul hdet]; ext; simp; ring
  have hVT_star : Vᵀ * V.map star = 1 := unitary_transpose_mul_map_star hV
  have hMc_VT_McInvT : Mc * (Vᵀ * McInvᵀ) = V := by
    rw [unitary_transpose_mul_imagInv_transpose hV hdet, Matrix.mul_add, ← Matrix.mul_assoc,
      imagMat_mul_inv hdet, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, real_add_I_imag_eq V]
  have hblk21 : (V * Pᵀ) * (((Complex.I / 2 : ℂ)) • (P * (McInv * V.map star) * Pᵀ)) +
      ((1 - V * Vᵀ) + V * Pᵀ * P * Vᵀ) * (((-Complex.I / 2 : ℂ)) • (McInvᵀ * Pᵀ)) = 0 := by
    have hterm2 : ((1 - V * Vᵀ) + V * Pᵀ * P * Vᵀ) * (McInvᵀ * Pᵀ) =
        ((-2 : ℂ) * Complex.I) • (V * Pᵀ) + (V * Pᵀ * P) * (Vᵀ * McInvᵀ) * Pᵀ := by
      rw [Matrix.add_mul, one_sub_unitary_mul_transpose hV, Matrix.smul_mul,
        show Mc * Vᵀ * (McInvᵀ * Pᵀ) = (Mc * (Vᵀ * McInvᵀ)) * Pᵀ by simp [Matrix.mul_assoc],
        hMc_VT_McInvT]; simp [Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.mul_smul, hterm2, smul_add, ← add_assoc, add_right_comm,
      show V * Pᵀ * (P * (McInv * V.map star) * Pᵀ) =
        (V * Pᵀ * P) * (McInv * V.map star) * Pᵀ by simp [Matrix.mul_assoc],
      proj_halfI_offdiag_cancel hPPT V hdiff_inv]; ext t s; simp
    linear_combination ((V * Pᵀ) t s) * Complex.I_mul_I
  have hblk22 : (V * Pᵀ) * (((-Complex.I / 2 : ℂ)) • (P * McInv)) +
      ((1 - V * Vᵀ) + V * Pᵀ * P * Vᵀ) * (((Complex.I / 2 : ℂ)) • (V.map star * McInv)) = 1 := by
    have hterm2 : ((1 - V * Vᵀ) + V * Pᵀ * P * Vᵀ) * (V.map star * McInv) =
        ((-2 : ℂ) * Complex.I) • 1 + V * Pᵀ * (P * McInv) := by
      rw [Matrix.add_mul, one_sub_unitary_mul_transpose hV, Matrix.smul_mul,
        show Mc * Vᵀ * (V.map star * McInv) = Mc * (Vᵀ * V.map star) * McInv by
          simp [Matrix.mul_assoc], hVT_star, Matrix.mul_one, imagMat_mul_inv hdet,
        show V * Pᵀ * P * Vᵀ * (V.map star * McInv) =
          V * Pᵀ * (P * ((Vᵀ * V.map star) * McInv)) by simp [Matrix.mul_assoc],
        hVT_star, Matrix.one_mul]
    rw [Matrix.mul_smul, Matrix.mul_smul, hterm2]
    exact halfI_diag_cancel (-Complex.I / 2) (Complex.I / 2) ((-2 : ℂ) * Complex.I)
      (by linear_combination -Complex.I_mul_I) (by ring) _
  rw [optimalTxScattering_def, optimalTxSusceptance, one_smul, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_add, Matrix.fromBlocks_map, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [add_zero, zero_add, hA22, hK11, hK12, hK21, hK22, hVbar, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  exact ⟨halfI_proj_block_diag hPPT rfl hdiff_inv, halfI_proj_block_zero P hVT_star, hblk21, hblk22⟩

private lemma det_add_one_ne_zero_of_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    {Θ R : Matrix n n ℂ} (hres : (Θ + 1) * R = 1) : (Θ + 1).det ≠ 0 := by
  have hmul := congr_arg Matrix.det hres
  rw [Matrix.det_mul, Matrix.det_one] at hmul; exact left_ne_zero_of_mul_eq_one hmul

private lemma admittanceOfScattering_eq_of_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) {Θ : Matrix n n ℂ} {B₁ : Matrix n n ℝ}
    (hres : (Θ + 1) * (((1 / 2 : ℂ)) • (1 + Complex.I • B₁.map Complex.ofReal)) = 1) :
    admittanceOfScattering Y₀ Θ = Complex.I • (Y₀ • B₁).map Complex.ofReal := by
  rw [admittanceOfScattering_def, Matrix.inv_eq_right_inv hres, map_ofReal_smul]; ext; simp; ring

private lemma resolvent_inv_of_cayley {n : Type*} [Fintype n] [DecidableEq n] {Y₀ : ℝ}
    (hY₀ : Y₀ ≠ 0) {Θ : Matrix n n ℂ} {B₁ : Matrix n n ℝ}
    (hres : (Θ + 1) * (((1 / 2 : ℂ)) • (1 + Complex.I • B₁.map Complex.ofReal)) = 1) :
    ((Y₀ : ℂ)⁻¹ • (Complex.I • (Y₀ • B₁).map Complex.ofReal) + 1)⁻¹ = ((1 / 2 : ℂ)) • (Θ + 1) := by
  have hY₀c : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hnorm : (Y₀ : ℂ)⁻¹ • (Complex.I • (Y₀ • B₁).map Complex.ofReal) + 1 =
      1 + Complex.I • B₁.map Complex.ofReal := by
    rw [map_ofReal_smul, smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hY₀c, one_mul,
      add_comm]
  have hmul : (((1 / 2 : ℂ)) • (Θ + 1)) * (1 + Complex.I • B₁.map Complex.ofReal) = 1 := by
    rwa [Matrix.smul_mul, ← Matrix.mul_smul]
  rw [hnorm]; exact Matrix.inv_eq_left_inv hmul

private lemma optimalTxSusceptance_eq_smul {N_S N_T : ℕ} (Y₀ : ℝ) (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    optimalTxSusceptance Y₀ hST V = Y₀ • optimalTxSusceptance 1 hST V := by
  simp [optimalTxSusceptance]

private lemma optimalRxSusceptance_eq_smul {N_S N_R : ℕ} (Y₀ : ℝ) (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    optimalRxSusceptance Y₀ hSR U = Y₀ • optimalRxSusceptance 1 hSR U := by
  simp [optimalRxSusceptance]

/-- Nonsingularity `det (Θ_F⋆ + I) ≠ 0` of the shifted optimal transmitter scattering matrix. -/
theorem det_optimalTxScattering_add_one_ne_zero {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) : (optimalTxScattering hST V + 1).det ≠ 0 :=
  det_add_one_ne_zero_of_resolvent (optimalTxScattering_add_one_mul_resolvent hST hV hdet)

/-- Inverse Cayley transform mapping `Θ_F⋆` to the closed-form optimal transmitter admittance
matrix `Y_F⋆ = j B_F⋆` (Eqs. (70)–(81)). -/
theorem admittanceOfScattering_optimalTxScattering_eq {N_S N_T : ℕ} (Y₀ : ℝ) (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdet : (imagPartMat V).det ≠ 0) :
    admittanceOfScattering Y₀ (optimalTxScattering hST V) = optimalTxAdmittance Y₀ hST V := by
  rw [optimalTxAdmittance, optimalTxSusceptance_eq_smul]
  exact admittanceOfScattering_eq_of_resolvent Y₀
    (optimalTxScattering_add_one_mul_resolvent hST hV hdet)

/-- The closed-form optimal transmitter admittance matrix `Y_F⋆` implements `F⋆ = (1 / 2) • Vbar`
for every `Y₀ ≠ 0`. -/
theorem txPrecoderOfAdmittance_optimalTxAdmittance {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (hST : N_S ≤ N_T) {V : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) (hdet : (imagPartMat V).det ≠ 0) :
    txPrecoderOfAdmittance Y₀ (optimalTxAdmittance Y₀ hST V) =
      ((1 / 2 : ℂ)) • txLeftSingularBlock hST V := by
  have hinv : ((Y₀ : ℂ)⁻¹ • optimalTxAdmittance Y₀ hST V + 1)⁻¹ =
      ((1 / 2 : ℂ)) • (optimalTxScattering hST V + 1) := by
    rw [optimalTxAdmittance, optimalTxSusceptance_eq_smul]
    exact resolvent_inv_of_cayley hY₀ (optimalTxScattering_add_one_mul_resolvent hST hV hdet)
  rw [txPrecoderOfAdmittance_def, hinv, ← txPrecoderOfScattering_optimalTxScattering hST V,
    txPrecoderOfScattering_def]; ext; simp [Matrix.toBlocks₂₁]

/-- Exact Cayley resolvent inversion for the receiver MiLAC:
`(Θ_G⋆ + I) * ((1 / 2) (I + j B_G⋆(Y₀=1))) = I` (Eqs. (82)–(93)). -/
theorem optimalRxScattering_add_one_mul_resolvent {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hdet : (imagPartMat U).det ≠ 0) :
    (optimalRxScattering hSR U + 1) *
      (((1 / 2 : ℂ)) • (1 + Complex.I • (optimalRxSusceptance 1 hSR U).map Complex.ofReal)) =
      1 := by
  set Rc := (realPartMat U).map Complex.ofReal; set Mc := (imagPartMat U).map Complex.ofReal
  set McInv := (imagPartMat U)⁻¹.map Complex.ofReal; set Q := selectProj hSR
  have hQQT : Q * Qᵀ = 1 := selectProj_mul_transpose hSR
  have hUbar : rxLeftSingularBlock hSR U = U * Qᵀ := leftCols_eq_mul_selectProj_transpose hSR U
  have hUbar_star : (rxLeftSingularBlock hSR U).map star = U.map star * Qᵀ := by
    ext r s; rw [mul_selectProj_transpose_apply]; rfl
  have hUbarH : (rxLeftSingularBlock hSR U)ᴴ = Q * Uᴴ := by
    rw [hUbar, Matrix.conjTranspose_mul]; congr 1
    ext; simp [Q, selectProj, Matrix.conjTranspose_apply]
  have hA11 : -(rxNullSingularBlock hSR U).map star * (rxNullSingularBlock hSR U)ᴴ + 1 =
      ((2 : ℂ) * Complex.I) • (Mc * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ := by
    have hstar : (rxLeftSingularBlock hSR U).map star * (rxLeftSingularBlock hSR U)ᴴ +
        (rxNullSingularBlock hSR U).map star * (rxNullSingularBlock hSR U)ᴴ =
        U.map star * Uᴴ := by
      ext r r'; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
        Matrix.conjTranspose_apply, rxLeftSingularBlock_apply, rxNullSingularBlock_apply]
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hSR))
        (fun a : Fin N_R ↦ star (U r a) * star (U r' a)), Fin.sum_univ_add]; congr 1
    rw [hUbar_star, hUbarH] at hstar
    calc -(rxNullSingularBlock hSR U).map star * (rxNullSingularBlock hSR U)ᴴ + 1
        = (1 - U.map star * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ := by
          rw [← hstar]; simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm, add_left_comm]
      _ = ((2 : ℂ) * Complex.I) • (Mc * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ := by
          rw [one_sub_unitary_map_star_mul_conjTranspose hU]
  have hL11 : ((1 / 2 : ℂ)) • ((1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Complex.I •
      (-(realPartMat U * (imagPartMat U)⁻¹)).map Complex.ofReal) =
      ((-Complex.I / 2 : ℂ)) • (U * McInv) := by
    rw [Matrix.map_neg _ Complex.ofReal_neg, map_ofReal_mul]
    change ((1 / 2 : ℂ)) • (1 + Complex.I • -(Rc * McInv)) = _
    rw [smul_neg, ← sub_eq_add_neg, one_sub_I_smul_eq, smul_smul]; congr 1
    · ring
    · rw [← real_add_I_imag_eq U, Matrix.add_mul, Matrix.smul_mul, imagMat_mul_inv hdet]
  have hL12 : ((1 / 2 : ℂ)) • (Complex.I • (Matrix.of fun (s : Fin N_S) (r : Fin N_R) ↦
      (imagPartMat U)⁻¹ ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ r)ᵀ.map Complex.ofReal) =
      ((Complex.I / 2 : ℂ)) • (McInvᵀ * Qᵀ) := by
    rw [map_ofReal_transpose, selectProj_mul_ofReal hSR, Matrix.transpose_mul, smul_smul]
    congr 1; ring
  have hL21 : ((1 / 2 : ℂ)) • (Complex.I • (Matrix.of fun (s : Fin N_S) (r : Fin N_R) ↦
      (imagPartMat U)⁻¹ ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ r).map Complex.ofReal) =
      ((Complex.I / 2 : ℂ)) • (Q * McInv) := halfI_selectProj_imInv hSR _
  have hL22 : ((1 / 2 : ℂ)) • ((1 : Matrix (Fin N_S) (Fin N_S) ℂ) + Complex.I •
      (-(Matrix.of fun s s' : Fin N_S ↦ ((imagPartMat U)⁻¹ * realPartMat U)
        ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ ⟨s'.1, lt_of_lt_of_le s'.2 hSR⟩)).map Complex.ofReal) =
      ((-Complex.I / 2 : ℂ)) • (Q * (McInv * U) * Qᵀ) := by
    rw [Matrix.map_neg _ Complex.ofReal_neg, selectProj_quad_ofReal hSR, map_ofReal_mul,
      ← Matrix.mul_neg, Matrix.mul_neg, ← Matrix.neg_mul, ← Matrix.mul_neg]
    exact halfI_proj_quad hQQT (-Complex.I) (A := -(McInv * Rc)) (B := McInv * U) (by
      rw [smul_neg, ← sub_eq_add_neg, ← real_add_I_imag_eq U, Matrix.mul_add, Matrix.mul_smul,
        imagMatInv_mul hdet, one_sub_I_smul_eq])
  have hUH_U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hMcInvU : McInv * U = McInv * Rc + Complex.I • 1 := by
    rw [← real_add_I_imag_eq U, Matrix.mul_add, Matrix.mul_smul, imagMatInv_mul hdet]
  have hdiff_inv : Uᴴ * McInvᵀ - McInv * U = ((-2 : ℂ) * Complex.I) • 1 := by
    rw [unitary_conjTranspose_mul_imagInv_transpose hU hdet, hMcInvU]; ext; simp; ring
  have hMc_UH_McInvT : Mc * (Uᴴ * McInvᵀ) = U.map star := by
    rw [unitary_conjTranspose_mul_imagInv_transpose hU hdet, Matrix.mul_sub, ← Matrix.mul_assoc,
      imagMat_mul_inv hdet, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, real_sub_I_imag_eq U]
  have hblk11 : (((2 : ℂ) * Complex.I) • (Mc * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ) *
      (((-Complex.I / 2 : ℂ)) • (U * McInv)) +
      (U.map star * Qᵀ) * (((Complex.I / 2 : ℂ)) • (Q * McInv)) = 1 := by
    have hterm1 : (((2 : ℂ) * Complex.I) • (Mc * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ) * (U * McInv) =
        ((2 : ℂ) * Complex.I) • 1 + U.map star * Qᵀ * (Q * McInv) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc Mc Uᴴ (U * McInv),
        ← Matrix.mul_assoc Uᴴ U McInv, hUH_U, Matrix.one_mul, imagMat_mul_inv hdet,
        show U.map star * Qᵀ * Q * Uᴴ * (U * McInv) =
          U.map star * Qᵀ * (Q * ((Uᴴ * U) * McInv)) by simp [Matrix.mul_assoc],
        hUH_U, Matrix.one_mul]
    rw [Matrix.mul_smul, Matrix.mul_smul, hterm1, add_comm]
    exact halfI_diag_cancel (Complex.I / 2) (-Complex.I / 2) ((2 : ℂ) * Complex.I)
      (by linear_combination -Complex.I_mul_I) (by ring) _
  have hblk12 : (((2 : ℂ) * Complex.I) • (Mc * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ) *
      (((Complex.I / 2 : ℂ)) • (McInvᵀ * Qᵀ)) +
      (U.map star * Qᵀ) * (((-Complex.I / 2 : ℂ)) • (Q * (McInv * U) * Qᵀ)) = 0 := by
    have hterm1 : (((2 : ℂ) * Complex.I) • (Mc * Uᴴ) + U.map star * Qᵀ * Q * Uᴴ) *
        (McInvᵀ * Qᵀ) =
        ((2 : ℂ) * Complex.I) • (U.map star * Qᵀ) + (U.map star * Qᵀ * Q) * (Uᴴ * McInvᵀ) * Qᵀ := by
      rw [Matrix.add_mul, Matrix.smul_mul,
        show Mc * Uᴴ * (McInvᵀ * Qᵀ) = (Mc * (Uᴴ * McInvᵀ)) * Qᵀ by simp [Matrix.mul_assoc],
        hMc_UH_McInvT]; simp [Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.mul_smul, hterm1, smul_add, add_assoc,
      show (U.map star * Qᵀ) * (Q * (McInv * U) * Qᵀ) =
        (U.map star * Qᵀ * Q) * (McInv * U) * Qᵀ by simp [Matrix.mul_assoc],
      proj_halfI_offdiag_cancel hQQT (U.map star) hdiff_inv]; ext r s
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    linear_combination ((U.map star * Qᵀ) r s) * Complex.I_mul_I
  rw [optimalRxScattering_def, optimalRxSusceptance, one_smul, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_add, Matrix.fromBlocks_map, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [add_zero, zero_add, hA11, hL11, hL12, hL21, hL22, hUbar_star, hUbarH]
  refine ⟨hblk11, hblk12, ?_, ?_⟩
  · rw [Matrix.one_mul, Matrix.mul_smul,
      show Q * Uᴴ * (U * McInv) = Q * ((Uᴴ * U) * McInv) by simp [Matrix.mul_assoc],
      hUH_U, Matrix.one_mul]; ext; simp; ring
  · rw [Matrix.one_mul, Matrix.mul_smul,
      show Q * Uᴴ * (McInvᵀ * Qᵀ) = Q * (Uᴴ * McInvᵀ) * Qᵀ by simp [Matrix.mul_assoc]]
    exact proj_halfI_sub_eq_one hQQT hdiff_inv

/-- Nonsingularity `det (Θ_G⋆ + I) ≠ 0` of the shifted optimal receiver scattering matrix. -/
theorem det_optimalRxScattering_add_one_ne_zero {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hdet : (imagPartMat U).det ≠ 0) : (optimalRxScattering hSR U + 1).det ≠ 0 :=
  det_add_one_ne_zero_of_resolvent (optimalRxScattering_add_one_mul_resolvent hSR hU hdet)

/-- Inverse Cayley transform mapping `Θ_G⋆` to the closed-form optimal receiver admittance
matrix `Y_G⋆ = j B_G⋆` (Eqs. (82)–(93)). -/
theorem admittanceOfScattering_optimalRxScattering_eq {N_S N_R : ℕ} (Y₀ : ℝ) (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hdet : (imagPartMat U).det ≠ 0) :
    admittanceOfScattering Y₀ (optimalRxScattering hSR U) = optimalRxAdmittance Y₀ hSR U := by
  rw [optimalRxAdmittance, optimalRxSusceptance_eq_smul]
  exact admittanceOfScattering_eq_of_resolvent Y₀
    (optimalRxScattering_add_one_mul_resolvent hSR hU hdet)

/-- The closed-form optimal receiver admittance matrix `Y_G⋆` implements `G⋆ = (1 / 2) • Ubarᴴ`
for every `Y₀ ≠ 0`. -/
theorem rxCombinerOfAdmittance_optimalRxAdmittance {N_S N_R : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (hSR : N_S ≤ N_R) {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) (hdet : (imagPartMat U).det ≠ 0) :
    rxCombinerOfAdmittance Y₀ (optimalRxAdmittance Y₀ hSR U) =
      ((1 / 2 : ℂ)) • (rxLeftSingularBlock hSR U)ᴴ := by
  have hinv : ((Y₀ : ℂ)⁻¹ • optimalRxAdmittance Y₀ hSR U + 1)⁻¹ =
      ((1 / 2 : ℂ)) • (optimalRxScattering hSR U + 1) := by
    rw [optimalRxAdmittance, optimalRxSusceptance_eq_smul]
    exact resolvent_inv_of_cayley hY₀ (optimalRxScattering_add_one_mul_resolvent hSR hU hdet)
  rw [rxCombinerOfAdmittance_def, hinv, ← rxCombinerOfScattering_optimalRxScattering hSR U,
    rxCombinerOfScattering_def]; ext; simp [Matrix.toBlocks₂₁]

end CayleyInversion

/-! ### Global Optimality and Digital Beamforming Capacity Equivalence (Sections V–VI) -/

section GlobalOptimality

/-- Global optimality of `(Θ_F⋆, Θ_G⋆, p⋆)` for scattering-domain MiLAC rate maximization
(Section V-B, line 646). -/
theorem globalOptimal_scatteringRateMaximization {N_R N_T N_S : ℕ}
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hH : H = U * rectDiagSigma σ * Vᴴ) (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) (hσ_anti : Antitone σ)
    (hσ_nonneg : ∀ k : Fin (min N_R N_T), 0 ≤ σ k) (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    (hσ_pos : ∀ s : Fin N_S,
      0 < σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩)
    {P_T σsq μ : ℝ} (hPT : 0 < P_T) (hσ : 0 < σsq) (hμ : 0 < μ)
    (hpStar : IsPowerAllocation (waterfillingPower N_S (fun s : Fin N_S ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2) P_T σsq μ)) :
    let lam : Fin N_S → ℝ := fun s ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2
    let pStar : Fin N_S → ℝ := waterfillingPower N_S lam P_T σsq μ
    IsFeasibleScatteringDesign (optimalTxScattering hST V) (optimalRxScattering hSR U) pStar ∧
      achievableRate H (txPrecoderOfScattering (optimalTxScattering hST V))
        (rxCombinerOfScattering (optimalRxScattering hSR U)) pStar P_T σsq =
        milacCapacity N_S lam pStar P_T σsq ∧
      ∀ (ΘF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ)
        (ΘG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) (p : Fin N_S → ℝ),
        IsFeasibleScatteringDesign ΘF ΘG p →
          achievableRate H (txPrecoderOfScattering ΘF) (rxCombinerOfScattering ΘG) p P_T σsq ≤
            milacCapacity N_S lam pStar P_T σsq := by
  intro lam pStar
  refine ⟨isFeasibleScatteringDesign_optimalScattering hSR hST hU hV hpStar, ?_, ?_⟩
  · rw [achievableRate_optimalScattering hSR hST hU hV hH hPT.le hσ hpStar.1, milacCapacity_def]
  · intro ΘF ΘG p ⟨hΘF, _, hp⟩
    have hcol := (colNormSq_txPrecoderOfScattering_le hΘF.1).2.2 p hp.1; rw [hp.2] at hcol
    exact (achievableRate_le_mimoMutualInfoBound H _ _ p hp.1 hPT.le hσ).trans
      (relaxedObjective_le_milacCapacity hH hU hV hσ_anti hσ_nonneg hSR hST hσ_pos hp.1
        hcol hPT hσ hμ hpStar)

/-- Global optimality of `(Y_F⋆, Y_G⋆, p⋆)` for MiLAC rate maximization (Section V-C, line 851). -/
theorem globalOptimal_milacRateMaximization {N_R N_T N_S : ℕ} {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hH : H = U * rectDiagSigma σ * Vᴴ) (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdetU : (imagPartMat U).det ≠ 0) (hdetV : (imagPartMat V).det ≠ 0)
    (hσ_anti : Antitone σ) (hσ_nonneg : ∀ k : Fin (min N_R N_T), 0 ≤ σ k)
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T) (hσ_pos : ∀ s : Fin N_S,
      0 < σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩)
    {P_T σsq μ : ℝ} (hPT : 0 < P_T) (hσ : 0 < σsq) (hμ : 0 < μ)
    (hpStar : IsPowerAllocation (waterfillingPower N_S (fun s : Fin N_S ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2) P_T σsq μ)) :
    let lam : Fin N_S → ℝ := fun s ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2
    let pStar : Fin N_S → ℝ := waterfillingPower N_S lam P_T σsq μ
    IsFeasibleAdmittanceDesign Y₀
        (optimalTxAdmittance Y₀ hST V) (optimalRxAdmittance Y₀ hSR U) pStar ∧
      achievableRate H (txPrecoderOfAdmittance Y₀ (optimalTxAdmittance Y₀ hST V))
        (rxCombinerOfAdmittance Y₀ (optimalRxAdmittance Y₀ hSR U)) pStar P_T σsq =
        milacCapacity N_S lam pStar P_T σsq ∧
      ∀ (YF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ)
        (YG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) (p : Fin N_S → ℝ),
        IsFeasibleAdmittanceDesign Y₀ YF YG p →
          achievableRate H (txPrecoderOfAdmittance Y₀ YF) (rxCombinerOfAdmittance Y₀ YG) p P_T σsq ≤
            milacCapacity N_S lam pStar P_T σsq := by
  intro lam pStar
  have hscat := globalOptimal_scatteringRateMaximization hH hU hV hσ_anti hσ_nonneg
    hSR hST hσ_pos hPT hσ hμ hpStar
  refine ⟨⟨isLosslessReciprocalAdmittance_optimalTxAdmittance Y₀ hST hV hdetV,
    isLosslessReciprocalAdmittance_optimalRxAdmittance Y₀ hSR hU hdetU, hpStar, hY₀⟩, ?_, ?_⟩
  · rw [txPrecoderOfAdmittance_optimalTxAdmittance hY₀.ne' hST hV hdetV,
      rxCombinerOfAdmittance_optimalRxAdmittance hY₀.ne' hSR hU hdetU,
      ← txPrecoderOfScattering_optimalTxScattering hST V,
      ← rxCombinerOfScattering_optimalRxScattering hSR U]
    exact hscat.2.1
  · intro YF YG p hfeas
    obtain ⟨hSfeas, hF_eq, hG_eq⟩ := feasibleScattering_of_admittance hfeas
    rw [hF_eq, hG_eq]; exact hscat.2.2 _ _ p hSfeas

/-- Global optimality of `W⋆ = Vbar P⋆^{1/2}` for digital MIMO beamforming (Section VI,
Eqs. (98)–(99)). -/
theorem globalOptimal_digitalRateMaximization {N_R N_T N_S : ℕ}
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hH : H = U * rectDiagSigma σ * Vᴴ) (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) (hσ_anti : Antitone σ)
    (hσ_nonneg : ∀ k : Fin (min N_R N_T), 0 ≤ σ k) (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    (hσ_pos : ∀ s : Fin N_S,
      0 < σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩)
    {P_T σsq μ : ℝ} (hPT : 0 < P_T) (hσ : 0 < σsq) (hμ : 0 < μ)
    (hpStar : IsPowerAllocation (waterfillingPower N_S (fun s : Fin N_S ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2) P_T σsq μ)) :
    let lam : Fin N_S → ℝ := fun s ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2
    let pStar : Fin N_S → ℝ := waterfillingPower N_S lam P_T σsq μ
    isFeasibleDigitalPrecoder (optimalDigitalPrecoder hST V pStar) ∧
      digitalAchievableRate H (optimalDigitalPrecoder hST V pStar) P_T σsq =
        milacCapacity N_S lam pStar P_T σsq ∧
      ∀ W : Matrix (Fin N_T) (Fin N_S) ℂ, isFeasibleDigitalPrecoder W →
        digitalAchievableRate H W P_T σsq ≤ milacCapacity N_S lam pStar P_T σsq := by
  intro lam pStar
  refine ⟨isFeasibleDigitalPrecoder_optimalDigitalPrecoder hST hV hpStar, ?_, fun W hW ↦
    logDet_precoder_le_milacCapacity hH hU hV hσ_anti hσ_nonneg hSR hST hσ_pos
      (le_of_eq hW) hPT hσ hμ hpStar⟩
  rw [digitalAchievableRate_optimalDigitalPrecoder hSR hST hH hU hV hpStar hPT.le hσ,
    milacCapacity_def]

/-- Capacity equivalence between MiLAC-aided and fully digital beamforming (Section VI,
line 911). -/
theorem milacCapacity_eq_maxDigitalRate {N_R N_T N_S : ℕ} {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hH : H = U * rectDiagSigma σ * Vᴴ) (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hdetU : (imagPartMat U).det ≠ 0) (hdetV : (imagPartMat V).det ≠ 0)
    (hσ_anti : Antitone σ) (hσ_nonneg : ∀ k : Fin (min N_R N_T), 0 ≤ σ k)
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T) (hσ_pos : ∀ s : Fin N_S,
      0 < σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩)
    {P_T σsq μ : ℝ} (hPT : 0 < P_T) (hσ : 0 < σsq) (hμ : 0 < μ)
    (hpStar : IsPowerAllocation (waterfillingPower N_S (fun s : Fin N_S ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2) P_T σsq μ)) :
    let lam : Fin N_S → ℝ := fun s ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2
    let pStar : Fin N_S → ℝ := waterfillingPower N_S lam P_T σsq μ
    achievableRate H (txPrecoderOfAdmittance Y₀ (optimalTxAdmittance Y₀ hST V))
        (rxCombinerOfAdmittance Y₀ (optimalRxAdmittance Y₀ hSR U)) pStar P_T σsq =
      digitalAchievableRate H (optimalDigitalPrecoder hST V pStar) P_T σsq ∧
      digitalAchievableRate H (optimalDigitalPrecoder hST V pStar) P_T σsq =
        milacCapacity N_S lam pStar P_T σsq := by
  intro lam pStar
  have hm := globalOptimal_milacRateMaximization hY₀ hH hU hV hdetU hdetV
    hσ_anti hσ_nonneg hSR hST hσ_pos hPT hσ hμ hpStar
  have hd := globalOptimal_digitalRateMaximization hH hU hV
    hσ_anti hσ_nonneg hSR hST hσ_pos hPT hσ hμ hpStar
  exact ⟨hm.2.1.trans hd.2.1.symm, hd.2.1⟩

/-- Concrete non-degenerate `2 × 2` witness for `globalOptimal_milacRateMaximization`. -/
theorem exists_nondegenerate_milac_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin 2 → ℝ),
      H ≠ 0 ∧ H = U * rectDiagSigma σ * Vᴴ ∧
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (imagPartMat U).det ≠ 0 ∧ (imagPartMat V).det ≠ 0 ∧
      Antitone σ ∧ (∀ k : Fin 2, 0 ≤ σ k) ∧ (∀ s : Fin 1, 0 < σ ⟨s.1, by omega⟩) ∧
      IsPowerAllocation (waterfillingPower 1 (fun s : Fin 1 ↦ (σ ⟨s.1, by omega⟩) ^ 2)
        4 1 (5 / 4)) ∧
      achievableRate H
          (txPrecoderOfAdmittance (1 / 50) (optimalTxAdmittance (1 / 50) (by omega) V))
          (rxCombinerOfAdmittance (1 / 50) (optimalRxAdmittance (1 / 50) (by omega) U))
          (waterfillingPower 1 (fun s : Fin 1 ↦ (σ ⟨s.1, by omega⟩) ^ 2) 4 1 (5 / 4)) 4 1 =
        milacCapacity 1 (fun s : Fin 1 ↦ (σ ⟨s.1, by omega⟩) ^ 2)
          (waterfillingPower 1 (fun s : Fin 1 ↦ (σ ⟨s.1, by omega⟩) ^ 2) 4 1 (5 / 4)) 4 1 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else Complex.I
  let σ : Fin 2 → ℝ := fun _ ↦ 2
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun _ : Fin 2 ↦ (2 : ℂ)
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
  have hW_unitary : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply] <;> ring_nf <;> norm_num [hsq2]
  have hW_im_det : (imagPartMat W).det ≠ 0 := by
    have hsqrt2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); field_simp; linarith
    have him : imagPartMat W =
        (Real.sqrt 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, hsqrt2]
    rw [him, Matrix.det_smul, Matrix.det_fin_two]
    simp only [Fintype.card_fin, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      mul_one, zero_sub, mul_neg, neg_ne_zero]; positivity
  have hWWH : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unitary
  have hSVD : H = W * rectDiagSigma σ * Wᴴ := by
    have hS : rectDiagSigma σ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ, rectDiagSigma_apply]
    rw [hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hWWH]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hpStar : IsPowerAllocation
      (waterfillingPower 1 (fun s : Fin 1 ↦ (σ ⟨s.1, by omega⟩) ^ 2) 4 1 (5 / 4)) :=
    ⟨fun s ↦ waterfillingPower_nonneg _ _ _ _ _ s,
      by simp only [Fin.sum_univ_one, waterfillingPower_apply, σ]; norm_num⟩
  refine ⟨H, W, W, σ, fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; simp [H] at h00,
    hSVD, hW_unitary, hW_unitary, hW_im_det, hW_im_det,
    fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num [σ], fun _ ↦ by norm_num [σ], hpStar, ?_⟩
  exact (globalOptimal_milacRateMaximization (by norm_num : (0 : ℝ) < 1 / 50) hSVD
    hW_unitary hW_unitary hW_im_det hW_im_det (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ by norm_num [σ]) (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
    (fun _ ↦ by norm_num [σ]) (by norm_num) (by norm_num) (by norm_num) hpStar).2.1

end GlobalOptimality

end Papers.arxiv_2506_05983
