module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "MIMO Systems
   Aided by Microwave Linear Analog Computers: Capacity-Achieving Architectures with Reduced
   Circuit Complexity", arXiv:2506.15052 (v2), https://arxiv.org/abs/2506.15052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockSVD
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2506_15052.GraphModel

import PaperLib.Analysis.Matrix.SymmetricEquation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Closed-Form Optimization of Transmitter-Side Stem-Connected MiLAC Architectures

This module formalizes Section V of Nerini and Clerckx, *"MIMO Systems Aided by Microwave Linear
Analog Computers: Capacity-Achieving Architectures with Reduced Circuit Complexity"*
(`arXiv:2506.15052v2`), together with general stem-connected transmitter-side realization.

## Main declarations

* `scatteringMatrix_losslessReciprocalAdmittance_eq`, `realTranspose`, `imagTranspose`,
  `conjTranspose_mul_self_eq_one_iff_real_imag`, `realTranspose_sq_add_imagTranspose_sq`,
  `realTranspose_mul_imagTranspose_eq`, `le_of_conjTranspose_mul_self_eq_one`: Real and imaginary
  semi-unitary identities for the target precoding matrix `V_bar`.
* `tx_scattering_eq_iff_blocks`: Linear real-coefficient block reformulation of the
  transmitter-side capacity-achieving scattering equation.
* `txPortEquiv`, `txStreamEquiv`, `txJ1`, `txJ2`, `txR1`, `txR2`, `txAugJ`: Block partitions and
  augmented square submatrices of `imagTranspose V_bar` and `realTranspose V_bar`.
* `TxNonDegenerateOn`, `TxNonDegenerate`, `txNonDegenerateOn_canonical_iff`,
  `txNonDegenerateOn_submatrix_iff`, `txJ1_rank_eq`: Permutation-invariant and canonical
  non-degeneracy predicates and full column rank of `txJ1`.
* `txB22_22`, `txB22_12`, `txB22_21`, `tx_symm_compat`, `txB22_11`, `txB22_11_unique`,
  `txB22_11_eq_svd`, `txB22`, `txJ1_mul_txB22_12_add_txJ2_mul_txB22_22`, `txJ1_mul_txB22_11`,
  `txB22_isSymm`, `txB22_mem_B22SusceptanceSubmodule`, `txJ_mul_txB22`: Closed-form construction
  and SVD formula of the output-port susceptance block `B22`.
* `txB12`, `txB21`, `txB11`, `txStemSusceptance`, `txB11_isSymm`, `txJ_mul_txB21`,
  `txB11_add_txR_mul_txB21`, `txB12_add_txR_mul_txB22`,
  `isLosslessReciprocalSusceptance_txStemSusceptance`,
  `scatteringOfSusceptance_txStemSusceptance`: Full closed-form transmitter-side stem-connected
  susceptance construction and optimality verification.
* `exists_txStemSusceptance_of_isTxStemGraph`, `exists_txStemSusceptance_of_isCenterGraphWith`,
  `txWitnessVBar`, `txWitnessVBar_def`, `txWitnessVBar_apply`, `exists_txStemSusceptance_witness`:
  General stem-connected transmitter-side realization for arbitrary central output-port subsets
  `S_out` of cardinality `N_S - 1` (and center graphs of size `2 * N_S - 1` containing all input
  ports) and a `2 × 3` non-vacuity witness.

## Source correspondence

* `\label{eq:tx-cond2}`–`\label{eq:tx-case4}`: `tx_scattering_eq_iff_blocks`
* `\label{sec:B22}`, `\label{eq:B22-cond-1}`–`\label{eq:B2212ji}`: `txB22_22`, `txB22_12`,
  `txB22_21`, `txJ1_mul_txB22_12_add_txJ2_mul_txB22_22`
* `\label{sec:B22-11}`, and Section V-B-2
  closed-form `B22,11`: `txB22_11`, `txB22_11_isSymm`, `txJ1_mul_txB22_11`, `txB22_11_unique`,
  `txB22_11_eq_svd`, `txB22`, `txJ_mul_txB22`
* `\label{alg:tx}`, `\label{eq:tx-B12}`–`\label{eq:tx-B11}`: `txB12`, `txB21`, `txB11`,
  `txStemSusceptance`
* `\label{sec:tx-check}`: `txB11_isSymm`, `txJ_mul_txB21`, `txB11_add_txR_mul_txB21`,
  `txB12_add_txR_mul_txB22`
* `\label{pro:tx}`: `isLosslessReciprocalSusceptance_txStemSusceptance`,
  `scatteringOfSusceptance_txStemSusceptance`, `exists_txStemSusceptance_of_isTxStemGraph`,
  `exists_txStemSusceptance_of_isCenterGraphWith`

## Source notes

* `\label{pro:tx}` omits the generic imaginary-part non-degeneracy hypothesis
  (`TxNonDegenerateOn`) invoked in Section V when inverting `[J₁, j_{N_S - 1 + i}]` (as well as
  `1 ≤ N_S ≤ N_T` and `Y₀ ≠ 0`); `exists_txStemSusceptance_of_isTxStemGraph` and
  `exists_txStemSusceptance_of_isCenterGraphWith` formalize the repaired statements under
  `TxNonDegenerateOn`. See `Papers/arxiv_2506_15052/README.md` (`## Formalization Notes`, Item 1)
  for full details and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2506_15052

open Matrix

/-! ### 1. Bridge & Real/Imaginary Semi-Unitary Identities -/

section RealImagIdentities

/-- Equivalence between `scatteringMatrix Y₀ (losslessReciprocalAdmittance B)` and
`scatteringOfSusceptance Y₀ B`. -/
theorem scatteringMatrix_losslessReciprocalAdmittance_eq
    {V : Type*} [Fintype V] [DecidableEq V] (Y₀ : ℝ) (B : Matrix V V ℝ) :
    scatteringMatrix Y₀ (losslessReciprocalAdmittance B) = scatteringOfSusceptance Y₀ B := by
  rfl

/-- Transpose of the real part `(M.map Complex.re)ᵀ` of a complex matrix. -/
def realTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin m) ℝ :=
  (M.map Complex.re)ᵀ

/-- Definitional equation for `realTranspose`. -/
theorem realTranspose_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    realTranspose M = (M.map Complex.re)ᵀ := by
  rfl

/-- Entrywise formula for `realTranspose`. -/
@[simp, grind =]
theorem realTranspose_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin n) (j : Fin m) :
    realTranspose M i j = (M j i).re := by
  rfl

/-- Transpose of the imaginary part `(M.map Complex.im)ᵀ` of a complex matrix. -/
def imagTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin m) ℝ :=
  (M.map Complex.im)ᵀ

/-- Definitional equation for `imagTranspose`. -/
theorem imagTranspose_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    imagTranspose M = (M.map Complex.im)ᵀ := by
  rfl

/-- Entrywise formula for `imagTranspose`. -/
@[simp, grind =]
theorem imagTranspose_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin n) (j : Fin m) :
    imagTranspose M i j = (M j i).im := by
  rfl

/-- Reindexing the rows of a complex matrix by an equivalence reindexes the columns of its real
transpose. -/
@[simp]
theorem realTranspose_submatrix_id {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (e : Fin k → Fin m) :
    realTranspose (M.submatrix e id) = (realTranspose M).submatrix id e := by
  rfl

/-- Reindexing the rows of a complex matrix by an equivalence reindexes the columns of its
imaginary transpose. -/
@[simp]
theorem imagTranspose_submatrix_id {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (e : Fin k → Fin m) :
    imagTranspose (M.submatrix e id) = (imagTranspose M).submatrix id e := by
  rfl

/-- Real and imaginary characterization of semi-unitary complex matrices `V_barᴴ * V_bar = 1`. -/
theorem conjTranspose_mul_self_eq_one_iff_real_imag {N_S N_T : ℕ}
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) :
    V_barᴴ * V_bar = 1 ↔
      realTranspose V_bar * (realTranspose V_bar)ᵀ +
          imagTranspose V_bar * (imagTranspose V_bar)ᵀ = 1 ∧
        realTranspose V_bar * (imagTranspose V_bar)ᵀ =
          imagTranspose V_bar * (realTranspose V_bar)ᵀ := by
  have hre : ∀ s t : Fin N_S,
      ((V_barᴴ * V_bar) s t).re =
        (realTranspose V_bar * (realTranspose V_bar)ᵀ +
          imagTranspose V_bar * (imagTranspose V_bar)ᵀ) s t := by
    intro s t
    simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_add_distrib]
  have him : ∀ s t : Fin N_S,
      ((V_barᴴ * V_bar) s t).im =
        (realTranspose V_bar * (imagTranspose V_bar)ᵀ -
          imagTranspose V_bar * (realTranspose V_bar)ᵀ) s t := by
    intro s t
    simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib, sub_eq_add_neg]
  have h1re : ∀ s t : Fin N_S,
      ((1 : Matrix (Fin N_S) (Fin N_S) ℂ) s t).re =
        (1 : Matrix (Fin N_S) (Fin N_S) ℝ) s t := fun s t ↦ by
    by_cases hst : s = t <;> simp [Matrix.one_apply, hst]
  have h1im : ∀ s t : Fin N_S,
      ((1 : Matrix (Fin N_S) (Fin N_S) ℂ) s t).im = 0 := fun s t ↦ by
    by_cases hst : s = t <;> simp [Matrix.one_apply, hst]
  rw [← Matrix.ext_iff]
  simp only [Complex.ext_iff, hre, him, h1re, h1im]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact Matrix.ext fun s t ↦ (h s t).1
    · exact Matrix.ext fun s t ↦ sub_eq_zero.mp (h s t).2
  · rintro ⟨h1, h2⟩ s t
    refine ⟨?_, ?_⟩
    · exact congrFun (congrFun h1 s) t
    · exact sub_eq_zero.mpr (congrFun (congrFun h2 s) t)

/-- Real part identity `R * Rᵀ + J * Jᵀ = 1` for `V_barᴴ * V_bar = 1`. -/
theorem realTranspose_sq_add_imagTranspose_sq {N_S N_T : ℕ}
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hV : V_barᴴ * V_bar = 1) :
    realTranspose V_bar * (realTranspose V_bar)ᵀ +
      imagTranspose V_bar * (imagTranspose V_bar)ᵀ = 1 :=
  (conjTranspose_mul_self_eq_one_iff_real_imag V_bar).mp hV |>.1

/-- Imaginary part symmetry `R * Jᵀ = J * Rᵀ` for `V_barᴴ * V_bar = 1`. -/
theorem realTranspose_mul_imagTranspose_eq {N_S N_T : ℕ}
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hV : V_barᴴ * V_bar = 1) :
    realTranspose V_bar * (imagTranspose V_bar)ᵀ =
      imagTranspose V_bar * (realTranspose V_bar)ᵀ :=
  (conjTranspose_mul_self_eq_one_iff_real_imag V_bar).mp hV |>.2

/-- Any `N_T × N_S` semi-unitary complex matrix `V_bar` (`V_barᴴ * V_bar = 1`) satisfies
`N_S ≤ N_T`. -/
theorem le_of_conjTranspose_mul_self_eq_one {N_S N_T : ℕ}
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hV : V_barᴴ * V_bar = 1) :
    N_S ≤ N_T := by
  have h1 : (1 : Matrix (Fin N_S) (Fin N_S) ℂ).rank = N_S := by
    rw [Matrix.rank_one, Fintype.card_fin]
  rw [← h1, ← hV]
  exact (Matrix.rank_mul_le_left V_barᴴ V_bar).trans
    (by simpa using V_barᴴ.rank_le_width)

end RealImagIdentities

/-! ### 2. Section V-A Linear & Real-Coefficient Reformulation -/

section LinearReformulation

private lemma tx_lhs_inl_re_im {N_S N_T : ℕ} (Y₀ : ℝ)
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ)
    (i s : Fin N_S) :
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) -
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
        (0 : Matrix (Fin N_T) (Fin N_S) ℂ)) (Sum.inl i) s).re =
        (if i = s then Y₀ else 0) ∧
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) -
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
        (0 : Matrix (Fin N_T) (Fin N_S) ℂ)) (Sum.inl i) s).im =
        -(B11 i s) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply, smul_eq_mul,
    mul_zero, Finset.sum_const_zero, add_zero]
  by_cases his : i = s <;> simp [his]

private lemma tx_lhs_inr_re_im {N_S N_T : ℕ} (Y₀ : ℝ)
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ)
    (k : Fin N_T) (s : Fin N_S) :
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) -
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
        (0 : Matrix (Fin N_T) (Fin N_S) ℂ)) (Sum.inr k) s).re = 0 ∧
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) -
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
        (0 : Matrix (Fin N_T) (Fin N_S) ℂ)) (Sum.inr k) s).im =
        -(B21 k s) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma tx_rhs_inl_re_im {N_S N_T : ℕ} (Y₀ : ℝ)
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ)
    (h12 : B12ᵀ = B21) (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (i s : Fin N_S) :
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) +
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (0 : Matrix (Fin N_S) (Fin N_S) ℂ) V_bar) (Sum.inl i) s).re =
        -((imagTranspose V_bar * B21) s i) ∧
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) +
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (0 : Matrix (Fin N_S) (Fin N_S) ℂ) V_bar) (Sum.inl i) s).im =
        (realTranspose V_bar * B21) s i := by
  have hentry : ∀ x y, B21 y x = B12 x y := fun x y ↦ congrFun (congrFun h12.symm y) x
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Complex.mul_re,
    Complex.mul_im, hentry, mul_comm]

private lemma tx_rhs_inr_re_im {N_S N_T : ℕ} (Y₀ : ℝ)
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ)
    (h22 : B22.IsSymm) (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (k : Fin N_T) (s : Fin N_S) :
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) +
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (0 : Matrix (Fin N_S) (Fin N_S) ℂ) V_bar) (Sum.inr k) s).re =
        (Y₀ • realTranspose V_bar) s k - (imagTranspose V_bar * B22) s k ∧
    ((((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) +
        Complex.I • (Matrix.fromBlocks B11 B12 B21 B22).map Complex.ofReal) *
      Matrix.fromRows (0 : Matrix (Fin N_S) (Fin N_S) ℂ) V_bar) (Sum.inr k) s).im =
        (Y₀ • imagTranspose V_bar) s k + (realTranspose V_bar * B22) s k := by
  have hsymm : ∀ x y, B22 x y = B22 y x := fun x y ↦ h22.apply y x
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Complex.mul_re,
    Complex.mul_im, hsymm, mul_comm, sub_eq_add_neg, apply_ite Complex.re,
    apply_ite Complex.im, Finset.sum_add_distrib, add_comm]

/-- Linear real-coefficient block reformulation of the transmitter-side capacity-achieving
scattering equation when `Y₀ ≠ 0` and the block susceptance matrix is symmetric. -/
theorem tx_scattering_eq_iff_blocks {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ)
    (h11 : B11.IsSymm) (h12 : B12ᵀ = B21) (h22 : B22.IsSymm)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) :
    scatteringOfSusceptance Y₀ (Matrix.fromBlocks B11 B12 B21 B22) *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 V_bar ↔
      imagTranspose V_bar * B21 = -(Y₀ • 1) ∧
      imagTranspose V_bar * B22 = Y₀ • realTranspose V_bar ∧
      B11 + realTranspose V_bar * B21 = 0 ∧
      B12 + realTranspose V_bar * B22 = -(Y₀ • imagTranspose V_bar) := by
  have h21 : B21ᵀ = B12 := by rw [← h12, Matrix.transpose_transpose]
  have hB : (Matrix.fromBlocks B11 B12 B21 B22).IsSymm :=
    Matrix.isSymm_fromBlocks_iff.mpr ⟨h11, h12, h21, h22⟩
  rw [scatteringOfSusceptance_tx_eq_iff hY₀ hB V_bar, ← Matrix.ext_iff]
  simp only [Sum.forall, Complex.ext_iff]
  have hc1 : (∀ i s : Fin N_S,
      (if i = s then Y₀ else 0) = -((imagTranspose V_bar * B21) s i)) ↔
      imagTranspose V_bar * B21 = -(Y₀ • 1) := by
    refine ⟨fun h ↦ Matrix.ext fun s i ↦ ?_, fun h i s ↦ ?_⟩
    · have his := h i s
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hsi : s = i
      · subst hsi; simp at his ⊢; linarith
      · have his' : i ≠ s := fun heq ↦ hsi heq.symm
        simp [hsi, his'] at his ⊢
        linarith
    · have hsi := congrFun (congrFun h s) i
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hsi
      by_cases his : i = s
      · subst his; simp at hsi ⊢; linarith
      · have hsi' : s ≠ i := fun heq ↦ his heq.symm
        simp [his, hsi'] at hsi ⊢
        linarith
  have hc2 : (∀ (k : Fin N_T) (s : Fin N_S),
      (0 : ℝ) = (Y₀ • realTranspose V_bar) s k - (imagTranspose V_bar * B22) s k) ↔
      imagTranspose V_bar * B22 = Y₀ • realTranspose V_bar := by
    refine ⟨fun h ↦ Matrix.ext fun s k ↦ ?_, fun h k s ↦ ?_⟩
    · linarith [h k s]
    · have hsk := congrFun (congrFun h s) k
      linarith
  have hc3 : (∀ i s : Fin N_S, -(B11 i s) = (realTranspose V_bar * B21) s i) ↔
      B11 + realTranspose V_bar * B21 = 0 := by
    refine ⟨fun h ↦ Matrix.ext fun s i ↦ ?_, fun h i s ↦ ?_⟩
    · have his := h i s
      rw [← h11.apply i s] at his
      simp only [Matrix.add_apply, Matrix.zero_apply]
      linarith
    · have hsi := congrFun (congrFun h s) i
      simp only [Matrix.add_apply, Matrix.zero_apply] at hsi
      rw [h11.apply i s] at hsi
      linarith
  have hc4 : (∀ (k : Fin N_T) (s : Fin N_S),
      -(B21 k s) = (Y₀ • imagTranspose V_bar) s k + (realTranspose V_bar * B22) s k) ↔
      B12 + realTranspose V_bar * B22 = -(Y₀ • imagTranspose V_bar) := by
    have h12' : ∀ s k, B12 s k = B21 k s := fun s k ↦ congrFun (congrFun h12 k) s
    refine ⟨fun h ↦ Matrix.ext fun s k ↦ ?_, fun h k s ↦ ?_⟩
    · simp only [Matrix.add_apply, Matrix.neg_apply, h12' s k]
      linarith [h k s]
    · have hsk := congrFun (congrFun h s) k
      simp only [Matrix.add_apply, Matrix.neg_apply, h12' s k] at hsk
      linarith
  constructor
  · rintro ⟨hinl, hinr⟩
    refine ⟨hc1.mp fun i s ↦ ?_, hc2.mp fun k s ↦ ?_, hc3.mp fun i s ↦ ?_, hc4.mp fun k s ↦ ?_⟩
    · have h := (hinl i s).1
      rw [(tx_lhs_inl_re_im Y₀ B11 B12 B21 B22 i s).1,
        (tx_rhs_inl_re_im Y₀ B11 B12 B21 B22 h12 V_bar i s).1] at h
      exact h
    · have h := (hinr k s).1
      rw [(tx_lhs_inr_re_im Y₀ B11 B12 B21 B22 k s).1,
        (tx_rhs_inr_re_im Y₀ B11 B12 B21 B22 h22 V_bar k s).1] at h
      exact h
    · have h := (hinl i s).2
      rw [(tx_lhs_inl_re_im Y₀ B11 B12 B21 B22 i s).2,
        (tx_rhs_inl_re_im Y₀ B11 B12 B21 B22 h12 V_bar i s).2] at h
      exact h
    · have h := (hinr k s).2
      rw [(tx_lhs_inr_re_im Y₀ B11 B12 B21 B22 k s).2,
        (tx_rhs_inr_re_im Y₀ B11 B12 B21 B22 h22 V_bar k s).2] at h
      exact h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i s ↦ ⟨?_, ?_⟩, fun k s ↦ ⟨?_, ?_⟩⟩
    · rw [(tx_lhs_inl_re_im Y₀ B11 B12 B21 B22 i s).1,
        (tx_rhs_inl_re_im Y₀ B11 B12 B21 B22 h12 V_bar i s).1]
      exact hc1.mpr h1 i s
    · rw [(tx_lhs_inl_re_im Y₀ B11 B12 B21 B22 i s).2,
        (tx_rhs_inl_re_im Y₀ B11 B12 B21 B22 h12 V_bar i s).2]
      exact hc3.mpr h3 i s
    · rw [(tx_lhs_inr_re_im Y₀ B11 B12 B21 B22 k s).1,
        (tx_rhs_inr_re_im Y₀ B11 B12 B21 B22 h22 V_bar k s).1]
      exact hc2.mpr h2 k s
    · rw [(tx_lhs_inr_re_im Y₀ B11 B12 B21 B22 k s).2,
        (tx_rhs_inr_re_im Y₀ B11 B12 B21 B22 h22 V_bar k s).2]
      exact hc4.mpr h4 k s

end LinearReformulation

/-! ### 3. Section V-B Block Construction for `B22` -/

section TxBlockB22

/-- Equivalence splitting `Fin N_T` into the `N_S - 1` central output ports and the remaining
`N_T - (N_S - 1)` non-central output ports. -/
def txPortEquiv {N_S N_T : ℕ} (hST : N_S - 1 ≤ N_T) :
    Fin (N_S - 1) ⊕ Fin (N_T - (N_S - 1)) ≃ Fin N_T :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hST))

/-- Value of `txPortEquiv` on the left summand `Sum.inl k`. -/
@[simp]
theorem txPortEquiv_inl_val {N_S N_T : ℕ} (hST : N_S - 1 ≤ N_T) (k : Fin (N_S - 1)) :
    (txPortEquiv hST (Sum.inl k) : ℕ) = k.1 := by
  rfl

/-- Value of `txPortEquiv` on the right summand `Sum.inr i`. -/
@[simp]
theorem txPortEquiv_inr_val {N_S N_T : ℕ} (hST : N_S - 1 ≤ N_T)
    (i : Fin (N_T - (N_S - 1))) :
    (txPortEquiv hST (Sum.inr i) : ℕ) = (N_S - 1) + i.1 := by
  rfl

/-- Equivalence splitting `Fin N_S` into `Fin (N_S - 1)` and `Fin 1` when `1 ≤ N_S`. -/
def txStreamEquiv {N_S : ℕ} (hNS : 1 ≤ N_S) :
    Fin (N_S - 1) ⊕ Fin 1 ≃ Fin N_S :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hNS))

/-- Value of `txStreamEquiv` on the left summand `Sum.inl k`. -/
@[simp]
theorem txStreamEquiv_inl_val {N_S : ℕ} (hNS : 1 ≤ N_S) (k : Fin (N_S - 1)) :
    (txStreamEquiv hNS (Sum.inl k) : ℕ) = k.1 := by
  rfl

/-- Value of `txStreamEquiv` on the right summand `Sum.inr z`. -/
@[simp]
theorem txStreamEquiv_inr_val {N_S : ℕ} (hNS : 1 ≤ N_S) (z : Fin 1) :
    (txStreamEquiv hNS (Sum.inr z) : ℕ) = (N_S - 1) + z.1 := by
  rfl

/-- Left `N_S × (N_S - 1)` block `J₁` of `J : Matrix (Fin N_S) (Fin N_T) ℝ`. -/
def txJ1 {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin N_S) (Fin (N_S - 1)) ℝ :=
  J.submatrix id (txPortEquiv hST ∘ Sum.inl)

/-- Definitional formula for `txJ1`. -/
theorem txJ1_def {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    txJ1 J hST = J.submatrix id (txPortEquiv hST ∘ Sum.inl) := by
  rfl

/-- Entrywise formula for `txJ1`. -/
@[simp, grind =]
theorem txJ1_apply {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T)
    (s : Fin N_S) (k : Fin (N_S - 1)) :
    txJ1 J hST s k = J s (txPortEquiv hST (Sum.inl k)) := by
  rfl

/-- Right `N_S × (N_T - (N_S - 1))` block `J₂` of `J : Matrix (Fin N_S) (Fin N_T) ℝ`. -/
def txJ2 {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin N_S) (Fin (N_T - (N_S - 1))) ℝ :=
  J.submatrix id (txPortEquiv hST ∘ Sum.inr)

/-- Definitional formula for `txJ2`. -/
theorem txJ2_def {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    txJ2 J hST = J.submatrix id (txPortEquiv hST ∘ Sum.inr) := by
  rfl

/-- Entrywise formula for `txJ2`. -/
@[simp, grind =]
theorem txJ2_apply {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T)
    (s : Fin N_S) (i : Fin (N_T - (N_S - 1))) :
    txJ2 J hST s i = J s (txPortEquiv hST (Sum.inr i)) := by
  rfl

/-- Left `N_S × (N_S - 1)` block `R₁` of `R : Matrix (Fin N_S) (Fin N_T) ℝ`. -/
def txR1 {N_S N_T : ℕ} (R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin N_S) (Fin (N_S - 1)) ℝ :=
  R.submatrix id (txPortEquiv hST ∘ Sum.inl)

/-- Definitional formula for `txR1`. -/
theorem txR1_def {N_S N_T : ℕ} (R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    txR1 R hST = R.submatrix id (txPortEquiv hST ∘ Sum.inl) := by
  rfl

/-- Entrywise formula for `txR1`. -/
@[simp, grind =]
theorem txR1_apply {N_S N_T : ℕ} (R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T)
    (s : Fin N_S) (k : Fin (N_S - 1)) :
    txR1 R hST s k = R s (txPortEquiv hST (Sum.inl k)) := by
  rfl

/-- Right `N_S × (N_T - (N_S - 1))` block `R₂` of `R : Matrix (Fin N_S) (Fin N_T) ℝ`. -/
def txR2 {N_S N_T : ℕ} (R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin N_S) (Fin (N_T - (N_S - 1))) ℝ :=
  R.submatrix id (txPortEquiv hST ∘ Sum.inr)

/-- Definitional formula for `txR2`. -/
theorem txR2_def {N_S N_T : ℕ} (R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    txR2 R hST = R.submatrix id (txPortEquiv hST ∘ Sum.inr) := by
  rfl

/-- Entrywise formula for `txR2`. -/
@[simp, grind =]
theorem txR2_apply {N_S N_T : ℕ} (R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T)
    (s : Fin N_S) (i : Fin (N_T - (N_S - 1))) :
    txR2 R hST s i = R s (txPortEquiv hST (Sum.inr i)) := by
  rfl

/-- Augmented `N_S × N_S` square matrix `[J₁, j_{N_S - 1 + i}]` whose first `N_S - 1` columns
are those of `txJ1 J hST` and whose last column is column `i` of `txJ2 J hST`. -/
def txAugJ {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) (i : Fin (N_T - (N_S - 1))) :
    Matrix (Fin N_S) (Fin N_S) ℝ :=
  Matrix.of fun r c ↦
    match (txStreamEquiv hNS).symm c with
    | Sum.inl k => txJ1 J hST r k
    | Sum.inr _ => txJ2 J hST r i

/-- Definitional formula for `txAugJ`. -/
theorem txAugJ_def {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) (i : Fin (N_T - (N_S - 1))) :
    txAugJ J hNS hST i = Matrix.of fun r c ↦
      match (txStreamEquiv hNS).symm c with
      | Sum.inl k => txJ1 J hST r k
      | Sum.inr _ => txJ2 J hST r i := by
  rfl

/-- Entry of `txAugJ` on the first `N_S - 1` columns `Sum.inl k`. -/
@[simp, grind =]
theorem txAugJ_apply_inl {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) (i : Fin (N_T - (N_S - 1)))
    (r : Fin N_S) (k : Fin (N_S - 1)) :
    txAugJ J hNS hST i r (txStreamEquiv hNS (Sum.inl k)) = txJ1 J hST r k := by
  simp [txAugJ]

/-- Entry of `txAugJ` on the final column `Sum.inr z`. -/
@[simp, grind =]
theorem txAugJ_apply_inr {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) (i : Fin (N_T - (N_S - 1)))
    (r : Fin N_S) (z : Fin 1) :
    txAugJ J hNS hST i r (txStreamEquiv hNS (Sum.inr z)) = txJ2 J hST r i := by
  simp [txAugJ]

/-- Permutation-invariant non-degeneracy predicate for a central output-port subset `S_out`:
for every non-central output port `k ∉ S_out`, the rows of `Im(V_bar)` indexed by `insert k S_out`
are linearly independent over `ℝ`. -/
def TxNonDegenerateOn {N_S N_T : ℕ} (S_out : Finset (Fin N_T))
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) : Prop :=
  ∀ k ∉ S_out, ∀ x : Fin N_T → ℝ,
    (∀ j, j ∉ insert k S_out → x j = 0) →
    (∀ s, ∑ j, (V_bar j s).im * x j = 0) →
    x = 0

/-- Unfolding characterization for `TxNonDegenerateOn`. -/
theorem txNonDegenerateOn_def {N_S N_T : ℕ} (S_out : Finset (Fin N_T))
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) :
    TxNonDegenerateOn S_out V_bar ↔
      ∀ k ∉ S_out, ∀ x : Fin N_T → ℝ,
        (∀ j, j ∉ insert k S_out → x j = 0) →
        (∀ s, ∑ j, (V_bar j s).im * x j = 0) →
        x = 0 := by
  rfl

/-- Canonical determinant non-degeneracy condition asserting that every augmented square block
`txAugJ (imagTranspose V_bar) hNS hST i` is invertible. -/
def TxNonDegenerate {N_S N_T : ℕ} (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) : Prop :=
  ∀ i : Fin (N_T - (N_S - 1)), IsUnit (txAugJ (imagTranspose V_bar) hNS hST i).det

/-- Unfolding characterization for `TxNonDegenerate`. -/
theorem txNonDegenerate_def {N_S N_T : ℕ} (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    TxNonDegenerate V_bar hNS hST ↔
      ∀ i : Fin (N_T - (N_S - 1)), IsUnit (txAugJ (imagTranspose V_bar) hNS hST i).det := by
  rfl

private lemma txAugJ_mulVec_eq {N_S N_T : ℕ} (J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) (i : Fin (N_T - (N_S - 1)))
    (y : Fin N_S → ℝ) (s : Fin N_S) :
    (txAugJ J hNS hST i *ᵥ y) s =
      (∑ k : Fin (N_S - 1), txJ1 J hST s k * y (txStreamEquiv hNS (Sum.inl k))) +
        txJ2 J hST s i * y (txStreamEquiv hNS (Sum.inr 0)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (txStreamEquiv hNS)
    (fun c ↦ txAugJ J hNS hST i s c * y c), Fintype.sum_sum_type, Fin.sum_univ_one]
  simp

/-- Equivalence between `TxNonDegenerateOn` on the canonical initial central set
`{j : Fin N_T | j.1 < N_S - 1}` and `TxNonDegenerate`. -/
theorem txNonDegenerateOn_canonical_iff {N_S N_T : ℕ}
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    TxNonDegenerateOn (Finset.univ.filter (fun j : Fin N_T ↦ j.1 < N_S - 1)) V_bar ↔
      TxNonDegenerate V_bar hNS hST := by
  let S₀ : Finset (Fin N_T) := Finset.univ.filter (fun j : Fin N_T ↦ j.1 < N_S - 1)
  let J : Matrix (Fin N_S) (Fin N_T) ℝ := imagTranspose V_bar
  have hmem_S₀ : ∀ j : Fin N_T, j ∈ S₀ ↔ j.1 < N_S - 1 := by
    simp [S₀]
  constructor
  · intro hnd i
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨y, hy_ne, hy_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let k : Fin N_T := txPortEquiv hST (Sum.inr i)
    have hk_not_mem : k ∉ S₀ := by
      rw [hmem_S₀]
      simp [k]
    let x : Fin N_T → ℝ := fun j ↦
      match (txPortEquiv hST).symm j with
      | Sum.inl a => y (txStreamEquiv hNS (Sum.inl a))
      | Sum.inr i' => if i' = i then y (txStreamEquiv hNS (Sum.inr 0)) else 0
    have hx_supp : ∀ j, j ∉ insert k S₀ → x j = 0 := by
      intro j hj
      rw [Finset.mem_insert, not_or, hmem_S₀] at hj
      obtain ⟨hjk, hjlt⟩ := hj
      have hge : N_S - 1 ≤ j.1 := Nat.le_of_not_lt hjlt
      let i' : Fin (N_T - (N_S - 1)) := ⟨j.1 - (N_S - 1), by omega⟩
      have hj_eq : j = txPortEquiv hST (Sum.inr i') := by
        ext
        simp [i', Nat.add_sub_of_le hge]
      have hi'_ne : i' ≠ i := fun heq ↦ hjk (hj_eq.trans (congrArg (txPortEquiv hST ∘ Sum.inr) heq))
      simp [x, hj_eq, hi'_ne]
    have hx_sum : ∀ s, ∑ j, (V_bar j s).im * x j = 0 := by
      intro s
      rw [← Equiv.sum_comp (txPortEquiv hST) (fun j ↦ (V_bar j s).im * x j),
        Fintype.sum_sum_type]
      simp only [x, Equiv.symm_apply_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hmul : (∑ a : Fin (N_S - 1),
          (V_bar (txPortEquiv hST (Sum.inl a)) s).im * y (txStreamEquiv hNS (Sum.inl a))) +
          (V_bar (txPortEquiv hST (Sum.inr i)) s).im * y (txStreamEquiv hNS (Sum.inr 0)) =
          (txAugJ J hNS hST i *ᵥ y) s := by
        rw [txAugJ_mulVec_eq]
        rfl
      rw [hmul, hy_eq, Pi.zero_apply]
    have hx_zero : x = 0 := hnd k hk_not_mem x hx_supp hx_sum
    apply hy_ne
    ext c
    obtain ⟨u, rfl⟩ := (txStreamEquiv hNS).surjective c
    rcases u with a | z
    · have ha := congrFun hx_zero (txPortEquiv hST (Sum.inl a))
      simpa [x] using ha
    · have hz : z = 0 := Fin.eq_zero z
      subst hz
      have hi := congrFun hx_zero (txPortEquiv hST (Sum.inr i))
      simpa [x] using hi
  · intro hdet k hk_not_mem x hx_supp hx_sum
    rw [hmem_S₀] at hk_not_mem
    have hge : N_S - 1 ≤ k.1 := Nat.le_of_not_lt hk_not_mem
    let i : Fin (N_T - (N_S - 1)) := ⟨k.1 - (N_S - 1), by omega⟩
    have hk_eq : k = txPortEquiv hST (Sum.inr i) := by
      ext
      simp [i, Nat.add_sub_of_le hge]
    let y : Fin N_S → ℝ := fun c ↦
      match (txStreamEquiv hNS).symm c with
      | Sum.inl a => x (txPortEquiv hST (Sum.inl a))
      | Sum.inr _ => x k
    have hy_mul : txAugJ J hNS hST i *ᵥ y = 0 := by
      ext s
      rw [txAugJ_mulVec_eq]
      simp only [y, Equiv.symm_apply_apply, Pi.zero_apply]
      have hxs := hx_sum s
      rw [← Equiv.sum_comp (txPortEquiv hST) (fun j ↦ (V_bar j s).im * x j),
        Fintype.sum_sum_type] at hxs
      have hsplit : ∑ i' : Fin (N_T - (N_S - 1)),
          (V_bar (txPortEquiv hST (Sum.inr i')) s).im * x (txPortEquiv hST (Sum.inr i')) =
          (V_bar k s).im * x k := by
        rw [Finset.sum_eq_single i]
        · rw [hk_eq]
        · intro i' _ hi'
          have hnot : txPortEquiv hST (Sum.inr i') ∉ insert k S₀ := by
            rw [Finset.mem_insert, not_or, hmem_S₀, hk_eq]
            refine ⟨fun h ↦ hi' (Sum.inr.inj ((txPortEquiv hST).injective h)), ?_⟩
            simp
          rw [hx_supp _ hnot, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsplit] at hxs
      simpa [J, txJ1_apply, txJ2_apply, hk_eq] using hxs
    have hy_zero : y = 0 := Matrix.mulVec_injective_of_isUnit
      ((txAugJ J hNS hST i).isUnit_iff_isUnit_det.mpr (hdet i)) (by simpa using hy_mul)
    ext j
    by_cases hj : j ∈ insert k S₀
    · rw [Finset.mem_insert, hmem_S₀] at hj
      rcases hj with rfl | hjlt
      · simpa [y] using congrFun hy_zero (txStreamEquiv hNS (Sum.inr 0))
      · let a : Fin (N_S - 1) := ⟨j.1, hjlt⟩
        have hj_eq : j = txPortEquiv hST (Sum.inl a) := by
          ext; rfl
        have ha := congrFun hy_zero (txStreamEquiv hNS (Sum.inl a))
        simpa [y, hj_eq] using ha
    · exact hx_supp j hj

/-- Equivariance of `TxNonDegenerateOn` under output-port permutations. -/
theorem txNonDegenerateOn_submatrix_iff {N_S N_T : ℕ}
    (S_out : Finset (Fin N_T)) (e : Fin N_T ≃ Fin N_T)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) :
    TxNonDegenerateOn S_out (V_bar.submatrix e id) ↔
      TxNonDegenerateOn (S_out.image e) V_bar := by
  constructor
  · intro h k' hk' x' hx'_supp hx'_sum
    obtain ⟨k, rfl⟩ := e.surjective k'
    have hk : k ∉ S_out := fun hmem ↦ hk' (Finset.mem_image_of_mem e hmem)
    let x : Fin N_T → ℝ := fun j ↦ x' (e j)
    have hx_supp : ∀ j, j ∉ insert k S_out → x j = 0 := by
      intro j hj
      have hj' : e j ∉ insert (e k) (S_out.image e) := by
        rw [← Finset.image_insert, Finset.mem_image]
        rintro ⟨j₀, hj₀, heq⟩
        exact hj (e.injective heq ▸ hj₀)
      exact hx'_supp (e j) hj'
    have hx_sum : ∀ s, ∑ j, ((V_bar.submatrix e id) j s).im * x j = 0 := by
      intro s
      simpa [x, Equiv.sum_comp e (fun j' ↦ (V_bar j' s).im * x' j')] using hx'_sum s
    have hx_zero : x = 0 := h k hk x hx_supp hx_sum
    ext j'
    obtain ⟨j, rfl⟩ := e.surjective j'
    exact congrFun hx_zero j
  · intro h k hk x hx_supp hx_sum
    have hk' : e k ∉ S_out.image e := by
      rw [Finset.mem_image]
      rintro ⟨j₀, hj₀, heq⟩
      exact hk (e.injective heq ▸ hj₀)
    let x' : Fin N_T → ℝ := fun j' ↦ x (e.symm j')
    have hx'_supp : ∀ j', j' ∉ insert (e k) (S_out.image e) → x' j' = 0 := by
      intro j' hj'
      have hj : e.symm j' ∉ insert k S_out := fun hmem ↦
        hj' (e.apply_symm_apply j' ▸ (Finset.image_insert e k S_out ▸
          Finset.mem_image_of_mem e hmem))
      exact hx_supp (e.symm j') hj
    have hx'_sum : ∀ s, ∑ j', (V_bar j' s).im * x' j' = 0 := by
      intro s
      rw [← Equiv.sum_comp e (fun j' ↦ (V_bar j' s).im * x' j')]
      simpa [x'] using hx_sum s
    have hx'_zero : x' = 0 := h (e k) hk' x' hx'_supp hx'_sum
    ext j
    simpa [x'] using congrFun hx'_zero (e j)

/-- Full column rank `(txJ1 (imagTranspose V_bar) ...).rank = N_S - 1` under
`TxNonDegenerate`. -/
theorem txJ1_rank_eq {N_S N_T : ℕ} (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ)
    (hNS : 1 ≤ N_S) (hST : N_S ≤ N_T)
    (hnd : TxNonDegenerate V_bar hNS ((Nat.sub_le N_S 1).trans hST)) :
    (txJ1 (imagTranspose V_bar) ((Nat.sub_le N_S 1).trans hST)).rank = N_S - 1 := by
  let hST' : N_S - 1 ≤ N_T := (Nat.sub_le N_S 1).trans hST
  let J1 : Matrix (Fin N_S) (Fin (N_S - 1)) ℝ := txJ1 (imagTranspose V_bar) hST'
  let P : Matrix (Fin N_S) (Fin (N_S - 1)) ℝ :=
    Matrix.of fun r c ↦ if r = txStreamEquiv hNS (Sum.inl c) then 1 else 0
  have hPtP : Pᵀ * P = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (txStreamEquiv hNS (Sum.inl a))]
    · simp [P, (txStreamEquiv hNS).injective.eq_iff, Matrix.one_apply]
    · intro r _ hr
      simp [P, hr]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  have hPrank : P.rank = N_S - 1 := by
    refine le_antisymm (by simpa using P.rank_le_width) ?_
    have h1 : (1 : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ).rank = N_S - 1 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc N_S - 1
        = (1 : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ).rank := h1.symm
      _ = (Pᵀ * P).rank := by rw [hPtP]
      _ ≤ P.rank := Matrix.rank_mul_le_right Pᵀ P
  let i₀ : Fin (N_T - (N_S - 1)) := ⟨0, by omega⟩
  let M : Matrix (Fin N_S) (Fin N_S) ℝ := txAugJ (imagTranspose V_bar) hNS hST' i₀
  have hMP : M * P = J1 := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (txStreamEquiv hNS (Sum.inl c))]
    · simp [P, M, J1]
    · intro k _ hk
      simp [P, hk]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  have hdet : IsUnit M.det := hnd i₀
  have hle : J1.rank ≤ P.rank := by
    rw [← hMP]
    exact Matrix.rank_mul_le_right M P
  have hge : P.rank ≤ J1.rank := by
    have hP_eq : M⁻¹ * J1 = P := by
      rw [← hMP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul]
    rw [← hP_eq]
    exact Matrix.rank_mul_le_right M⁻¹ J1
  exact (le_antisymm hle hge).trans hPrank

/-- Bottom-right diagonal block `B22,22` of the transmitter-side output-port susceptance
matrix. -/
noncomputable def txB22_22 {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin (N_T - (N_S - 1))) (Fin (N_T - (N_S - 1))) ℝ :=
  Matrix.diagonal fun i ↦
    Y₀ * ((txAugJ J hNS hST i)⁻¹ *ᵥ (fun s ↦ txR2 R hST s i))
      (txStreamEquiv hNS (Sum.inr 0))

/-- Definitional formula for `txB22_22`. -/
theorem txB22_22_def {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    txB22_22 Y₀ R J hNS hST = Matrix.diagonal fun i ↦
      Y₀ * ((txAugJ J hNS hST i)⁻¹ *ᵥ (fun s ↦ txR2 R hST s i))
        (txStreamEquiv hNS (Sum.inr 0)) := by
  rfl

/-- Diagonal entry formula for `txB22_22`. -/
@[simp, grind =]
theorem txB22_22_apply_self {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) (i : Fin (N_T - (N_S - 1))) :
    txB22_22 Y₀ R J hNS hST i i =
      Y₀ * ((txAugJ J hNS hST i)⁻¹ *ᵥ (fun s ↦ txR2 R hST s i))
        (txStreamEquiv hNS (Sum.inr 0)) := by
  rw [txB22_22_def]
  exact Matrix.diagonal_apply_eq _ i

/-- Diagonality of `txB22_22`. -/
theorem txB22_22_isDiag {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    (txB22_22 Y₀ R J hNS hST).IsDiag := by
  rw [txB22_22_def]
  exact Matrix.isDiag_diagonal _

/-- Transpose invariance of `txB22_22`. -/
@[simp]
theorem txB22_22_transpose {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    (txB22_22 Y₀ R J hNS hST)ᵀ = txB22_22 Y₀ R J hNS hST := by
  rw [txB22_22_def]
  exact Matrix.diagonal_transpose _

/-- Top-right block `B22,12` of the transmitter-side output-port susceptance matrix. -/
noncomputable def txB22_12 {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin (N_S - 1)) (Fin (N_T - (N_S - 1))) ℝ :=
  Matrix.of fun k i ↦
    Y₀ * ((txAugJ J hNS hST i)⁻¹ *ᵥ (fun s ↦ txR2 R hST s i))
      (txStreamEquiv hNS (Sum.inl k))

/-- Definitional formula for `txB22_12`. -/
theorem txB22_12_def {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    txB22_12 Y₀ R J hNS hST = Matrix.of fun k i ↦
      Y₀ * ((txAugJ J hNS hST i)⁻¹ *ᵥ (fun s ↦ txR2 R hST s i))
        (txStreamEquiv hNS (Sum.inl k)) := by
  rfl

/-- Entrywise formula for `txB22_12`. -/
@[simp, grind =]
theorem txB22_12_apply {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (k : Fin (N_S - 1)) (i : Fin (N_T - (N_S - 1))) :
    txB22_12 Y₀ R J hNS hST k i =
      Y₀ * ((txAugJ J hNS hST i)⁻¹ *ᵥ (fun s ↦ txR2 R hST s i))
        (txStreamEquiv hNS (Sum.inl k)) := by
  rfl

/-- Bottom-left block `B22,21 = B22,12ᵀ` of the transmitter-side output-port susceptance
matrix. -/
noncomputable def txB22_21 {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    Matrix (Fin (N_T - (N_S - 1))) (Fin (N_S - 1)) ℝ :=
  (txB22_12 Y₀ R J hNS hST)ᵀ

/-- Definitional formula for `txB22_21`. -/
theorem txB22_21_def {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    txB22_21 Y₀ R J hNS hST = (txB22_12 Y₀ R J hNS hST)ᵀ := by
  rfl

/-- Transpose identity `(txB22_21 Y₀ R J hNS hST)ᵀ = txB22_12 Y₀ R J hNS hST`. -/
@[simp]
theorem txB22_21_transpose {N_S N_T : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_T) ℝ)
    (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T) :
    (txB22_21 Y₀ R J hNS hST)ᵀ = txB22_12 Y₀ R J hNS hST := by
  rw [txB22_21_def]
  exact Matrix.transpose_transpose _

/-- Verification of the second block equation `J₁ * B22,12 + J₂ * B22,22 = Y₀ • R₂`. -/
theorem txJ1_mul_txB22_12_add_txJ2_mul_txB22_22 {N_S N_T : ℕ} (Y₀ : ℝ)
    (R J : Matrix (Fin N_S) (Fin N_T) ℝ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hdet : ∀ i : Fin (N_T - (N_S - 1)), IsUnit (txAugJ J hNS hST i).det) :
    txJ1 J hST * txB22_12 Y₀ R J hNS hST + txJ2 J hST * txB22_22 Y₀ R J hNS hST =
      Y₀ • txR2 R hST := by
  ext s i
  let v : Fin N_S → ℝ := (txAugJ J hNS hST i)⁻¹ *ᵥ (fun r ↦ txR2 R hST r i)
  have hv_mul : (txAugJ J hNS hST i *ᵥ v) s = txR2 R hST s i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet i), Matrix.one_mulVec]
  have h1 : (txJ1 J hST * txB22_12 Y₀ R J hNS hST) s i =
      Y₀ * ∑ k : Fin (N_S - 1), txJ1 J hST s k * v (txStreamEquiv hNS (Sum.inl k)) := by
    simp only [Matrix.mul_apply, txB22_12_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v]
    ring
  have h2 : (txJ2 J hST * txB22_22 Y₀ R J hNS hST) s i =
      Y₀ * (txJ2 J hST s i * v (txStreamEquiv hNS (Sum.inr 0))) := by
    simp only [Matrix.mul_apply, txB22_22_def, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      dsimp only [v]
      ring
    · intro i' _ hi'
      simp [hi']
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h1, h2, ← mul_add, ← txAugJ_mulVec_eq J hNS hST i v s, hv_mul]

private lemma txR_mul_txJ_transpose {N_S N_T : ℕ}
    (R J : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    R * Jᵀ =
      txR1 R hST * (txJ1 J hST)ᵀ + txR2 R hST * (txJ2 J hST)ᵀ := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, txR1_apply, txJ1_apply,
    txR2_apply, txJ2_apply]
  rw [← Equiv.sum_comp (txPortEquiv hST) (fun j ↦ R r j * J s j), Fintype.sum_sum_type]

private lemma txJ_mul_txR_transpose {N_S N_T : ℕ}
    (J R : Matrix (Fin N_S) (Fin N_T) ℝ) (hST : N_S - 1 ≤ N_T) :
    J * Rᵀ =
      txJ1 J hST * (txR1 R hST)ᵀ + txJ2 J hST * (txR2 R hST)ᵀ := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, txR1_apply, txJ1_apply,
    txR2_apply, txJ2_apply]
  rw [← Equiv.sum_comp (txPortEquiv hST) (fun j ↦ J r j * R s j), Fintype.sum_sum_type]

/-- Symmetry-compatibility condition `J₁ * (Y₀ • R₁ - J₂ * B22,21)ᵀ = (Y₀ • R₁ - J₂ * B22,21) * J₁ᵀ`
ensuring the existence of a unique symmetric solution `B22,11`. -/
theorem tx_symm_compat {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txJ1 (imagTranspose V_bar) hST *
        (Y₀ • txR1 (realTranspose V_bar) hST -
          txJ2 (imagTranspose V_bar) hST *
            txB22_21 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST)ᵀ =
      (Y₀ • txR1 (realTranspose V_bar) hST -
          txJ2 (imagTranspose V_bar) hST *
            txB22_21 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST) *
        (txJ1 (imagTranspose V_bar) hST)ᵀ := by
  let R := realTranspose V_bar
  let J := imagTranspose V_bar
  let J1 := txJ1 J hST
  let J2 := txJ2 J hST
  let R1 := txR1 R hST
  let R2 := txR2 R hST
  let B12 := txB22_12 Y₀ R J hNS hST
  let B21 := txB22_21 Y₀ R J hNS hST
  let B22 := txB22_22 Y₀ R J hNS hST
  have hcond2 : J1 * B12 + J2 * B22 = Y₀ • R2 :=
    txJ1_mul_txB22_12_add_txJ2_mul_txB22_22 Y₀ R J hNS hST hnd
  have hRJ : R1 * J1ᵀ + R2 * J2ᵀ = J1 * R1ᵀ + J2 * R2ᵀ := by
    dsimp only [R1, J1, R2, J2]
    rw [← txR_mul_txJ_transpose R J hST, ← txJ_mul_txR_transpose J R hST]
    exact realTranspose_mul_imagTranspose_eq hV
  have hJ1R1 : J1 * R1ᵀ = R1 * J1ᵀ - J2 * R2ᵀ + R2 * J2ᵀ := by
    calc J1 * R1ᵀ
        = (J1 * R1ᵀ + J2 * R2ᵀ) - J2 * R2ᵀ := by abel
      _ = (R1 * J1ᵀ + R2 * J2ᵀ) - J2 * R2ᵀ := by rw [← hRJ]
      _ = R1 * J1ᵀ - J2 * R2ᵀ + R2 * J2ᵀ := by abel
  have hB22J2 : J2 * B22 * J2ᵀ = Y₀ • (R2 * J2ᵀ) - J1 * B12 * J2ᵀ := by
    calc J2 * B22 * J2ᵀ
        = (J1 * B12 + J2 * B22) * J2ᵀ - J1 * B12 * J2ᵀ := by
            rw [Matrix.add_mul]
            abel
      _ = (Y₀ • R2) * J2ᵀ - J1 * B12 * J2ᵀ := by rw [hcond2]
      _ = Y₀ • (R2 * J2ᵀ) - J1 * B12 * J2ᵀ := by rw [Matrix.smul_mul]
  have hB21J1 : Y₀ • R2ᵀ - B22 * J2ᵀ = B21 * J1ᵀ := by
    have hT := congrArg Matrix.transpose hcond2
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_smul, txB22_22_transpose] at hT
    change B12ᵀ * J1ᵀ + B22 * J2ᵀ = Y₀ • R2ᵀ at hT
    calc Y₀ • R2ᵀ - B22 * J2ᵀ
        = (B12ᵀ * J1ᵀ + B22 * J2ᵀ) - B22 * J2ᵀ := by rw [hT]
      _ = B21 * J1ᵀ := by
            change (B12ᵀ * J1ᵀ + B22 * J2ᵀ) - B22 * J2ᵀ = B12ᵀ * J1ᵀ
            abel
  have hB21T : B21ᵀ = B12 := txB22_21_transpose Y₀ R J hNS hST
  calc J1 * (Y₀ • R1 - J2 * B21)ᵀ
      = Y₀ • (J1 * R1ᵀ) - J1 * B12 * J2ᵀ := by
          simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
            Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc, hB21T]
    _ = Y₀ • (R1 * J1ᵀ - J2 * R2ᵀ + R2 * J2ᵀ) - J1 * B12 * J2ᵀ := by rw [hJ1R1]
    _ = Y₀ • (R1 * J1ᵀ) - Y₀ • (J2 * R2ᵀ) + (Y₀ • (R2 * J2ᵀ) - J1 * B12 * J2ᵀ) := by
          simp only [smul_add, smul_sub]
          abel
    _ = Y₀ • (R1 * J1ᵀ) - Y₀ • (J2 * R2ᵀ) + J2 * B22 * J2ᵀ := by rw [hB22J2]
    _ = Y₀ • (R1 * J1ᵀ) - J2 * (Y₀ • R2ᵀ - B22 * J2ᵀ) := by
          simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
          abel
    _ = Y₀ • (R1 * J1ᵀ) - J2 * (B21 * J1ᵀ) := by rw [hB21J1]
    _ = (Y₀ • R1 - J2 * B21) * J1ᵀ := by
          simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Top-left symmetric block `B22,11` of the transmitter-side output-port susceptance matrix,
obtained as the unique symmetric solution to `J₁ * B22,11 = Y₀ • R₁ - J₂ * B22,21`. -/
noncomputable def txB22_11 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ :=
  Classical.choose (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq V_bar hNS (le_of_conjTranspose_mul_self_eq_one hV) hnd)
    (tx_symm_compat Y₀ V_bar hNS hST hV hnd))

/-- Symmetry of the top-left block `txB22_11`. -/
@[simp]
theorem txB22_11_isSymm {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    (txB22_11 Y₀ V_bar hNS hST hV hnd).IsSymm := by
  exact (Classical.choose_spec (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq V_bar hNS (le_of_conjTranspose_mul_self_eq_one hV) hnd)
    (tx_symm_compat Y₀ V_bar hNS hST hV hnd))).1.1

/-- Linear equation `J₁ * txB22_11 = Y₀ • R₁ - J₂ * B22,21` satisfied by `txB22_11`. -/
@[simp]
theorem txJ1_mul_txB22_11 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txJ1 (imagTranspose V_bar) hST * txB22_11 Y₀ V_bar hNS hST hV hnd =
      Y₀ • txR1 (realTranspose V_bar) hST -
        txJ2 (imagTranspose V_bar) hST *
          txB22_21 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST := by
  exact (Classical.choose_spec (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq V_bar hNS (le_of_conjTranspose_mul_self_eq_one hV) hnd)
    (tx_symm_compat Y₀ V_bar hNS hST hV hnd))).1.2

/-- Uniqueness of `txB22_11`: any symmetric matrix `X` solving `J₁ * X = Y₀ • R₁ - J₂ * B22,21`
equals `txB22_11`. -/
theorem txB22_11_unique {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST)
    {X : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ}
    (hX : X.IsSymm)
    (hJX : txJ1 (imagTranspose V_bar) hST * X =
      Y₀ • txR1 (realTranspose V_bar) hST -
        txJ2 (imagTranspose V_bar) hST *
          txB22_21 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST) :
    X = txB22_11 Y₀ V_bar hNS hST hV hnd := by
  exact (Classical.choose_spec (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq V_bar hNS (le_of_conjTranspose_mul_self_eq_one hV) hnd)
    (tx_symm_compat Y₀ V_bar hNS hST hV hnd))).2 X ⟨hX, hJX⟩

/-- Explicit SVD closed-form formula: for any block SVD
`hSVD : Matrix.IsBlockSVD eRow eCol (txJ1 (imagTranspose V_bar) hST) U_J σ_J V_J` with empty right
kernel (`IsEmpty n₂`), `txB22_11` equals
`V_{J,1} * Σ_J⁻¹ * U_{J,1}ᵀ * (Y₀ • R₁ - J₂ * B_{22,21})`. -/
theorem txB22_11_eq_svd {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST)
    {r m₂ n₂ : Type*} [Fintype r] [DecidableEq r] [IsEmpty n₂]
    {eRow : r ⊕ m₂ ≃ Fin N_S} {eCol : r ⊕ n₂ ≃ Fin (N_S - 1)}
    {U_J : Matrix (Fin N_S) (Fin N_S) ℝ} {σ_J : r → ℝ}
    {V_J : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ}
    (hSVD : Matrix.IsBlockSVD eRow eCol (txJ1 (imagTranspose V_bar) hST) U_J σ_J V_J) :
    txB22_11 Y₀ V_bar hNS hST hV hnd =
      Matrix.colBlockLeft eCol V_J * Matrix.diagonal σ_J⁻¹ * (Matrix.colBlockLeft eRow U_J)ᵀ *
        (Y₀ • txR1 (realTranspose V_bar) hST -
          txJ2 (imagTranspose V_bar) hST *
            txB22_21 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST) := by
  exact hSVD.eq_of_isSymm_mul_eq_of_isEmpty
    (txB22_11_isSymm Y₀ V_bar hNS hST hV hnd)
    (txJ1_mul_txB22_11 Y₀ V_bar hNS hST hV hnd)

/-- Assembled `N_T × N_T` output-port susceptance block `B22` of the stem-connected
transmitter-side MiLAC. -/
noncomputable def txB22 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    Matrix (Fin N_T) (Fin N_T) ℝ :=
  let R := realTranspose V_bar
  let J := imagTranspose V_bar
  (Matrix.fromBlocks
    (txB22_11 Y₀ V_bar hNS hST hV hnd)
    (txB22_12 Y₀ R J hNS hST)
    (txB22_21 Y₀ R J hNS hST)
    (txB22_22 Y₀ R J hNS hST)).reindex (txPortEquiv hST) (txPortEquiv hST)

/-- Definitional block-matrix formula for `txB22`. -/
theorem txB22_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB22 Y₀ V_bar hNS hST hV hnd =
      (Matrix.fromBlocks
        (txB22_11 Y₀ V_bar hNS hST hV hnd)
        (txB22_12 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST)
        (txB22_21 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST)
        (txB22_22 Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST)).reindex
        (txPortEquiv hST) (txPortEquiv hST) := by
  rfl

/-- Symmetry of the output-port susceptance block `txB22`. -/
theorem txB22_isSymm {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    (txB22 Y₀ V_bar hNS hST hV hnd).IsSymm := by
  rw [txB22_def]
  refine Matrix.IsSymm.reindex ?_ (txPortEquiv hST)
  exact Matrix.isSymm_fromBlocks_iff.mpr ⟨txB22_11_isSymm Y₀ V_bar hNS hST hV hnd, rfl,
    Matrix.transpose_transpose _,
    (txB22_22_isDiag Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST).isSymm⟩

/-- Graph compatibility of `txB22` with the canonical transmitter-side stem graph
(`txB22 ∈ B22SusceptanceSubmodule N_S N_T`). -/
theorem txB22_mem_B22SusceptanceSubmodule {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB22 Y₀ V_bar hNS hST hV hnd ∈ B22SusceptanceSubmodule N_S N_T := by
  rw [txB22_def]
  exact reindex_fromBlocks_mem_B22SusceptanceSubmodule hST _ _ _ _
    (txB22_22_isDiag Y₀ (realTranspose V_bar) (imagTranspose V_bar) hNS hST)

/-- Verification of the output-port linear equation `J * txB22 = Y₀ • R`. -/
theorem txJ_mul_txB22 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    imagTranspose V_bar * txB22 Y₀ V_bar hNS hST hV hnd = Y₀ • realTranspose V_bar := by
  let R := realTranspose V_bar
  let J := imagTranspose V_bar
  let e := txPortEquiv hST
  have hcond1 : txJ1 J hST * txB22_11 Y₀ V_bar hNS hST hV hnd +
      txJ2 J hST * txB22_21 Y₀ R J hNS hST = Y₀ • txR1 R hST := by
    rw [txJ1_mul_txB22_11]
    abel
  have hcond2 : txJ1 J hST * txB22_12 Y₀ R J hNS hST +
      txJ2 J hST * txB22_22 Y₀ R J hNS hST = Y₀ • txR2 R hST :=
    txJ1_mul_txB22_12_add_txJ2_mul_txB22_22 Y₀ R J hNS hST hnd
  ext s j
  obtain ⟨u, rfl⟩ := e.surjective j
  simp only [txB22_def, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp e (fun l ↦ J s l * Matrix.fromBlocks (txB22_11 Y₀ V_bar hNS hST hV hnd)
    (txB22_12 Y₀ R J hNS hST) (txB22_21 Y₀ R J hNS hST) (txB22_22 Y₀ R J hNS hST)
    (e.symm l) (e.symm (e u))), Fintype.sum_sum_type]
  rcases u with a | b
  · have hsa := congrFun (congrFun hcond1 s) a
    dsimp only [R, J] at hsa ⊢
    simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      txJ1_apply, txJ2_apply, txR1_apply, realTranspose_apply] using hsa
  · have hsb := congrFun (congrFun hcond2 s) b
    dsimp only [R, J] at hsb ⊢
    simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      txJ1_apply, txJ2_apply, txR2_apply, realTranspose_apply] using hsb

end TxBlockB22

/-! ### 4. Section V-C & V-D Full Construction, Optimality Check & General Realization -/

section TxFullConstruction

/-- Cross-port susceptance block `B12 = -Y₀ • J - R * B22` of the stem-connected transmitter-side
MiLAC. -/
noncomputable def txB12 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    Matrix (Fin N_S) (Fin N_T) ℝ :=
  -(Y₀ • imagTranspose V_bar) - realTranspose V_bar * txB22 Y₀ V_bar hNS hST hV hnd

/-- Definitional formula for `txB12`. -/
theorem txB12_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB12 Y₀ V_bar hNS hST hV hnd =
      -(Y₀ • imagTranspose V_bar) - realTranspose V_bar * txB22 Y₀ V_bar hNS hST hV hnd := by
  rfl

/-- Cross-port susceptance block `B21 = B12ᵀ` of the stem-connected transmitter-side MiLAC. -/
noncomputable def txB21 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    Matrix (Fin N_T) (Fin N_S) ℝ :=
  (txB12 Y₀ V_bar hNS hST hV hnd)ᵀ

/-- Definitional formula for `txB21`. -/
theorem txB21_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB21 Y₀ V_bar hNS hST hV hnd = (txB12 Y₀ V_bar hNS hST hV hnd)ᵀ := by
  rfl

/-- Input-port susceptance block `B11 = -R * B21` of the stem-connected transmitter-side
MiLAC. -/
noncomputable def txB11 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    Matrix (Fin N_S) (Fin N_S) ℝ :=
  -(realTranspose V_bar * txB21 Y₀ V_bar hNS hST hV hnd)

/-- Definitional formula for `txB11`. -/
theorem txB11_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB11 Y₀ V_bar hNS hST hV hnd = -(realTranspose V_bar * txB21 Y₀ V_bar hNS hST hV hnd) := by
  rfl

/-- Complete `(N_S + N_T) × (N_S + N_T)` susceptance matrix `B` produced by the closed-form
transmitter-side stem-connected optimization algorithm. -/
noncomputable def txStemSusceptance {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ :=
  Matrix.fromBlocks
    (txB11 Y₀ V_bar hNS hST hV hnd)
    (txB12 Y₀ V_bar hNS hST hV hnd)
    (txB21 Y₀ V_bar hNS hST hV hnd)
    (txB22 Y₀ V_bar hNS hST hV hnd)

/-- Definitional block-matrix formula for `txStemSusceptance`. -/
theorem txStemSusceptance_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txStemSusceptance Y₀ V_bar hNS hST hV hnd =
      Matrix.fromBlocks
        (txB11 Y₀ V_bar hNS hST hV hnd)
        (txB12 Y₀ V_bar hNS hST hV hnd)
        (txB21 Y₀ V_bar hNS hST hV hnd)
        (txB22 Y₀ V_bar hNS hST hV hnd) := by
  rfl

/-- Optimality check (i): the constructed input-port susceptance block `txB11` is symmetric
(`B11ᵀ = B11`). -/
theorem txB11_isSymm {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    (txB11 Y₀ V_bar hNS hST hV hnd).IsSymm := by
  let R := realTranspose V_bar
  let J := imagTranspose V_bar
  let B22 := txB22 Y₀ V_bar hNS hST hV hnd
  have hB22T : B22ᵀ = B22 := (txB22_isSymm Y₀ V_bar hNS hST hV hnd).eq
  have hRJ : R * Jᵀ = J * Rᵀ := realTranspose_mul_imagTranspose_eq hV
  rw [Matrix.IsSymm, txB11_def, txB21_def, txB12_def]
  change (-(R * (-(Y₀ • J) - R * B22)ᵀ))ᵀ = -(R * (-(Y₀ • J) - R * B22)ᵀ)
  calc (-(R * (-(Y₀ • J) - R * B22)ᵀ))ᵀ
      = (-(Y₀ • J) - R * B22) * (-Rᵀ) := by
          simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_neg]
    _ = Y₀ • (J * Rᵀ) + R * B22 * Rᵀ := by
          simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul]
          abel
    _ = Y₀ • (R * Jᵀ) + R * B22ᵀ * Rᵀ := by rw [hRJ, hB22T]
    _ = -(R * (-(Y₀ • J) - R * B22)ᵀ) := by
          simp only [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul,
            Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul,
            Matrix.mul_assoc]
          abel

/-- Optimality check (ii): the constructed cross-port block `txB21` satisfies
`J * B21 = -(Y₀ • 1)`. -/
theorem txJ_mul_txB21 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    imagTranspose V_bar * txB21 Y₀ V_bar hNS hST hV hnd = -(Y₀ • 1) := by
  let R := realTranspose V_bar
  let J := imagTranspose V_bar
  let B22 := txB22 Y₀ V_bar hNS hST hV hnd
  have hB22T : B22ᵀ = B22 := (txB22_isSymm Y₀ V_bar hNS hST hV hnd).eq
  have hJB22 : J * B22 = Y₀ • R := txJ_mul_txB22 Y₀ V_bar hNS hST hV hnd
  have hRRJJ : R * Rᵀ + J * Jᵀ = 1 := realTranspose_sq_add_imagTranspose_sq hV
  rw [txB21_def, txB12_def]
  change J * (-(Y₀ • J) - R * B22)ᵀ = -(Y₀ • 1)
  calc J * (-(Y₀ • J) - R * B22)ᵀ
      = -(Y₀ • (J * Jᵀ)) - J * B22ᵀ * Rᵀ := by
          simp only [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul,
            Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul,
            Matrix.mul_assoc]
    _ = -(Y₀ • (J * Jᵀ)) - (J * B22) * Rᵀ := by rw [hB22T]
    _ = -(Y₀ • (J * Jᵀ)) - Y₀ • (R * Rᵀ) := by rw [hJB22, Matrix.smul_mul]
    _ = -(Y₀ • (R * Rᵀ + J * Jᵀ)) := by
          rw [smul_add]
          abel
    _ = -(Y₀ • 1) := by rw [hRRJJ]

/-- Verification of the input-port block equation `B11 + R * B21 = 0`. -/
theorem txB11_add_txR_mul_txB21 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB11 Y₀ V_bar hNS hST hV hnd +
      realTranspose V_bar * txB21 Y₀ V_bar hNS hST hV hnd = 0 := by
  rw [txB11_def]
  exact neg_add_cancel _

/-- Verification of the cross-port block equation `B12 + R * B22 = -(Y₀ • J)`. -/
theorem txB12_add_txR_mul_txB22 {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    txB12 Y₀ V_bar hNS hST hV hnd +
      realTranspose V_bar * txB22 Y₀ V_bar hNS hST hV hnd = -(Y₀ • imagTranspose V_bar) := by
  rw [txB12_def]
  exact sub_add_cancel _ _

/-- The constructed susceptance matrix `txStemSusceptance` is lossless, reciprocal, and
compatible with `canonicalTxStemGraph N_S N_T`. -/
theorem isLosslessReciprocalSusceptance_txStemSusceptance {N_S N_T : ℕ} (Y₀ : ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    IsLosslessReciprocalSusceptance (canonicalTxStemGraph N_S N_T)
      (txStemSusceptance Y₀ V_bar hNS hST hV hnd) := by
  rw [txStemSusceptance_def,
    fromBlocks_isLosslessReciprocalSusceptance_canonicalTxStemGraph_iff]
  exact ⟨txB11_isSymm Y₀ V_bar hNS hST hV hnd, rfl,
    txB22_isSymm Y₀ V_bar hNS hST hV hnd,
    txB22_mem_B22SusceptanceSubmodule Y₀ V_bar hNS hST hV hnd⟩

/-- The scattering matrix of `txStemSusceptance` realizes the target semi-unitary precoding
matrix `V_bar` on the first `N_S` columns whenever `Y₀ ≠ 0`. -/
theorem scatteringOfSusceptance_txStemSusceptance {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hST : N_S - 1 ≤ N_T)
    (hV : V_barᴴ * V_bar = 1) (hnd : TxNonDegenerate V_bar hNS hST) :
    scatteringOfSusceptance Y₀ (txStemSusceptance Y₀ V_bar hNS hST hV hnd) *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 V_bar := by
  rw [txStemSusceptance_def, tx_scattering_eq_iff_blocks hY₀
    (txB11 Y₀ V_bar hNS hST hV hnd) (txB12 Y₀ V_bar hNS hST hV hnd)
    (txB21 Y₀ V_bar hNS hST hV hnd) (txB22 Y₀ V_bar hNS hST hV hnd)
    (txB11_isSymm Y₀ V_bar hNS hST hV hnd) rfl
    (txB22_isSymm Y₀ V_bar hNS hST hV hnd) V_bar]
  exact ⟨txJ_mul_txB21 Y₀ V_bar hNS hST hV hnd,
    txJ_mul_txB22 Y₀ V_bar hNS hST hV hnd,
    txB11_add_txR_mul_txB21 Y₀ V_bar hNS hST hV hnd,
    txB12_add_txR_mul_txB22 Y₀ V_bar hNS hST hV hnd⟩

/-- General stem-connected transmitter-side realization: for any center graph `G` whose central
vertices consist of all `N_S` input ports together with an arbitrary `(N_S - 1)`-element subset
`S_out` of output ports, and any semi-unitary matrix `V_bar` satisfying
`TxNonDegenerateOn S_out V_bar`, there exists a lossless reciprocal susceptance matrix `B`
compatible with `G` realizing `V_bar` (`RealizesTxPrecoding Y₀ G V_bar`). -/
theorem exists_txStemSusceptance_of_isTxStemGraph
    {N_S N_T : ℕ} (hNS : 1 ≤ N_S) {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {G : SimpleGraph (Fin N_S ⊕ Fin N_T)} {S_out : Finset (Fin N_T)}
    (hcard : S_out.card = N_S - 1)
    (hG : IsCenterGraphWith G (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr))
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hV : V_barᴴ * V_bar = 1)
    (hnd : TxNonDegenerateOn S_out V_bar) :
    RealizesTxPrecoding Y₀ G V_bar := by
  let S₀ : Finset (Fin N_T) := Finset.univ.filter (fun j : Fin N_T ↦ j.1 < N_S - 1)
  have hST : N_S - 1 ≤ N_T := by
    simpa [hcard, Fintype.card_fin] using Finset.card_le_univ S_out
  obtain ⟨e, he⟩ := permOfFinsetCardEq S₀ S_out ((card_filter_fin_lt hST).trans hcard.symm)
  have himg : S₀.image e = S_out := by
    ext k
    simp only [Finset.mem_image]
    refine ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (he j).mpr hj, fun hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩⟩
    rw [← he (e.symm k), e.apply_symm_apply]
    exact hk
  let V_bar' : Matrix (Fin N_T) (Fin N_S) ℂ := V_bar.submatrix e id
  have hV' : V_bar'ᴴ * V_bar' = 1 := by
    ext s t
    have hst := congrFun (congrFun hV s) t
    simp only [V_bar', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq]
    rw [Equiv.sum_comp e (fun j ↦ star (V_bar j s) * V_bar j t)]
    simpa [Matrix.mul_apply] using hst
  have hnd' : TxNonDegenerate V_bar' hNS hST := by
    rw [← txNonDegenerateOn_canonical_iff V_bar' hNS hST]
    change TxNonDegenerateOn S₀ (V_bar.submatrix e id)
    rw [txNonDegenerateOn_submatrix_iff S₀ e V_bar, himg]
    exact hnd
  refine realizesTxPrecoding_of_isCenterGraphWith hG e (fun j ↦ by simpa [S₀] using he j) ?_
  exact ⟨txStemSusceptance Y₀ V_bar' hNS hST hV' hnd',
    isLosslessReciprocalSusceptance_txStemSusceptance Y₀ V_bar' hNS hST hV' hnd',
    scatteringOfSusceptance_txStemSusceptance hY₀ V_bar' hNS hST hV' hnd'⟩

/-- Center-graph formulation of transmitter-side stem-connected realization: for any center
graph `G` on `Fin N_S ⊕ Fin N_T` with central vertex set `S` of cardinality `2 * N_S - 1`
containing all `N_S` input ports (`∀ i : Fin N_S, Sum.inl i ∈ S`), and any semi-unitary matrix
`V_bar` satisfying `TxNonDegenerateOn` on the central output ports
`{j : Fin N_T | Sum.inr j ∈ S}`, there exists a lossless reciprocal susceptance matrix `B`
compatible with `G` realizing `V_bar` (`RealizesTxPrecoding Y₀ G V_bar`). -/
theorem exists_txStemSusceptance_of_isCenterGraphWith
    {N_S N_T : ℕ} (hNS : 1 ≤ N_S) {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {G : SimpleGraph (Fin N_S ⊕ Fin N_T)} {S : Finset (Fin N_S ⊕ Fin N_T)}
    (hcard : S.card = 2 * N_S - 1) (hinl : ∀ i : Fin N_S, Sum.inl i ∈ S)
    (hG : IsCenterGraphWith G S)
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hV : V_barᴴ * V_bar = 1)
    (hnd : TxNonDegenerateOn (Finset.univ.filter (fun j : Fin N_T ↦ Sum.inr j ∈ S)) V_bar) :
    RealizesTxPrecoding Y₀ G V_bar := by
  let S_out : Finset (Fin N_T) := Finset.univ.filter (fun j : Fin N_T ↦ Sum.inr j ∈ S)
  have hSeq : S = Finset.univ.image Sum.inl ∪ S_out.image Sum.inr := by
    ext (i | j)
    · simp [hinl i]
    · simp [S_out]
  have hdisj : Disjoint (Finset.univ.image Sum.inl : Finset (Fin N_S ⊕ Fin N_T))
      (S_out.image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp
  have hcard_union : S.card = N_S + S_out.card := by
    rw [hSeq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hcard_out : S_out.card = N_S - 1 := by omega
  exact exists_txStemSusceptance_of_isTxStemGraph hNS hY₀ hcard_out (hSeq ▸ hG) hV hnd

end TxFullConstruction

section NonVacuityWitness

/-- Explicit `3 × 2` semi-unitary precoding matrix witnessing joint satisfiability of the
transmitter-side stem-connected non-degeneracy and semi-unitarity hypotheses for `N_S = 2`,
`N_T = 3`. -/
noncomputable def txWitnessVBar : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![⟨1 / 2, 1 / 2⟩, 0],
              ![⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩],
              ![⟨0, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩]]

/-- Definitional formula for the `3 × 2` witness precoder `txWitnessVBar`. -/
theorem txWitnessVBar_def :
    txWitnessVBar =
      Matrix.of ![![⟨1 / 2, 1 / 2⟩, 0],
                  ![⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩],
                  ![⟨0, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩]] := by
  rfl

/-- Entrywise evaluation of `txWitnessVBar`. -/
theorem txWitnessVBar_apply (i : Fin 3) (j : Fin 2) :
    txWitnessVBar i j =
      ![![⟨1 / 2, 1 / 2⟩, 0],
        ![⟨1 / 2, 0⟩, ⟨-1 / 2, 1 / 2⟩],
        ![⟨0, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩]] i j := by
  rfl

/-- Semi-unitarity `txWitnessVBarᴴ * txWitnessVBar = 1` of the `3 × 2` witness precoder. -/
theorem txWitnessVBar_conjTranspose_mul_self :
    txWitnessVBarᴴ * txWitnessVBar = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [txWitnessVBar, Complex.ext_iff] <;>
    norm_num

/-- Non-degeneracy `TxNonDegenerate txWitnessVBar` of the `3 × 2` witness precoder. -/
theorem txWitnessVBar_nonDegenerate :
    TxNonDegenerate txWitnessVBar (by decide) (by decide) := by
  have h12 : 1 ≤ 2 := by decide
  have h13 : 2 - 1 ≤ 3 := by decide
  change ∀ i : Fin (3 - (2 - 1)), IsUnit (txAugJ (imagTranspose txWitnessVBar) h12 h13 i).det
  have hs0 : (0 : Fin 2) = txStreamEquiv h12 (Sum.inl 0) := by rfl
  have hs1 : (1 : Fin 2) = txStreamEquiv h12 (Sum.inr 0) := by rfl
  have hp0 : txPortEquiv h13 (Sum.inl 0) = 0 := Fin.ext (txPortEquiv_inl_val h13 0)
  have hp1 : txPortEquiv h13 (Sum.inr 0) = 1 := Fin.ext (txPortEquiv_inr_val h13 0)
  have hp2 : txPortEquiv h13 (Sum.inr 1) = 2 := Fin.ext (txPortEquiv_inr_val h13 1)
  intro i
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two, hs0, hs1]
  fin_cases i
  · dsimp
    rw [txAugJ_apply_inl, txAugJ_apply_inr, txAugJ_apply_inr, txAugJ_apply_inl,
      txJ1_apply, txJ2_apply, txJ2_apply, txJ1_apply, hp0, hp1, ← hs0, ← hs1]
    simp [txWitnessVBar]
  · dsimp
    rw [txAugJ_apply_inl, txAugJ_apply_inr, txAugJ_apply_inr, txAugJ_apply_inl,
      txJ1_apply, txJ2_apply, txJ2_apply, txJ1_apply, hp0, hp2, ← hs0, ← hs1]
    simp [txWitnessVBar]

/-- Non-vacuity witness for `exists_txStemSusceptance_of_isTxStemGraph` on a `2 × 3`
stem-connected MiLAC (`Q = 3`). -/
theorem exists_txStemSusceptance_witness :
    RealizesTxPrecoding 1 (canonicalTxStemGraph 2 3) txWitnessVBar := by
  exact ⟨txStemSusceptance 1 txWitnessVBar (by decide) (by decide)
      txWitnessVBar_conjTranspose_mul_self txWitnessVBar_nonDegenerate,
    isLosslessReciprocalSusceptance_txStemSusceptance 1 txWitnessVBar (by decide) (by decide)
      txWitnessVBar_conjTranspose_mul_self txWitnessVBar_nonDegenerate,
    scatteringOfSusceptance_txStemSusceptance one_ne_zero txWitnessVBar (by decide) (by decide)
      txWitnessVBar_conjTranspose_mul_self txWitnessVBar_nonDegenerate⟩

end NonVacuityWitness

end Papers.arxiv_2506_15052

end
