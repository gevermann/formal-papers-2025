module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03940.Defs

import Mathlib.Data.Matrix.Basic

/-!
# Errata and Corrected Forms of Lemma 3.1 (`arXiv:2511.03940`)

In Lemma 3.1 (`\ref{lemunitary}`) of Jifeng Chu, Kang Lyu, and Chuan-Fu Yang, *Weak separability
and partial Fermi isospectrality of discrete periodic Schrödinger operators* (`arXiv:2511.03940v1`),
it is stated without restricting `z = (z_1, ..., z_d)` to the unit torus `|z_j| = 1` (or even
`z_j ≠ 0`) that the rescaled Floquet matrix `D̃_V(z)` is unitarily equivalent to `A_z + B_V`.

Off the unit torus (`∃ j, ‖z_j‖ ≠ 1`), `D̃_V(z)` is generally *not* unitarily equivalent to
`A_z + B_V`, although for all `z_j ≠ 0` the two matrices remain similar via the invertible discrete
Floquet transform `P_z` and therefore share the same characteristic polynomial.

## Main Results

1. `frobeniusNormSq_unitary_conj`: invariance of squared Frobenius norm under unitary conjugation.
2. `not_unitarily_equivalent_rescaledFloquetMatrix_off_unit_torus` and
   `not_unitarily_equivalent_rescaledFloquetMatrix_explicit`: explicit `1`-dimensional period-`2`
   counterexample (`d = 1`, `q = (2)`, `V = 0`, `z = (2)`) where `D̃_0(2)` has squared Frobenius
   norm `425 / 16` whereas `A_2 + B_0 = diag(5/2, -5/2)` has squared Frobenius norm `25 / 2`.
3. `lemunitary_unitary_on_torus` and `lemunitary_similar_and_det_on_nonzero`: the sharp corrected
   unitary and similarity/determinant forms of Lemma 3.1.
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix

/-! ### 1. Squared Frobenius Norm and Unitary Invariance -/

/-- Squared Frobenius norm `∑ i, ∑ j, Complex.normSq (M i j)` of a complex matrix. -/
noncomputable def frobeniusNormSq {n : Type*} [Fintype n] (M : Matrix n n ℂ) : ℝ :=
  ∑ i : n, ∑ j : n, Complex.normSq (M i j)

lemma frobeniusNormSq_def {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    frobeniusNormSq M = ∑ i : n, ∑ j : n, Complex.normSq (M i j) := by
  unfold frobeniusNormSq; rfl

lemma frobeniusNormSq_eq_re_trace_conjTranspose_mul {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    frobeniusNormSq M = (Matrix.trace (Mᴴ * M)).re := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Squared Frobenius norm is invariant under unitary conjugation `Uᴴ * M * U`. -/
theorem frobeniusNormSq_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    frobeniusNormSq ((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) = frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, frobeniusNormSq_eq_re_trace_conjTranspose_mul]
  congr 1
  have hu : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self U
  calc
    Matrix.trace (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ))ᴴ *
        ((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)))
      = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (Mᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * M) *
          (U : Matrix n n ℂ)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (Mᴴ * M) * (U : Matrix n n ℂ)) := by
          rw [hu, Matrix.mul_one]
    _ = Matrix.trace (((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * (Mᴴ * M)) := by
          rw [Matrix.trace_mul_cycle]
    _ = Matrix.trace (Mᴴ * M) := by
          rw [hu, Matrix.one_mul]

/-! ### 2. Explicit Counterexample Off the Unit Torus (`d = 1`, `q = (2)`, `V = 0`, `z = (2)`) -/

private def cexPeriod : Fin 1 → ℕ := ![2]

private lemma cexPeriod_pos : ∀ j : Fin 1, 0 < cexPeriod j := by
  intro j; fin_cases j; decide

private def cexVec : Fin 1 → ℂ := ![2]

private lemma cexVec_ne_zero : ∀ j : Fin 1, cexVec j ≠ 0 := by
  intro j; fin_cases j; simp [cexVec]

private lemma cexVec_norm_ne_one : ‖cexVec 0‖ ≠ 1 := by
  simp [cexVec]

private def cexIdx0 : FundDom cexPeriod := fun j ↦ ⟨0, cexPeriod_pos j⟩

private def cexIdx1 : FundDom cexPeriod := fun j ↦ ⟨1, by fin_cases j; decide⟩

private lemma cexIdx0_ne_cexIdx1 : cexIdx0 ≠ cexIdx1 := by
  intro h
  have h0 : (cexIdx0 0 : ℕ) = (cexIdx1 0 : ℕ) := congrArg (fun f : FundDom cexPeriod ↦ (f 0 : ℕ)) h
  simp [cexIdx0, cexIdx1] at h0

private lemma cexFundDom_cases (n : FundDom cexPeriod) : n = cexIdx0 ∨ n = cexIdx1 := by
  have hlt : (n 0 : ℕ) < 2 := (n 0).isLt
  by_cases h0 : (n 0 : ℕ) = 0
  · left; ext j; rw [Fin.fin_one_eq_zero j]; exact h0
  · right; ext j; rw [Fin.fin_one_eq_zero j]; change (n 0 : ℕ) = 1; omega

private lemma sum_cexFundDom {α : Type*} [AddCommMonoid α] (f : FundDom cexPeriod → α) :
    (∑ n : FundDom cexPeriod, f n) = f cexIdx0 + f cexIdx1 := by
  have huniv : (Finset.univ : Finset (FundDom cexPeriod)) = {cexIdx0, cexIdx1} := by
    ext n; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact cexFundDom_cases n
  rw [huniv, Finset.sum_pair cexIdx0_ne_cexIdx1]

private lemma cexShiftFwd_idx0 : fundDomShiftFwd cexPeriod_pos 0 cexIdx0 = cexIdx1 := by
  ext j; rw [Fin.fin_one_eq_zero j, fundDomShiftFwd_apply_self]
  dsimp [cexIdx0, cexIdx1, cexPeriod]

private lemma cexShiftBwd_idx0 : fundDomShiftBwd cexPeriod_pos 0 cexIdx0 = cexIdx1 := by
  ext j; rw [Fin.fin_one_eq_zero j, fundDomShiftBwd_apply_self]
  dsimp [cexIdx0, cexIdx1, cexPeriod]

private lemma cexShiftFwd_idx1 : fundDomShiftFwd cexPeriod_pos 0 cexIdx1 = cexIdx0 := by
  ext j; rw [Fin.fin_one_eq_zero j, fundDomShiftFwd_apply_self]
  dsimp [cexIdx0, cexIdx1, cexPeriod]

private lemma cexShiftBwd_idx1 : fundDomShiftBwd cexPeriod_pos 0 cexIdx1 = cexIdx0 := by
  ext j; rw [Fin.fin_one_eq_zero j, fundDomShiftBwd_apply_self]
  dsimp [cexIdx0, cexIdx1, cexPeriod]

private lemma rescaledFloquet_cex_00 :
    rescaledFloquetMatrix cexPeriod_pos 0 cexVec cexIdx0 cexIdx0 = 0 := by
  rw [rescaledFloquetMatrix_def, floquetMatrix_apply, Fin.sum_univ_one]
  simp [cexShiftFwd_idx0, cexShiftBwd_idx0, cexIdx0_ne_cexIdx1]

private lemma rescaledFloquet_cex_01 :
    rescaledFloquetMatrix cexPeriod_pos 0 cexVec cexIdx0 cexIdx1 = 5 / 4 := by
  rw [rescaledFloquetMatrix_def, floquetMatrix_apply, Fin.sum_univ_one,
    cexShiftFwd_idx0, cexShiftBwd_idx0,
    ite_eq_right_iff.mpr (fun h ↦ absurd h cexIdx0_ne_cexIdx1),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp [cexIdx0, cexPeriod, cexVec]
  norm_num

private lemma rescaledFloquet_cex_10 :
    rescaledFloquetMatrix cexPeriod_pos 0 cexVec cexIdx1 cexIdx0 = 5 := by
  rw [rescaledFloquetMatrix_def, floquetMatrix_apply, Fin.sum_univ_one,
    cexShiftFwd_idx1, cexShiftBwd_idx1,
    ite_eq_right_iff.mpr (fun h ↦ absurd h cexIdx0_ne_cexIdx1.symm),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp [cexIdx1, cexPeriod, cexVec]
  norm_num

private lemma rescaledFloquet_cex_11 :
    rescaledFloquetMatrix cexPeriod_pos 0 cexVec cexIdx1 cexIdx1 = 0 := by
  rw [rescaledFloquetMatrix_def, floquetMatrix_apply, Fin.sum_univ_one]
  simp [cexShiftFwd_idx1, cexShiftBwd_idx1, cexIdx0_ne_cexIdx1.symm]

private lemma rho_cex_one : rho cexPeriod 0 1 = -1 := by
  rw [rho_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((cexPeriod 0 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    simp only [cexPeriod, Matrix.cons_val_zero, Int.cast_one, Nat.cast_ofNat]
    ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma fourierPotential_cex_zero (n n' : FundDom cexPeriod) :
    fourierPotentialMatrix cexPeriod 0 n n' = 0 := by
  simp [fourierPotentialMatrix_apply, dftCoeff_def]

private lemma diagLaplacian_add_fourier_cex_00 :
    (diagLaplacianMatrix cexPeriod cexVec + fourierPotentialMatrix cexPeriod 0)
      cexIdx0 cexIdx0 = 5 / 2 := by
  simp only [Matrix.add_apply, diagLaplacianMatrix_apply, ↓reduceIte, Fin.sum_univ_one,
    fourierPotential_cex_zero, add_zero, cexIdx0, cexVec, Matrix.cons_val_zero]
  norm_num

private lemma diagLaplacian_add_fourier_cex_01 :
    (diagLaplacianMatrix cexPeriod cexVec + fourierPotentialMatrix cexPeriod 0)
      cexIdx0 cexIdx1 = 0 := by
  simp [Matrix.add_apply, diagLaplacianMatrix_apply, cexIdx0_ne_cexIdx1, fourierPotential_cex_zero]

private lemma diagLaplacian_add_fourier_cex_10 :
    (diagLaplacianMatrix cexPeriod cexVec + fourierPotentialMatrix cexPeriod 0)
      cexIdx1 cexIdx0 = 0 := by
  simp [Matrix.add_apply, diagLaplacianMatrix_apply, cexIdx0_ne_cexIdx1.symm,
    fourierPotential_cex_zero]

private lemma diagLaplacian_add_fourier_cex_11 :
    (diagLaplacianMatrix cexPeriod cexVec + fourierPotentialMatrix cexPeriod 0)
      cexIdx1 cexIdx1 = -(5 / 2) := by
  simp only [Matrix.add_apply, diagLaplacianMatrix_apply, ↓reduceIte, Fin.sum_univ_one,
    fourierPotential_cex_zero, add_zero, cexIdx1, Nat.cast_one, rho_cex_one, cexVec,
    Matrix.cons_val_zero]
  norm_num

private lemma frobeniusNormSq_rescaledFloquet_cex :
    frobeniusNormSq (rescaledFloquetMatrix cexPeriod_pos 0 cexVec) = 425 / 16 := by
  rw [frobeniusNormSq_def]
  simp_rw [sum_cexFundDom]
  rw [rescaledFloquet_cex_00, rescaledFloquet_cex_01, rescaledFloquet_cex_10,
    rescaledFloquet_cex_11]
  norm_num

private lemma frobeniusNormSq_diagLaplacian_add_fourier_cex :
    frobeniusNormSq (diagLaplacianMatrix cexPeriod cexVec + fourierPotentialMatrix cexPeriod 0) =
      25 / 2 := by
  rw [frobeniusNormSq_def]
  simp_rw [sum_cexFundDom]
  rw [diagLaplacian_add_fourier_cex_00, diagLaplacian_add_fourier_cex_01,
    diagLaplacian_add_fourier_cex_10, diagLaplacian_add_fourier_cex_11]
  norm_num

/-- Counterexample to unrestricted unitary equivalence in Lemma 3.1 (`\ref{lemunitary}`):
for `d = 1`, `q = (2)`, `V = 0`, and `z = (2)` (with `z_0 ≠ 0` and `‖z_0‖ = 2 ≠ 1`), the
matrices `D̃_V(z)` and `A_z + B_V` have distinct squared Frobenius norms (`425/16 ≠ 25/2`), hence
are not unitarily equivalent. -/
theorem not_unitarily_equivalent_rescaledFloquetMatrix_off_unit_torus :
    ∃ (q : Fin 1 → ℕ) (hq : ∀ j, 0 < q j) (V : (Fin 1 → ℤ) → ℂ) (z : Fin 1 → ℂ),
      IsLatticePeriodic q V ∧ (∀ j, z j ≠ 0) ∧
      ¬ ∃ U : Matrix.unitaryGroup (FundDom q) ℂ,
        (U : Matrix (FundDom q) (FundDom q) ℂ)ᴴ * rescaledFloquetMatrix hq V z *
          (U : Matrix (FundDom q) (FundDom q) ℂ) =
          diagLaplacianMatrix q z + fourierPotentialMatrix q V := by
  refine ⟨cexPeriod, cexPeriod_pos, 0, cexVec,
    isLatticePeriodic_const cexPeriod 0, cexVec_ne_zero, ?_⟩
  rintro ⟨U, hU⟩
  have hnorm := congrArg frobeniusNormSq hU
  rw [frobeniusNormSq_unitary_conj, frobeniusNormSq_rescaledFloquet_cex,
    frobeniusNormSq_diagLaplacian_add_fourier_cex] at hnorm
  norm_num at hnorm

/-- Explicit version of `not_unitarily_equivalent_rescaledFloquetMatrix_off_unit_torus` recording
that `‖z 0‖ ≠ 1`. -/
theorem not_unitarily_equivalent_rescaledFloquetMatrix_explicit :
    ∃ (q : Fin 1 → ℕ) (hq : ∀ j, 0 < q j) (V : (Fin 1 → ℤ) → ℂ) (z : Fin 1 → ℂ),
      IsLatticePeriodic q V ∧ (∀ j, z j ≠ 0) ∧ ‖z 0‖ ≠ 1 ∧
      ¬ ∃ U : Matrix.unitaryGroup (FundDom q) ℂ,
        (U : Matrix (FundDom q) (FundDom q) ℂ)ᴴ * rescaledFloquetMatrix hq V z *
          (U : Matrix (FundDom q) (FundDom q) ℂ) =
          diagLaplacianMatrix q z + fourierPotentialMatrix q V := by
  refine ⟨cexPeriod, cexPeriod_pos, 0, cexVec, isLatticePeriodic_const cexPeriod 0,
    cexVec_ne_zero, cexVec_norm_ne_one, ?_⟩
  rintro ⟨U, hU⟩
  have hnorm := congrArg frobeniusNormSq hU
  rw [frobeniusNormSq_unitary_conj, frobeniusNormSq_rescaledFloquet_cex,
    frobeniusNormSq_diagLaplacian_add_fourier_cex] at hnorm
  norm_num at hnorm

/-! ### 3. Sharp Corrected Forms of Lemma 3.1 (`\ref{lemunitary}`) -/

/-- Corrected Lemma 3.1 (`\ref{lemunitary}`), unitary form: on the unit torus `‖z_j‖ = 1`,
`D̃_V(z)` is unitarily equivalent to `A_z + B_V` via the discrete Floquet transform. -/
theorem lemunitary_unitary_on_torus {d : ℕ} {q : Fin d → ℕ} (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ∃ U : Matrix.unitaryGroup (FundDom q) ℂ,
      (U : Matrix (FundDom q) (FundDom q) ℂ)ᴴ * rescaledFloquetMatrix hq V z *
        (U : Matrix (FundDom q) (FundDom q) ℂ) =
        diagLaplacianMatrix q z + fourierPotentialMatrix q V :=
  ⟨floquetTransformMatrixUnitary hq hz, unitary_conj_rescaledFloquetMatrix hq V hz⟩

/-- Corrected Lemma 3.1 (`\ref{lemunitary}`), similarity and characteristic polynomial form:
for all nonzero `z_j ≠ 0`, `D̃_V(z)` is similar to `A_z + B_V` via the invertible Floquet
transform `P_z`, and `P̃_V(z, λ) = det(A_z + B_V - λ I)`. -/
theorem lemunitary_similar_and_det_on_nonzero {d : ℕ} {q : Fin d → ℕ} (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) {z : Fin d → ℂ} (hz : ∀ j, z j ≠ 0) :
    (∃ P Pinv : Matrix (FundDom q) (FundDom q) ℂ,
      Pinv * P = 1 ∧ P * Pinv = 1 ∧
      Pinv * rescaledFloquetMatrix hq V z * P =
        diagLaplacianMatrix q z + fourierPotentialMatrix q V) ∧
    ∀ lam : ℂ, rescaledBlochCharPoly hq V z lam =
      (diagLaplacianMatrix q z + fourierPotentialMatrix q V -
        lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det :=
  ⟨⟨floquetTransformMatrix q z, floquetTransformMatrixInv q z,
      floquetTransformMatrixInv_mul_self hq hz, self_mul_floquetTransformMatrixInv hq hz,
      similarity_conj_rescaledFloquetMatrix hq V hz⟩,
    rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential hq V hz⟩

end Papers.arxiv_2511_03940
