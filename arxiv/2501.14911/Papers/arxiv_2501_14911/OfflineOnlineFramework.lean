module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2501_14911.BayesianInverse
public import Papers.arxiv_2501_14911.LTIModel
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

/-!
# Offline–Online Real-Time Bayesian Inference and Goal-Oriented Prediction Framework

Formalization of the 4-phase offline–online real-time inference and prediction framework from
`4_methodology.tex`:

1. **FFT-based block-Toeplitz matvecs and Phase 1 reconstruction**: single-frequency-array forward
   and transpose matvecs via `Matrix.blockCirculantFreq` and `posDFTMatrix`, plus reconstruction
   of `p2oMatrix` and `p2qMatrix` from `N_d` (resp. `N_q`) adjoint impulse solves at the final
   observation time.
2. **Phase 2 compact Woodbury and Cholesky representation of posterior covariance**: data-space
   covariance `K = Γnoise + F * Γprior * Fᵀ`, its positive definiteness and Cholesky factorization
   `K = L * Lᵀ` via `TauCeti.cholesky`, triangular-solve equivalence, Sherman–Morrison–Woodbury
   representations with `Gᵀ := Γprior * Fᵀ`, spatial-only time-invariant prior block-Toeplitz
   preservation `IsBlockToeplitz ((1 ⊗ₖ Γspatial) * Fᵀ)` and `N_d`-solve last-column reconstruction,
   and precomputable prior-mean MAP contribution `m_map^prior`.
3. **Phase 3 QoI posterior covariance and data-to-QoI map**: `Gqᵀ := Γprior * Fqᵀ`, block-Toeplitz
   reconstruction under spatial-only priors, fast QoI posterior covariance `qoiPostCov`, dense
   data-to-QoI map `d2qMap`, and prior-mean QoI contribution `q_map^prior`.
4. **Phase 4 online inference and prediction**: real-time parameter MAP computation
   `onlineMapPoint` and direct observation-to-QoI forecast `onlineQoIPredict`, proved algebraically
   equal to `mapPoint` and `qoiMapPoint`, plus an end-to-end `Fin 2 × Fin 1` LTI witness.

## Main declarations

* **FFT & Phase 1**: `Papers.arxiv_2501_14911.toeplitzFreqBlocks`,
  `Papers.arxiv_2501_14911.p2oMatrix_mulVec_eq_fft`,
  `Papers.arxiv_2501_14911.p2oMatrix_transpose_mulVec_eq_fft`,
  `Papers.arxiv_2501_14911.p2qMatrix_mulVec_eq_fft`,
  `Papers.arxiv_2501_14911.p2qMatrix_transpose_mulVec_eq_fft`,
  `Papers.arxiv_2501_14911.p2oMatrix_eq_of_lastRow_adjoint`,
  `Papers.arxiv_2501_14911.p2qMatrix_eq_of_lastRow_adjoint`.
* **Phase 2 (Woodbury, Cholesky, spatial priors)**: `Papers.arxiv_2501_14911.dataCovariance`,
  `Papers.arxiv_2501_14911.priorAdjMap`, `Papers.arxiv_2501_14911.dataCovariancePosDef`,
  `Papers.arxiv_2501_14911.dataCovarianceCholesky`,
  `Papers.arxiv_2501_14911.dataCovarianceCholesky_mul_transpose`,
  `Papers.arxiv_2501_14911.cholesky_solve_eq_dataCovariance_inv_mulVec`,
  `Papers.arxiv_2501_14911.posteriorCov_eq_woodbury`,
  `Papers.arxiv_2501_14911.posteriorCov_eq_woodbury_priorAdj`,
  `Papers.arxiv_2501_14911.isBlockToeplitz_spatialPrior_mul_transpose`,
  `Papers.arxiv_2501_14911.spatialPrior_mul_p2o_transpose_eq_of_lastBlockCol`,
  `Papers.arxiv_2501_14911.mapPointPriorContrib`,
  `Papers.arxiv_2501_14911.mapPointPriorContrib_eq`.
* **Phase 3 (QoI covariance & d2q map)**: `Papers.arxiv_2501_14911.qoiPostCov_eq_fast`,
  `Papers.arxiv_2501_14911.d2qMap`, `Papers.arxiv_2501_14911.d2qMap_eq_fast`,
  `Papers.arxiv_2501_14911.qoiMapPointPriorContrib`,
  `Papers.arxiv_2501_14911.qoiMapPointPriorContrib_eq`.
* **Phase 4 (online inference & prediction)**: `Papers.arxiv_2501_14911.onlineMapPoint`,
  `Papers.arxiv_2501_14911.onlineQoIPredict`,
  `Papers.arxiv_2501_14911.onlineMapPoint_eq_mapPoint`,
  `Papers.arxiv_2501_14911.onlineQoIPredict_eq_qoiMapPoint`,
  `Papers.arxiv_2501_14911.offlineOnline_fin2_witness`.

## Source correspondence

Corresponds to `JCP-tsunami-paper.tex` (`arXiv:2501.14911`), Section 4:
* `\label{eq:map-point}`, `\label{eq:qoi-map-point}`, `\label{eq:map-point-precompute}`
* FFT matvec section & Phase 1: `toeplitzFreqBlocks`, `p2oMatrix_mulVec_eq_fft`,
  `p2oMatrix_transpose_mulVec_eq_fft`, `p2oMatrix_eq_of_lastRow_adjoint`,
  `p2qMatrix_eq_of_lastRow_adjoint`
* `\label{eq:woodbury}`: `posteriorCov_eq_woodbury`
* `\label{eq:fast-Hessian-matvec}`: `posteriorCov_eq_woodbury_priorAdj`,
  `isBlockToeplitz_spatialPrior_mul_transpose`
* `\label{eq:map-point-prior}`: `mapPointPriorContrib`, `mapPointPriorContrib_eq`
* `\label{eq:qoi-covariance}`, `\label{eq:fast-qoi-covariance}`: `qoiPostCov_eq_fast`
* `\label{eq:d2q-map}`: `d2qMap`, `d2qMap_eq_fast`
* Eq. `(4.12)`: `qoiMapPointPriorContrib`, `qoiMapPointPriorContrib_eq`
* `\label{eq:real-time-parameter}`: `onlineMapPoint`, `onlineMapPoint_eq_mapPoint`
* `\label{eq:real-time-qoi}`: `onlineQoIPredict`, `onlineQoIPredict_eq_qoiMapPoint`

See `README.md#formalization-notes` and `NumericalExample.lean` for the spatial block-diagonal
prior hypothesis in `isBlockToeplitz_spatialPrior_mul_transpose`.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2501_14911

/-! ### 1. FFT-based block-Toeplitz matvecs and Phase 1 adjoint reconstruction -/

section FFTAndPhase1

/-- Precomputed `2N`-point Fourier frequency blocks for any real block matrix `T`, embedding `T`
into a `2N × 2N` block-circulant matrix and transforming blockwise to frequency space. -/
noncomputable def toeplitzFreqBlocks {Nt : ℕ} {α β : Type*}
    (T : Matrix (Fin Nt × α) (Fin Nt × β) ℝ) (k : Fin (2 * Nt)) : Matrix α β ℂ :=
  Matrix.blockCirculantFreq (fun m ↦ (Matrix.blockToeplitzEmbedBlocks T m).map Complex.ofReal) k

/-- Definitional unfolding of `Papers.arxiv_2501_14911.toeplitzFreqBlocks`. -/
theorem toeplitzFreqBlocks_def {Nt : ℕ} {α β : Type*}
    (T : Matrix (Fin Nt × α) (Fin Nt × β) ℝ) (k : Fin (2 * Nt)) :
    toeplitzFreqBlocks T k =
      Matrix.blockCirculantFreq (fun m ↦ (Matrix.blockToeplitzEmbedBlocks T m).map Complex.ofReal)
        k :=
  rfl

/-- FFT-based forward matvec for `p2oMatrix A B C` via precomputed `toeplitzFreqBlocks`. -/
theorem p2oMatrix_mulVec_eq_fft {Nt : ℕ} [NeZero Nt] {iw im id : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype im]
    (A : Matrix iw iw ℝ) (B : Matrix id iw ℝ) (C : Matrix iw im ℝ)
    (x : Fin Nt × im → ℝ) (i : Fin Nt) (a : id) :
    ((p2oMatrix (Nt := Nt) A B C *ᵥ x) (i, a) : ℂ) =
      ((Matrix.posDFTMatrix (2 * Nt))ᴴ *ᵥ fun k ↦
        (toeplitzFreqBlocks (p2oMatrix (Nt := Nt) A B C) k *ᵥ fun b ↦
          (Matrix.posDFTMatrix (2 * Nt) *ᵥ fun q ↦
            Matrix.zeroPadBlock (fun p ↦ (x p : ℂ)) (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left Nt two_pos) i) :=
  Matrix.mulVec_blockToeplitz_real_eq_fft (isBlockToeplitz_p2oMatrix A B C) x i a

/-- FFT-based adjoint (transpose) matvec for `(p2oMatrix A B C)ᵀ` reusing the conjugate transpose
of the same `toeplitzFreqBlocks`. -/
theorem p2oMatrix_transpose_mulVec_eq_fft {Nt : ℕ} [NeZero Nt] {iw im id : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype id]
    (A : Matrix iw iw ℝ) (B : Matrix id iw ℝ) (C : Matrix iw im ℝ)
    (y : Fin Nt × id → ℝ) (j : Fin Nt) (b : im) :
    (((p2oMatrix (Nt := Nt) A B C)ᵀ *ᵥ y) (j, b) : ℂ) =
      ((Matrix.posDFTMatrix (2 * Nt))ᴴ *ᵥ fun k ↦
        ((toeplitzFreqBlocks (p2oMatrix (Nt := Nt) A B C) k)ᴴ *ᵥ fun a ↦
          (Matrix.posDFTMatrix (2 * Nt) *ᵥ fun p ↦
            Matrix.zeroPadBlock (fun q ↦ (y q : ℂ)) (p, a)) k) b)
        (Fin.castLE (Nat.le_mul_of_pos_left Nt two_pos) j) :=
  Matrix.transpose_mulVec_blockToeplitz_real_eq_fft (isBlockToeplitz_p2oMatrix A B C) y j b

/-- FFT-based forward matvec for `p2qMatrix A Bq C` via precomputed `toeplitzFreqBlocks`. -/
theorem p2qMatrix_mulVec_eq_fft {Nt : ℕ} [NeZero Nt] {iw im iq : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype im]
    (A : Matrix iw iw ℝ) (Bq : Matrix iq iw ℝ) (C : Matrix iw im ℝ)
    (x : Fin Nt × im → ℝ) (i : Fin Nt) (a : iq) :
    ((p2qMatrix (Nt := Nt) A Bq C *ᵥ x) (i, a) : ℂ) =
      ((Matrix.posDFTMatrix (2 * Nt))ᴴ *ᵥ fun k ↦
        (toeplitzFreqBlocks (p2qMatrix (Nt := Nt) A Bq C) k *ᵥ fun b ↦
          (Matrix.posDFTMatrix (2 * Nt) *ᵥ fun q ↦
            Matrix.zeroPadBlock (fun p ↦ (x p : ℂ)) (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left Nt two_pos) i) :=
  Matrix.mulVec_blockToeplitz_real_eq_fft (isBlockToeplitz_p2qMatrix A Bq C) x i a

/-- FFT-based adjoint (transpose) matvec for `(p2qMatrix A Bq C)ᵀ` reusing the conjugate
transpose of the same `toeplitzFreqBlocks`. -/
theorem p2qMatrix_transpose_mulVec_eq_fft {Nt : ℕ} [NeZero Nt] {iw im iq : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype iq]
    (A : Matrix iw iw ℝ) (Bq : Matrix iq iw ℝ) (C : Matrix iw im ℝ)
    (y : Fin Nt × iq → ℝ) (j : Fin Nt) (b : im) :
    (((p2qMatrix (Nt := Nt) A Bq C)ᵀ *ᵥ y) (j, b) : ℂ) =
      ((Matrix.posDFTMatrix (2 * Nt))ᴴ *ᵥ fun k ↦
        ((toeplitzFreqBlocks (p2qMatrix (Nt := Nt) A Bq C) k)ᴴ *ᵥ fun a ↦
          (Matrix.posDFTMatrix (2 * Nt) *ᵥ fun p ↦
            Matrix.zeroPadBlock (fun q ↦ (y q : ℂ)) (p, a)) k) b)
        (Fin.castLE (Nat.le_mul_of_pos_left Nt two_pos) j) :=
  Matrix.transpose_mulVec_blockToeplitz_real_eq_fft (isBlockToeplitz_p2qMatrix A Bq C) y j b

private lemma blockLowerToeplitz_eq_of_lastRow_adjoint {n : ℕ} {α β R : Type*}
    [Fintype α] [DecidableEq α] [CommRing R]
    {T : Matrix (Fin (n + 1) × α) (Fin (n + 1) × β) R}
    (hT : Matrix.IsBlockToeplitz T) (hL : Matrix.IsBlockLowerTriangular T)
    (i j : Fin (n + 1)) (a : α) (b : β) :
    T (i, a) (j, b) = if (j : ℕ) ≤ i then
      (Tᵀ *ᵥ Pi.single (Fin.last n, a) (1 : R))
        (⟨n - ((i : ℕ) - j), by omega⟩, b) else 0 := by
  split_ifs with hij
  · simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Matrix.transpose_apply]
    exact (hT (Fin.last n) ⟨n - ((i : ℕ) - j), by omega⟩ i j a b
      (by simp only [Fin.val_last]; omega)).symm
  · exact hL i j a b (Fin.lt_def.mpr (not_le.mp hij))

/-- **Phase 1 p2o reconstruction**: the entire `(N_t N_d) × (N_t N_m)` matrix `p2oMatrix A B C`
(`N_t = n + 1`) is reconstructed by shifting the `N_d` adjoint impulse responses
`Fᵀ *ᵥ Pi.single (Fin.last n, a) 1` (one terminal-source adjoint solve per sensor `a`). -/
theorem p2oMatrix_eq_of_lastRow_adjoint {n : ℕ} {iw im id : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype id] [DecidableEq id]
    (A : Matrix iw iw ℝ) (B : Matrix id iw ℝ) (C : Matrix iw im ℝ)
    (i j : Fin (n + 1)) (a : id) (b : im) :
    p2oMatrix (Nt := n + 1) A B C (i, a) (j, b) = if (j : ℕ) ≤ i then
      ((p2oMatrix (Nt := n + 1) A B C)ᵀ *ᵥ Pi.single (Fin.last n, a) (1 : ℝ))
        (⟨n - ((i : ℕ) - j), by omega⟩, b) else 0 :=
  blockLowerToeplitz_eq_of_lastRow_adjoint
    (isBlockToeplitz_p2oMatrix A B C) (isBlockLowerTriangular_p2oMatrix A B C) i j a b

/-- **Phase 1 p2q reconstruction**: the entire `(N_t N_q) × (N_t N_m)` matrix `p2qMatrix A Bq C`
(`N_t = n + 1`) is reconstructed by shifting the `N_q` adjoint impulse responses
`Fqᵀ *ᵥ Pi.single (Fin.last n, a) 1` (one terminal-source adjoint solve per QoI point `a`). -/
theorem p2qMatrix_eq_of_lastRow_adjoint {n : ℕ} {iw im iq : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype iq] [DecidableEq iq]
    (A : Matrix iw iw ℝ) (Bq : Matrix iq iw ℝ) (C : Matrix iw im ℝ)
    (i j : Fin (n + 1)) (a : iq) (b : im) :
    p2qMatrix (Nt := n + 1) A Bq C (i, a) (j, b) = if (j : ℕ) ≤ i then
      ((p2qMatrix (Nt := n + 1) A Bq C)ᵀ *ᵥ Pi.single (Fin.last n, a) (1 : ℝ))
        (⟨n - ((i : ℕ) - j), by omega⟩, b) else 0 :=
  blockLowerToeplitz_eq_of_lastRow_adjoint
    (isBlockToeplitz_p2qMatrix A Bq C) (isBlockLowerTriangular_p2qMatrix A Bq C) i j a b

end FFTAndPhase1

/-! ### 2. Phase 2: Woodbury data-space matrix, Cholesky, prior-adjoint map, and `m_map^prior` -/

section Phase2Woodbury

variable {ιm ιd : Type*}

/-- Data-space marginal covariance matrix `K = Γnoise + F * Γprior * Fᵀ`. -/
def dataCovariance [Fintype ιm] (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) : Matrix ιd ιd ℝ :=
  Γnoise + F * Γprior * Fᵀ

/-- Definitional unfolding of `Papers.arxiv_2501_14911.dataCovariance`. -/
theorem dataCovariance_def [Fintype ιm] (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) :
    dataCovariance F Γprior Γnoise = Γnoise + F * Γprior * Fᵀ := rfl

@[simp, grind =]
theorem dataCovariance_apply [Fintype ιm] (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (i j : ιd) :
    dataCovariance F Γprior Γnoise i j = (Γnoise + F * Γprior * Fᵀ) i j := rfl

/-- Prior-weighted adjoint operator `Gᵀ = Γprior * Fᵀ`. -/
def priorAdjMap [Fintype ιm] (Γprior : Matrix ιm ιm ℝ) (F : Matrix ιd ιm ℝ) : Matrix ιm ιd ℝ :=
  Γprior * Fᵀ

/-- Definitional unfolding of `Papers.arxiv_2501_14911.priorAdjMap`. -/
theorem priorAdjMap_def [Fintype ιm] (Γprior : Matrix ιm ιm ℝ) (F : Matrix ιd ιm ℝ) :
    priorAdjMap Γprior F = Γprior * Fᵀ := rfl

@[simp, grind =]
theorem priorAdjMap_apply [Fintype ιm] (Γprior : Matrix ιm ιm ℝ) (F : Matrix ιd ιm ℝ)
    (i : ιm) (j : ιd) : priorAdjMap Γprior F i j = (Γprior * Fᵀ) i j := rfl

/-- Expression `K = Γnoise + F * Gᵀ` for `dataCovariance` via `priorAdjMap`. -/
theorem dataCovariance_eq_add_mul_priorAdjMap [Fintype ιm] (F : Matrix ιd ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) :
    dataCovariance F Γprior Γnoise = Γnoise + F * priorAdjMap Γprior F := by
  rw [dataCovariance_def, priorAdjMap_def, Matrix.mul_assoc]

/-- Positive definiteness of `dataCovariance F Γprior Γnoise` when `Γprior` and `Γnoise` are
positive definite. -/
theorem posDef_dataCovariance [Fintype ιm] [Finite ιd] (F : Matrix ιd ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (dataCovariance F Γprior Γnoise).PosDef := by
  classical
  have := Fintype.ofFinite ιd
  exact posDef_dataMarginalCov F hΓp hΓn

/-- Bundled `TauCeti.PosDefMatrix` packaging `dataCovariance F Γprior Γnoise` on `Fin nd`. -/
noncomputable def dataCovariancePosDef {nd : ℕ} [Fintype ιm] (F : Matrix (Fin nd) ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix (Fin nd) (Fin nd) ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) : TauCeti.PosDefMatrix nd :=
  ⟨⟨dataCovariance F Γprior Γnoise,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (posDef_dataCovariance F hΓp hΓn).isHermitian⟩,
    posDef_dataCovariance F hΓp hΓn⟩

/-- Lower-triangular Cholesky factor `L` of `K = Γnoise + F * Γprior * Fᵀ`
via `TauCeti.cholesky`. -/
noncomputable def dataCovarianceCholesky {nd : ℕ} [Fintype ιm] (F : Matrix (Fin nd) ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix (Fin nd) (Fin nd) ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) : TauCeti.PosDiagLowerTriangular nd :=
  TauCeti.cholesky (dataCovariancePosDef F hΓp hΓn)

/-- Exact Cholesky factorization identity `L * Lᵀ = K` for `dataCovarianceCholesky`. -/
theorem dataCovarianceCholesky_mul_transpose {nd : ℕ} [Fintype ιm] (F : Matrix (Fin nd) ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix (Fin nd) (Fin nd) ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (dataCovarianceCholesky F hΓp hΓn).1 * ((dataCovarianceCholesky F hΓp hΓn).1)ᵀ =
      dataCovariance F Γprior Γnoise :=
  TauCeti.cholesky_mul_transpose (dataCovariancePosDef F hΓp hΓn)

/-- Two triangular solves with the Cholesky factor `L` and `Lᵀ` recover `(K⁻¹) *ᵥ r`:
`((Lᵀ)⁻¹) *ᵥ (L⁻¹ *ᵥ r) = (dataCovariance F Γprior Γnoise)⁻¹ *ᵥ r`. -/
theorem cholesky_solve_eq_dataCovariance_inv_mulVec {nd : ℕ} [Fintype ιm]
    (F : Matrix (Fin nd) ιm ℝ) {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix (Fin nd) (Fin nd) ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) (r : Fin nd → ℝ) :
    let L := (dataCovarianceCholesky F hΓp hΓn).1
    (Lᵀ)⁻¹ *ᵥ (L⁻¹ *ᵥ r) = (dataCovariance F Γprior Γnoise)⁻¹ *ᵥ r := by
  intro L
  have hK : L * Lᵀ = dataCovariance F Γprior Γnoise :=
    dataCovarianceCholesky_mul_transpose F hΓp hΓn
  have hLdet : IsUnit L.det := by
    rw [isUnit_iff_ne_zero,
      Matrix.det_of_isLowerTriangular L (dataCovarianceCholesky F hΓp hΓn).2.1]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (dataCovarianceCholesky F hΓp hΓn).2.2 i |>.ne'
  have hLtdet : IsUnit Lᵀ.det := by simpa only [Matrix.det_transpose] using hLdet
  have hinv : (Lᵀ)⁻¹ * L⁻¹ = (L * Lᵀ)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc (L * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * 1 * L⁻¹ := by rw [Matrix.mul_nonsing_inv Lᵀ hLtdet]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv L hLdet]
  rw [← hK, ← hinv, Matrix.mulVec_mulVec]

section WoodburyIdentities

variable [Fintype ιm] [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

/-- **Sherman–Morrison–Woodbury posterior covariance formula**:
`posteriorCov F Γprior Γnoise = Γprior * (1 - Fᵀ * K⁻¹ * F * Γprior)`. -/
theorem posteriorCov_eq_woodbury (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    posteriorCov F Γprior Γnoise =
      Γprior * (1 - Fᵀ * (dataCovariance F Γprior Γnoise)⁻¹ * F * Γprior) := by
  have hW := Matrix.PosDef.woodbury_inv_eq_sub hΓp.inv hΓn.inv F
  have : Invertible Γprior := hΓp.isUnit.invertible
  have : Invertible Γnoise := hΓn.isUnit.invertible
  simp only [Matrix.inv_inv_of_invertible, Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  rw [posteriorCov_def, bayesianHessian_def, add_comm (Fᵀ * Γnoise⁻¹ * F) Γprior⁻¹, hW,
    dataCovariance_def, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- **Fast Hessian-inverse representation via `priorAdjMap` `Gᵀ = Γprior * Fᵀ`**:
`posteriorCov F Γprior Γnoise = (1 - Gᵀ * K⁻¹ * F) * Γprior`. -/
theorem posteriorCov_eq_woodbury_priorAdj (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    posteriorCov F Γprior Γnoise =
      (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) * Γprior := by
  rw [posteriorCov_eq_woodbury F hΓp hΓn, priorAdjMap_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- Precomputable prior-mean contribution `m_map^prior = posteriorCov *ᵥ (Γprior⁻¹ *ᵥ mprior)`
to the parameter MAP point. -/
noncomputable def mapPointPriorContrib (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) : ιm → ℝ :=
  posteriorCov F Γprior Γnoise *ᵥ (Γprior⁻¹ *ᵥ mprior)

/-- Definitional unfolding of `Papers.arxiv_2501_14911.mapPointPriorContrib`. -/
theorem mapPointPriorContrib_def (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) :
    mapPointPriorContrib F Γprior Γnoise mprior =
      posteriorCov F Γprior Γnoise *ᵥ (Γprior⁻¹ *ᵥ mprior) := rfl

/-- Compact Woodbury expression for `mapPointPriorContrib`:
`m_map^prior = (1 - Gᵀ * K⁻¹ * F) *ᵥ mprior`. -/
theorem mapPointPriorContrib_eq (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) (mprior : ιm → ℝ) :
    mapPointPriorContrib F Γprior Γnoise mprior =
      (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) *ᵥ mprior := by
  have : Invertible Γprior := hΓp.isUnit.invertible
  rw [mapPointPriorContrib_def, Matrix.mulVec_mulVec, posteriorCov_eq_woodbury_priorAdj F hΓp hΓn,
    Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

end WoodburyIdentities

section SpatialPriorToeplitz

/-- If the prior covariance is spatially correlated and block-diagonal in time
(`Γprior = 1 ⊗ₖ Γspatial`) and `F` is block Toeplitz, then `Gᵀ = Γprior * Fᵀ` is also block
Toeplitz (so `Gᵀ` requires only `N_d` spatial solves and supports FFT-based matvecs). -/
theorem isBlockToeplitz_spatialPrior_mul_transpose {Nt : ℕ} {im id : Type*} [Fintype im]
    (Γspatial : Matrix im im ℝ) {F : Matrix (Fin Nt × id) (Fin Nt × im) ℝ}
    (hF : Matrix.IsBlockToeplitz F) :
    Matrix.IsBlockToeplitz
      (priorAdjMap ((1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ Γspatial) F) := by
  rw [priorAdjMap_def]
  exact hF.transpose.one_kronecker_mul Γspatial

/-- Specialization of `isBlockToeplitz_spatialPrior_mul_transpose` to `p2oMatrix A B C`. -/
theorem isBlockToeplitz_spatialPrior_mul_p2o_transpose {Nt : ℕ} {iw im id : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype im]
    (Γspatial : Matrix im im ℝ) (A : Matrix iw iw ℝ) (B : Matrix id iw ℝ) (C : Matrix iw im ℝ) :
    Matrix.IsBlockToeplitz
      (priorAdjMap ((1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ Γspatial)
        (p2oMatrix (Nt := Nt) A B C)) :=
  isBlockToeplitz_spatialPrior_mul_transpose Γspatial (isBlockToeplitz_p2oMatrix A B C)

/-- Reconstructing the entire `Gᵀ = (1 ⊗ₖ Γspatial) * (p2oMatrix A B C)ᵀ` (`Nt = n + 1`) from
only the `N_d` spatial prior applications on the last block column `(Fin.last n, a)`. -/
theorem spatialPrior_mul_p2o_transpose_eq_of_lastBlockCol {n : ℕ} {iw im id : Type*}
    [Fintype iw] [DecidableEq iw] [Fintype im]
    (Γspatial : Matrix im im ℝ) (A : Matrix iw iw ℝ) (B : Matrix id iw ℝ) (C : Matrix iw im ℝ)
    (i j : Fin (n + 1)) (b : im) (a : id) :
    priorAdjMap ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ⊗ₖ Γspatial)
        (p2oMatrix (Nt := n + 1) A B C) (i, b) (j, a) =
      if (i : ℕ) ≤ j then
        (Γspatial *ᵥ fun c ↦
          (p2oMatrix (Nt := n + 1) A B C) (Fin.last n, a) (⟨n - ((j : ℕ) - i), by omega⟩, c)) b
      else 0 := by
  rw [priorAdjMap_def, Matrix.one_kronecker_mul_apply]
  split_ifs with hij
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hidx : ((Fin.last n : Fin (n + 1)) : ℕ) + (i : ℕ) =
        (j : ℕ) + ((⟨n - ((j : ℕ) - i), by omega⟩ : Fin (n + 1)) : ℕ) := by
      simp only [Fin.val_last]; omega
    rw [isBlockToeplitz_p2oMatrix A B C (Fin.last n) ⟨n - ((j : ℕ) - i), by omega⟩ j i a c hidx]
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Matrix.transpose_apply, isBlockLowerTriangular_p2oMatrix A B C j i a c
      (Fin.lt_def.mpr (not_le.mp hij)), mul_zero]

end SpatialPriorToeplitz

end Phase2Woodbury

/-! ### 3. Phase 3: QoI posterior covariance and data-to-QoI (d2q) map -/

section Phase3QoI

variable {ιm ιd ιq : Type*} [Fintype ιm] [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

/-- Fast Phase 3 formula for the QoI posterior covariance:
`qoiPostCov F Fq Γprior Γnoise = Fq * (1 - Gᵀ * K⁻¹ * F) * Gqᵀ` where `Gqᵀ = Γprior * Fqᵀ`. -/
theorem qoiPostCov_eq_fast (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    qoiPostCov F Fq Γprior Γnoise =
      Fq * (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) *
        priorAdjMap Γprior Fq := by
  rw [qoiPostCov_def, posteriorCov_eq_woodbury_priorAdj F hΓp hΓn]
  simp only [priorAdjMap_def, Matrix.mul_assoc]

/-- The data-to-QoI (d2q) linear map `Q = Fq * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹`. -/
noncomputable def d2qMap (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) : Matrix ιq ιd ℝ :=
  Fq * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹

/-- Definitional unfolding of `Papers.arxiv_2501_14911.d2qMap`. -/
theorem d2qMap_def (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) :
    d2qMap F Fq Γprior Γnoise = Fq * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ := rfl

@[simp, grind =]
theorem d2qMap_apply (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (i : ιq) (j : ιd) :
    d2qMap F Fq Γprior Γnoise i j = (Fq * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) i j := rfl

/-- Compact Phase 3 representation of the d2q map:
`d2qMap F Fq Γprior Γnoise = Fq * (1 - Gᵀ * K⁻¹ * F) * Gᵀ * Γnoise⁻¹`. -/
theorem d2qMap_eq_fast (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    d2qMap F Fq Γprior Γnoise =
      Fq * (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) *
        priorAdjMap Γprior F * Γnoise⁻¹ := by
  rw [d2qMap_def, posteriorCov_eq_woodbury_priorAdj F hΓp hΓn, priorAdjMap_def]
  simp only [Matrix.mul_assoc]

/-- Precomputable prior-mean contribution `q_map^prior = Fq *ᵥ m_map^prior` to the QoI MAP
prediction. -/
noncomputable def qoiMapPointPriorContrib (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) : ιq → ℝ :=
  Fq *ᵥ mapPointPriorContrib F Γprior Γnoise mprior

/-- Definitional unfolding of `Papers.arxiv_2501_14911.qoiMapPointPriorContrib`. -/
theorem qoiMapPointPriorContrib_def (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) :
    qoiMapPointPriorContrib F Fq Γprior Γnoise mprior =
      Fq *ᵥ mapPointPriorContrib F Γprior Γnoise mprior := rfl

/-- Compact Phase 3 expression for `q_map^prior`:
`q_map^prior = (Fq * (1 - Gᵀ * K⁻¹ * F)) *ᵥ mprior`. -/
theorem qoiMapPointPriorContrib_eq (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) (mprior : ιm → ℝ) :
    qoiMapPointPriorContrib F Fq Γprior Γnoise mprior =
      (Fq * (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F)) *ᵥ mprior := by
  rw [qoiMapPointPriorContrib_def, mapPointPriorContrib_eq F hΓp hΓn mprior, Matrix.mulVec_mulVec]

end Phase3QoI

/-! ### 4. Phase 4: Real-time online parameter inference and direct QoI prediction -/

section Phase4Online

variable {ιm ιd ιq : Type*} [Fintype ιm] [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

/-- Phase 4 real-time parameter MAP inference formula using precomputed `Gᵀ`, prefactorized `K`,
and precomputed `m_map^prior`:
`onlineMapPoint ... dobs = (1 - Gᵀ * K⁻¹ * F) *ᵥ (Gᵀ *ᵥ (Γnoise⁻¹ *ᵥ dobs)) + m_map^prior`. -/
noncomputable def onlineMapPoint (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) : ιm → ℝ :=
  (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) *ᵥ
      (priorAdjMap Γprior F *ᵥ (Γnoise⁻¹ *ᵥ dobs)) +
    mapPointPriorContrib F Γprior Γnoise mprior

/-- Definitional unfolding of `Papers.arxiv_2501_14911.onlineMapPoint`. -/
theorem onlineMapPoint_def (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    onlineMapPoint F Γprior Γnoise mprior dobs =
      (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) *ᵥ
          (priorAdjMap Γprior F *ᵥ (Γnoise⁻¹ *ᵥ dobs)) +
        mapPointPriorContrib F Γprior Γnoise mprior := rfl

/-- Exact equivalence between Phase 4 `onlineMapPoint` and the Bayesian MAP estimator
`mapPoint`. -/
theorem onlineMapPoint_eq_mapPoint (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    onlineMapPoint F Γprior Γnoise mprior dobs = mapPoint F Γprior Γnoise mprior dobs := by
  rw [onlineMapPoint_def, mapPointPriorContrib_def, mapPoint_def, Matrix.mulVec_add,
    posteriorCov_eq_woodbury_priorAdj F hΓp hΓn, priorAdjMap_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Specialization of `onlineMapPoint` when the prior mean vanishes (`mprior = 0`). -/
theorem onlineMapPoint_zero_priorMean (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (dobs : ιd → ℝ) :
    onlineMapPoint F Γprior Γnoise 0 dobs =
      (1 - priorAdjMap Γprior F * (dataCovariance F Γprior Γnoise)⁻¹ * F) *ᵥ
        (priorAdjMap Γprior F *ᵥ (Γnoise⁻¹ *ᵥ dobs)) := by
  simp [onlineMapPoint_def, mapPointPriorContrib_def]

/-- Phase 4 direct real-time QoI prediction formula using the precomputed `d2qMap` `Q` and
`q_map^prior`: `onlineQoIPredict ... dobs = Q *ᵥ dobs + q_map^prior`. -/
noncomputable def onlineQoIPredict (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    ιq → ℝ :=
  d2qMap F Fq Γprior Γnoise *ᵥ dobs + qoiMapPointPriorContrib F Fq Γprior Γnoise mprior

/-- Definitional unfolding of `Papers.arxiv_2501_14911.onlineQoIPredict`. -/
theorem onlineQoIPredict_def (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    onlineQoIPredict F Fq Γprior Γnoise mprior dobs =
      d2qMap F Fq Γprior Γnoise *ᵥ dobs + qoiMapPointPriorContrib F Fq Γprior Γnoise mprior := rfl

/-- Exact equivalence between Phase 4 direct `onlineQoIPredict` and the push-forward QoI MAP
estimator `qoiMapPoint`. -/
theorem onlineQoIPredict_eq_qoiMapPoint (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    onlineQoIPredict F Fq Γprior Γnoise mprior dobs =
      qoiMapPoint F Fq Γprior Γnoise mprior dobs := by
  rw [onlineQoIPredict_def, d2qMap_def, qoiMapPointPriorContrib_def, mapPointPriorContrib_def,
    qoiMapPoint_def, mapPoint_def, Matrix.mulVec_add]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]

/-- Specialization of `onlineQoIPredict` when the prior mean vanishes (`mprior = 0`). -/
theorem onlineQoIPredict_zero_priorMean (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) (dobs : ιd → ℝ) :
    onlineQoIPredict F Fq Γprior Γnoise 0 dobs = d2qMap F Fq Γprior Γnoise *ᵥ dobs := by
  simp [onlineQoIPredict_def, qoiMapPointPriorContrib_def, mapPointPriorContrib_def]

end Phase4Online

/-! ### 5. End-to-end finite LTI offline–online non-vacuity witness -/

section Witness

/-- Concrete `Fin 2 × Fin 1` LTI offline–online witness combining `p2oMatrix`, `p2qMatrix`,
spatial-only prior `(1 ⊗ₖ Γspatial)`, `IsBlockToeplitz` preservation for `Gᵀ` and `Gqᵀ`,
`TauCeti.cholesky` of `K`, exact `d2qMap`, and Phase 4 equivalence `onlineMapPoint = mapPoint` and
`onlineQoIPredict = qoiMapPoint`. -/
theorem offlineOnline_fin2_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bq : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F := p2oMatrix (Nt := 2) A B C
    let Fq := p2qMatrix (Nt := 2) A Bq C
    let Γspatial : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Γprior : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Γspatial
    let Γnoise : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let e : (Fin 2 × Fin 1) ≃ Fin 2 :=
      { toFun := fun p ↦ p.1, invFun := fun i ↦ (i, 0),
        left_inv := fun ⟨_, u⟩ ↦ by fin_cases u; rfl, right_inv := fun _ ↦ rfl }
    let F2 := Matrix.reindex e e F
    let Γp2 := Matrix.reindex e e Γprior
    let Γn2 := Matrix.reindex e e Γnoise
    let mprior : Fin 2 × Fin 1 → ℝ := fun | (0, 0) => 1 | (1, 0) => 0
    let dobs : Fin 2 × Fin 1 → ℝ := fun | (0, 0) => 2 | (1, 0) => 4
    F ≠ 0 ∧ Fq ≠ 0 ∧ Γprior.PosDef ∧ Γnoise.PosDef ∧
      Matrix.IsBlockToeplitz (priorAdjMap Γprior F) ∧
      Matrix.IsBlockToeplitz (priorAdjMap Γprior Fq) ∧
      (∀ (hΓp2 : Γp2.PosDef) (hΓn2 : Γn2.PosDef),
        (dataCovarianceCholesky F2 hΓp2 hΓn2).1 *
            ((dataCovarianceCholesky F2 hΓp2 hΓn2).1)ᵀ =
          dataCovariance F2 Γp2 Γn2) ∧
      onlineMapPoint F Γprior Γnoise mprior dobs = mapPoint F Γprior Γnoise mprior dobs ∧
      onlineQoIPredict F Fq Γprior Γnoise mprior dobs =
        qoiMapPoint F Fq Γprior Γnoise mprior dobs := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set B : Matrix (Fin 1) (Fin 1) ℝ := 1
  set Bq : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  set C : Matrix (Fin 1) (Fin 1) ℝ := 1
  set F := p2oMatrix (Nt := 2) A B C
  set Fq := p2qMatrix (Nt := 2) A Bq C
  set Γspatial : Matrix (Fin 1) (Fin 1) ℝ := 1
  set Γprior : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Γspatial
  set Γnoise : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
  set e : (Fin 2 × Fin 1) ≃ Fin 2 :=
    { toFun := fun p ↦ p.1, invFun := fun i ↦ (i, 0),
      left_inv := fun ⟨_, u⟩ ↦ by fin_cases u; rfl, right_inv := fun _ ↦ rfl }
  set F2 := Matrix.reindex e e F
  set Γp2 := Matrix.reindex e e Γprior
  set Γn2 := Matrix.reindex e e Γnoise
  set mprior : Fin 2 × Fin 1 → ℝ := fun | (0, 0) => 1 | (1, 0) => 0
  set dobs : Fin 2 × Fin 1 → ℝ := fun | (0, 0) => 2 | (1, 0) => 4
  have hFne : F ≠ 0 := fun h0 ↦ by
    have h := congrFun₂ h0 (0, 0) (0, 0)
    simp [F, B, C] at h
  have hFqne : Fq ≠ 0 := fun h0 ↦ by
    have h := congrFun₂ h0 (0, 0) (0, 0)
    simp [Fq, Bq, C] at h
  have hΓp_eq : Γprior = (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
    simp [Γprior, Γspatial]
  have hΓp : Γprior.PosDef := by
    rw [hΓp_eq]
    exact Matrix.PosDef.one
  have hΓn : Γnoise.PosDef := Matrix.PosDef.one
  refine ⟨hFne, hFqne, hΓp, hΓn,
    isBlockToeplitz_spatialPrior_mul_p2o_transpose Γspatial A B C,
    isBlockToeplitz_spatialPrior_mul_transpose Γspatial (isBlockToeplitz_p2qMatrix A Bq C),
    fun hΓp2 hΓn2 ↦ dataCovarianceCholesky_mul_transpose F2 hΓp2 hΓn2,
    onlineMapPoint_eq_mapPoint F hΓp hΓn mprior dobs,
    onlineQoIPredict_eq_qoiMapPoint F Fq Γprior Γnoise mprior dobs⟩

end Witness

end Papers.arxiv_2501_14911
