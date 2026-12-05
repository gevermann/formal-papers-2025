module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Rugui Yao, Alexandros-Apostolos
   A. Boulogeorgos, Theodoros A. Tsiftsis, "Fairness vs. Equality: RSMA-Based Multi-Target and
   Multi-User Integrated Sensing and Communications", arXiv:2504.03361 (v1),
   https://arxiv.org/abs/2504.03361. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2504_03361.SignalModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Multi-Target Radar Sensing Echo Model, Slepian-Bangs FIM, and Cramér-Rao Bound

Formalizes the multi-target radar echo signal model, echo signal-to-clutter-plus-noise ratio
(SCNR), column-stacking vectorization (`Matrix.vec`), Slepian-Bangs Fisher information matrix
(FIM), closed-form `3K × 3K` block FIM identities, unconditional positive semidefiniteness of the
FIM for positive semidefinite transmit covariances, and the Cramér-Rao bound (CRB) matrix from
Section II-C of `arXiv:2504.03361v1`.

## Main declarations

- `sensingWeightDiag`, `effectiveTargetDiag`, `echoSignalVec`, `echoMeanMatrix`, `echoMatrix`,
  `echoMatrix_col_eq_echoSignalVec`: Multi-target echo model in vector and block-matrix forms.
- `echoMeanVec`, `vec_echoMatrix`, `kronecker_echoMeanVec`: Column-major matrix vectorization of the
  echo model via `Matrix.vec` and Kronecker-product representation.
- `echoUnitScnr`, `echoScnr`, `re_trace_steering_eq_norm_sq`, `echoUnitScnr_nonneg`,
  `echoUnitScnr_pos`: Target echo SCNR and steering-vector Euclidean norm factorization.
- `slepianBangsFim`, `echoJacobianMat`, `echoJacobianVec`, `hasDerivAt_echoMeanMatrix_angle`,
  `echoMeanMatrix_update_gain_sub`, `fimBlock11`, `fimBlock12`, `fimBlock22`, `fisherInfoMatrix`,
  `radarFisherInfo`: Slepian-Bangs FIM, verified parameter derivatives, and closed-form Hadamard
  FIM subblocks.
- `slepianBangsFim_echo_eq_radarFisherInfo`: Exact agreement between the Slepian-Bangs FIM of the
  vectorized noiseless echo Jacobian and `radarFisherInfo` whenever `X * Xᴴ = T • RX`.
- `posSemidef_fromBlocks_fimBlocks`, `radarFisherInfo_posSemidef`: Unconditional positive
  semidefiniteness of the `2K × 2K` complex block matrix and `3K × 3K` real FIM whenever
  `RX.PosSemidef` and `0 < σSq`.
- `crbMatrix`: Cramér-Rao bound matrix `F_b⁻¹`.

## Source correspondence

- Section I-D (`ref_MTMU_RSMA_ISAC.tex`, line 165): `Matrix.vec`, `Matrix.star_vec_dotProduct_vec`.
- Section II-C (`ref_MTMU_RSMA_ISAC.tex`, eqs. (15), (17), (18), `\label{echo}`, `\label{echo2}`,
  `\label{echo3}`): `sensingWeightDiag`, `effectiveTargetDiag`, `echoSignalVec`, `echoMeanMatrix`,
  `echoMatrix`, `echoMeanVec`, `echoMatrix_col_eq_echoSignalVec`, `vec_echoMatrix`,
  `kronecker_echoMeanVec`.
- Section II-C (`ref_MTMU_RSMA_ISAC.tex`, eq. (16), `\label{gamma_echo}`): `echoUnitScnr`,
  `echoScnr`, `re_trace_steering_eq_norm_sq`, `echoUnitScnr_nonneg`, `echoUnitScnr_pos`.
- Section II-C (`ref_MTMU_RSMA_ISAC.tex`, eqs. (19)–(25), `\label{FIM}`, `\label{deri_1}`,
  `\label{F12}`, `\label{F22}`, `\label{F11}`, `\label{FIM2}`): `slepianBangsFim`,
  `echoJacobianMat`, `echoJacobianVec`, `hasDerivAt_echoMeanMatrix_angle`,
  `echoMeanMatrix_update_gain_sub`, `fimBlock11`, `fimBlock12`, `fimBlock22`,
  `fisherInfoMatrix`, `radarFisherInfo`, `slepianBangsFim_echo_eq_radarFisherInfo`,
  `posSemidef_fromBlocks_fimBlocks`, `radarFisherInfo_posSemidef`, `crbMatrix`.

## Formalization notes

- In `arXiv:2504.03361v1`, eq. (17) omits the target sensing power weights `√o_k` present in
  eq. (15) (recovered at `o_k = 1`), eq. (21) writes `P dQ_tᵀ R_Xᵀ dQ_t` with a doubled angular
  derivative `dQ_t` (which produces an indefinite FIM even for `R_X = 1`), and eqs. (21)–(23) write
  ordinary transposes `Q_rᵀ`, `Q_tᵀ`, `P` where the Slepian-Bangs inner product eq. (19) requires
  conjugate-transposes `Q_rᴴ`, `(Q_tᴴ R_X Q_t)ᵀ`, `(Q_tᴴ R_X dQ_t)ᵀ`, `(dQ_tᴴ R_X Q_t)ᵀ`, and `Pᴴ`
  on the row factor. `fimBlock11`, `fimBlock12`, and `fimBlock22` formalize the exact Slepian-Bangs
  expressions verified by `slepianBangsFim_echo_eq_radarFisherInfo` and
  `radarFisherInfo_posSemidef`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_03361

open scoped Matrix Kronecker ComplexOrder

/-! ### Multi-Target Radar Echo Signal and Vectorization -/

/-- Diagonal matrix `diag(√o_1, ..., √o_K)` of sensing amplitude weights across `K` targets. -/
noncomputable def sensingWeightDiag {K : ℕ} (o : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ ((Real.sqrt (o k) : ℝ) : ℂ)

theorem sensingWeightDiag_def {K : ℕ} (o : Fin K → ℝ) :
    sensingWeightDiag o = Matrix.diagonal fun k ↦ ((Real.sqrt (o k) : ℝ) : ℂ) := by rfl

@[simp]
theorem sensingWeightDiag_apply_same {K : ℕ} (o : Fin K → ℝ) (k : Fin K) :
    sensingWeightDiag o k k = ((Real.sqrt (o k) : ℝ) : ℂ) := by
  simp [sensingWeightDiag_def]

theorem sensingWeightDiag_apply_of_ne {K : ℕ} (o : Fin K → ℝ) {i j : Fin K} (hij : i ≠ j) :
    sensingWeightDiag o i j = 0 := by
  simp [sensingWeightDiag_def, hij]

/-- Diagonal matrix `diag(√o_1 * p_1, ..., √o_K * p_K)` combining sensing amplitude weights and
complex target reflection gains. -/
noncomputable def effectiveTargetDiag {K : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ ((Real.sqrt (o k) : ℝ) : ℂ) * p k

theorem effectiveTargetDiag_def {K : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ) :
    effectiveTargetDiag o p =
      Matrix.diagonal fun k ↦ ((Real.sqrt (o k) : ℝ) : ℂ) * p k := by rfl

@[simp]
theorem effectiveTargetDiag_apply_same {K : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ) (k : Fin K) :
    effectiveTargetDiag o p k k = ((Real.sqrt (o k) : ℝ) : ℂ) * p k := by
  simp [effectiveTargetDiag_def]

theorem effectiveTargetDiag_apply_of_ne {K : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    {i j : Fin K} (hij : i ≠ j) :
    effectiveTargetDiag o p i j = 0 := by
  simp [effectiveTargetDiag_def, hij]

/-- Under unit sensing weights `o = 1`, `effectiveTargetDiag` reduces to `Matrix.diagonal p`. -/
@[simp]
theorem effectiveTargetDiag_ones {K : ℕ} (p : Fin K → ℂ) :
    effectiveTargetDiag (fun _ ↦ 1) p = Matrix.diagonal p := by
  ext i j
  by_cases hij : i = j <;> simp [effectiveTargetDiag_def, hij]

/-- Single-snapshot received radar echo vector
`y_BS(t) = ∑_k (√o_k p_k) • (q_r(φ_k) q_t(φ_k)ᴴ x(t)) + n(t)` at the base station receiver. -/
noncomputable def echoSignalVec {nr nt K : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (xt : Fin nt → ℂ) (ntVec : Fin nr → ℂ) : Fin nr → ℂ :=
  (∑ k : Fin K, (((Real.sqrt (o k) : ℝ) : ℂ) * p k) •
    (Matrix.vecMulVec (fun r ↦ Qr r k) (star fun i ↦ Qt i k) *ᵥ xt)) + ntVec

theorem echoSignalVec_def {nr nt K : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (xt : Fin nt → ℂ) (ntVec : Fin nr → ℂ) :
    echoSignalVec o p Qr Qt xt ntVec =
      (∑ k : Fin K, (((Real.sqrt (o k) : ℝ) : ℂ) * p k) •
        (Matrix.vecMulVec (fun r ↦ Qr r k) (star fun i ↦ Qt i k) *ᵥ xt)) + ntVec := by rfl

/-- Noiseless `nr × T` radar echo block matrix `Q_r * diag(√o_k p_k) * Q_tᴴ * X`. -/
noncomputable def echoMeanMatrix {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) : Matrix (Fin nr) (Fin T) ℂ :=
  Qr * effectiveTargetDiag o p * Qtᴴ * X

theorem echoMeanMatrix_def {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) :
    echoMeanMatrix o p Qr Qt X = Qr * effectiveTargetDiag o p * Qtᴴ * X := by rfl

/-- Noisy `nr × T` radar echo block matrix `Y_BS = Q_r * diag(√o_k p_k) * Q_tᴴ * X + N`. -/
noncomputable def echoMatrix {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (N : Matrix (Fin nr) (Fin T) ℂ) :
    Matrix (Fin nr) (Fin T) ℂ :=
  echoMeanMatrix o p Qr Qt X + N

theorem echoMatrix_def {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (N : Matrix (Fin nr) (Fin T) ℂ) :
    echoMatrix o p Qr Qt X N = echoMeanMatrix o p Qr Qt X + N := by rfl

/-- Column `t` of `echoMatrix` coincides with `echoSignalVec` evaluated on column `t` of `X` and
column `t` of `N`. -/
theorem echoMatrix_col_eq_echoSignalVec {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (N : Matrix (Fin nr) (Fin T) ℂ) (t : Fin T) :
    (fun r ↦ echoMatrix o p Qr Qt X N r t) =
      echoSignalVec o p Qr Qt (fun i ↦ X i t) (fun r ↦ N r t) := by
  ext r
  simp only [echoMatrix_def, echoMeanMatrix_def, echoSignalVec_def, effectiveTargetDiag_def,
    Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Pi.star_apply]
  congr 1
  have hlhs :
      (∑ x : Fin nt,
        (∑ x_1 : Fin K,
          (∑ x_2 : Fin K, Qr r x_2 * (if x_2 = x_1 then ↑√(o x_2) * p x_2 else 0)) *
            star (Qt x x_1)) * X x t) =
      ∑ k : Fin K, ∑ x : Fin nt, (Qr r k * (↑√(o k) * p k)) * star (Qt x k) * X x t := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hlhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Vectorized noiseless radar echo signal `Matrix.vec (echoMeanMatrix o p Qr Qt X)`. -/
noncomputable def echoMeanVec {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) : Fin T × Fin nr → ℂ :=
  Matrix.vec (echoMeanMatrix o p Qr Qt X)

theorem echoMeanVec_def {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) :
    echoMeanVec o p Qr Qt X = Matrix.vec (echoMeanMatrix o p Qr Qt X) := by rfl

/-- Column-vectorized noisy radar echo `Matrix.vec (echoMatrix ...)` decomposes into `echoMeanVec`
plus vectorized receiver noise `Matrix.vec N`. -/
theorem vec_echoMatrix {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (N : Matrix (Fin nr) (Fin T) ℂ) :
    Matrix.vec (echoMatrix o p Qr Qt X N) = echoMeanVec o p Qr Qt X + Matrix.vec N := by
  rw [echoMatrix_def, Matrix.vec_add, echoMeanVec_def]

/-- Kronecker-product factorization `(Xᵀ ⊗ₖ 1) *ᵥ Matrix.vec (Q_r P_o Q_tᴴ) = echoMeanVec` of the
vectorized noiseless radar echo mean. -/
theorem kronecker_echoMeanVec {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) :
    (Xᵀ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ)) *ᵥ
        Matrix.vec (Qr * effectiveTargetDiag o p * Qtᴴ) =
      echoMeanVec o p Qr Qt X := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose, echoMeanVec_def,
    echoMeanMatrix_def]

/-! ### Target Echo SCNR -/

/-- Normalized unit-power target echo SCNR `p_0 * Re Tr((q_r q_tᴴ)(q_t q_rᴴ)) / σ²`. -/
noncomputable def echoUnitScnr {nr nt : ℕ} (qr : Fin nr → ℂ) (qt : Fin nt → ℂ)
    (p0 σSq : ℝ) : ℝ :=
  p0 * ((Matrix.vecMulVec qr (star qt) * Matrix.vecMulVec qt (star qr)).trace.re) / σSq

theorem echoUnitScnr_def {nr nt : ℕ} (qr : Fin nr → ℂ) (qt : Fin nt → ℂ) (p0 σSq : ℝ) :
    echoUnitScnr qr qt p0 σSq =
      p0 * ((Matrix.vecMulVec qr (star qt) * Matrix.vecMulVec qt (star qr)).trace.re) / σSq := by
  rfl

/-- Target echo SCNR `o * echoUnitScnr qr qt p0 σSq` weighted by sensing power factor `o`. -/
noncomputable def echoScnr {nr nt : ℕ} (o : ℝ) (qr : Fin nr → ℂ) (qt : Fin nt → ℂ)
    (p0 σSq : ℝ) : ℝ :=
  o * echoUnitScnr qr qt p0 σSq

theorem echoScnr_def {nr nt : ℕ} (o : ℝ) (qr : Fin nr → ℂ) (qt : Fin nt → ℂ) (p0 σSq : ℝ) :
    echoScnr o qr qt p0 σSq = o * echoUnitScnr qr qt p0 σSq := by rfl

/-- Trace-to-norm identity `Re Tr(q_r q_tᴴ q_t q_rᴴ) = (∑ i, ‖q_r i‖^2) * (∑ j, ‖q_t j‖^2)`. -/
theorem re_trace_steering_eq_norm_sq {nr nt : ℕ} (qr : Fin nr → ℂ) (qt : Fin nt → ℂ) :
    (Matrix.vecMulVec qr (star qt) * Matrix.vecMulVec qt (star qr)).trace.re =
      (∑ i : Fin nr, ‖qr i‖ ^ 2) * (∑ j : Fin nt, ‖qt j‖ ^ 2) := by
  have htr : (Matrix.vecMulVec qr (star qt) * Matrix.vecMulVec qt (star qr)).trace =
      (∑ i : Fin nr, qr i * star (qr i)) * (∑ j : Fin nt, star (qt j) * qt j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr]
  have hr : (∑ i : Fin nr, qr i * star (qr i)) = ((∑ i : Fin nr, ‖qr i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht : (∑ j : Fin nt, star (qt j) * qt j) = ((∑ j : Fin nt, ‖qt j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hr, ht, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Nonnegativity of `echoUnitScnr` when `0 ≤ p0` and `0 < σSq`. -/
theorem echoUnitScnr_nonneg {nr nt : ℕ} (qr : Fin nr → ℂ) (qt : Fin nt → ℂ)
    {p0 σSq : ℝ} (hp0 : 0 ≤ p0) (hσ : 0 < σSq) :
    0 ≤ echoUnitScnr qr qt p0 σSq := by
  rw [echoUnitScnr_def, re_trace_steering_eq_norm_sq]
  positivity

/-- Strict positivity of `echoUnitScnr` for nonzero receive and transmit steering vectors when
`0 < p0` and `0 < σSq`. -/
theorem echoUnitScnr_pos {nr nt : ℕ} {qr : Fin nr → ℂ} {qt : Fin nt → ℂ}
    (hqr : qr ≠ 0) (hqt : qt ≠ 0) {p0 σSq : ℝ} (hp0 : 0 < p0) (hσ : 0 < σSq) :
    0 < echoUnitScnr qr qt p0 σSq := by
  rw [echoUnitScnr_def, re_trace_steering_eq_norm_sq]
  have hqr_pos : 0 < ∑ i : Fin nr, ‖qr i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, qr i ≠ 0 := Function.ne_iff.mp hqr
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖qr j‖) (Finset.mem_univ i))
  have hqt_pos : 0 < ∑ j : Fin nt, ‖qt j‖ ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, qt j ≠ 0 := Function.ne_iff.mp hqt
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖qt k‖) (Finset.mem_univ j))
  positivity

/-! ### Slepian-Bangs Fisher Information Matrix and Closed-Form Hadamard Blocks -/

/-- Slepian-Bangs Fisher information matrix `(2 / σSq) * Re(∂v̄ᴴ/∂b_i ⬝ ∂v̄/∂b_j)` for a circularly
symmetric complex Gaussian observation model of noise variance `σSq` and Jacobian columns `dV`. -/
noncomputable def slepianBangsFim {ι α : Type*} [Fintype α] (σSq : ℝ) (dV : ι → α → ℂ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (2 / σSq) * (star (dV i) ⬝ᵥ dV j).re

theorem slepianBangsFim_def {ι α : Type*} [Fintype α] (σSq : ℝ) (dV : ι → α → ℂ) :
    slepianBangsFim σSq dV = Matrix.of fun i j ↦ (2 / σSq) * (star (dV i) ⬝ᵥ dV j).re := by rfl

@[simp]
theorem slepianBangsFim_apply {ι α : Type*} [Fintype α] (σSq : ℝ) (dV : ι → α → ℂ) (i j : ι) :
    slepianBangsFim σSq dV i j = (2 / σSq) * (star (dV i) ⬝ᵥ dV j).re := by rfl

/-- Partial-derivative matrices of `echoMeanMatrix` with respect to the `3K` real target parameters
`b = (φ, p_Re, p_Im)` indexed by `Fin K ⊕ (Fin K ⊕ Fin K)`. -/
noncomputable def echoJacobianMat {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) :
    Fin K ⊕ (Fin K ⊕ Fin K) → Matrix (Fin nr) (Fin T) ℂ
  | Sum.inl k =>
      (((Real.sqrt (o k) : ℝ) : ℂ) * p k) •
        ((Matrix.vecMulVec (fun r ↦ dQr r k) (star fun u ↦ Qt u k) +
          Matrix.vecMulVec (fun r ↦ Qr r k) (star fun u ↦ dQt u k)) * X)
  | Sum.inr (Sum.inl k) =>
      ((Real.sqrt (o k) : ℝ) : ℂ) •
        (Matrix.vecMulVec (fun r ↦ Qr r k) (star fun u ↦ Qt u k) * X)
  | Sum.inr (Sum.inr k) =>
      (Complex.I * ((Real.sqrt (o k) : ℝ) : ℂ)) •
        (Matrix.vecMulVec (fun r ↦ Qr r k) (star fun u ↦ Qt u k) * X)

/-- Vectorized Jacobian columns `Matrix.vec (echoJacobianMat ...)` of `echoMeanVec` with respect to
`(φ, p_Re, p_Im)`. -/
noncomputable def echoJacobianVec {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ)
    (b : Fin K ⊕ (Fin K ⊕ Fin K)) : Fin T × Fin nr → ℂ :=
  Matrix.vec (echoJacobianMat o p Qr dQr Qt dQt X b)

theorem echoJacobianVec_def {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (b : Fin K ⊕ (Fin K ⊕ Fin K)) :
    echoJacobianVec o p Qr dQr Qt dQt X b =
      Matrix.vec (echoJacobianMat o p Qr dQr Qt dQt X b) := by rfl

private lemma echoMeanMatrix_apply_eq_sum {nr nt K T : ℕ} (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr : Matrix (Fin nr) (Fin K) ℂ) (Qt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (r : Fin nr) (t : Fin T) :
    echoMeanMatrix o p Qr Qt X r t =
      ∑ j : Fin K, (((Real.sqrt (o j) : ℝ) : ℂ) * p j) *
        ∑ u : Fin nt, (Qr r j * star (Qt u j)) * X u t := by
  simp only [echoMeanMatrix_def, effectiveTargetDiag_def, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]; ring
  · intro i _ hij; simp [hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (f' : ι → ℂ) (φ₀ : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) φ₀) :
    HasDerivAt (fun φ ↦ ∑ i ∈ s, f i φ) (∑ i ∈ s, f' i) φ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const φ₀ (0 : ℂ)
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact h1.add h2

/-- Entrywise `HasDerivAt` verification of the angular derivative block `echoJacobianMat` at
`Sum.inl k`: when column `k` of `Q_r` and column `k` of `Q_t` vary smoothly with angle `φ` at `φ₀`
with derivatives `dQr · k` and `dQt · k`, differentiating `echoMeanMatrix` with respect to `φ`
yields `echoJacobianMat o p Qr dQr Qt dQt X (Sum.inl k)`. -/
theorem hasDerivAt_echoMeanMatrix_angle {nr nt K T : ℕ}
    (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (k : Fin K) {φ₀ : ℝ}
    {qr : ℝ → Fin nr → ℂ} {qt : ℝ → Fin nt → ℂ}
    (hqr₀ : ∀ r, qr φ₀ r = Qr r k) (hqt₀ : ∀ u, qt φ₀ u = Qt u k)
    (hqr : ∀ r, HasDerivAt (fun φ ↦ qr φ r) (dQr r k) φ₀)
    (hqt : ∀ u, HasDerivAt (fun φ ↦ qt φ u) (dQt u k) φ₀)
    (r : Fin nr) (t : Fin T) :
    HasDerivAt
      (fun φ ↦ echoMeanMatrix o p
        (Matrix.of fun r' j ↦ if j = k then qr φ r' else Qr r' j)
        (Matrix.of fun u' j ↦ if j = k then qt φ u' else Qt u' j) X r t)
      (echoJacobianMat o p Qr dQr Qt dQt X (Sum.inl k) r t) φ₀ := by
  let g : Fin K → ℝ → ℂ := fun j φ ↦
    (((Real.sqrt (o j) : ℝ) : ℂ) * p j) *
      ∑ u : Fin nt,
        ((if j = k then qr φ r else Qr r j) *
          star (if j = k then qt φ u else Qt u j)) * X u t
  let g' : Fin K → ℂ := fun j ↦
    if j = k then
      (((Real.sqrt (o k) : ℝ) : ℂ) * p k) *
        ∑ u : Fin nt, (dQr r k * star (Qt u k) + Qr r k * star (dQt u k)) * X u t
    else 0
  have hfun :
      (fun φ ↦ echoMeanMatrix o p
        (Matrix.of fun r' j ↦ if j = k then qr φ r' else Qr r' j)
        (Matrix.of fun u' j ↦ if j = k then qt φ u' else Qt u' j) X r t) =
      fun φ ↦ ∑ j : Fin K, g j φ := by
    ext φ
    rw [echoMeanMatrix_apply_eq_sum]
    rfl
  have hval : (∑ j : Fin K, g' j) = echoJacobianMat o p Qr dQr Qt dQt X (Sum.inl k) r t := by
    rw [Finset.sum_eq_single k]
    · simp only [g', ↓reduceIte, echoJacobianMat, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    · intro j _ hjk; simp [g', hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hfun, ← hval]
  refine hasDerivAt_finset_sum Finset.univ g g' φ₀ fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [g, g', ↓reduceIte]
    have hsum :
        HasDerivAt (fun φ ↦ ∑ u : Fin nt, (qr φ r * star (qt φ u)) * X u t)
          (∑ u : Fin nt, (dQr r j * star (Qt u j) + Qr r j * star (dQt u j)) * X u t) φ₀ := by
      refine hasDerivAt_finset_sum Finset.univ
        (fun u φ ↦ (qr φ r * star (qt φ u)) * X u t)
        (fun u ↦ (dQr r j * star (Qt u j) + Qr r j * star (dQt u j)) * X u t) φ₀ fun u _ ↦ ?_
      have hprod := ((hqr r).mul (hqt u).star).mul_const (X u t)
      simpa [hqr₀ r, hqt₀ u] using hprod
    exact hsum.const_mul (((Real.sqrt (o j) : ℝ) : ℂ) * p j)
  · simp only [g, g', hjk, ↓reduceIte]
    exact hasDerivAt_const φ₀ _

/-- Exact real-linear increment of `echoMeanMatrix` under a perturbation `δRe + I * δIm` of the
`k`-th target reflection coefficient `p k`, matching `echoJacobianMat` on `p_Re` and `p_Im`. -/
theorem echoMeanMatrix_update_gain_sub {nr nt K T : ℕ}
    (o : Fin K → ℝ) (p : Fin K → ℂ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (X : Matrix (Fin nt) (Fin T) ℂ) (k : Fin K) (δRe δIm : ℝ) :
    echoMeanMatrix o (Function.update p k (p k + (δRe : ℂ) + Complex.I * (δIm : ℂ))) Qr Qt X -
        echoMeanMatrix o p Qr Qt X =
      δRe • echoJacobianMat o p Qr dQr Qt dQt X (Sum.inr (Sum.inl k)) +
        δIm • echoJacobianMat o p Qr dQr Qt dQt X (Sum.inr (Sum.inr k)) := by
  ext r t
  simp only [echoMeanMatrix_def, effectiveTargetDiag_def, echoJacobianMat, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hdiff :
      (∑ u : Fin nt,
        (∑ i : Fin K,
          (∑ j : Fin K, Qr r j *
            (if j = i then ↑√(o j) *
              Function.update p k (p k + ↑δRe + Complex.I * ↑δIm) j else 0)) *
            star (Qt u i)) * X u t) -
      (∑ u : Fin nt,
        (∑ i : Fin K,
          (∑ j : Fin K, Qr r j * (if j = i then ↑√(o j) * p j else 0)) *
            star (Qt u i)) * X u t) =
      ∑ u : Fin nt, Qr r k * (↑√(o k) * (↑δRe + Complex.I * ↑δIm)) * star (Qt u k) * X u t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Function.update_self]
          ring
        · intro j _ hjk; simp [hjk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      · intro j _ hjk; simp [hjk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    · intro i _ hik
      have hsame :
          (∑ j : Fin K, Qr r j *
            (if j = i then ↑√(o j) *
              Function.update p k (p k + ↑δRe + Complex.I * ↑δIm) j else 0)) =
          ∑ j : Fin K, Qr r j * (if j = i then ↑√(o j) * p j else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp [Function.update_of_ne hik]
        · simp [hji]
      rw [hsame, sub_self]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hdiff]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Closed-form complex `K × K` angle-gain cross Fisher submatrix `F_{12}` derived from the
Slepian-Bangs formula. -/
noncomputable def fimBlock12 {nr nt K : ℕ} (T : ℕ) (Qr dQr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt dQt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ) (p : Fin K → ℂ)
    (RX : Matrix (Fin nt) (Fin nt) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  let Po := effectiveTargetDiag o p
  let Do := sensingWeightDiag o
  Matrix.hadamard ((T : ℂ) • (dQrᴴ * Qr)) (Poᴴ * (Qtᴴ * RX * Qt)ᵀ * Do) +
    Matrix.hadamard ((T : ℂ) • (Qrᴴ * Qr)) (Poᴴ * (Qtᴴ * RX * dQt)ᵀ * Do)

theorem fimBlock12_def {nr nt K : ℕ} (T : ℕ) (Qr dQr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt dQt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ) (p : Fin K → ℂ)
    (RX : Matrix (Fin nt) (Fin nt) ℂ) :
    fimBlock12 T Qr dQr Qt dQt o p RX =
      Matrix.hadamard ((T : ℂ) • (dQrᴴ * Qr))
        ((effectiveTargetDiag o p)ᴴ * (Qtᴴ * RX * Qt)ᵀ * sensingWeightDiag o) +
      Matrix.hadamard ((T : ℂ) • (Qrᴴ * Qr))
        ((effectiveTargetDiag o p)ᴴ * (Qtᴴ * RX * dQt)ᵀ * sensingWeightDiag o) := by rfl

/-- Closed-form complex `K × K` gain-gain Fisher submatrix `F_{22}` derived from the Slepian-Bangs
formula. -/
noncomputable def fimBlock22 {nr nt K : ℕ} (T : ℕ) (Qr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ)
    (RX : Matrix (Fin nt) (Fin nt) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  let Do := sensingWeightDiag o
  Matrix.hadamard ((T : ℂ) • (Qrᴴ * Qr)) (Do * (Qtᴴ * RX * Qt)ᵀ * Do)

theorem fimBlock22_def {nr nt K : ℕ} (T : ℕ) (Qr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ)
    (RX : Matrix (Fin nt) (Fin nt) ℂ) :
    fimBlock22 T Qr Qt o RX =
      Matrix.hadamard ((T : ℂ) • (Qrᴴ * Qr))
        (sensingWeightDiag o * (Qtᴴ * RX * Qt)ᵀ * sensingWeightDiag o) := by rfl

/-- Closed-form complex `K × K` angle-angle Fisher submatrix `F_{11}` derived from the
Slepian-Bangs formula. -/
noncomputable def fimBlock11 {nr nt K : ℕ} (T : ℕ) (Qr dQr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt dQt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ) (p : Fin K → ℂ)
    (RX : Matrix (Fin nt) (Fin nt) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  let Po := effectiveTargetDiag o p
  Matrix.hadamard ((T : ℂ) • (dQrᴴ * dQr)) (Poᴴ * (Qtᴴ * RX * Qt)ᵀ * Po) +
    Matrix.hadamard ((T : ℂ) • (dQrᴴ * Qr)) (Poᴴ * (dQtᴴ * RX * Qt)ᵀ * Po) +
    Matrix.hadamard ((T : ℂ) • (Qrᴴ * Qr)) (Poᴴ * (dQtᴴ * RX * dQt)ᵀ * Po) +
    Matrix.hadamard ((T : ℂ) • (Qrᴴ * dQr)) (Poᴴ * (Qtᴴ * RX * dQt)ᵀ * Po)

theorem fimBlock11_def {nr nt K : ℕ} (T : ℕ) (Qr dQr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt dQt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ) (p : Fin K → ℂ)
    (RX : Matrix (Fin nt) (Fin nt) ℂ) :
    fimBlock11 T Qr dQr Qt dQt o p RX =
      Matrix.hadamard ((T : ℂ) • (dQrᴴ * dQr))
        ((effectiveTargetDiag o p)ᴴ * (Qtᴴ * RX * Qt)ᵀ * effectiveTargetDiag o p) +
      Matrix.hadamard ((T : ℂ) • (dQrᴴ * Qr))
        ((effectiveTargetDiag o p)ᴴ * (dQtᴴ * RX * Qt)ᵀ * effectiveTargetDiag o p) +
      Matrix.hadamard ((T : ℂ) • (Qrᴴ * Qr))
        ((effectiveTargetDiag o p)ᴴ * (dQtᴴ * RX * dQt)ᵀ * effectiveTargetDiag o p) +
      Matrix.hadamard ((T : ℂ) • (Qrᴴ * dQr))
        ((effectiveTargetDiag o p)ᴴ * (Qtᴴ * RX * dQt)ᵀ * effectiveTargetDiag o p) := by rfl

/-- Entrywise specification of the real `3K × 3K` block Fisher information matrix built from
complex `K × K` subblocks `F11`, `F12`, `F22`. -/
noncomputable def fisherInfoEntry {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ) :
    Fin K ⊕ (Fin K ⊕ Fin K) → Fin K ⊕ (Fin K ⊕ Fin K) → ℝ
  | Sum.inl i, Sum.inl j => (2 / σSq) * (F11 i j).re
  | Sum.inl i, Sum.inr (Sum.inl j) => (2 / σSq) * (F12 i j).re
  | Sum.inl i, Sum.inr (Sum.inr j) => -(2 / σSq) * (F12 i j).im
  | Sum.inr (Sum.inl i), Sum.inl j => (2 / σSq) * (F12 j i).re
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (2 / σSq) * (F22 i j).re
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr j) => -(2 / σSq) * (F22 i j).im
  | Sum.inr (Sum.inr i), Sum.inl j => -(2 / σSq) * (F12 j i).im
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inl j) => -(2 / σSq) * (F22 j i).im
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => (2 / σSq) * (F22 i j).re

/-- Real `3K × 3K` block Fisher information matrix assembled from `F11`, `F12`, and `F22`. -/
noncomputable def fisherInfoMatrix {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin K ⊕ (Fin K ⊕ Fin K)) (Fin K ⊕ (Fin K ⊕ Fin K)) ℝ :=
  Matrix.of (fisherInfoEntry σSq F11 F12 F22)

theorem fisherInfoMatrix_def {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ) :
    fisherInfoMatrix σSq F11 F12 F22 = Matrix.of (fisherInfoEntry σSq F11 F12 F22) := by rfl

@[simp]
theorem fisherInfoMatrix_inl_inl {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inl i) (Sum.inl j) = (2 / σSq) * (F11 i j).re := by rfl

@[simp]
theorem fisherInfoMatrix_inl_inr_inl {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inl i) (Sum.inr (Sum.inl j)) =
      (2 / σSq) * (F12 i j).re := by rfl

@[simp]
theorem fisherInfoMatrix_inl_inr_inr {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inl i) (Sum.inr (Sum.inr j)) =
      -(2 / σSq) * (F12 i j).im := by rfl

@[simp]
theorem fisherInfoMatrix_inr_inl_inl {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inr (Sum.inl i)) (Sum.inl j) =
      (2 / σSq) * (F12 j i).re := by rfl

@[simp]
theorem fisherInfoMatrix_inr_inl_inr_inl {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) =
      (2 / σSq) * (F22 i j).re := by rfl

@[simp]
theorem fisherInfoMatrix_inr_inl_inr_inr {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) =
      -(2 / σSq) * (F22 i j).im := by rfl

@[simp]
theorem fisherInfoMatrix_inr_inr_inl {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inr (Sum.inr i)) (Sum.inl j) =
      -(2 / σSq) * (F12 j i).im := by rfl

@[simp]
theorem fisherInfoMatrix_inr_inr_inr_inl {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) =
      -(2 / σSq) * (F22 j i).im := by rfl

@[simp]
theorem fisherInfoMatrix_inr_inr_inr_inr {K : ℕ} (σSq : ℝ) (F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ)
    (i j : Fin K) :
    fisherInfoMatrix σSq F11 F12 F22 (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) =
      (2 / σSq) * (F22 i j).re := by rfl

/-- Complete `3K × 3K` real radar Fisher information matrix assembled from `fimBlock11`,
`fimBlock12`, and `fimBlock22` for transmit covariance matrix `RX`. -/
noncomputable def radarFisherInfo {nr nt K : ℕ} (T : ℕ) (σSq : ℝ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (o : Fin K → ℝ) (p : Fin K → ℂ) (RX : Matrix (Fin nt) (Fin nt) ℂ) :
    Matrix (Fin K ⊕ (Fin K ⊕ Fin K)) (Fin K ⊕ (Fin K ⊕ Fin K)) ℝ :=
  fisherInfoMatrix σSq (fimBlock11 T Qr dQr Qt dQt o p RX)
    (fimBlock12 T Qr dQr Qt dQt o p RX) (fimBlock22 T Qr Qt o RX)

theorem radarFisherInfo_def {nr nt K : ℕ} (T : ℕ) (σSq : ℝ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (o : Fin K → ℝ) (p : Fin K → ℂ) (RX : Matrix (Fin nt) (Fin nt) ℂ) :
    radarFisherInfo T σSq Qr dQr Qt dQt o p RX =
      fisherInfoMatrix σSq (fimBlock11 T Qr dQr Qt dQt o p RX)
        (fimBlock12 T Qr dQr Qt dQt o p RX) (fimBlock22 T Qr Qt o RX) := by rfl

private lemma rankOne_echo_inner {nr nt K T : ℕ} {RX : Matrix (Fin nt) (Fin nt) ℂ}
    {X : Matrix (Fin nt) (Fin T) ℂ} (hX : X * Xᴴ = (T : ℂ) • RX)
    (A B : Matrix (Fin nr) (Fin K) ℂ) (C D : Matrix (Fin nt) (Fin K) ℂ)
    (c₁ c₂ : ℂ) (i j : Fin K) :
    star (Matrix.vec (c₁ • (Matrix.vecMulVec (fun r ↦ A r i) (star fun u ↦ C u i) * X))) ⬝ᵥ
        Matrix.vec (c₂ • (Matrix.vecMulVec (fun r ↦ B r j) (star fun v ↦ D v j) * X)) =
      star c₁ * ((T : ℂ) * (Aᴴ * B) i j * ((Dᴴ * RX * C)ᵀ) i j) * c₂ := by
  rw [Matrix.star_vec_dotProduct_vec]
  have hcell : ∀ u v : Fin nt, (∑ t : Fin T, X v t * star (X u t)) = (T : ℂ) * RX v u := by
    intro u v
    have h0 := congrFun (congrFun hX v) u
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply] using h0
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_sum,
    star_star, Matrix.transpose_apply]
  calc
    (∑ t : Fin T, ∑ r : Fin nr,
        (star c₁ * ∑ u : Fin nt, (star (A r i) * C u i) * star (X u t)) *
          (c₂ * ∑ v : Fin nt, (B r j * star (D v j)) * X v t))
      = ∑ r : Fin nr, (star (A r i) * B r j) *
          ∑ v : Fin nt, ∑ u : Fin nt,
            star c₁ * star (D v j) * (∑ t : Fin T, X v t * star (X u t)) * C u i * c₂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    _ = ∑ r : Fin nr, (star (A r i) * B r j) *
          ∑ v : Fin nt, ∑ u : Fin nt,
            star c₁ * star (D v j) * ((T : ℂ) * RX v u) * C u i * c₂ := by
      simp_rw [hcell]
    _ = star c₁ * ((T : ℂ) * (∑ r : Fin nr, star (A r i) * B r j) *
          (∑ u : Fin nt, (∑ v : Fin nt, star (D v j) * RX v u) * C u i)) * c₂ := by
      have hfac : ∀ (S₁ S₂ : ℂ), star c₁ * ((T : ℂ) * S₁ * S₂) * c₂ =
          S₁ * (star c₁ * (T : ℂ) * c₂ * S₂) := fun _ _ ↦ by ring
      rw [hfac, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    _ = star c₁ * ((T : ℂ) * (Aᴴ * B) i j * ((Dᴴ * RX * C)ᵀ) i j) * c₂ := by
      rfl

private lemma diag_mul_apply_mul_diag {K : ℕ} (d₁ d₂ : Fin K → ℂ)
    (M : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) i j = d₁ i * M i j * d₂ j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [mul_assoc]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj; simp [hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Exact Slepian-Bangs FIM theorem: whenever the coherent block transmit matrix `X` has sample
covariance `(T : ℂ)⁻¹ • (X * Xᴴ) = RX` (written `X * Xᴴ = (T : ℂ) • RX`), the Slepian-Bangs Fisher
information matrix of `echoJacobianVec` equals `radarFisherInfo`. -/
theorem slepianBangsFim_echo_eq_radarFisherInfo {nr nt K T : ℕ} (σSq : ℝ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (o : Fin K → ℝ) (p : Fin K → ℂ)
    {X : Matrix (Fin nt) (Fin T) ℂ} {RX : Matrix (Fin nt) (Fin nt) ℂ}
    (hX : X * Xᴴ = (T : ℂ) • RX) :
    slepianBangsFim σSq (echoJacobianVec o p Qr dQr Qt dQt X) =
      radarFisherInfo T σSq Qr dQr Qt dQt o p RX := by
  have hPo_diag : (effectiveTargetDiag o p)ᴴ =
      Matrix.diagonal fun i ↦ star (((Real.sqrt (o i) : ℝ) : ℂ) * p i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [effectiveTargetDiag_def]
    · simp [effectiveTargetDiag_def, hij, Ne.symm hij]
  have hDo_star : ∀ i : Fin K, star ((Real.sqrt (o i) : ℝ) : ℂ) = ((Real.sqrt (o i) : ℝ) : ℂ) :=
    fun i ↦ by simp
  have hF22_eq : ∀ i j : Fin K,
      star (echoJacobianVec o p Qr dQr Qt dQt X (Sum.inr (Sum.inl i))) ⬝ᵥ
          echoJacobianVec o p Qr dQr Qt dQt X (Sum.inr (Sum.inl j)) =
        fimBlock22 T Qr Qt o RX i j := by
    intro i j
    rw [echoJacobianVec_def, echoJacobianVec_def, echoJacobianMat, echoJacobianMat,
      rankOne_echo_inner hX Qr Qr Qt Qt _ _ i j, hDo_star i, fimBlock22_def,
      Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul, sensingWeightDiag_def,
      diag_mul_apply_mul_diag]
    ring
  have hF12_eq : ∀ i j : Fin K,
      star (echoJacobianVec o p Qr dQr Qt dQt X (Sum.inl i)) ⬝ᵥ
          echoJacobianVec o p Qr dQr Qt dQt X (Sum.inr (Sum.inl j)) =
        fimBlock12 T Qr dQr Qt dQt o p RX i j := by
    intro i j
    rw [echoJacobianVec_def, echoJacobianVec_def, echoJacobianMat, echoJacobianMat]
    have hsplit :
        Matrix.vec ((((Real.sqrt (o i) : ℝ) : ℂ) * p i) •
          ((Matrix.vecMulVec (fun r ↦ dQr r i) (star fun u ↦ Qt u i) +
            Matrix.vecMulVec (fun r ↦ Qr r i) (star fun u ↦ dQt u i)) * X)) =
        Matrix.vec ((((Real.sqrt (o i) : ℝ) : ℂ) * p i) •
          (Matrix.vecMulVec (fun r ↦ dQr r i) (star fun u ↦ Qt u i) * X)) +
        Matrix.vec ((((Real.sqrt (o i) : ℝ) : ℂ) * p i) •
          (Matrix.vecMulVec (fun r ↦ Qr r i) (star fun u ↦ dQt u i) * X)) := by
      rw [Matrix.add_mul, smul_add, Matrix.vec_add]
    rw [hsplit, star_add, add_dotProduct,
      rankOne_echo_inner hX dQr Qr Qt Qt _ _ i j,
      rankOne_echo_inner hX Qr Qr dQt Qt _ _ i j,
      fimBlock12_def, Matrix.add_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hPo_diag,
      sensingWeightDiag_def, diag_mul_apply_mul_diag, diag_mul_apply_mul_diag]
    ring
  have hF11_eq : ∀ i j : Fin K,
      star (echoJacobianVec o p Qr dQr Qt dQt X (Sum.inl i)) ⬝ᵥ
          echoJacobianVec o p Qr dQr Qt dQt X (Sum.inl j) =
        fimBlock11 T Qr dQr Qt dQt o p RX i j := by
    intro i j
    rw [echoJacobianVec_def, echoJacobianVec_def, echoJacobianMat, echoJacobianMat]
    have hsplit : ∀ k : Fin K,
        Matrix.vec ((((Real.sqrt (o k) : ℝ) : ℂ) * p k) •
          ((Matrix.vecMulVec (fun r ↦ dQr r k) (star fun u ↦ Qt u k) +
            Matrix.vecMulVec (fun r ↦ Qr r k) (star fun u ↦ dQt u k)) * X)) =
        Matrix.vec ((((Real.sqrt (o k) : ℝ) : ℂ) * p k) •
          (Matrix.vecMulVec (fun r ↦ dQr r k) (star fun u ↦ Qt u k) * X)) +
        Matrix.vec ((((Real.sqrt (o k) : ℝ) : ℂ) * p k) •
          (Matrix.vecMulVec (fun r ↦ Qr r k) (star fun u ↦ dQt u k) * X)) := fun k ↦ by
      rw [Matrix.add_mul, smul_add, Matrix.vec_add]
    rw [hsplit i, hsplit j, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      rankOne_echo_inner hX dQr dQr Qt Qt _ _ i j,
      rankOne_echo_inner hX dQr Qr Qt dQt _ _ i j,
      rankOne_echo_inner hX Qr dQr dQt Qt _ _ i j,
      rankOne_echo_inner hX Qr Qr dQt dQt _ _ i j,
      fimBlock11_def, hPo_diag, effectiveTargetDiag_def]
    simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul,
      diag_mul_apply_mul_diag]
    ring
  have him_vec : ∀ k : Fin K,
      echoJacobianVec o p Qr dQr Qt dQt X (Sum.inr (Sum.inr k)) =
        Complex.I • echoJacobianVec o p Qr dQr Qt dQt X (Sum.inr (Sum.inl k)) := fun k ↦ by
    ext ij
    simp [echoJacobianVec_def, echoJacobianMat, Complex.real_smul, mul_assoc]
  have hstar_dot_comm : ∀ u v : Fin T × Fin nr → ℂ, star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
    intro u v
    simp [dotProduct, star_sum, mul_comm]
  ext a b
  rw [slepianBangsFim_apply, radarFisherInfo_def]
  rcases a with i | (i | i) <;> rcases b with j | (j | j)
  · simp [hF11_eq i j]
  · simp [hF12_eq i j]
  · rw [him_vec j, dotProduct_smul, smul_eq_mul, hF12_eq i j]
    simp [Complex.mul_re]
  · rw [hstar_dot_comm, hF12_eq j i]
    simp
  · simp [hF22_eq i j]
  · rw [him_vec j, dotProduct_smul, smul_eq_mul, hF22_eq i j]
    simp [Complex.mul_re]
  · rw [him_vec i, star_smul, smul_dotProduct, smul_eq_mul, hstar_dot_comm, hF12_eq j i]
    simp [Complex.mul_re]
  · rw [him_vec i, star_smul, smul_dotProduct, smul_eq_mul, hstar_dot_comm, hF22_eq j i]
    simp [Complex.mul_re]
  · rw [him_vec i, him_vec j, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hF22_eq i j]
    simp [Complex.mul_re]

/-- Symmetry of `fisherInfoMatrix σSq F11 F12 F22` whenever `F11` and `F22` are Hermitian. -/
theorem isSymm_fisherInfoMatrix {K : ℕ} (σSq : ℝ) {F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ}
    (h11 : F11.IsHermitian) (h22 : F22.IsHermitian) :
    (fisherInfoMatrix σSq F11 F12 F22).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · have hij : star (F11 i j) = F11 j i := congrFun (congrFun h11 j) i
    have hre := congrArg Complex.re hij
    simp only [Complex.star_def, Complex.conj_re] at hre
    simp [hre]
  · simp
  · simp
  · simp
  · have hij : star (F22 i j) = F22 j i := congrFun (congrFun h22 j) i
    have hre := congrArg Complex.re hij
    simp only [Complex.star_def, Complex.conj_re] at hre
    simp [hre]
  · simp
  · simp
  · simp
  · have hij : star (F22 i j) = F22 j i := congrFun (congrFun h22 j) i
    have hre := congrArg Complex.re hij
    simp only [Complex.star_def, Complex.conj_re] at hre
    simp [hre]

/-- Positive semidefiniteness of `fisherInfoMatrix σSq F11 F12 F22` from positive semidefiniteness
of the `2K × 2K` complex block matrix `fromBlocks F11 F12 F12ᴴ F22` and `0 < σSq`. -/
theorem posSemidef_fisherInfoMatrix_of_fromBlocks {K : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {F11 F12 F22 : Matrix (Fin K) (Fin K) ℂ}
    (hBlock : (Matrix.fromBlocks F11 F12 F12ᴴ F22).PosSemidef) :
    (fisherInfoMatrix σSq F11 F12 F22).PosSemidef := by
  have h11 : F11.IsHermitian := by
    have hH := hBlock.1
    ext i j
    have hij := congrFun (congrFun hH (Sum.inl i)) (Sum.inl j)
    simpa using hij
  have h22 : F22.IsHermitian := by
    have hH := hBlock.1
    ext i j
    have hij := congrFun (congrFun hH (Sum.inr i)) (Sum.inr j)
    simpa using hij
  have hsymm : (fisherInfoMatrix σSq F11 F12 F22).IsSymm :=
    isSymm_fisherInfoMatrix σSq h11 h22
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm ?_
  intro z
  let x : Fin K → ℝ := z ∘ Sum.inl
  let y₁ : Fin K → ℝ := z ∘ Sum.inr ∘ Sum.inl
  let y₂ : Fin K → ℝ := z ∘ Sum.inr ∘ Sum.inr
  have hz : z = Sum.elim x (Sum.elim y₁ y₂) := by
    ext i
    rcases i with i | (i | i) <;> rfl
  rw [hz]
  let w : Fin K ⊕ Fin K → ℂ := Sum.elim (fun i ↦ (x i : ℂ)) (fun i ↦ ⟨y₁ i, y₂ i⟩)
  have hw := hBlock.re_dotProduct_nonneg w
  have h22_im : ∀ i j : Fin K, (F22 j i).im = -(F22 i j).im := by
    intro i j
    have hij : star (F22 i j) = F22 j i := congrFun (congrFun h22 j) i
    have him := congrArg Complex.im hij
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  let xC : Fin K → ℂ := fun i ↦ (x i : ℂ)
  let yC : Fin K → ℂ := fun i ↦ ⟨y₁ i, y₂ i⟩
  have hw_eq : w = Sum.elim xC yC := rfl
  have hC_quad :
      (star w ⬝ᵥ Matrix.fromBlocks F11 F12 F12ᴴ F22 *ᵥ w) =
        (star xC ⬝ᵥ F11 *ᵥ xC) + (star xC ⬝ᵥ F12 *ᵥ yC) +
          (star yC ⬝ᵥ F12ᴴ *ᵥ xC) + (star yC ⬝ᵥ F22 *ᵥ yC) := by
    rw [hw_eq]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have hRe_quad :
      RCLike.re (star w ⬝ᵥ Matrix.fromBlocks F11 F12 F12ᴴ F22 *ᵥ w) =
        (∑ i : Fin K, ∑ j : Fin K, x i * (F11 i j).re * x j) +
        (∑ i : Fin K, ∑ j : Fin K, x i * ((F12 i j).re * y₁ j - (F12 i j).im * y₂ j)) +
        (∑ i : Fin K, ∑ j : Fin K, (y₁ i * (F12 j i).re - y₂ i * (F12 j i).im) * x j) +
        (∑ i : Fin K, ∑ j : Fin K,
          (y₁ i * (F22 i j).re * y₁ j + y₂ i * (F22 i j).re * y₂ j -
           y₁ i * (F22 i j).im * y₂ j + y₂ i * (F22 i j).im * y₁ j)) := by
    change (star w ⬝ᵥ Matrix.fromBlocks F11 F12 F12ᴴ F22 *ᵥ w).re = _
    rw [hC_quad, Complex.add_re, Complex.add_re, Complex.add_re]
    have hb11 : (star xC ⬝ᵥ F11 *ᵥ xC).re =
        ∑ i : Fin K, ∑ j : Fin K, x i * (F11 i j).re * x j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum, xC]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re]
      ring
    have hb12 : (star xC ⬝ᵥ F12 *ᵥ yC).re =
        ∑ i : Fin K, ∑ j : Fin K, x i * ((F12 i j).re * y₁ j - (F12 i j).im * y₂ j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum,
        xC, yC]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re]
    have hb21 : (star yC ⬝ᵥ F12ᴴ *ᵥ xC).re =
        ∑ i : Fin K, ∑ j : Fin K, (y₁ i * (F12 j i).re - y₂ i * (F12 j i).im) * x j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Finset.mul_sum, xC, yC]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re]
      ring
    have hb22 : (star yC ⬝ᵥ F22 *ᵥ yC).re =
        ∑ i : Fin K, ∑ j : Fin K,
          (y₁ i * (F22 i j).re * y₁ j + y₂ i * (F22 i j).re * y₂ j -
           y₁ i * (F22 i j).im * y₂ j + y₂ i * (F22 i j).im * y₁ j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum, yC]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re]
      ring
    rw [hb11, hb12, hb21, hb22]
  have hx_block :
      (∑ i : Fin K, x i *
        (∑ j : Fin K, (2 / σSq) * (F11 i j).re * x j +
          (∑ j : Fin K, (2 / σSq) * (F12 i j).re * y₁ j +
            ∑ j : Fin K, -(2 / σSq) * (F12 i j).im * y₂ j))) =
      (2 / σSq) *
        ((∑ i : Fin K, ∑ j : Fin K, x i * (F11 i j).re * x j) +
         (∑ i : Fin K, ∑ j : Fin K, x i * ((F12 i j).re * y₁ j - (F12 i j).im * y₂ j))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hy1_block :
      (∑ i : Fin K, y₁ i *
        (∑ j : Fin K, (2 / σSq) * (F12 j i).re * x j +
          (∑ j : Fin K, (2 / σSq) * (F22 i j).re * y₁ j +
            ∑ j : Fin K, -(2 / σSq) * (F22 i j).im * y₂ j))) =
      (2 / σSq) *
        ((∑ i : Fin K, ∑ j : Fin K, y₁ i * (F12 j i).re * x j) +
         (∑ i : Fin K, ∑ j : Fin K,
           (y₁ i * (F22 i j).re * y₁ j - y₁ i * (F22 i j).im * y₂ j))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hy2_block :
      (∑ i : Fin K, y₂ i *
        (∑ j : Fin K, -(2 / σSq) * (F12 j i).im * x j +
          (∑ j : Fin K, -(2 / σSq) * (F22 j i).im * y₁ j +
            ∑ j : Fin K, (2 / σSq) * (F22 i j).re * y₂ j))) =
      (2 / σSq) *
        ((∑ i : Fin K, ∑ j : Fin K, -(y₂ i * (F12 j i).im * x j)) +
         (∑ i : Fin K, ∑ j : Fin K,
           (y₂ i * (F22 i j).re * y₂ j + y₂ i * (F22 i j).im * y₁ j))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [h22_im i j]; ring
  have hLHS :
      (star (Sum.elim x (Sum.elim y₁ y₂)) ⬝ᵥ
        fisherInfoMatrix σSq F11 F12 F22 *ᵥ Sum.elim x (Sum.elim y₁ y₂)) =
      (∑ i : Fin K, x i *
        (∑ j : Fin K, (2 / σSq) * (F11 i j).re * x j +
          (∑ j : Fin K, (2 / σSq) * (F12 i j).re * y₁ j +
            ∑ j : Fin K, -(2 / σSq) * (F12 i j).im * y₂ j))) +
      (∑ i : Fin K, y₁ i *
        (∑ j : Fin K, (2 / σSq) * (F12 j i).re * x j +
          (∑ j : Fin K, (2 / σSq) * (F22 i j).re * y₁ j +
            ∑ j : Fin K, -(2 / σSq) * (F22 i j).im * y₂ j))) +
      (∑ i : Fin K, y₂ i *
        (∑ j : Fin K, -(2 / σSq) * (F12 j i).im * x j +
          (∑ j : Fin K, -(2 / σSq) * (F22 j i).im * y₁ j +
            ∑ j : Fin K, (2 / σSq) * (F22 i j).re * y₂ j))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      star_trivial, fisherInfoMatrix_inl_inl, fisherInfoMatrix_inl_inr_inl,
      fisherInfoMatrix_inl_inr_inr, fisherInfoMatrix_inr_inl_inl,
      fisherInfoMatrix_inr_inl_inr_inl, fisherInfoMatrix_inr_inl_inr_inr,
      fisherInfoMatrix_inr_inr_inl, fisherInfoMatrix_inr_inr_inr_inl,
      fisherInfoMatrix_inr_inr_inr_inr]
    ring
  have hcombine1 :
      (∑ i : Fin K, ∑ j : Fin K, y₁ i * (F12 j i).re * x j) +
        (∑ i : Fin K, ∑ j : Fin K, -(y₂ i * (F12 j i).im * x j)) =
      ∑ i : Fin K, ∑ j : Fin K, (y₁ i * (F12 j i).re - y₂ i * (F12 j i).im) * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcombine2 :
      (∑ i : Fin K, ∑ j : Fin K, (y₁ i * (F22 i j).re * y₁ j - y₁ i * (F22 i j).im * y₂ j)) +
        (∑ i : Fin K, ∑ j : Fin K, (y₂ i * (F22 i j).re * y₂ j + y₂ i * (F22 i j).im * y₁ j)) =
      ∑ i : Fin K, ∑ j : Fin K,
        (y₁ i * (F22 i j).re * y₁ j + y₂ i * (F22 i j).re * y₂ j -
         y₁ i * (F22 i j).im * y₂ j + y₂ i * (F22 i j).im * y₁ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad :
      (star (Sum.elim x (Sum.elim y₁ y₂)) ⬝ᵥ
        fisherInfoMatrix σSq F11 F12 F22 *ᵥ Sum.elim x (Sum.elim y₁ y₂)) =
      (2 / σSq) * RCLike.re (star w ⬝ᵥ (Matrix.fromBlocks F11 F12 F12ᴴ F22 *ᵥ w)) := by
    rw [hLHS, hx_block, hy1_block, hy2_block, hRe_quad, ← mul_add, ← mul_add]
    congr 1
    linarith [hcombine1, hcombine2]
  rw [hquad]
  exact mul_nonneg (by positivity) (by simpa using hw)

private noncomputable def fimRowBasis {nr nt K : ℕ} (Qr dQr : Matrix (Fin nr) (Fin K) ℂ)
    (Qt dQt : Matrix (Fin nt) (Fin K) ℂ) (o : Fin K → ℝ) (p : Fin K → ℂ) :
    Fin K ⊕ Fin K → Fin nr → Fin nt → ℂ
  | Sum.inl k, r, u =>
      (((Real.sqrt (o k) : ℝ) : ℂ) * p k) * (dQr r k * star (Qt u k) + Qr r k * star (dQt u k))
  | Sum.inr k, r, u =>
      ((Real.sqrt (o k) : ℝ) : ℂ) * (Qr r k * star (Qt u k))

private lemma fromBlocks_fimBlocks_entry_eq {nr nt K : ℕ} (T : ℕ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (o : Fin K → ℝ) (p : Fin K → ℂ) {RX : Matrix (Fin nt) (Fin nt) ℂ} (hRX : RX.IsHermitian)
    (a b : Fin K ⊕ Fin K) :
    Matrix.fromBlocks (fimBlock11 T Qr dQr Qt dQt o p RX)
        (fimBlock12 T Qr dQr Qt dQt o p RX)
        (fimBlock12 T Qr dQr Qt dQt o p RX)ᴴ
        (fimBlock22 T Qr Qt o RX) a b =
      (T : ℂ) * ∑ r : Fin nr, ∑ v : Fin nt, ∑ u : Fin nt,
        star (fimRowBasis Qr dQr Qt dQt o p a r u) * RX v u *
          fimRowBasis Qr dQr Qt dQt o p b r v := by
  have hRX_cell : ∀ u v : Fin nt, star (RX u v) = RX v u := fun u v ↦
    congrFun (congrFun hRX v) u
  have h_ofReal_star : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
  have h_nat_star : star (T : ℂ) = (T : ℂ) := Complex.conj_natCast T
  have hPo_diag : (effectiveTargetDiag o p)ᴴ =
      Matrix.diagonal fun i ↦ star (((Real.sqrt (o i) : ℝ) : ℂ) * p i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [effectiveTargetDiag_def]
    · simp [effectiveTargetDiag_def, hij, Ne.symm hij]
  have hterm : ∀ (A B : Matrix (Fin nr) (Fin K) ℂ) (C D : Matrix (Fin nt) (Fin K) ℂ)
      (c₁ c₂ : ℂ) (i j : Fin K),
      (T : ℂ) * (Aᴴ * B) i j * (c₁ * ((Dᴴ * RX * C)ᵀ) i j * c₂) =
        (T : ℂ) * ∑ r : Fin nr, ∑ v : Fin nt, ∑ u : Fin nt,
          (c₁ * star (A r i) * C u i) * RX v u * (c₂ * B r j * star (D v j)) := by
    intro A B C D c₁ c₂ i j
    rw [mul_assoc ((T : ℂ))]
    congr 1
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rcases a with i | i <;> rcases b with j | j
  · rw [Matrix.fromBlocks_apply₁₁, fimBlock11_def, hPo_diag]
    simp only [effectiveTargetDiag_def, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, diag_mul_apply_mul_diag, fimRowBasis]
    rw [hterm dQr dQr Qt Qt _ _ i j, hterm dQr Qr Qt dQt _ _ i j,
      hterm Qr Qr dQt dQt _ _ i j, hterm Qr dQr dQt Qt _ _ i j]
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [star_mul', star_add, star_star]
    ring
  · rw [Matrix.fromBlocks_apply₁₂, fimBlock12_def, hPo_diag]
    simp only [sensingWeightDiag_def, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, diag_mul_apply_mul_diag, fimRowBasis]
    rw [hterm dQr Qr Qt Qt _ _ i j, hterm Qr Qr dQt Qt _ _ i j]
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [star_mul', star_add, star_star]
    ring
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, fimBlock12_def, hPo_diag]
    simp only [sensingWeightDiag_def, Matrix.add_apply, Matrix.hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, diag_mul_apply_mul_diag, fimRowBasis]
    have hconj : ∀ (A : Matrix (Fin nr) (Fin K) ℂ) (C : Matrix (Fin nt) (Fin K) ℂ),
        star ((T : ℂ) * (Aᴴ * Qr) j i *
          (star (((Real.sqrt (o j) : ℝ) : ℂ) * p j) * ((Qtᴴ * RX * C)ᵀ) j i *
            ((Real.sqrt (o i) : ℝ) : ℂ))) =
        (T : ℂ) * (Qrᴴ * A) i j *
          (((Real.sqrt (o i) : ℝ) : ℂ) * ((Cᴴ * RX * Qt)ᵀ) i j *
            (((Real.sqrt (o j) : ℝ) : ℂ) * p j)) := by
      intro A C
      have h1 : star ((Aᴴ * Qr) j i) = (Qrᴴ * A) i j := by
        simp [Matrix.mul_apply, star_sum, mul_comm]
      have h2 : star (((Qtᴴ * RX * C)ᵀ) j i) = ((Cᴴ * RX * Qt)ᵀ) i j := by
        simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hRX_cell u v]
        ring
      simp only [star_mul', star_star, h_nat_star, h_ofReal_star, h1, h2]
      ring
    rw [star_add, hconj dQr Qt, hconj Qr dQt, hterm Qr dQr Qt Qt _ _ i j,
      hterm Qr Qr Qt dQt _ _ i j]
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [star_mul', star_star, h_ofReal_star]
    ring
  · rw [Matrix.fromBlocks_apply₂₂, fimBlock22_def]
    simp only [sensingWeightDiag_def, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul,
      diag_mul_apply_mul_diag, fimRowBasis]
    rw [hterm Qr Qr Qt Qt _ _ i j]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [star_mul', star_star, h_ofReal_star]
    ring

/-- Unconditional positive semidefiniteness of the `2K × 2K` complex block matrix
`fromBlocks F11 F12 F12ᴴ F22` for any positive semidefinite transmit covariance `RX`. -/
theorem posSemidef_fromBlocks_fimBlocks {nr nt K : ℕ} (T : ℕ)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (o : Fin K → ℝ) (p : Fin K → ℂ)
    {RX : Matrix (Fin nt) (Fin nt) ℂ} (hRX : RX.PosSemidef) :
    (Matrix.fromBlocks (fimBlock11 T Qr dQr Qt dQt o p RX)
      (fimBlock12 T Qr dQr Qt dQt o p RX)
      (fimBlock12 T Qr dQr Qt dQt o p RX)ᴴ
      (fimBlock22 T Qr Qt o RX)).PosSemidef := by
  let B := Matrix.fromBlocks (fimBlock11 T Qr dQr Qt dQt o p RX)
    (fimBlock12 T Qr dQr Qt dQt o p RX)
    (fimBlock12 T Qr dQr Qt dQt o p RX)ᴴ
    (fimBlock22 T Qr Qt o RX)
  have hRX_cell : ∀ u v : Fin nt, star (RX u v) = RX v u := fun u v ↦
    congrFun (congrFun hRX.1 v) u
  have h_nat_star : star (T : ℂ) = (T : ℂ) := Complex.conj_natCast T
  have hHerm : B.IsHermitian := by
    ext a b
    dsimp only [B]
    rw [Matrix.conjTranspose_apply, fromBlocks_fimBlocks_entry_eq T Qr dQr Qt dQt o p hRX.1 b a,
      fromBlocks_fimBlocks_entry_eq T Qr dQr Qt dQt o p hRX.1 a b]
    simp only [star_mul', star_sum, star_star, h_nat_star]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hRX_cell u v]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  let m : Fin nr → Fin nt → ℂ := fun r u ↦
    ∑ a : Fin K ⊕ Fin K, star (w a) * star (fimRowBasis Qr dQr Qt dQt o p a r u)
  have hquad : star w ⬝ᵥ B *ᵥ w = (T : ℂ) * ∑ r : Fin nr, (star (m r) ⬝ᵥ RX *ᵥ m r) := by
    have hlhs : star w ⬝ᵥ B *ᵥ w =
        ∑ r : Fin nr, ∑ v : Fin nt, ∑ u : Fin nt, ∑ a : Fin K ⊕ Fin K, ∑ b : Fin K ⊕ Fin K,
          star (w a) *
            ((T : ℂ) *
              (star (fimRowBasis Qr dQr Qt dQt o p a r u) * RX v u *
                fimRowBasis Qr dQr Qt dQt o p b r v) * w b) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, B,
        fromBlocks_fimBlocks_entry_eq T Qr dQr Qt dQt o p hRX.1, Finset.mul_sum, Finset.sum_mul]
      have hs1 : ∀ a : Fin K ⊕ Fin K,
          (∑ b : Fin K ⊕ Fin K, ∑ r : Fin nr, ∑ v : Fin nt, ∑ u : Fin nt,
            star (w a) * ((T : ℂ) * (star (fimRowBasis Qr dQr Qt dQt o p a r u) * RX v u *
              fimRowBasis Qr dQr Qt dQt o p b r v) * w b)) =
          ∑ r : Fin nr, ∑ v : Fin nt, ∑ u : Fin nt, ∑ b : Fin K ⊕ Fin K,
            star (w a) * ((T : ℂ) * (star (fimRowBasis Qr dQr Qt dQt o p a r u) * RX v u *
              fimRowBasis Qr dQr Qt dQt o p b r v) * w b) := fun a ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]
      simp_rw [hs1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [m, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hquad]
  have hsum_nn : 0 ≤ ∑ r : Fin nr, (star (m r) ⬝ᵥ RX *ᵥ m r) :=
    Finset.sum_nonneg fun r _ ↦ hRX.dotProduct_mulVec_nonneg (m r)
  have hT_nn : (0 : ℂ) ≤ (T : ℂ) := Nat.cast_nonneg T
  exact mul_nonneg hT_nn hsum_nn

/-- Unconditional positive semidefiniteness of the `3K × 3K` real radar Fisher information matrix
whenever `0 < σSq` and `RX.PosSemidef`. -/
theorem radarFisherInfo_posSemidef {nr nt K : ℕ} (T : ℕ) {σSq : ℝ} (hσ : 0 < σSq)
    (Qr dQr : Matrix (Fin nr) (Fin K) ℂ) (Qt dQt : Matrix (Fin nt) (Fin K) ℂ)
    (o : Fin K → ℝ) (p : Fin K → ℂ)
    {RX : Matrix (Fin nt) (Fin nt) ℂ} (hRX : RX.PosSemidef) :
    (radarFisherInfo T σSq Qr dQr Qt dQt o p RX).PosSemidef :=
  posSemidef_fisherInfoMatrix_of_fromBlocks hσ
    (posSemidef_fromBlocks_fimBlocks T Qr dQr Qt dQt o p hRX)

/-- Cramér-Rao bound matrix `F_b⁻¹` associated with Fisher information matrix `Fb`. -/
noncomputable def crbMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (Fb : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Fb⁻¹

theorem crbMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Fb : Matrix ι ι ℝ) :
    crbMatrix Fb = Fb⁻¹ := by rfl

end Papers.arxiv_2504_03361
