module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import PaperLib.Analysis.TotalPositivity.PenaBlock
public import PaperLib.Analysis.TotalPositivity.SignConsistency
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2503_19126.SystemSpectrum

import PaperLib.Combinatorics.MatroidHodge.LogConcave
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Log-Concave LTI Impulse Profiles and Unimodal Tail Decay (arXiv:2503.19126)

Formalization of log-concavity for transformed controllability pseudoinverse coordinate and
`ℓ_1` tail sequences under infinite-horizon sign consistency, full-vector unimodality of the
pseudoinverse `ℓ_1` profile, monotone tail Basis Pursuit `(BP)` failure, and asymptotic decay
below `1` when the spectrum lies in `[0, 1)` from Marmary and Grussler (arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.ltiTransformedColVec`,
  `Papers.arxiv_2503_19126.ltiCoordSeq`, `Papers.arxiv_2503_19126.ltiTailSumSeq`,
  `Papers.arxiv_2503_19126.ltiCoordSeq_nonneg`,
  `Papers.arxiv_2503_19126.ltiTailSumSeq_eq_vecL1Norm`,
  `Papers.arxiv_2503_19126.pinvColL1Vec_extControllabilityMatrix_add_eq_ltiTailSumSeq`:
  transformed controllability column coordinates and exact `ℓ_1` tail identities.
- `Papers.arxiv_2503_19126.isLogConcaveSeq_ltiCoordSeq`,
  `Papers.arxiv_2503_19126.isLogConcaveSeq_ltiTailSumSeq`,
  `Papers.arxiv_2503_19126.ltiTailSumSeq_one_le_sq_zero`,
  `Papers.arxiv_2503_19126.isUnimodalFin_pinvColL1Vec_extControllabilityMatrix`,
  `Papers.arxiv_2503_19126.pinvColL1Vec_extControllabilityMatrix_lt_one_of_le`,
  `Papers.arxiv_2503_19126.not_isBPMinimizer_extControllabilityMatrix_of_pinvColL1Vec_lt_one`:
  coordinate and `ℓ_1` tail log-concavity, full-vector unimodality, and monotone tail `(BP)`
  failure.
- `Papers.arxiv_2503_19126.tendsto_ltiTailSumSeq_zero_of_spectrum_subset_Ico`,
  `Papers.arxiv_2503_19126.exists_pinvColL1Vec_lt_one_of_spectrum_subset_Ico`,
  `Papers.arxiv_2503_19126.\
    exists_pinvColL1Vec_lt_one_of_isControllableVec_of_spectrum_subset_Ico`:
  asymptotic decay to `0` and existence of entries `< 1` for sufficiently large horizons `N` when
  `σ(A) ⊂ [0, 1)`.

## Source correspondence

- `\label{thm:log_conv}` and unimodal tail consequences (`sec_main.tex:133–144`,
  `sec_appendix.tex:49–125`): `ltiTransformedColVec`, `ltiCoordSeq`, `ltiTailSumSeq`,
  `ltiCoordSeq_nonneg`, `ltiTailSumSeq_eq_vecL1Norm`, `isLogConcaveSeq_ltiCoordSeq`,
  `isLogConcaveSeq_ltiTailSumSeq`, `isUnimodalFin_pinvColL1Vec_extControllabilityMatrix`,
  `pinvColL1Vec_extControllabilityMatrix_lt_one_of_le`,
  `not_isBPMinimizer_extControllabilityMatrix_of_pinvColL1Vec_lt_one`.
- `sec_main.tex:144` (asymptotic decay `< 1` for `σ(A) ⊂ [0, 1)`):
  `tendsto_ltiTailSumSeq_zero_of_spectrum_subset_Ico`,
  `exists_pinvColL1Vec_lt_one_of_spectrum_subset_Ico`,
  `exists_pinvColL1Vec_lt_one_of_isControllableVec_of_spectrum_subset_Ico`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Log-Concave LTI Impulse Sequences, Unimodal Profile, and Asymptotic Decay -/

section LogConcaveLTI

variable {m : ℕ}

/-- Transformed `(r + q)`-th controllability column vector
`K_rᵀ *ᵥ (V_r.pinv *ᵥ (A ^ (r + q) *ᵥ b))` on the `r`-dimensional controllable subspace. -/
noncomputable def ltiTransformedColVec (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ) :
    Fin (infControllabilityRank A b) → ℝ :=
  (signedAntidiag ℝ (infControllabilityRank A b))ᵀ *ᵥ
    ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
      (A ^ (infControllabilityRank A b + q) *ᵥ b))

/-- Definitional unfolding of `ltiTransformedColVec`. -/
theorem ltiTransformedColVec_def (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ) :
    ltiTransformedColVec A b q =
      (signedAntidiag ℝ (infControllabilityRank A b))ᵀ *ᵥ
        ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (A ^ (infControllabilityRank A b + q) *ᵥ b)) := by rfl

/-- Coordinatewise evaluation of `ltiTransformedColVec`. -/
@[simp, grind =]
theorem ltiTransformedColVec_apply (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ)
    (i : Fin (infControllabilityRank A b)) :
    ltiTransformedColVec A b q i =
      ((signedAntidiag ℝ (infControllabilityRank A b))ᵀ *ᵥ
        ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (A ^ (infControllabilityRank A b + q) *ᵥ b))) i := by rfl

/-- The `i`-th transformed coordinate sequence `q ↦ (ltiTransformedColVec A b q) i`. -/
noncomputable def ltiCoordSeq (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin (infControllabilityRank A b)) (q : ℕ) : ℝ :=
  ltiTransformedColVec A b q i

/-- Definitional unfolding of `ltiCoordSeq`. -/
theorem ltiCoordSeq_def (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin (infControllabilityRank A b)) :
    ltiCoordSeq A b i = fun q ↦ ltiTransformedColVec A b q i := by rfl

/-- Pointwise evaluation of `ltiCoordSeq`. -/
@[simp, grind =]
theorem ltiCoordSeq_apply (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin (infControllabilityRank A b)) (q : ℕ) :
    ltiCoordSeq A b i q =
      ((signedAntidiag ℝ (infControllabilityRank A b))ᵀ *ᵥ
        ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (A ^ (infControllabilityRank A b + q) *ᵥ b))) i := by rfl

/-- Tail sum sequence `q ↦ ∑ i, ltiCoordSeq A b i q` of the transformed controllability columns. -/
noncomputable def ltiTailSumSeq (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin (infControllabilityRank A b), ltiCoordSeq A b i q

/-- Definitional unfolding of `ltiTailSumSeq`. -/
theorem ltiTailSumSeq_def (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ltiTailSumSeq A b =
      fun q ↦ ∑ i : Fin (infControllabilityRank A b), ltiCoordSeq A b i q := by rfl

/-- Pointwise evaluation of `ltiTailSumSeq`. -/
@[simp, grind =]
theorem ltiTailSumSeq_apply (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ) :
    ltiTailSumSeq A b q =
      ∑ i : Fin (infControllabilityRank A b),
        ((signedAntidiag ℝ (infControllabilityRank A b))ᵀ *ᵥ
          ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
            (A ^ (infControllabilityRank A b + q) *ᵥ b))) i := by rfl

private lemma signedAntidiag_transpose_mulVec {r : ℕ} (v : Fin r → ℝ) (i : Fin r) :
    ((signedAntidiag ℝ r)ᵀ *ᵥ v) i = (-1 : ℝ) ^ i.1 * v i.rev := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i.rev]
  · rw [transpose_apply, signedAntidiag_apply_eq_ite_rev]; simp
  · intro j _ hj; rw [transpose_apply, signedAntidiag_apply_eq_ite_rev]
    simp [show i ≠ j.rev from fun h ↦ hj (by rw [h, Fin.rev_rev])]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private lemma signedAntidiag_mulVec_single {r : ℕ} (j : Fin r) :
    signedAntidiag ℝ r *ᵥ Pi.single j (1 : ℝ) = (-1 : ℝ) ^ j.1 • Pi.single j.rev 1 := by
  ext k; rw [mulVec_single_one, col_apply, signedAntidiag_apply_eq_ite_rev, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hkj : k = j.rev
  · subst hkj; simp
  · simp [hkj, show j ≠ k.rev from fun h ↦ hkj (by rw [h, Fin.rev_rev])]

private lemma signedAntidiag_mul_transpose (r : ℕ) :
    signedAntidiag ℝ r * (signedAntidiag ℝ r)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · rw [transpose_apply, signedAntidiag_apply_eq_ite_rev ℝ i i.rev,
      signedAntidiag_apply_eq_ite_rev ℝ j i.rev]
    by_cases hij : i = j
    · subst hij; simp [← pow_add, ← two_mul, pow_mul]
    · simp [hij, show i.rev ≠ j.rev from fun h ↦ hij (Fin.rev_injective h)]
  · intro k _ hk; rw [signedAntidiag_apply_eq_ite_rev ℝ i k]; simp [hk]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Signed coordinate formula expressing `ltiCoordSeq A b i q` via `(-1) ^ i` and the `i.rev`
entry of `V_r.pinv *ᵥ (A ^ (r + q) *ᵥ b)`. -/
theorem ltiCoordSeq_eq_signed_pinv (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin (infControllabilityRank A b)) (q : ℕ) :
    ltiCoordSeq A b i q = (-1 : ℝ) ^ i.1 *
      ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
        (A ^ (infControllabilityRank A b + q) *ᵥ b)) i.rev := by
  rw [ltiCoordSeq_apply, signedAntidiag_transpose_mulVec]

local notation "rkLTI" => infControllabilityRank
local notation "leadCtrl(" A ", " b ")" => extControllabilityMatrix (infControllabilityRank A b) A b
local notation "redMat(" A ", " b ")" =>
  (Matrix.pinv (extControllabilityMatrix (infControllabilityRank A b) A b) * A *
    extControllabilityMatrix (infControllabilityRank A b) A b)

private noncomputable def redSignedCoeff (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (k : Fin (rkLTI A b)) : ℝ :=
  (-1 : ℝ) ^ (k.1 + 1) * (redMat(A, b)).charpoly.coeff (rkLTI A b - 1 - k.1)

private lemma extControllabilityMatrix_reduced_eq_pinv_mul (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (N : ℕ) :
    extControllabilityMatrix N (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b) =
      leadCtrl(A, b).pinv * extControllabilityMatrix N A b := by
  ext i j; rw [extControllabilityMatrix_apply, ← pinv_extControllabilityMatrix_mulVec_pow A b j.1]
  simp [mulVec, dotProduct, Matrix.mul_apply]

private lemma extControllabilityMatrix_reduced_self (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    extControllabilityMatrix (rkLTI A b) (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b) = 1 := by
  rw [extControllabilityMatrix_reduced_eq_pinv_mul,
    pinv_mul_extControllabilityMatrix_infControllabilityRank]

private lemma isControllableVec_reduced (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    IsControllableVec (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b) := by
  rw [isControllableVec_iff, extControllabilityMatrix_reduced_self, det_one]; exact one_ne_zero

private lemma isSignConsistent_reduced {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (rkLTI A b)) :
    (infControllabilityMatrix (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b)).IsSignConsistent
      (rkLTI A b) := by
  have hSC_ext := (isSignConsistent_infControllabilityMatrix_iff A b).mp hSC
  have hpinvSC : leadCtrl(A, b).pinv.IsSignConsistent (rkLTI A b) :=
    (Matrix.isSignConsistent_pinv_iff _
      (rank_extControllabilityMatrix_infControllabilityRank A b)).mpr (hSC_ext _ le_rfl)
  rw [isSignConsistent_infControllabilityMatrix_iff]; intro N hrN
  rw [extControllabilityMatrix_reduced_eq_pinv_mul]; exact hpinvSC.mul (hSC_ext N hrN)

private lemma redSignedCoeff_nonneg {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (rkLTI A b)) (k : Fin (rkLTI A b)) :
    0 ≤ redSignedCoeff A b k :=
  signed_charpoly_coeff_nonneg_of_isControllableVec_of_isSignConsistent
    (isControllableVec_reduced A b) (isSignConsistent_reduced hSC) k

private lemma penaBlockMatrix_reduced_apply_and_isTotallyNonnegRect {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hr : 1 ≤ rkLTI A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (rkLTI A b))
    {N : ℕ} (hrN : rkLTI A b < N) :
    let X := (extControllabilityMatrix N (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b))ᵀ
    (penaBlockMatrix hrN.le X).IsTotallyNonnegRect ∧
      ∀ (q : Fin (N - rkLTI A b)) (i : Fin (rkLTI A b)),
        penaBlockMatrix hrN.le X q i = ltiTransformedColVec A b q.1 i := by
  set X : Matrix (Fin N) (Fin (rkLTI A b)) ℝ :=
    (extControllabilityMatrix N (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b))ᵀ
  have hlead : leadingSquareBlock hrN.le X = 1 := by
    have hsub : (extControllabilityMatrix N (redMat(A, b)) (leadCtrl(A, b).pinv *ᵥ b)).submatrix
        id (Fin.castLE hrN.le) = 1 := by
      rw [extControllabilityMatrix_submatrix_castLE, extControllabilityMatrix_reduced_self]
    rw [← transpose_one]; ext i j
    simpa only [X, leadingSquareBlock_apply, transpose_apply, submatrix_apply, id_eq] using
      congrArg (fun M ↦ M j i) hsub
  have hXSC : X.IsSignConsistent (rkLTI A b) := (isSignConsistent_transpose_iff _ _).mpr
    ((isSignConsistent_infControllabilityMatrix_iff _ _).mp (isSignConsistent_reduced hSC) N hrN.le)
  refine ⟨(Matrix.isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix hr hrN X
      (hlead ▸ isUnit_one)).mp hXSC, fun q i ↦ ?_⟩
  rw [penaBlockMatrix_def, hlead, inv_one, Matrix.mul_one, Matrix.mul_apply,
    ltiTransformedColVec_apply, pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b + q.1)]
  simp [X, trailingRowsBlock_apply, mulVec, dotProduct, mul_comm]

/-- Nonnegativity of every coordinate sequence `ltiCoordSeq A b i` under `r`-sign consistency of
the infinite controllability operator (`r = infControllabilityRank A b`). -/
theorem ltiCoordSeq_nonneg {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (i : Fin (infControllabilityRank A b)) (q : ℕ) : 0 ≤ ltiCoordSeq A b i q := by
  obtain ⟨hTN, hEq⟩ := penaBlockMatrix_reduced_apply_and_isTotallyNonnegRect
    (by have := i.2; omega) hSC (by omega : rkLTI A b < rkLTI A b + q + 1)
  have hq : q < rkLTI A b + q + 1 - rkLTI A b := by omega
  change 0 ≤ ltiTransformedColVec A b q i
  rw [← hEq ⟨q, hq⟩ i]; exact hTN.entry_nonneg ⟨q, hq⟩ i

/-- Under `r`-sign consistency, `ltiCoordSeq A b i q` equals the absolute value of the `i.rev`
coordinate of `V_r.pinv *ᵥ (A ^ (r + q) *ᵥ b)`. -/
theorem ltiCoordSeq_eq_abs_pinv {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (i : Fin (infControllabilityRank A b)) (q : ℕ) :
    ltiCoordSeq A b i q =
      |((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (A ^ (infControllabilityRank A b + q) *ᵥ b)) i.rev| := by
  rw [← abs_of_nonneg (ltiCoordSeq_nonneg hSC i q), ltiCoordSeq_eq_signed_pinv, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

/-- Exact `ℓ_1` identity: under `r`-sign consistency (`r = infControllabilityRank A b`),
`ltiTailSumSeq A b q` equals `vecL1Norm (V_r.pinv *ᵥ (A ^ (r + q) *ᵥ b))`. -/
theorem ltiTailSumSeq_eq_vecL1Norm {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b)) (q : ℕ) :
    ltiTailSumSeq A b q =
      vecL1Norm ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
        (A ^ (infControllabilityRank A b + q) *ᵥ b)) := by
  change (∑ i : Fin (rkLTI A b), ltiCoordSeq A b i q) = _
  rw [vecL1Norm_def, ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ltiCoordSeq_eq_abs_pinv hSC (Fin.revPerm i) q, Fin.revPerm_apply, Fin.rev_rev]

/-- For every horizon `N` and `q : ℕ` with `r + q < N` (`r = infControllabilityRank A b`),
`pinvColL1Vec` at column `r + q` equals `ltiTailSumSeq A b q`. -/
theorem pinvColL1Vec_extControllabilityMatrix_add_eq_ltiTailSumSeq
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    {N q : ℕ} (hq : infControllabilityRank A b + q < N) :
    pinvColL1Vec (by omega : infControllabilityRank A b ≤ N) (extControllabilityMatrix N A b)
        ⟨infControllabilityRank A b + q, hq⟩ = ltiTailSumSeq A b q := by
  rw [pinvColL1Vec_apply, extControllabilityMatrix_submatrix_castLE, ltiTailSumSeq_eq_vecL1Norm hSC]
  simp only [extControllabilityMatrix_apply]

private noncomputable def ltiSignedCompanion (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (rkLTI A b)) (Fin (rkLTI A b)) ℝ :=
  (signedAntidiag ℝ (rkLTI A b))ᵀ * redMat(A, b) * signedAntidiag ℝ (rkLTI A b)

private lemma ltiTransformedColVec_succ (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ) :
    ltiTransformedColVec A b (q + 1) = ltiSignedCompanion A b *ᵥ ltiTransformedColVec A b q := by
  have hu : leadCtrl(A, b).pinv *ᵥ (A ^ (rkLTI A b + (q + 1)) *ᵥ b) =
      redMat(A, b) *ᵥ (leadCtrl(A, b).pinv *ᵥ (A ^ (rkLTI A b + q) *ᵥ b)) := by
    rw [pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b + (q + 1)),
      pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b + q),
      show rkLTI A b + (q + 1) = (rkLTI A b + q) + 1 by omega, pow_succ', ← mulVec_mulVec]
  rw [ltiTransformedColVec_def, ltiTransformedColVec_def, hu]
  conv_lhs =>
    rw [← one_mulVec (leadCtrl(A, b).pinv *ᵥ (A ^ (rkLTI A b + q) *ᵥ b)),
      ← signedAntidiag_mul_transpose (rkLTI A b)]
  simp only [ltiSignedCompanion, Matrix.mul_assoc, mulVec_mulVec]

private lemma ltiTransformedColVec_zero (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hr : 1 ≤ rkLTI A b) : ltiTransformedColVec A b 0 = redSignedCoeff A b := by
  have hr0 : 0 < rkLTI A b := hr
  have hcol0 : b = leadCtrl(A, b) *ᵥ Pi.single ⟨0, hr0⟩ 1 := by
    ext k; rw [mulVec_single_one, col_apply, extControllabilityMatrix_apply]; simp
  have hb_pinv : leadCtrl(A, b).pinv *ᵥ b = Pi.single ⟨0, hr0⟩ 1 :=
    (congrArg (leadCtrl(A, b).pinv *ᵥ ·) hcol0).trans
      (by rw [mulVec_mulVec, pinv_mul_extControllabilityMatrix_infControllabilityRank, one_mulVec])
  have hAr_r : redMat(A, b) ^ (rkLTI A b) *ᵥ (leadCtrl(A, b).pinv *ᵥ b) =
      fun j : Fin (rkLTI A b) ↦ -(redMat(A, b)).charpoly.coeff j.1 := by
    rw [hb_pinv, ← pinv_mul_mul_extControllabilityMatrix_mulVec_single_last A b hr0]
    have hprev : redMat(A, b) ^ (rkLTI A b - 1) *ᵥ Pi.single ⟨0, hr0⟩ 1 =
        Pi.single ⟨rkLTI A b - 1, Nat.sub_lt hr0 one_pos⟩ 1 := by
      rw [← hb_pinv, ← pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b - 1)]
      have hcol : A ^ (rkLTI A b - 1) *ᵥ b =
          leadCtrl(A, b) *ᵥ Pi.single ⟨rkLTI A b - 1, Nat.sub_lt hr0 one_pos⟩ 1 := by
        ext k; rw [mulVec_single_one, col_apply, extControllabilityMatrix_apply]
      exact (congrArg (leadCtrl(A, b).pinv *ᵥ ·) hcol).trans
        (by rw [mulVec_mulVec, pinv_mul_extControllabilityMatrix_infControllabilityRank,
          one_mulVec])
    rw [← hprev, mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel hr0]
  ext i; rw [ltiTransformedColVec_apply, Nat.add_zero,
    pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b), hAr_r,
    signedAntidiag_transpose_mulVec, show i.rev.1 = rkLTI A b - 1 - i.1 by
      rw [Fin.val_rev]; have := i.2; omega, redSignedCoeff, pow_succ]; ring

private lemma transpose_mulVec_apply_eq_mulVec_single_dotProduct {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) (j : Fin r) :
    (Mᵀ *ᵥ v) j = (M *ᵥ Pi.single j 1) ⬝ᵥ v := by
  simp [mulVec, dotProduct, Pi.single_apply]

private lemma ltiSignedCompanion_transpose_mulVec (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hr : 1 ≤ rkLTI A b) (v : Fin (rkLTI A b) → ℝ) :
    ((ltiSignedCompanion A b)ᵀ *ᵥ v) ⟨0, hr⟩ = redSignedCoeff A b ⬝ᵥ v ∧
      ∀ j : Fin (rkLTI A b), 1 ≤ j.1 →
        ((ltiSignedCompanion A b)ᵀ *ᵥ v) j = -v ⟨j.1 - 1, by omega⟩ := by
  have hcol0 : ltiSignedCompanion A b *ᵥ Pi.single ⟨0, hr⟩ 1 = redSignedCoeff A b := by
    rw [ltiSignedCompanion, ← mulVec_mulVec, signedAntidiag_mulVec_single, pow_zero, one_smul]
    have hrev0 : (⟨0, hr⟩ : Fin (rkLTI A b)).rev = ⟨rkLTI A b - 1, Nat.sub_lt hr one_pos⟩ := by
      ext; simp [Fin.val_rev]
    rw [hrev0, ← mulVec_mulVec, pinv_mul_mul_extControllabilityMatrix_mulVec_single_last A b hr]
    ext k; rw [signedAntidiag_transpose_mulVec, redSignedCoeff,
      show k.rev.1 = rkLTI A b - 1 - k.1 by rw [Fin.val_rev]; have := k.2; omega, pow_succ]; ring
  have hcol_pos : ∀ (j : Fin (rkLTI A b)) (hj : 1 ≤ j.1),
      ltiSignedCompanion A b *ᵥ Pi.single j 1 = -Pi.single ⟨j.1 - 1, by omega⟩ 1 := fun j hj ↦ by
    rw [ltiSignedCompanion, ← mulVec_mulVec, signedAntidiag_mulVec_single, mulVec_smul,
      ← mulVec_mulVec]
    have hjrev_lt : j.rev.1 + 1 < rkLTI A b := by rw [Fin.val_rev]; have := j.2; omega
    rw [pinv_mul_mul_extControllabilityMatrix_mulVec_single_of_lt A b hjrev_lt]
    ext k; rw [Pi.smul_apply, smul_eq_mul, signedAntidiag_transpose_mulVec, Pi.neg_apply,
      Pi.single_apply, Pi.single_apply]
    have hiff : k.rev = ⟨j.rev.1 + 1, hjrev_lt⟩ ↔ k = ⟨j.1 - 1, by omega⟩ := by
      simp only [Fin.ext_iff, Fin.val_rev]; have := k.2; have := j.2; omega
    by_cases hk : k = ⟨j.1 - 1, by omega⟩
    · simp only [hiff.mpr hk, ↓reduceIte]; simp only [hk, ↓reduceIte]
      rw [mul_one, ← pow_add, show j.1 + (j.1 - 1) = 2 * (j.1 - 1) + 1 by omega,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp only [mt hiff.mp hk, ↓reduceIte]; simp only [hk, ↓reduceIte, mul_zero, neg_zero]
  refine ⟨by rw [transpose_mulVec_apply_eq_mulVec_single_dotProduct, hcol0], fun j hj ↦ ?_⟩
  rw [transpose_mulVec_apply_eq_mulVec_single_dotProduct, hcol_pos j hj, neg_dotProduct,
    single_dotProduct, one_mul]

private lemma isLogConcaveSeq_ltiTransformedColVec_dot {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hr : 1 ≤ rkLTI A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (rkLTI A b))
    {v : Fin (rkLTI A b) → ℝ}
    (hminor : ∀ k₁ k₂ : Fin (rkLTI A b), k₁ < k₂ →
      v k₁ * ((ltiSignedCompanion A b)ᵀ *ᵥ v) k₂ -
        v k₂ * ((ltiSignedCompanion A b)ᵀ *ᵥ v) k₁ ≤ 0) :
    IsLogConcaveSeq (fun q ↦ ltiTransformedColVec A b q ⬝ᵥ v) := by
  rw [isLogConcaveSeq_iff_succ]; intro q
  have hrN : rkLTI A b < rkLTI A b + q + 2 := by omega
  obtain ⟨hTN, hEq⟩ := penaBlockMatrix_reduced_apply_and_isTotallyNonnegRect hr hSC hrN
  have hq0 : q < rkLTI A b + q + 2 - rkLTI A b := by omega
  have hq1 : q + 1 < rkLTI A b + q + 2 - rkLTI A b := by omega
  let rowIdx : Fin 2 → Fin (rkLTI A b + q + 2 - rkLTI A b) := ![⟨q, hq0⟩, ⟨q + 1, hq1⟩]
  have hrow_mono : StrictMono rowIdx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [rowIdx]
  let L : Matrix (Fin 2) (Fin (rkLTI A b)) ℝ :=
    (penaBlockMatrix hrN.le ((extControllabilityMatrix (rkLTI A b + q + 2) (redMat(A, b))
      (leadCtrl(A, b).pinv *ᵥ b))ᵀ)).submatrix rowIdx id
  have hL_TN : L.IsTotallyNonnegRect := hTN.submatrix hrow_mono strictMono_id
  have hL0 : ∀ k, L 0 k = ltiTransformedColVec A b q k := fun k ↦ hEq ⟨q, hq0⟩ k
  have hL1 : ∀ k, L 1 k = ltiTransformedColVec A b (q + 1) k := fun k ↦ hEq ⟨q + 1, hq1⟩ k
  let R_v : Matrix (Fin (rkLTI A b)) (Fin 2) ℝ :=
    Matrix.of fun k j ↦ if j.1 = 0 then v k else ((ltiSignedCompanion A b)ᵀ *ᵥ v) k
  have hR0 : ∀ k, R_v k 0 = v k := fun _ ↦ rfl
  have hR1 : ∀ k, R_v k 1 = ((ltiSignedCompanion A b)ᵀ *ᵥ v) k := fun _ ↦ rfl
  have hprod00 : (L * R_v) 0 0 = ltiTransformedColVec A b q ⬝ᵥ v := by
    rw [Matrix.mul_apply, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hL0 k, hR0 k]
  have hprod01 : (L * R_v) 0 1 = ltiTransformedColVec A b (q + 1) ⬝ᵥ v := by
    rw [ltiTransformedColVec_succ, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm, Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hL0 k, hR1 k]
  have hprod10 : (L * R_v) 1 0 = ltiTransformedColVec A b (q + 1) ⬝ᵥ v := by
    rw [Matrix.mul_apply, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hL1 k, hR0 k]
  have hprod11 : (L * R_v) 1 1 = ltiTransformedColVec A b (q + 2) ⬝ᵥ v := by
    rw [show q + 2 = (q + 1) + 1 by omega, ltiTransformedColVec_succ, dotProduct_comm,
      dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hL1 k, hR1 k]
  have hdet_eq : (L * R_v).det =
      (ltiTransformedColVec A b q ⬝ᵥ v) * (ltiTransformedColVec A b (q + 2) ⬝ᵥ v) -
        (ltiTransformedColVec A b (q + 1) ⬝ᵥ v) ^ 2 := by
    rw [Matrix.det_fin_two, hprod00, hprod01, hprod10, hprod11, sq]
  have hcb := Matrix.det_submatrix_mul_eq_sum_powersetCard L R_v id id
  simp only [submatrix_id_id] at hcb
  have hdet_nonpos : (L * R_v).det ≤ 0 := by
    rw [hcb]; refine Finset.sum_nonpos fun s _ ↦ ?_
    let emb := s.1.orderEmbOfFin s.2
    have hL_minor : 0 ≤ (L.submatrix id emb).det :=
      (Matrix.isTotallyNonnegRect_def L).mp hL_TN strictMono_id emb.strictMono
    have hR_minor : (R_v.submatrix emb id).det ≤ 0 := by
      rw [Matrix.det_fin_two]; simp only [submatrix_apply, id_eq, hR0, hR1]
      linarith [hminor (emb 0) (emb 1) (emb.strictMono (by decide : (0 : Fin 2) < 1))]
    exact mul_nonpos_of_nonneg_of_nonpos hL_minor hR_minor
  linarith

private lemma fin_univ_eq_empty_of_zero {r : ℕ} (hr0 : r = 0) :
    (Finset.univ : Finset (Fin r)) = ∅ := by
  ext x; exact False.elim (Nat.not_lt_zero x.1 (hr0 ▸ x.2))

/-- Coordinate log-concavity: under `r`-sign consistency (`r = infControllabilityRank A b`),
every transformed coordinate sequence `ltiCoordSeq A b i` (`i : Fin r`) is log-concave. -/
theorem isLogConcaveSeq_ltiCoordSeq {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (i : Fin (infControllabilityRank A b)) : IsLogConcaveSeq (ltiCoordSeq A b i) := by
  have hr : 1 ≤ rkLTI A b := by have := i.2; omega
  let v : Fin (rkLTI A b) → ℝ := Pi.single i 1
  have hv_nn : ∀ k : Fin (rkLTI A b), 0 ≤ v k := fun k ↦ by
    dsimp only [v]; by_cases h : k = i <;> simp [h]
  obtain ⟨hH0, hHpos⟩ := ltiSignedCompanion_transpose_mulVec A b hr v
  have hdot_eq : (fun q ↦ ltiTransformedColVec A b q ⬝ᵥ v) = ltiCoordSeq A b i := by
    ext q; simp [v, ltiCoordSeq_apply]
  rw [← hdot_eq]
  refine isLogConcaveSeq_ltiTransformedColVec_dot hr hSC fun k₁ k₂ hk ↦ ?_
  have hk₂ : 1 ≤ k₂.1 := by omega
  rw [hHpos k₂ hk₂]
  have h1 : v k₁ * (-v ⟨k₂.1 - 1, by omega⟩) ≤ 0 := by
    have := mul_nonneg (hv_nn k₁) (hv_nn ⟨k₂.1 - 1, by omega⟩); linarith
  by_cases hk₁ : k₁.1 = 0
  · have hk₁_eq : k₁ = ⟨0, hr⟩ := Fin.ext hk₁
    rw [hk₁_eq, hH0]; simp only [v, dotProduct_single, mul_one]
    have h2 : 0 ≤ (Pi.single i (1 : ℝ) : Fin (rkLTI A b) → ℝ) k₂ * redSignedCoeff A b i :=
      mul_nonneg (hv_nn k₂) (redSignedCoeff_nonneg hSC i)
    dsimp only [v] at h1; rw [hk₁_eq] at h1; linarith
  · have hk₁' : 1 ≤ k₁.1 := by omega
    rw [hHpos k₁ hk₁']
    have hprod0 : v k₂ * v ⟨k₁.1 - 1, by omega⟩ = 0 := by
      by_cases hki : k₂ = i
      · have hne : (⟨k₁.1 - 1, by omega⟩ : Fin (rkLTI A b)) ≠ i := fun heq ↦ by
          have hlt_sub : k₁.1 - 1 < i.1 := by
            have : k₁.1 < k₂.1 := hk
            have := congrArg Fin.val hki
            omega
          exact hlt_sub.ne (congrArg Fin.val heq)
        simp [v, hne]
      · simp [v, hki]
    linarith

/-- Tail `ℓ_1` log-concavity: under `r`-sign consistency (`r = infControllabilityRank A b`),
the `ℓ_1` tail profile `ltiTailSumSeq A b` is log-concave. -/
theorem isLogConcaveSeq_ltiTailSumSeq {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b)) :
    IsLogConcaveSeq (ltiTailSumSeq A b) := by
  by_cases hr : 1 ≤ rkLTI A b
  · let v : Fin (rkLTI A b) → ℝ := fun _ ↦ 1
    obtain ⟨hH0, hHpos⟩ := ltiSignedCompanion_transpose_mulVec A b hr v
    have hdot_eq : (fun q ↦ ltiTransformedColVec A b q ⬝ᵥ v) = ltiTailSumSeq A b := by
      ext q; simp [v, dotProduct]
    rw [← hdot_eq]
    refine isLogConcaveSeq_ltiTransformedColVec_dot hr hSC fun k₁ k₂ hk ↦ ?_
    have hk₂ : 1 ≤ k₂.1 := by have : k₁.1 < k₂.1 := hk; omega
    rw [hHpos k₂ hk₂]
    by_cases hk₁ : k₁.1 = 0
    · rw [(Fin.ext hk₁ : k₁ = ⟨0, hr⟩), hH0]
      have hsum_nn : 0 ≤ redSignedCoeff A b ⬝ᵥ v :=
        Finset.sum_nonneg fun k _ ↦ by simp [v, redSignedCoeff_nonneg hSC k]
      dsimp only [v]; linarith
    · have hk₁' : 1 ≤ k₁.1 := by omega
      rw [hHpos k₁ hk₁']; dsimp only [v]; linarith
  · have hzero : ltiTailSumSeq A b = fun _ ↦ 0 := by
      ext q; rw [ltiTailSumSeq_apply, fin_univ_eq_empty_of_zero (by omega), Finset.sum_empty]
    rw [hzero]; exact isLogConcaveSeq_const 0

/-- Initial boundary inequality `ltiTailSumSeq A b 1 ≤ (ltiTailSumSeq A b 0) ^ 2` connecting the
leading unit entries `1` of `pinvColL1Vec` to the log-concave tail `ltiTailSumSeq A b`. -/
theorem ltiTailSumSeq_one_le_sq_zero {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b)) :
    ltiTailSumSeq A b 1 ≤ (ltiTailSumSeq A b 0) ^ 2 := by
  by_cases hr : 1 ≤ rkLTI A b
  · have hw0 := ltiTransformedColVec_zero A b hr
    have hp0 : ltiTailSumSeq A b 0 = ∑ k : Fin (rkLTI A b), redSignedCoeff A b k := by
      change ∑ k : Fin (rkLTI A b), ltiTransformedColVec A b 0 k = _; rw [hw0]
    let ones : Fin (rkLTI A b) → ℝ := fun _ ↦ 1
    obtain ⟨hH0, hHpos⟩ := ltiSignedCompanion_transpose_mulVec A b hr ones
    have hp1 : ltiTailSumSeq A b 1 = redSignedCoeff A b ⬝ᵥ ((ltiSignedCompanion A b)ᵀ *ᵥ ones) := by
      change ∑ k : Fin (rkLTI A b), ltiTransformedColVec A b 1 k = _
      have hdot : (∑ k : Fin (rkLTI A b), ltiTransformedColVec A b 1 k) =
          ltiTransformedColVec A b 1 ⬝ᵥ ones := by simp only [ones, dotProduct, mul_one]
      rw [hdot, ltiTransformedColVec_succ A b 0, dotProduct_comm, dotProduct_mulVec,
        ← mulVec_transpose, dotProduct_comm, hw0]
    have hle_each : ∀ k : Fin (rkLTI A b),
        redSignedCoeff A b k * ((ltiSignedCompanion A b)ᵀ *ᵥ ones) k ≤
          redSignedCoeff A b k * (∑ j : Fin (rkLTI A b), redSignedCoeff A b j) := fun k ↦ by
      by_cases hk0 : k.1 = 0
      · rw [(Fin.ext hk0 : k = ⟨0, hr⟩), hH0]
        exact le_of_eq (congrArg (redSignedCoeff A b ⟨0, hr⟩ * ·) (by simp [ones, dotProduct]))
      · have hk1 : 1 ≤ k.1 := by omega
        rw [hHpos k hk1]
        have hsum_nn : 0 ≤ ∑ j : Fin (rkLTI A b), redSignedCoeff A b j :=
          Finset.sum_nonneg fun j _ ↦ redSignedCoeff_nonneg hSC j
        have hneg : redSignedCoeff A b k * (-ones ⟨k.1 - 1, by omega⟩) ≤ 0 := by
          dsimp [ones]; linarith [redSignedCoeff_nonneg hSC k]
        exact hneg.trans (mul_nonneg (redSignedCoeff_nonneg hSC k) hsum_nn)
    calc ltiTailSumSeq A b 1
        = ∑ k : Fin (rkLTI A b), redSignedCoeff A b k * ((ltiSignedCompanion A b)ᵀ *ᵥ ones) k := by
            rw [hp1, dotProduct]
      _ ≤ ∑ k : Fin (rkLTI A b),
            redSignedCoeff A b k * (∑ j : Fin (rkLTI A b), redSignedCoeff A b j) :=
          Finset.sum_le_sum fun k _ ↦ hle_each k
      _ = (ltiTailSumSeq A b 0) ^ 2 := by rw [← Finset.sum_mul, hp0, sq]
  · have h0 : ∀ q, ltiTailSumSeq A b q = 0 := fun q ↦ by
      rw [ltiTailSumSeq_apply, fin_univ_eq_empty_of_zero (by omega), Finset.sum_empty]
    rw [h0 1, h0 0]; norm_num

private lemma ltiTailSumSeq_add_eq_zero_of_eq_zero {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (rkLTI A b))
    {q : ℕ} (hq : ltiTailSumSeq A b q = 0) (d : ℕ) : ltiTailSumSeq A b (q + d) = 0 := by
  have hw0 : ltiTransformedColVec A b q = 0 := funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ltiCoordSeq_nonneg hSC j q).mp hq i
      (Finset.mem_univ i)
  have hwd : ltiTransformedColVec A b (q + d) = 0 := by
    induction d with
    | zero => simpa using hw0
    | succ d ih => rw [← Nat.add_assoc, ltiTransformedColVec_succ, ih, mulVec_zero]
  change ∑ i : Fin (rkLTI A b), ltiTransformedColVec A b (q + d) i = 0; rw [hwd]; simp

private lemma hasNoInternalZerosFin_ltiTailSumSeq {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (rkLTI A b)) (M : ℕ) :
    HasNoInternalZerosFin (fun q : Fin M ↦ ltiTailSumSeq A b q.1) := by
  rw [hasNoInternalZerosFin_iff]; intro i j k _ hjk _ hk
  refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ ltiCoordSeq_nonneg hSC s j.1) fun h0 ↦ ?_
  have hk0 : ltiTailSumSeq A b k.1 = 0 := by
    rw [show k.1 = j.1 + (k.1 - j.1) by have := hjk; omega]
    exact ltiTailSumSeq_add_eq_zero_of_eq_zero hSC h0.symm (k.1 - j.1)
  linarith

/-- Full-vector unimodality: under `r`-sign consistency (`r = infControllabilityRank A b`), for
every horizon `N ≥ max r 1`, `pinvColL1Vec hrN (extControllabilityMatrix N A b)` is unimodal. -/
theorem isUnimodalFin_pinvColL1Vec_extControllabilityMatrix {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    {N : ℕ} (hN : max (infControllabilityRank A b) 1 ≤ N) :
    IsUnimodalFin
      (pinvColL1Vec (le_trans (le_max_left _ _) hN) (extControllabilityMatrix N A b)) := by
  have hrN : rkLTI A b ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  let pVec : Fin N → ℝ := pinvColL1Vec hrN (extControllabilityMatrix N A b)
  change IsUnimodalFin pVec
  have hp_lt : ∀ (k : Fin N), k.1 < rkLTI A b → pVec k = 1 := fun k hk ↦ by
    have hrk : ((extControllabilityMatrix N A b).submatrix id (Fin.castLE hrN)).rank = rkLTI A b :=
      by rw [extControllabilityMatrix_submatrix_castLE]; exact
        rank_extControllabilityMatrix_infControllabilityRank A b
    rw [show k = Fin.castLE hrN ⟨k.1, hk⟩ from Fin.ext rfl]
    exact pinvColL1Vec_castLE_eq_one hrN hrk ⟨k.1, hk⟩
  have hp_ge : ∀ (k : Fin N), rkLTI A b ≤ k.1 →
      pVec k = ltiTailSumSeq A b (k.1 - rkLTI A b) := fun k hk ↦ by
    have hlt : rkLTI A b + (k.1 - rkLTI A b) < N := by have := k.2; omega
    have hk_eq : k = ⟨rkLTI A b + (k.1 - rkLTI A b), hlt⟩ := by ext; dsimp; omega
    have hEq := pinvColL1Vec_extControllabilityMatrix_add_eq_ltiTailSumSeq hSC hlt
    conv_lhs => dsimp only [pVec]; rw [hk_eq]
    exact hEq
  let M : ℕ := N - rkLTI A b
  let tail : Fin M → ℝ := fun q ↦ ltiTailSumSeq A b q.1
  have htail_nn : ∀ q : Fin M, 0 ≤ tail q := fun q ↦
    Finset.sum_nonneg fun s _ ↦ ltiCoordSeq_nonneg hSC s q.1
  have htail_noz : HasNoInternalZerosFin tail := hasNoInternalZerosFin_ltiTailSumSeq hSC M
  have htail_lc : IsLogConcaveFin tail := (isLogConcaveSeq_ltiTailSumSeq hSC).isLogConcaveFin M
  by_cases hM : 0 < M
  · by_cases hp0_le : ltiTailSumSeq A b 0 ≤ 1
    · have htail_anti : ∀ (q : ℕ) (hq : q + 1 < M), tail ⟨q + 1, hq⟩ ≤ tail ⟨q, by omega⟩ := by
        intro q hq
        have h1M : 1 < M := by omega
        have hstep0 : tail ⟨1, h1M⟩ ≤ tail ⟨0, hM⟩ :=
          (ltiTailSumSeq_one_le_sq_zero hSC).trans (by have := htail_nn ⟨0, hM⟩; nlinarith)
        by_cases hp1_pos : 0 < tail ⟨0 + 1, h1M⟩
        · exact htail_lc.le_of_le_succ_of_pos htail_nn htail_noz (Nat.zero_le q) hq hstep0 hp1_pos
        · have hp1_zero : ltiTailSumSeq A b 1 = 0 :=
            le_antisymm (not_lt.mp hp1_pos) (htail_nn ⟨1, h1M⟩)
          by_cases hq0_eq : q = 0
          · subst hq0_eq; exact hstep0
          · have hq1_zero : tail ⟨q + 1, hq⟩ = 0 := by
              simpa [tail, show q + 1 = 1 + q by omega] using
                ltiTailSumSeq_add_eq_zero_of_eq_zero hSC hp1_zero q
            rw [hq1_zero]; exact htail_nn ⟨q, by omega⟩
      refine ⟨⟨0, hN1⟩, IsModeOfFin.of_adjacent (fun i _ hi ↦ False.elim (Nat.not_lt_zero _ hi))
        fun j hj _ ↦ ?_⟩
      by_cases hjr : j.1 + 1 < rkLTI A b
      · rw [hp_lt j (by omega), hp_lt ⟨j.1 + 1, hj⟩ hjr]
      · by_cases hj_lt : j.1 < rkLTI A b
        · rw [hp_lt j hj_lt, hp_ge ⟨j.1 + 1, hj⟩ (by dsimp; omega)]
          simpa [show j.1 + 1 = rkLTI A b by omega] using hp0_le
        · rw [hp_ge j (by omega), hp_ge ⟨j.1 + 1, hj⟩ (by dsimp; omega)]
          simpa only [tail, show j.1 + 1 - rkLTI A b = (j.1 - rkLTI A b) + 1 by omega] using
            htail_anti (j.1 - rkLTI A b) (by dsimp [M]; omega)
    · push Not at hp0_le
      obtain ⟨qm, hqm⟩ := htail_lc.isUnimodalFin hM htail_nn htail_noz
      obtain ⟨hqm_left, hqm_right⟩ := isModeOfFin_iff_adjacent.mp hqm
      let km : Fin N := ⟨rkLTI A b + qm.1, by dsimp [M] at qm; have := qm.2; omega⟩
      refine ⟨km, IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun j hj hkmj ↦ ?_)⟩
      · by_cases hir1 : i.1 + 1 < rkLTI A b
        · rw [hp_lt i (by omega), hp_lt ⟨i.1 + 1, hi⟩ hir1]
        · by_cases hi_lt : i.1 < rkLTI A b
          · rw [hp_lt i hi_lt, hp_ge ⟨i.1 + 1, hi⟩ (by dsimp; omega)]
            simpa [show i.1 + 1 = rkLTI A b by omega] using hp0_le.le
          · rw [hp_ge i (by omega), hp_ge ⟨i.1 + 1, hi⟩ (by dsimp; omega)]
            have hik' : (⟨i.1 - rkLTI A b, by omega⟩ : Fin M) < qm := by
              change i.1 - rkLTI A b < qm.1; have : i.1 < rkLTI A b + qm.1 := hik; omega
            simpa only [tail, show i.1 + 1 - rkLTI A b = (i.1 - rkLTI A b) + 1 by omega] using
              hqm_left ⟨i.1 - rkLTI A b, by omega⟩ (by dsimp [M]; omega) hik'
      · have hj_ge : rkLTI A b ≤ j.1 := by have : rkLTI A b + qm.1 ≤ j.1 := hkmj; omega
        rw [hp_ge j hj_ge, hp_ge ⟨j.1 + 1, hj⟩ (by dsimp; omega)]
        have hkmj' : qm ≤ (⟨j.1 - rkLTI A b, by omega⟩ : Fin M) := by
          change qm.1 ≤ j.1 - rkLTI A b; have : rkLTI A b + qm.1 ≤ j.1 := hkmj; omega
        simpa only [tail, show j.1 + 1 - rkLTI A b = (j.1 - rkLTI A b) + 1 by omega] using
          hqm_right ⟨j.1 - rkLTI A b, by omega⟩ (by dsimp [M]; omega) hkmj'
  · have hNr : N = rkLTI A b := by dsimp [M] at hM; omega
    refine ⟨⟨0, hN1⟩, IsModeOfFin.of_adjacent (fun i _ hi ↦ False.elim (Nat.not_lt_zero _ hi))
      fun j hj _ ↦ ?_⟩
    rw [hp_lt j (by omega), hp_lt ⟨j.1 + 1, hj⟩ (by omega)]

/-- Monotone tail `< 1` property: under `r`-sign consistency (`r = infControllabilityRank A b`),
if `pinvColL1Vec hrN (extControllabilityMatrix N A b) k₀ < 1`, then `r ≤ k₀.1` and
`pinvColL1Vec hrN (extControllabilityMatrix N A b) k < 1` for all `k ≥ k₀`. -/
theorem pinvColL1Vec_extControllabilityMatrix_lt_one_of_le {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    {N : ℕ} (hrN : infControllabilityRank A b ≤ N) {k₀ : Fin N}
    (hk₀ : pinvColL1Vec hrN (extControllabilityMatrix N A b) k₀ < 1) :
    infControllabilityRank A b ≤ k₀.1 ∧
      ∀ k : Fin N, k₀ ≤ k → pinvColL1Vec hrN (extControllabilityMatrix N A b) k < 1 := by
  have hrk : ((extControllabilityMatrix N A b).submatrix id (Fin.castLE hrN)).rank = rkLTI A b := by
    rw [extControllabilityMatrix_submatrix_castLE]
    exact rank_extControllabilityMatrix_infControllabilityRank A b
  refine ⟨le_of_pinvColL1Vec_lt_one hrN hrk hk₀, fun k hk ↦ ?_⟩
  by_cases hr1 : 1 ≤ rkLTI A b
  · have hN1 : 1 ≤ N := by have := k₀.2; omega
    obtain ⟨km, hkm⟩ := isUnimodalFin_pinvColL1Vec_extControllabilityMatrix hSC (max_le hrN hN1)
    have h0_eq : pinvColL1Vec hrN (extControllabilityMatrix N A b)
        (Fin.castLE hrN ⟨0, hr1⟩) = 1 := pinvColL1Vec_castLE_eq_one hrN hrk ⟨0, hr1⟩
    have hkm_lt : km < k₀ := by
      by_contra! hge
      have hle1 := hkm.mono_left (show (⟨0, hN1⟩ : Fin N) ≤ k₀ from Nat.zero_le _) hge
      have hcast0 : (Fin.castLE hrN ⟨0, hr1⟩ : Fin N) = ⟨0, hN1⟩ := rfl
      rw [← hcast0, h0_eq] at hle1; linarith
    exact (hkm.anti_right hkm_lt.le hk).trans_lt hk₀
  · rw [pinvColL1Vec_apply, vecL1Norm_def]; change (∑ j : Fin (rkLTI A b), _) < 1
    rw [fin_univ_eq_empty_of_zero (by omega), Finset.sum_empty]; exact zero_lt_one

/-- Under `r`-sign consistency, if `pinvColL1Vec hrN (extControllabilityMatrix N A b) k₀ < 1`,
then Basis Pursuit `(BP)` fails for every `ℓ_0` minimizer `uStar` supported at any `k ≥ k₀`. -/
theorem not_isBPMinimizer_extControllabilityMatrix_of_pinvColL1Vec_lt_one
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    {N : ℕ} (hrN : infControllabilityRank A b ≤ N) {k₀ k : Fin N}
    (hk₀ : pinvColL1Vec hrN (extControllabilityMatrix N A b) k₀ < 1) (hk : k₀ ≤ k)
    {y : Fin m → ℝ} {uStar : Fin N → ℝ}
    (huStar : IsL0Minimizer (extControllabilityMatrix N A b) y uStar) (huk : uStar k ≠ 0) :
    ¬ IsBPMinimizer (extControllabilityMatrix N A b) y uStar := by
  have hk_lt := (pinvColL1Vec_extControllabilityMatrix_lt_one_of_le hSC hrN hk₀).2 k hk
  have hrk_lead : ((extControllabilityMatrix N A b).submatrix id (Fin.castLE hrN)).rank =
      infControllabilityRank A b := by
    rw [extControllabilityMatrix_submatrix_castLE]
    exact rank_extControllabilityMatrix_infControllabilityRank A b
  exact not_isBPMinimizer_of_isL0Minimizer_of_rank_eq hrN huStar hrk_lead
    (rank_extControllabilityMatrix_eq_infControllabilityRank hrN) huk
    (by simpa only [pinvColL1Vec_apply] using hk_lt)

private lemma isRoot_charpoly_reduced_imp_mem_spectrum {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} {z : ℂ}
    (hz : ((redMat(A, b)).charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  let r := rkLTI A b
  let Vr_ℂ : Matrix (Fin m) (Fin r) ℂ := leadCtrl(A, b).map (algebraMap ℝ ℂ)
  let VrPinv_ℂ : Matrix (Fin r) (Fin m) ℂ := leadCtrl(A, b).pinv.map (algebraMap ℝ ℂ)
  let Ar_ℂ : Matrix (Fin r) (Fin r) ℂ := (redMat(A, b)).map (algebraMap ℝ ℂ)
  let A_ℂ : Matrix (Fin m) (Fin m) ℂ := A.map (algebraMap ℝ ℂ)
  have hroot : Ar_ℂ.charpoly.IsRoot z := by rwa [Matrix.charpoly_map]
  have hnotUnit : ¬ IsUnit (Matrix.scalar (Fin r) z - Ar_ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.eval_charpoly]
    exact hroot
  have hnotInj : ¬ Function.Injective (Matrix.scalar (Fin r) z - Ar_ℂ).mulVec :=
    mt Matrix.mulVec_injective_iff_isUnit.mp hnotUnit
  rw [← coe_mulVecLin, injective_iff_map_eq_zero] at hnotInj; push Not at hnotInj
  obtain ⟨w, hw_ker, hw_ne⟩ := hnotInj
  have hscalar : (Matrix.scalar (Fin r) z) *ᵥ w = z • w := by ext i; simp [Matrix.scalar_apply]
  have heig : Ar_ℂ *ᵥ w = z • w := by
    rw [mulVecLin_apply, sub_mulVec, hscalar, sub_eq_zero] at hw_ker; exact hw_ker.symm
  have hintertwine : Vr_ℂ * Ar_ℂ = A_ℂ * Vr_ℂ := by
    have h := mul_pinv_mul_mul_extControllabilityMatrix A b
    ext i j
    have hij := congrArg (algebraMap ℝ ℂ) (congrFun (congrFun h i) j)
    simpa [Vr_ℂ, Ar_ℂ, A_ℂ, Matrix.mul_apply, map_sum, map_mul] using hij
  have hpinv : VrPinv_ℂ * Vr_ℂ = 1 := by
    have h := pinv_mul_extControllabilityMatrix_infControllabilityRank A b
    ext i j
    have hij := congrArg (algebraMap ℝ ℂ) (congrFun (congrFun h i) j)
    simpa [VrPinv_ℂ, Vr_ℂ, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using hij
  let v : Fin m → ℂ := Vr_ℂ *ᵥ w
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (by
    calc w = (VrPinv_ℂ * Vr_ℂ) *ᵥ w := by rw [hpinv, one_mulVec]
      _ = VrPinv_ℂ *ᵥ v := (mulVec_mulVec w VrPinv_ℂ Vr_ℂ).symm
      _ = 0 := by rw [hv0, mulVec_zero])
  have hv_eig : A_ℂ *ᵥ v = z • v := by
    calc A_ℂ *ᵥ v
        = (A_ℂ * Vr_ℂ) *ᵥ w := mulVec_mulVec w A_ℂ Vr_ℂ
      _ = (Vr_ℂ * Ar_ℂ) *ᵥ w := by rw [← hintertwine]
      _ = Vr_ℂ *ᵥ (Ar_ℂ *ᵥ w) := (mulVec_mulVec w Vr_ℂ Ar_ℂ).symm
      _ = Vr_ℂ *ᵥ (z • w) := by rw [heig]
      _ = z • v := mulVec_smul Vr_ℂ z w
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  intro hu
  have hinjA := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  have hkerA : (Matrix.scalar (Fin m) z - A_ℂ) *ᵥ v = 0 := by
    rw [sub_mulVec, hv_eig]
    ext i; simp [Matrix.scalar_apply]
  exact hv_ne (hinjA (hkerA.trans (mulVec_zero _).symm))

private lemma ltiTailSumSeq_charpoly_rec (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (q : ℕ) :
    ∑ j ∈ Finset.range ((redMat(A, b)).charpoly.natDegree + 1),
      (redMat(A, b)).charpoly.coeff j * ltiTailSumSeq A b (q + j) = 0 := by
  let Ar := redMat(A, b)
  let K := (signedAntidiag ℝ (rkLTI A b))ᵀ
  let u₀ : Fin (rkLTI A b) → ℝ := leadCtrl(A, b).pinv *ᵥ (A ^ (rkLTI A b + q) *ᵥ b)
  have hch : Polynomial.aeval Ar Ar.charpoly = 0 := Matrix.aeval_self_charpoly Ar
  rw [Polynomial.aeval_eq_sum_range] at hch
  have hvec : (∑ j ∈ Finset.range (Ar.charpoly.natDegree + 1),
      Ar.charpoly.coeff j • (K *ᵥ (Ar ^ j *ᵥ u₀))) = 0 := by
    have h0 : K *ᵥ ((∑ j ∈ Finset.range (Ar.charpoly.natDegree + 1),
        Ar.charpoly.coeff j • Ar ^ j) *ᵥ u₀) = 0 := by
      rw [hch, zero_mulVec, mulVec_zero]
    rw [sum_mulVec, mulVec_sum] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    rw [smul_mulVec, mulVec_smul]
  have hterm : ∀ j : ℕ, K *ᵥ (Ar ^ j *ᵥ u₀) = ltiTransformedColVec A b (q + j) := fun j ↦ by
    have hu_eq : u₀ = Ar ^ (rkLTI A b + q) *ᵥ (leadCtrl(A, b).pinv *ᵥ b) :=
      pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b + q)
    calc K *ᵥ (Ar ^ j *ᵥ u₀)
        = K *ᵥ (Ar ^ j *ᵥ (Ar ^ (rkLTI A b + q) *ᵥ (leadCtrl(A, b).pinv *ᵥ b))) := by rw [hu_eq]
      _ = K *ᵥ ((Ar ^ j * Ar ^ (rkLTI A b + q)) *ᵥ (leadCtrl(A, b).pinv *ᵥ b)) :=
            congrArg (K *ᵥ ·) (mulVec_mulVec _ (Ar ^ j) (Ar ^ (rkLTI A b + q)))
      _ = K *ᵥ (Ar ^ (rkLTI A b + (q + j)) *ᵥ (leadCtrl(A, b).pinv *ᵥ b)) := by
            rw [← pow_add, show j + (rkLTI A b + q) = rkLTI A b + (q + j) by omega]
      _ = ltiTransformedColVec A b (q + j) := by
            rw [← pinv_extControllabilityMatrix_mulVec_pow A b (rkLTI A b + (q + j)),
              ltiTransformedColVec_def]
  have hsum_i := congrArg (fun v : Fin (rkLTI A b) → ℝ ↦ ∑ i : Fin (rkLTI A b), v i) hvec
  simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_const_zero] at hsum_i
  rw [Finset.sum_comm] at hsum_i
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum_i
  change Ar.charpoly.coeff j * ltiTailSumSeq A b (q + j) = _
  rw [hterm j, ltiTailSumSeq_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ltiTransformedColVec_apply]

/-- Asymptotic tail decay: when `σ(A) ⊂ [0, 1)`, the `ℓ_1` tail profile `ltiTailSumSeq A b q`
converges to `0` as `q → ∞`. -/
theorem tendsto_ltiTailSumSeq_zero_of_spectrum_subset_Ico {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ}
    (hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) →
      μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) :
    Filter.Tendsto (ltiTailSumSeq A b) Filter.atTop (nhds 0) := by
  refine tendsto_zero_of_annihilated_by_monic_roots_norm_lt_one (redMat(A, b)).charpoly_monic
    (fun z hz ↦ ?_) (ltiTailSumSeq_charpoly_rec A b)
  obtain ⟨him, hre_nn, hre_lt⟩ := hspec z (isRoot_charpoly_reduced_imp_mem_spectrum hz)
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
  rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nn]
  exact hre_lt

/-- Existence of post-basis entries strictly below `1`: under `r`-sign consistency
(`r = infControllabilityRank A b`) and `σ(A) ⊂ [0, 1)`, there is a threshold horizon `N₀ > r`
such that for every `N ≥ N₀`, `pinvColL1Vec` on `extControllabilityMatrix N A b` has an entry
strictly less than `1`. -/
theorem exists_pinvColL1Vec_lt_one_of_spectrum_subset_Ico {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) →
      μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) :
    ∃ N₀ : ℕ, ∃ hN₀ : infControllabilityRank A b < N₀,
      ∀ N : ℕ, (hN : N₀ ≤ N) →
        ∃ k : Fin N,
          pinvColL1Vec (le_trans hN₀.le hN) (extControllabilityMatrix N A b) k < 1 := by
  obtain ⟨q₀, hq₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_ltiTailSumSeq_zero_of_spectrum_subset_Ico hspec) 1 zero_lt_one
  have hlt1 : ltiTailSumSeq A b q₀ < 1 := by
    have h0 := hq₀ q₀ le_rfl
    have hnn : 0 ≤ ltiTailSumSeq A b q₀ := Finset.sum_nonneg fun i _ ↦ ltiCoordSeq_nonneg hSC i q₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
    exact h0
  refine ⟨infControllabilityRank A b + q₀ + 1, by omega, fun N hN ↦ ?_⟩
  refine ⟨⟨infControllabilityRank A b + q₀, by omega⟩, ?_⟩
  rw [pinvColL1Vec_extControllabilityMatrix_add_eq_ltiTailSumSeq hSC]
  exact hlt1

private lemma pinvColL1Vec_heq_of_eq {N r₁ r₂ : ℕ} (hrr : r₁ = r₂)
    (h1 : r₁ ≤ N) (h2 : r₂ ≤ N) (V : Matrix (Fin m) (Fin N) ℝ) (k : Fin N) :
    pinvColL1Vec h1 V k = pinvColL1Vec h2 V k := by
  subst hrr; rfl

/-- Controllable specialization of `exists_pinvColL1Vec_lt_one_of_spectrum_subset_Ico`: if
`(A, b)` is controllable (`IsControllableVec A b`),
`(infControllabilityMatrix A b).IsSignConsistent m`, and `σ(A) ⊂ [0, 1)`, then for all
sufficiently large `N`, `pinvColL1Vec` has entries `< 1`. -/
theorem exists_pinvColL1Vec_lt_one_of_isControllableVec_of_spectrum_subset_Ico
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent m)
    (hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) →
      μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) :
    ∃ N₀ : ℕ, ∃ hN₀ : m < N₀,
      ∀ N : ℕ, (hN : N₀ ≤ N) →
        ∃ k : Fin N, pinvColL1Vec (le_trans hN₀.le hN) (extControllabilityMatrix N A b) k < 1 := by
  have hr_eq : infControllabilityRank A b = m := by
    rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
    simpa using Matrix.rank_of_det_ne_zero ((isControllableVec_iff A b).mp hctrl)
  have hSC_rk : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b) := by
    rwa [hr_eq]
  obtain ⟨N₀, hN₀, hall⟩ := exists_pinvColL1Vec_lt_one_of_spectrum_subset_Ico hSC_rk hspec
  refine ⟨N₀, hr_eq ▸ hN₀, fun N hN ↦ ?_⟩
  obtain ⟨k, hk⟩ := hall N hN
  refine ⟨k, ?_⟩
  rwa [← pinvColL1Vec_heq_of_eq hr_eq _ _ _ k]

end LogConcaveLTI

end Papers.arxiv_2503_19126
