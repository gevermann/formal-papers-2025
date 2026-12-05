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

public import PaperLib.Analysis.TotalPositivity.SignConsistency
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2503_19126.SystemLogConcave

import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complete Symmetric Polynomials, Similarity Invariance, and Hankel Matrices (arXiv:2503.19126)

Formalization of log-concavity for complete homogeneous symmetric polynomial sequences on
nonnegative real vectors via Vandermonde LTI realizations, similarity invariance of Moore–Penrose
controllability coordinates, the counterexample to the literal unsigned sum in `cor:transform`
together with the repaired `ℓ_1` log-concavity theorem, and observable Hankel matrix log-concavity
and unimodality from Marmary and Grussler (arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.completeHomogSymm`,
  `Papers.arxiv_2503_19126.isTotallyPositive_extControllabilityMatrix_diagonal_ones`,
  `Papers.arxiv_2503_19126.infControllabilityRank_diagonal_ones`,
  `Papers.arxiv_2503_19126.isSignConsistent_infControllabilityMatrix_diagonal_ones`,
  `Papers.arxiv_2503_19126.ltiCoordSeq_diagonal_zero_eq_completeHomogSymm`,
  `Papers.arxiv_2503_19126.isLogConcaveSeq_completeHomogSymm_succ`,
  `Papers.arxiv_2503_19126.isLogConcaveSeq_completeHomogSymm`: complete homogeneous symmetric
  polynomials, Vandermonde LTI realization, and log-concavity on nonnegative vectors.
- `Papers.arxiv_2503_19126.pinv_mul_extControllabilityMatrix_mulVec_pow`,
  `Papers.arxiv_2503_19126.pinv_submatrix_mul_extControllabilityMatrix_mulVec`,
  `Papers.arxiv_2503_19126.pinvColL1Vec_mul_extControllabilityMatrix`,
  `Papers.arxiv_2503_19126.isLogConcaveSeq_abs_pinv_mul_extControllabilityMatrix_coord`,
  `Papers.arxiv_2503_19126.not_isLogConcaveSeq_literal_transform_counterexample`,
  `Papers.arxiv_2503_19126.isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix`,
  `Papers.arxiv_2503_19126.isLogConcaveSeq_abs_signedOnes_dot_pinv_mul_extControllabilityMatrix`:
  similarity invariance, counterexample to the literal unsigned sum in `cor:transform`, and
  repaired `ℓ_1` log-concavity.
- `Papers.arxiv_2503_19126.isLogConcaveSeq_vecL1Norm_pinv_ltiHankelMatrix`,
  `Papers.arxiv_2503_19126.isUnimodalFin_pinvColL1Vec_ltiHankelMatrix`: observable Hankel
  matrix tail `ℓ_1` log-concavity and full-vector unimodality.

## Source correspondence

- `sec_main.tex:146–148` (Remark 3): `completeHomogSymm`,
  `ltiCoordSeq_diagonal_zero_eq_completeHomogSymm`, `isLogConcaveSeq_completeHomogSymm`.
- `\label[corollary]{cor:transform}` and observable Hankel matrices (`sec_main.tex:151–160`,
  `sec_appendix.tex:126–131`): `pinv_mul_extControllabilityMatrix_mulVec_pow`,
  `isLogConcaveSeq_abs_pinv_mul_extControllabilityMatrix_coord`,
  `not_isLogConcaveSeq_literal_transform_counterexample`,
  `isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix`,
  `isLogConcaveSeq_vecL1Norm_pinv_ltiHankelMatrix`,
  `isUnimodalFin_pinvColL1Vec_ltiHankelMatrix`.

## Formalization Notes

- `sec_main.tex:155` (`\label[corollary]{cor:transform}`): the
  displayed definition `p(k) := |\mathbf{1}_r^\top V_{(:,(1:r))}^\dagger V_{(:,\{r+k\})}|` omits
  the signed anti-diagonal factor `K_r` (or componentwise absolute values). Even for `m = 2`,
  `A = \mathrm{diag}(3/2, 2)`, `b = [1, 1]^\top`, and `T = I_2`, `(A, b)` is controllable with
  `\mathcal{C}(A, b)` totally positive (`\mathrm{SC}_2`), yet the literal sequence takes values
  `p(1) = 1/2`, `p(2) = 5/4`, `p(3) = 47/8` with `(5/4)^2 = 25/16 < 47/16 = (1/2)(47/8)`, so it
  is not log-concave (`not_isLogConcaveSeq_literal_transform_counterexample`). As indicated by the
  proof in `sec_appendix.tex:128–130` (which identifies `W_k` with `K_r^\top V_{(:,(1:r))}^\dagger
  V_{(:,\{r+k\})}`), replacing `|\mathbf{1}_r^\top \cdots|` by the `ℓ_1` norm
  `\|V_{(:,(1:r))}^\dagger V_{(:,\{r+k\})}\|_{\ell_1}` (equivalently
  `|(K_r \mathbf{1}_r)^\top V_{(:,(1:r))}^\dagger V_{(:,\{r+k\})}|`) restores log-concavity
  (`isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix`,
  `isLogConcaveSeq_abs_signedOnes_dot_pinv_mul_extControllabilityMatrix`).
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 1: Complete Homogeneous Symmetric Polynomials and Vandermonde Systems -/

section CompleteHomogeneousSymmetric

/-- Complete homogeneous symmetric polynomial of degree `k` in `m` real variables `x : Fin m → ℝ`,
summed over all monotone index tuples `f : { f : Fin k → Fin m // Monotone f }`. -/
def completeHomogSymm (m k : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ f : { f : Fin k → Fin m // Monotone f }, ∏ j : Fin k, x (f.1 j)

/-- Definitional unfolding of `completeHomogSymm`. -/
theorem completeHomogSymm_def (m k : ℕ) :
    completeHomogSymm m k =
      fun x : Fin m → ℝ ↦ ∑ f : { f : Fin k → Fin m // Monotone f }, ∏ j : Fin k, x (f.1 j) := by
  rfl

/-- Evaluation of `completeHomogSymm`. -/
@[grind =]
theorem completeHomogSymm_apply (m k : ℕ) (x : Fin m → ℝ) :
    completeHomogSymm m k x =
      ∑ f : { f : Fin k → Fin m // Monotone f }, ∏ j : Fin k, x (f.1 j) := by rfl

private lemma completeHomogSymm_eq_multiset_hsymm (m k : ℕ) (x : Fin m → ℝ) :
    completeHomogSymm m k x = PaperLib.Multiset.hsymm (Finset.univ.val.map x) k :=
  (PaperLib.Multiset.hsymm_map_fin_eq_sum_monotone x k).symm

/-- At degree `k = 0`, `completeHomogSymm m 0 x = 1` for every `m` and `x`. -/
@[simp]
theorem completeHomogSymm_zero_right (m : ℕ) (x : Fin m → ℝ) : completeHomogSymm m 0 x = 1 := by
  rw [completeHomogSymm_eq_multiset_hsymm, PaperLib.Multiset.hsymm_zero_degree]

/-- In `0` variables (`m = 0`), `completeHomogSymm 0 (k + 1) x = 0`. -/
@[simp]
theorem completeHomogSymm_zero_left_succ (k : ℕ) (x : Fin 0 → ℝ) :
    completeHomogSymm 0 (k + 1) x = 0 := by
  rw [completeHomogSymm_eq_multiset_hsymm,
    show (Finset.univ : Finset (Fin 0)).val.map x = 0 by simp,
    PaperLib.Multiset.zero_hsymm]
  simp

private lemma completeHomogSymm_comp_perm {m : ℕ} (k : ℕ) (x : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : completeHomogSymm m k (x ∘ σ) = completeHomogSymm m k x := by
  have hmap : (Finset.univ : Finset (Fin m)).val.map σ = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [completeHomogSymm_eq_multiset_hsymm, completeHomogSymm_eq_multiset_hsymm,
    ← Multiset.map_map, hmap]

private lemma continuous_completeHomogSymm (m k : ℕ) : Continuous (completeHomogSymm m k) := by
  rw [completeHomogSymm_def]; fun_prop

private lemma extControllabilityMatrix_diagonal_ones {m : ℕ} (N : ℕ) (x : Fin m → ℝ) :
    extControllabilityMatrix N (diagonal x) (fun _ ↦ (1 : ℝ)) = vandermondeRect x := by
  ext i j; simp [diagonal_pow, mulVec_diagonal, vandermondeRect_apply]

/-- For positive strictly increasing `x : Fin m → ℝ`, `extControllabilityMatrix N (diagonal x) 1`
is totally positive for all `N`. -/
theorem isTotallyPositive_extControllabilityMatrix_diagonal_ones {m : ℕ} (N : ℕ)
    {x : Fin m → ℝ} (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    (extControllabilityMatrix N (diagonal x) (fun _ ↦ (1 : ℝ))).IsTotallyPositive := by
  rw [extControllabilityMatrix_diagonal_ones]
  exact Matrix.isTotallyPositive_vandermondeRect hxpos hx

/-- For positive strictly increasing `x : Fin m → ℝ`, `(diagonal x, 1)` is controllable and has
`infControllabilityRank (diagonal x) 1 = m`. -/
theorem infControllabilityRank_diagonal_ones {m : ℕ} {x : Fin m → ℝ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    IsControllableVec (diagonal x) (fun _ ↦ (1 : ℝ)) ∧
      infControllabilityRank (diagonal x) (fun _ ↦ (1 : ℝ)) = m := by
  have hdet := (isTotallyPositive_extControllabilityMatrix_diagonal_ones m hxpos hx).det_pos.ne'
  refine ⟨(isControllableVec_iff _ _).mpr hdet, ?_⟩
  rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
  simpa using Matrix.rank_of_det_ne_zero hdet

/-- For positive strictly increasing `x : Fin m → ℝ`, the infinite controllability operator of
`(diagonal x, 1)` is `m`-sign consistent. -/
theorem isSignConsistent_infControllabilityMatrix_diagonal_ones {m : ℕ} {x : Fin m → ℝ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    (infControllabilityMatrix (diagonal x) (fun _ ↦ (1 : ℝ))).IsSignConsistent m :=
  (isSignConsistent_infControllabilityMatrix_iff _ _).mpr fun N hmN ↦
    (isTotallyPositive_extControllabilityMatrix_diagonal_ones N hxpos
      hx).isTotallyNonnegRect.isSignConsistent_fin (le_min le_rfl hmN)

/-- Vandermonde LTI realization: for `1 ≤ m` and positive strictly increasing `x : Fin m → ℝ`,
`ltiCoordSeq (diagonal x) 1 ⟨0, _⟩ q` equals `completeHomogSymm m (q + 1) x`. -/
theorem ltiCoordSeq_diagonal_zero_eq_completeHomogSymm {m : ℕ} (hm : 1 ≤ m)
    {x : Fin m → ℝ} (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) (q : ℕ) :
    ltiCoordSeq (diagonal x) (fun _ ↦ (1 : ℝ))
        ⟨0, by rw [(infControllabilityRank_diagonal_ones hxpos hx).2]; omega⟩ q =
      completeHomogSymm m (q + 1) x := by
  let A : Matrix (Fin m) (Fin m) ℝ := diagonal x
  let b : Fin m → ℝ := fun _ ↦ 1
  obtain ⟨hctrl, hr_eq⟩ := infControllabilityRank_diagonal_ones hxpos hx
  have hr_ab : infControllabilityRank A b = m := hr_eq
  let Vm : Matrix (Fin m) (Fin m) ℝ := extControllabilityMatrix m A b
  have hVm_det : IsUnit Vm.det := isUnit_iff_ne_zero.mpr ((isControllableVec_iff A b).mp hctrl)
  have hVm_inj : Function.Injective Vm.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Vm).mpr hVm_det)
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  have hcoord_eq : ltiCoordSeq A b ⟨0, by rw [hr_eq]; omega⟩ q =
      (Vm⁻¹ *ᵥ (A ^ (m + q) *ᵥ b)) lastIdx := by
    rw [ltiCoordSeq_eq_signed_pinv, pow_zero, one_mul,
      show infControllabilityRank A b + q = m + q by rw [hr_ab]]
    let u : Fin (infControllabilityRank A b) → ℝ :=
      (extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ (A ^ (m + q) *ᵥ b)
    have hu_mul : Vm *ᵥ (u ∘ (finCongr hr_ab).symm) = A ^ (m + q) *ᵥ b := by
      have h1 := mulVec_pinv_extControllabilityMatrix_pow_mulVec A b (m + q)
      ext a
      have ha : (extControllabilityMatrix (infControllabilityRank A b) A b *ᵥ u) a =
          (A ^ (m + q) *ᵥ b) a := congrFun h1 a
      rw [← ha, mulVec, dotProduct, mulVec, dotProduct, ← Equiv.sum_comp (finCongr hr_ab).symm]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Vm, Function.comp_apply]
    have hinv_mul : Vm *ᵥ (Vm⁻¹ *ᵥ (A ^ (m + q) *ᵥ b)) = A ^ (m + q) *ᵥ b := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv Vm hVm_det, one_mulVec]
    have hu_eq := hVm_inj (hu_mul.trans hinv_mul.symm)
    have hidx : (finCongr hr_ab).symm lastIdx =
        (⟨0, by rw [hr_eq]; omega⟩ : Fin (infControllabilityRank A b)).rev := by
      ext; simp [lastIdx, Fin.val_rev, hr_ab]
    simpa only [u, Function.comp_apply, hidx] using congrFun hu_eq lastIdx
  rw [hcoord_eq]
  let s : Multiset ℝ := Finset.univ.val.map x
  have hs_card : s.card = m := by simp [s]
  let Lseq : ℕ → ℝ := fun n ↦ (Vm⁻¹ *ᵥ (A ^ n *ᵥ b)) lastIdx
  let Rseq : ℕ → ℝ := fun n ↦
    if n < m - 1 then 0 else PaperLib.Multiset.hsymm s (n - (m - 1))
  have hL_init : ∀ n < m, Lseq n = Rseq n := fun n hn ↦ by
    have hcol : A ^ n *ᵥ b = Vm *ᵥ Pi.single ⟨n, hn⟩ 1 := by
      ext a; dsimp only [Vm]; rw [mulVec_single_one, col_apply, extControllabilityMatrix_apply]
    have hinv : Vm⁻¹ *ᵥ (A ^ n *ᵥ b) = Pi.single ⟨n, hn⟩ 1 :=
      hVm_inj (by rw [mulVec_mulVec, Matrix.mul_nonsing_inv Vm hVm_det, one_mulVec, hcol])
    dsimp only [Lseq, Rseq]; rw [hinv, Pi.single_apply]
    by_cases hlt : n < m - 1
    · simp [hlt, show lastIdx ≠ ⟨n, hn⟩ from fun h ↦ by
        have := congrArg Fin.val h; dsimp [lastIdx] at this; omega]
    · simp [show lastIdx = ⟨n, hn⟩ by ext; dsimp [lastIdx]; omega, show n = m - 1 by omega,
        PaperLib.Multiset.hsymm_zero_degree]
  have hL_rec : ∀ k : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * s.esymm j * Lseq (k + m - j) =
      0 := fun k ↦ by
    have hvec : ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * s.esymm j) • (A ^ (k + m - j) *ᵥ b) =
        0 := by
      ext i; rw [Finset.sum_apply, Pi.zero_apply]
      have hpow_i : ∀ n : ℕ, (A ^ n *ᵥ b) i = x i ^ n := fun n ↦ by
        simp [A, b, diagonal_pow, mulVec_diagonal]
      have hprod0 : Polynomial.eval (x i) (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod = 0 :=
        by
          rw [Polynomial.eval_multiset_prod]
          exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (x i),
            Multiset.mem_map.mpr ⟨x i, by simp [s], rfl⟩, by simp⟩)
      have hsum_eval : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * s.esymm j * x i ^ (m - j) = 0 :=
        by
          have hp := congrArg (Polynomial.evalRingHom (x i)) (Multiset.prod_X_sub_X_eq_sum_esymm s)
          rw [map_sum, Polynomial.coe_evalRingHom, hprod0, hs_card] at hp
          simpa [Polynomial.coe_evalRingHom, mul_assoc] using hp.symm
      have hsplit : ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ j * s.esymm j) * (A ^ (k + m - j) *ᵥ b) i =
          x i ^ k * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * s.esymm j * x i ^ (m - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hpow_i, show k + m - j = k + (m - j) by omega, pow_add]; ring
      simpa only [Pi.smul_apply, smul_eq_mul] using hsplit.trans (by rw [hsum_eval, mul_zero])
    have hlin := congrFun (congrArg (Vm⁻¹ *ᵥ ·) hvec) lastIdx
    rw [mulVec_zero, Pi.zero_apply, mulVec_sum, Finset.sum_apply] at hlin
    simpa only [Lseq, mulVec_smul, Pi.smul_apply, smul_eq_mul] using hlin
  have hR_rec : ∀ k : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * s.esymm j * Rseq (k + m - j) =
      0 := fun k ↦ by
    let d : ℕ := k + 1
    have hw := PaperLib.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm
      s (Nat.le_add_left 1 k)
    by_cases hdm : d ≤ m
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdm 1))]
      · dsimp only [d]; rw [← hw]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Rseq, show ¬ (k + m - j < m - 1) by omega, ↓reduceIte,
          show k + m - j - (m - 1) = k + 1 - j by omega]
      · intro j hj hnot
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hgt : d < j := by simp only [Finset.mem_range, not_lt] at hnot; omega
        simp only [Rseq, show k + m - j < m - 1 by dsimp [d] at hgt; omega, ↓reduceIte, mul_zero]
    · push Not at hdm
      have hw' : ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * s.esymm j * PaperLib.Multiset.hsymm s (d - j) = 0 := by
        rw [Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdm.le 1))]
        · exact hw
        · intro j _ hnot
          have hgt : s.card < j := by
            rw [hs_card]; simp only [Finset.mem_range, not_lt] at hnot; omega
          rw [show s.esymm j = 0 by simp [Multiset.esymm, Multiset.powersetCard_eq_empty j hgt],
            mul_zero, zero_mul]
      rw [← hw']; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Rseq, show ¬ (k + m - j < m - 1) by dsimp [d] at hdm; omega, ↓reduceIte,
        show k + m - j - (m - 1) = d - j by dsimp [d] at hdm ⊢; omega]
  have hLR : ∀ n : ℕ, Lseq n = Rseq n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < m
      · exact hL_init n hn
      · let k : ℕ := n - m
        have hnk : k + m = n := by dsimp [k]; omega
        have hL_sp := hL_rec k; have hR_sp := hR_rec k
        rw [Finset.sum_range_succ'] at hL_sp hR_sp
        simp only [pow_zero, Multiset.esymm_zero, one_mul, Nat.sub_zero, hnk] at hL_sp hR_sp
        have htail_eq :
            ∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 1) * s.esymm (i + 1) * Lseq (n - (i + 1)) =
            ∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 1) * s.esymm (i + 1) * Rseq (n - (i + 1)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have := Finset.mem_range.mp hi; rw [ih (n - (i + 1)) (by omega)]
        linarith
  change Lseq (m + q) = completeHomogSymm m (q + 1) x
  rw [hLR (m + q)]
  simp only [Rseq, show ¬ (m + q < m - 1) by omega, ↓reduceIte,
    show m + q - (m - 1) = q + 1 by omega, s]
  exact (completeHomogSymm_eq_multiset_hsymm m (q + 1) x).symm

/-- For every `m : ℕ` and every nonnegative vector `x : Fin m → ℝ`, the positive-degree sequence
`q ↦ completeHomogSymm m (q + 1) x` is log-concave. -/
theorem isLogConcaveSeq_completeHomogSymm_succ (m : ℕ) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsLogConcaveSeq (fun q ↦ completeHomogSymm m (q + 1) x) := by
  by_cases hm : 1 ≤ m
  · let y : Fin m → ℝ := x ∘ Tuple.sort x
    have hy_mono : Monotone y := Tuple.monotone_sort x
    have hy_eq : ∀ k : ℕ, completeHomogSymm m k y = completeHomogSymm m k x :=
      fun k ↦ completeHomogSymm_comp_perm k x (Tuple.sort x)
    let ySeq : ℕ → Fin m → ℝ := fun n i ↦ y i + ((i.1 + 1 : ℝ) * ((n : ℝ) + 1)⁻¹)
    have hySeq_pos : ∀ n i, 0 < ySeq n i := fun n i ↦
      add_pos_of_nonneg_of_pos (hx (Tuple.sort x i))
        (mul_pos (by positivity) (inv_pos.mpr (by positivity)))
    have hySeq_strict : ∀ n, StrictMono (ySeq n) := fun n i j hij ↦ by
      have hij_lt : ((i.1 : ℝ) + 1) < ((j.1 : ℝ) + 1) := by exact_mod_cast Nat.succ_lt_succ hij
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [ySeq]; linarith [hy_mono hij.le, mul_lt_mul_of_pos_right hij_lt hinv]
    have hySeq_lc : ∀ n, IsLogConcaveSeq (fun q ↦ completeHomogSymm m (q + 1) (ySeq n)) :=
      fun n ↦ by
        have hfn : (fun q ↦ completeHomogSymm m (q + 1) (ySeq n)) =
            ltiCoordSeq (diagonal (ySeq n)) (fun _ ↦ (1 : ℝ))
              ⟨0, by rw [(infControllabilityRank_diagonal_ones (hySeq_pos n)
                (hySeq_strict n)).2]; omega⟩ :=
          funext fun q ↦ (ltiCoordSeq_diagonal_zero_eq_completeHomogSymm hm (hySeq_pos n)
            (hySeq_strict n) q).symm
        have hSC : (infControllabilityMatrix (diagonal (ySeq n)) (fun _ ↦ (1 : ℝ))).IsSignConsistent
            (infControllabilityRank (diagonal (ySeq n)) (fun _ ↦ (1 : ℝ))) := by
          rw [(infControllabilityRank_diagonal_ones (hySeq_pos n) (hySeq_strict n)).2]
          exact isSignConsistent_infControllabilityMatrix_diagonal_ones (hySeq_pos n)
            (hySeq_strict n)
        rw [hfn]; exact isLogConcaveSeq_ltiCoordSeq hSC _
    have htend_y : Filter.Tendsto ySeq Filter.atTop (nhds y) := by
      rw [tendsto_pi_nhds]; intro i
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop
      have hinv0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          tendsto_inv_atTop_zero.comp hnat
      simpa only [ySeq, mul_zero, add_zero] using
        (tendsto_const_nhds (x := y i)).add ((tendsto_const_nhds (x := (i.1 + 1 : ℝ))).mul hinv0)
    rw [isLogConcaveSeq_iff_succ]; intro q
    rw [← hy_eq (q + 1), ← hy_eq (q + 1 + 2), ← hy_eq (q + 1 + 1)]
    have ht k := (continuous_completeHomogSymm m k).continuousAt.tendsto.comp htend_y
    exact le_of_tendsto_of_tendsto ((ht (q + 1)).mul (ht (q + 1 + 2))) ((ht (q + 1 + 1)).pow 2)
      (Filter.Eventually.of_forall fun n ↦ (isLogConcaveSeq_iff_succ.mp (hySeq_lc n)) q)
  · obtain rfl : m = 0 := by omega
    rw [show (fun q ↦ completeHomogSymm 0 (q + 1) x) = fun _ ↦ 0 by ext; simp]
    exact isLogConcaveSeq_const 0

/-- Log-concavity of complete homogeneous symmetric polynomials: for every `m : ℕ` and nonnegative
vector `x : Fin m → ℝ`, the full sequence `q ↦ completeHomogSymm m q x` is log-concave. -/
theorem isLogConcaveSeq_completeHomogSymm (m : ℕ) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsLogConcaveSeq (fun q ↦ completeHomogSymm m q x) := by
  rw [isLogConcaveSeq_iff_succ]; intro q
  cases q with
  | zero =>
    let s : Multiset ℝ := Finset.univ.val.map x
    have hw1 := PaperLib.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm s (le_rfl : 1 ≤ 1)
    have hw2 := PaperLib.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm s (by decide : 1 ≤ 2)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hw1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hw2
    simp only [pow_zero, Multiset.esymm_zero, PaperLib.Multiset.hsymm_zero_degree, one_mul,
      mul_one, Nat.sub_zero, Nat.sub_self, pow_one, neg_one_sq,
      show 2 - 1 = 1 from rfl] at hw1 hw2
    have he2_nn : 0 ≤ s.esymm 2 := by
      refine Multiset.sum_nonneg fun p hp ↦ ?_
      rcases Multiset.mem_map.mp hp with ⟨t, ht, rfl⟩
      refine Multiset.prod_nonneg fun r hr ↦ ?_
      rcases Multiset.mem_map.mp
        (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hr) with ⟨i, _, rfl⟩
      exact hx i
    rw [completeHomogSymm_zero_right, one_mul, completeHomogSymm_eq_multiset_hsymm,
      completeHomogSymm_eq_multiset_hsymm]
    change PaperLib.Multiset.hsymm s 2 ≤ PaperLib.Multiset.hsymm s 1 ^ 2
    have he1 : s.esymm 1 = PaperLib.Multiset.hsymm s 1 := by linarith
    have hw2' : PaperLib.Multiset.hsymm s 2 + s.esymm 2 = PaperLib.Multiset.hsymm s 1 ^ 2 := by
      linear_combination hw2 + PaperLib.Multiset.hsymm s 1 * he1
    linarith [he2_nn, hw2']
  | succ q =>
    exact (isLogConcaveSeq_iff_succ.mp (isLogConcaveSeq_completeHomogSymm_succ m hx)) q

end CompleteHomogeneousSymmetric

/-! ### Section 2: Similarity Invariance, Counterexample, and Observable Hankel Matrices -/

section TransformAndHankel

variable {m : ℕ}

/-- Left-multiplication invariance of Moore–Penrose controllability coordinates under any
invertible `T : Matrix (Fin m) (Fin m) ℝ` (`IsUnit T.det`). -/
theorem pinv_mul_extControllabilityMatrix_mulVec_pow {A T : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hT : IsUnit T.det) (k : ℕ) :
    (T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
        (T *ᵥ (A ^ k *ᵥ b)) =
      (extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ (A ^ k *ᵥ b) := by
  let U := extControllabilityMatrix (infControllabilityRank A b) A b
  let M := T * U
  let w := U.pinv *ᵥ (A ^ k *ᵥ b)
  have hUw : U *ᵥ w = A ^ k *ᵥ b := mulVec_pinv_extControllabilityMatrix_pow_mulVec A b k
  have hinjU : Function.Injective U.mulVec := U.rank_eq_card_iff_mulVec_injective.mp (by simp [U])
  have hinjT : Function.Injective T.mulVec :=
    T.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr hT)
  have hinjM : Function.Injective M.mulVec := fun x y hxy ↦
    hinjU (hinjT (by simpa only [M, mulVec_mulVec] using hxy))
  have hTM : T *ᵥ (A ^ k *ᵥ b) = M *ᵥ w := by rw [← hUw, mulVec_mulVec]
  change M.pinv *ᵥ (T *ᵥ (A ^ k *ᵥ b)) = w
  rw [hTM]
  exact hinjM (by rw [mulVec_mulVec, mulVec_mulVec]; dsimp only [M]; rw [Matrix.mul_pinv_mul_self])

/-- Finite-horizon submatrix form of left-multiplication invariance on
`T * extControllabilityMatrix N A b` for `hrN : infControllabilityRank A b ≤ N`. -/
theorem pinv_submatrix_mul_extControllabilityMatrix_mulVec {A T : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hT : IsUnit T.det) {N : ℕ} (hrN : infControllabilityRank A b ≤ N) (k : ℕ) :
    (((T * extControllabilityMatrix N A b).submatrix id (Fin.castLE hrN)).pinv *ᵥ
        (T *ᵥ (A ^ k *ᵥ b))) =
      (extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ (A ^ k *ᵥ b) := by
  have hsub : (T * extControllabilityMatrix N A b).submatrix id (Fin.castLE hrN) =
      T * extControllabilityMatrix (infControllabilityRank A b) A b := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, pinv_mul_extControllabilityMatrix_mulVec_pow hT]

/-- Exact invariance of `pinvColL1Vec` under invertible left multiplication `T * C^N(A, b)`. -/
theorem pinvColL1Vec_mul_extControllabilityMatrix {A T : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hT : IsUnit T.det) {N : ℕ} (hrN : infControllabilityRank A b ≤ N) :
    pinvColL1Vec hrN (T * extControllabilityMatrix N A b) =
      pinvColL1Vec hrN (extControllabilityMatrix N A b) := by
  ext j
  have hcol : (fun a ↦ (T * extControllabilityMatrix N A b) a j) = T *ᵥ (A ^ j.1 *ᵥ b) := by
    ext a; simp [Matrix.mul_apply, mulVec, dotProduct]
  have hcol0 : (fun a ↦ extControllabilityMatrix N A b a j) = A ^ j.1 *ᵥ b := by ext a; simp
  rw [pinvColL1Vec_apply, pinvColL1Vec_apply, hcol, hcol0,
    pinv_submatrix_mul_extControllabilityMatrix_mulVec hT hrN,
    extControllabilityMatrix_submatrix_castLE]

/-- Coordinate log-concavity under invertible transformation: if `(infControllabilityMatrix A b)`
is `r`-sign consistent and `IsUnit T.det`, each `|((T * V_r).pinv *ᵥ ...) i|` is log-concave. -/
theorem isLogConcaveSeq_abs_pinv_mul_extControllabilityMatrix_coord
    {A T : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (hT : IsUnit T.det) (i : Fin (infControllabilityRank A b)) :
    IsLogConcaveSeq (fun q ↦
      |((T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (T *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b))) i|) := by
  have heq : (fun q ↦
      |((T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (T *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b))) i|) =
      ltiCoordSeq A b i.rev := funext fun q ↦ by
    rw [pinv_mul_extControllabilityMatrix_mulVec_pow hT, ltiCoordSeq_eq_abs_pinv hSC i.rev q,
      Fin.rev_rev]
  rw [heq]; exact isLogConcaveSeq_ltiCoordSeq hSC i.rev

/-- Counterexample to the literal unsigned sum `|1_rᵀ V_r^\dagger V_{(:, r + k)}|`: for
`A = diagonal ![3 / 2, 2]`, `b = ![1, 1]`, and `T = 1`, `(A, b)` is controllable (`r = 2`) and
`2`-sign consistent, yet `pLit 0 = 1 / 2`, `pLit 1 = 5 / 4`, `pLit 2 = 47 / 8`, so `pLit` is not
log-concave. -/
theorem not_isLogConcaveSeq_literal_transform_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(3 / 2 : ℝ), 2]
    let b : Fin 2 → ℝ := ![1, 1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let pLit : ℕ → ℝ := fun q ↦
      |∑ i : Fin 2, ((T * extControllabilityMatrix 2 A b).pinv *ᵥ (T *ᵥ (A ^ (2 + q) *ᵥ b))) i|
    IsControllableVec A b ∧ infControllabilityRank A b = 2 ∧
      (∀ N : ℕ, 2 ≤ N → (extControllabilityMatrix N A b).IsSignConsistent 2) ∧
      (infControllabilityMatrix A b).IsSignConsistent 2 ∧ IsUnit T.det ∧
      pLit 0 = 1 / 2 ∧ pLit 1 = 5 / 4 ∧ pLit 2 = 47 / 8 ∧ ¬ IsLogConcaveSeq pLit := by
  let x : Fin 2 → ℝ := ![(3 / 2 : ℝ), 2]
  have hxpos : ∀ i : Fin 2, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hxmono : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]; norm_num
  have hb_eq : (![1, 1] : Fin 2 → ℝ) = (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext i; fin_cases i <;> rfl
  obtain ⟨hctrl, hrk⟩ := infControllabilityRank_diagonal_ones hxpos hxmono
  have hSC := isSignConsistent_infControllabilityMatrix_diagonal_ones hxpos hxmono
  rw [← hb_eq] at hctrl hrk hSC
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal x
  let b : Fin 2 → ℝ := ![1, 1]
  let V₂ := extControllabilityMatrix 2 A b
  have hinjV₂ : Function.Injective V₂.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det V₂).mpr
      (isUnit_iff_ne_zero.mpr ((isControllableVec_iff A b).mp hctrl)))
  have hpinv_of (k : ℕ) (w : Fin 2 → ℝ) (hw : V₂ *ᵥ w = A ^ k *ᵥ b) :
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) * V₂).pinv *ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (A ^ k *ᵥ b)) = w := by
    rw [Matrix.one_mul, one_mulVec, ← hw]
    exact hinjV₂ (by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self])
  have hw0 := hpinv_of 2 ![-3, (7 / 2 : ℝ)] (by
    ext i; fin_cases i <;>
      simp [V₂, A, b, x, diagonal_pow, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
  have hw1 := hpinv_of 3 ![-(21 / 2 : ℝ), (37 / 4 : ℝ)] (by
    ext i; fin_cases i <;>
      simp [V₂, A, b, x, diagonal_pow, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
  have hw2 := hpinv_of 4 ![-(111 / 4 : ℝ), (175 / 8 : ℝ)] (by
    ext i; fin_cases i <;>
      simp [V₂, A, b, x, diagonal_pow, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
  let pLit : ℕ → ℝ := fun q ↦
    |∑ i : Fin 2, (((1 : Matrix (Fin 2) (Fin 2) ℝ) * V₂).pinv *ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (A ^ (2 + q) *ᵥ b))) i|
  have hp0 : pLit 0 = 1 / 2 := by dsimp [pLit]; rw [hw0, Fin.sum_univ_two]; norm_num
  have hp1 : pLit 1 = 5 / 4 := by dsimp [pLit]; rw [hw1, Fin.sum_univ_two]; norm_num
  have hp2 : pLit 2 = 47 / 8 := by dsimp [pLit]; rw [hw2, Fin.sum_univ_two]; norm_num
  have hnot_lc : ¬ IsLogConcaveSeq pLit := fun hlc ↦ by
    have h := (isLogConcaveSeq_iff_succ.mp hlc) 0; rw [hp0, hp1, hp2] at h; norm_num at h
  exact ⟨hctrl, hrk, (isSignConsistent_infControllabilityMatrix_iff A b).mp hSC, hSC, by simp,
    hp0, hp1, hp2, hnot_lc⟩

/-- Repaired tail `ℓ_1` log-concavity under invertible transformation: under `r`-sign consistency
and `IsUnit T.det`, `q ↦ vecL1Norm ((T * V_r).pinv *ᵥ (T *ᵥ (A ^ (r + q) *ᵥ b)))` is log-concave. -/
theorem isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix
    {A T : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (hT : IsUnit T.det) :
    IsLogConcaveSeq (fun q ↦
      vecL1Norm ((T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
        (T *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b)))) := by
  have heq : (fun q ↦
      vecL1Norm ((T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
        (T *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b)))) = ltiTailSumSeq A b := funext fun q ↦
    by rw [pinv_mul_extControllabilityMatrix_mulVec_pow hT, ltiTailSumSeq_eq_vecL1Norm hSC]
  rw [heq]; exact isLogConcaveSeq_ltiTailSumSeq hSC

/-- Equivalent signed-ones dot-product form `|(K_r *ᵥ 1_r) ⬝ᵥ ((T * V_r).pinv *ᵥ ...)|` of the
repaired transformed tail sequence. -/
theorem isLogConcaveSeq_abs_signedOnes_dot_pinv_mul_extControllabilityMatrix
    {A T : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (hT : IsUnit T.det) :
    IsLogConcaveSeq (fun q ↦
      |(signedAntidiag ℝ (infControllabilityRank A b) *ᵥ fun _ ↦ 1) ⬝ᵥ
        ((T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (T *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b)))|) := by
  have heq : (fun q ↦
      |(signedAntidiag ℝ (infControllabilityRank A b) *ᵥ fun _ ↦ 1) ⬝ᵥ
        ((T * extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
          (T *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b)))|) = ltiTailSumSeq A b :=
    funext fun q ↦ by
      have hnn : 0 ≤ ltiTailSumSeq A b q :=
        ltiTailSumSeq_eq_vecL1Norm hSC q ▸ vecL1Norm_nonneg _
      rw [pinv_mul_extControllabilityMatrix_mulVec_pow hT, dotProduct_comm, dotProduct_mulVec,
        ← mulVec_transpose, show ((signedAntidiag ℝ (infControllabilityRank A b))ᵀ *ᵥ
          ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
            (A ^ (infControllabilityRank A b + q) *ᵥ b))) ⬝ᵥ (fun _ ↦ 1) =
          ltiTailSumSeq A b q by rw [ltiTailSumSeq_apply]; simp [dotProduct], abs_of_nonneg hnn]
  rw [heq]; exact isLogConcaveSeq_ltiTailSumSeq hSC

/-- Observable Hankel matrix tail `ℓ_1` log-concavity: if `IsObservableVec A c` and
`(infControllabilityMatrix A b).IsSignConsistent r`, the Hankel tail `ℓ_1` sequence is
log-concave. -/
theorem isLogConcaveSeq_vecL1Norm_pinv_ltiHankelMatrix
    {A : Matrix (Fin m) (Fin m) ℝ} {b c : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (hobs : IsObservableVec A c) :
    IsLogConcaveSeq (fun q ↦
      vecL1Norm ((ltiHankelMatrix m (infControllabilityRank A b) A b c).pinv *ᵥ
        (extObservabilityMatrix m A c *ᵥ (A ^ (infControllabilityRank A b + q) *ᵥ b)))) :=
  ltiHankelMatrix_def m (infControllabilityRank A b) A b c ▸
    isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix hSC
      (isUnit_iff_ne_zero.mpr ((isObservableVec_iff A c).mp hobs))

/-- Full-vector unimodality for observable Hankel matrices: under `IsObservableVec A c` and
`r`-sign consistency, `pinvColL1Vec hrN (ltiHankelMatrix m N A b c)` equals
`pinvColL1Vec hrN (extControllabilityMatrix N A b)` and is unimodal for `N ≥ max r 1`. -/
theorem isUnimodalFin_pinvColL1Vec_ltiHankelMatrix
    {A : Matrix (Fin m) (Fin m) ℝ} {b c : Fin m → ℝ}
    (hSC : (infControllabilityMatrix A b).IsSignConsistent (infControllabilityRank A b))
    (hobs : IsObservableVec A c) {N : ℕ} (hN : max (infControllabilityRank A b) 1 ≤ N) :
    pinvColL1Vec (le_trans (le_max_left _ _) hN) (ltiHankelMatrix m N A b c) =
        pinvColL1Vec (le_trans (le_max_left _ _) hN) (extControllabilityMatrix N A b) ∧
      IsUnimodalFin
        (pinvColL1Vec (le_trans (le_max_left _ _) hN) (ltiHankelMatrix m N A b c)) := by
  have heq : pinvColL1Vec (le_trans (le_max_left _ _) hN) (ltiHankelMatrix m N A b c) =
      pinvColL1Vec (le_trans (le_max_left _ _) hN) (extControllabilityMatrix N A b) := by
    rw [ltiHankelMatrix_def]
    exact pinvColL1Vec_mul_extControllabilityMatrix
      (isUnit_iff_ne_zero.mpr ((isObservableVec_iff A c).mp hobs)) (le_trans (le_max_left _ _) hN)
  exact ⟨heq, heq.symm ▸ isUnimodalFin_pinvColL1Vec_extControllabilityMatrix hSC hN⟩

end TransformAndHankel

end Papers.arxiv_2503_19126
