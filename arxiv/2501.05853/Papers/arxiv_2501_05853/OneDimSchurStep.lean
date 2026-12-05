module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov, "Multidimensional moment
   problem and diagonal Schur algorithm", arXiv:2501.05853, https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05853.HankelNormalIndices
public import Papers.arxiv_2501_05853.NontangentialAsymptotics
public import Papers.arxiv_2501_05853.StieltjesFractions

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# One-Step Schur Reduction, Lower-Hessenberg Toeplitz Calculus, and Atom Formulas

This module develops the one-step Schur algebraic and asymptotic engine over general filters
`ℱ : Filter α` and variables `w : α → ℂ` (`arXiv:2501.05853v1`, Section 1):

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `cauchyInv`, `lowerTriToeplitz`, `lowerHessToeplitz`, `cauchyInv_eq_lowerHessToeplitz_det`:
  Cauchy-convolution reciprocal sequence and Cramer's determinantal formula in terms of
  lower-Hessenberg Toeplitz matrices.
* `schurStepSeq`, `schurStepSeq_eq_lowerHessToeplitz`, `hankelOrthoPoly_eq_sum_cauchyInv`:
  the corrected `\eqref{14.int.th_4}` determinantal step sequence and polynomial atom `a_0`.
* `sFracAtomMMatrix`, `sFracAtomM`, `sFracRemainderG`, `sFracAtomL`, `sFracNextSeq`:
  S-fraction atoms `(m_1, l_1)` matching `\eqref{eqimnm1:}` and `\eqref{eq:l_j0xxx1}`, and
  the residual sequences `s^{(2)}` and `s^{(3)}`.
* `HasInvLittleO`, `hasInvPowerAsymptotic_jStep_iff`, `hasInvPowerAsymptotic_jStep_boundary_iff`,
  `hasInvPowerAsymptotic_oddSFraction_base_iff`, `hasInvPowerAsymptotic_sStep_base_iff`,
  `hasInvPowerAsymptotic_sStep_succ_iff`: general-filter one-step J-fraction
  (`\label{14p.int.th_ind}`) and S-fraction reductions.

## Source correspondence

* `\label{14p.int.th_ind}`, `\eqref{14.int.th_2}`--`\eqref{14.int.th_4}` —
  `schurStepSeq`, `schurStepSeq_eq_lowerHessToeplitz`, `hasInvPowerAsymptotic_jStep_iff`.
* `\eqref{eqimnm1:}`--`\eqref{eq:l_j0xxx1}` — `sFracAtomM`, `sFracAtomL`,
  `sFracRemainderG`, `sFracNextSeq`.

## Formalization notes

* Eq. `(14.int.th_4)` of `arXiv:2501.05853v1` writes denominator `s_0^{j+n_1+2}` instead of
  `s_{n_1-1}^{j+n_1+1}`, and `\eqref{14.int.th_3}` writes `-∑_{j=0}^{ℓ-2n_1} s_j^{(1)} / z^j`
  without the `+1` exponent shift and `+ o(1/z^{ℓ-2n_1+1})` remainder;
  `schurStepSeq_eq_lowerHessToeplitz` and `hasInvPowerAsymptotic_jStep_iff` establish the
  corrected statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix Polynomial
open scoped OnePoint Topology

/-! ### 1. Cauchy Inverse and Lower-Hessenberg Toeplitz Cramer Formula -/

section CauchyInv

variable {K : Type*} [Field K]

/-- Cauchy-convolution reciprocal sequence `q` of `t : ℕ → K` satisfying
`∑_{k=0}^m q_k t_{m-k} = δ_{m,0}` when `t 0 ≠ 0`. -/
def cauchyInv (t : ℕ → K) : ℕ → K
  | 0 => (t 0)⁻¹
  | m + 1 => -(t 0)⁻¹ * ∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1)

theorem cauchyInv_def (t : ℕ → K) (m : ℕ) :
    cauchyInv t m =
      match m with
      | 0 => (t 0)⁻¹
      | k + 1 => -(t 0)⁻¹ * ∑ i : Fin (k + 1), cauchyInv t i.1 * t (k + 1 - i.1) := by
  cases m <;> simp only [cauchyInv]

@[simp, grind =]
theorem cauchyInv_zero (t : ℕ → K) : cauchyInv t 0 = (t 0)⁻¹ := by
  simp only [cauchyInv]

theorem cauchyInv_succ (t : ℕ → K) (m : ℕ) :
    cauchyInv t (m + 1) = -(t 0)⁻¹ * ∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1) := by
  simp only [cauchyInv]

/-- Fundamental Cauchy convolution identity `∑_{k=0}^m cauchyInv t k * t (m - k) = δ_{m, 0}`
whenever `t 0 ≠ 0`. -/
theorem cauchyInv_conv {t : ℕ → K} (ht : t 0 ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), cauchyInv t k * t (m - k) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [inv_mul_cancel₀ ht]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, ← Fin.sum_univ_eq_sum_range, cauchyInv_succ]
    have hmul : (-(t 0)⁻¹ * ∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1)) * t 0 =
        - ∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1) := by
      calc
        (-(t 0)⁻¹ * ∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1)) * t 0 =
            -((t 0)⁻¹ * t 0) * ∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1) := by ring
        _ = -∑ k : Fin (m + 1), cauchyInv t k.1 * t (m + 1 - k.1) := by
          rw [inv_mul_cancel₀ ht, neg_one_mul]
    rw [hmul, add_neg_cancel]
    simp

/-- Lower-triangular `n × n` Toeplitz matrix `(t (r - c))` for `c ≤ r`. -/
def lowerTriToeplitz {R : Type*} [Zero R] (t : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if c.1 ≤ r.1 then t (r.1 - c.1) else 0

theorem lowerTriToeplitz_def {R : Type*} [Zero R] (t : ℕ → R) (n : ℕ) :
    lowerTriToeplitz t n = Matrix.of fun r c ↦ if c.1 ≤ r.1 then t (r.1 - c.1) else 0 := by
  simp only [lowerTriToeplitz]

@[simp, grind =]
theorem lowerTriToeplitz_apply {R : Type*} [Zero R] (t : ℕ → R) (n : ℕ) (r c : Fin n) :
    lowerTriToeplitz t n r c = if c.1 ≤ r.1 then t (r.1 - c.1) else 0 := by
  simp only [lowerTriToeplitz, Matrix.of_apply]

/-- Lower-Hessenberg `m × m` Toeplitz matrix `(t (r + 1 - c))` for `c ≤ r + 1`. -/
def lowerHessToeplitz {R : Type*} [Zero R] (t : ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ if c.1 ≤ r.1 + 1 then t (r.1 + 1 - c.1) else 0

theorem lowerHessToeplitz_def {R : Type*} [Zero R] (t : ℕ → R) (m : ℕ) :
    lowerHessToeplitz t m = Matrix.of fun r c ↦ if c.1 ≤ r.1 + 1 then t (r.1 + 1 - c.1) else 0 := by
  simp only [lowerHessToeplitz]

@[simp, grind =]
theorem lowerHessToeplitz_apply {R : Type*} [Zero R] (t : ℕ → R) (m : ℕ) (r c : Fin m) :
    lowerHessToeplitz t m r c = if c.1 ≤ r.1 + 1 then t (r.1 + 1 - c.1) else 0 := by
  simp only [lowerHessToeplitz, Matrix.of_apply]

/-- Determinant of `lowerTriToeplitz t n` equals `(t 0) ^ n`. -/
theorem det_lowerTriToeplitz {R : Type*} [CommRing R] (t : ℕ → R) (n : ℕ) :
    (lowerTriToeplitz t n).det = (t 0) ^ n := by
  have hlow : (lowerTriToeplitz t n).IsLowerTriangular := fun r c hrc ↦ by
    have hnot : ¬ c.1 ≤ r.1 := not_le_of_gt hrc
    simp [hnot]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  simp

private lemma lowerTriToeplitz_mulVec_cauchyInv {t : ℕ → K} (ht : t 0 ≠ 0) (n : ℕ) :
    lowerTriToeplitz t (n + 1) *ᵥ (fun k : Fin (n + 1) ↦ cauchyInv t k.1) =
      Pi.single (0 : Fin (n + 1)) 1 := by
  classical
  ext r
  simp only [Matrix.mulVec, dotProduct, lowerTriToeplitz_apply]
  have hsum : (∑ c : Fin (n + 1), (if c.1 ≤ r.1 then t (r.1 - c.1) else 0) * cauchyInv t c.1) =
      ∑ c ∈ Finset.range (r.1 + 1), cauchyInv t c * t (r.1 - c) := by
    rw [Fin.sum_univ_eq_sum_range (fun c ↦
      (if c ≤ r.1 then t (r.1 - c) else 0) * cauchyInv t c)]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt r.isLt)]
    have h0 : ∑ c ∈ Finset.Ico (r.1 + 1) (n + 1),
        (if c ≤ r.1 then t (r.1 - c) else 0) * cauchyInv t c = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have := (Finset.mem_Ico.mp hc).1
        rw [ite_eq_right (by omega), zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [ite_eq_left this, mul_comm]
  rw [hsum, cauchyInv_conv ht r.1]
  by_cases hr0 : r = (0 : Fin (n + 1))
  · subst hr0; simp
  · have hrv : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
    simp [hrv, hr0]

/-- Cramer's rule formula expressing `cauchyInv t m` as `(-1)^m (t 0)^{-(m+1)}` times the
determinant of the `m × m` lower-Hessenberg Toeplitz matrix `lowerHessToeplitz t m`. -/
theorem cauchyInv_eq_lowerHessToeplitz_det {t : ℕ → K} (ht : t 0 ≠ 0) (m : ℕ) :
    cauchyInv t m = (-1 : K) ^ m * (t 0)⁻¹ ^ (m + 1) * (lowerHessToeplitz t m).det := by
  classical
  let A := lowerTriToeplitz t (m + 1)
  let qVec : Fin (m + 1) → K := fun k ↦ cauchyInv t k.1
  let e0 : Fin (m + 1) → K := Pi.single (0 : Fin (m + 1)) 1
  have hAq : A *ᵥ qVec = e0 := lowerTriToeplitz_mulVec_cauchyInv ht m
  have hdetA : A.det = t 0 ^ (m + 1) := det_lowerTriToeplitz t (m + 1)
  have hA_cram : A *ᵥ (A.cramer e0 - A.det • qVec) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_cramer, Matrix.mulVec_smul, hAq, sub_self]
  have hdet_ne : A.det ≠ 0 := by rw [hdetA]; exact pow_ne_zero _ ht
  have heq_vec : A.cramer e0 = A.det • qVec :=
    sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hA_cram)
  have hlast : A.cramer e0 (Fin.last m) = A.det * cauchyInv t m := by
    simpa [qVec] using congr_fun heq_vec (Fin.last m)
  have hcol : A.cramer e0 (Fin.last m) = (A.updateCol (Fin.last m) e0).det :=
    Matrix.cramer_apply A e0 (Fin.last m)
  have hdet_exp : (A.updateCol (Fin.last m) e0).det =
      (-1 : K) ^ m * (lowerHessToeplitz t m).det := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row _ (Fin.last m)]
    have hrow : ∀ j : Fin (m + 1), (A.updateCol (Fin.last m) e0)ᵀ (Fin.last m) j = e0 j :=
      fun j ↦ by simp
    have hj_only : ∀ j : Fin (m + 1), j ≠ (0 : Fin (m + 1)) →
        (-1 : K) ^ ((Fin.last m : ℕ) + j.1) *
          (A.updateCol (Fin.last m) e0)ᵀ (Fin.last m) j *
            ((A.updateCol (Fin.last m) e0)ᵀ.submatrix (Fin.last m).succAbove j.succAbove).det =
          0 := by
      intro j hj
      rw [hrow j]
      simp [e0, hj]
    rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun j _ hj ↦ hj_only j hj) (by simp)]
    rw [hrow 0, Fin.val_zero, Fin.val_last, add_zero]
    have he00 : e0 (0 : Fin (m + 1)) = 1 := by simp [e0]
    have hsub : ((A.updateCol (Fin.last m) e0)ᵀ.submatrix (Fin.last m).succAbove
        (0 : Fin (m + 1)).succAbove) = (lowerHessToeplitz t m)ᵀ := by
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.succAbove_last,
        Fin.succAbove_zero]
      rw [Matrix.updateCol_ne (Fin.castSucc_ne_last r)]
      simp [A]
    rw [he00, mul_one, hsub, Matrix.det_transpose]
  rw [hcol, hdet_exp, hdetA] at hlast
  have hpow_ne : t 0 ^ (m + 1) ≠ 0 := pow_ne_zero _ ht
  calc
    cauchyInv t m = (t 0 ^ (m + 1))⁻¹ * (t 0 ^ (m + 1) * cauchyInv t m) := by
      field_simp [hpow_ne]
    _ = (t 0 ^ (m + 1))⁻¹ * ((-1 : K) ^ m * (lowerHessToeplitz t m).det) := by rw [← hlast]
    _ = (-1 : K) ^ m * (t 0)⁻¹ ^ (m + 1) * (lowerHessToeplitz t m).det := by
      rw [inv_pow]; ring

end CauchyInv

/-! ### 2. First Normal Index Orthogonality and Atom Polynomials -/

section AtomFormulas

variable {K : Type*} [Field K]

/-- Schur-reduced moment sequence `s^{(1)}` of `\eqref{14.int.th_4}` after one J-fraction step
at first normal index `n₁`: `s_j^{(1)} = -s_{n₁-1} q_{n₁+1+j}`. -/
def schurStepSeq (s : ℕ → K) (n₁ : ℕ) (j : ℕ) : K :=
  -s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) (n₁ + 1 + j)

theorem schurStepSeq_def (s : ℕ → K) (n₁ j : ℕ) :
    schurStepSeq s n₁ j = -s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) (n₁ + 1 + j) := by
  simp only [schurStepSeq]

/-- Entrywise presentation of the `(j + n₁ + 1) × (j + n₁ + 1)` lower-Hessenberg Toeplitz
matrix appearing in `\eqref{14.int.th_4}`. -/
theorem lowerHessToeplitz_shift_apply (s : ℕ → K) (n₁ m : ℕ) (r c : Fin m) :
    lowerHessToeplitz (fun u ↦ s (n₁ - 1 + u)) m r c =
      if c.1 ≤ r.1 + 1 then
        if 1 ≤ n₁ then s (n₁ + r.1 - c.1) else s (r.1 + 1 - c.1)
      else 0 := by
  simp only [lowerHessToeplitz_apply]
  split_ifs with h1 h2
  · congr 1; omega
  · have hn0 : n₁ = 0 := by omega
    subst hn0; simp
  · rfl

/-- Corrected determinantal formula `\eqref{14.int.th_4}`:
`s_j^{(1)} = (-1)^{j+n₁} / s_{n₁-1}^{j+n₁+1} * det(H_{j+n₁+1})`. -/
theorem schurStepSeq_eq_lowerHessToeplitz {s : ℕ → K} {n₁ : ℕ}
    (hs : s (n₁ - 1) ≠ 0) (j : ℕ) :
    schurStepSeq s n₁ j =
      (-1 : K) ^ (j + n₁) / s (n₁ - 1) ^ (j + n₁ + 1) *
        (lowerHessToeplitz (fun r ↦ s (n₁ - 1 + r)) (j + n₁ + 1)).det := by
  rw [schurStepSeq_def, show n₁ + 1 + j = j + n₁ + 1 by omega,
    cauchyInv_eq_lowerHessToeplitz_det (by simpa using hs)]
  have hneg : (-1 : K) ^ (j + n₁ + 1) = -(-1 : K) ^ (j + n₁) := by rw [pow_succ]; ring
  have hpow : s (n₁ - 1) ^ (j + n₁ + 1 + 1) =
      s (n₁ - 1) * s (n₁ - 1) ^ (j + n₁ + 1) := by rw [pow_succ]; ring
  simp only [add_zero]
  rw [hneg, inv_pow, hpow]
  field_simp [hs]

/-- Explicit matrix presentation of `\eqref{14.int.th_4}` for `1 ≤ n₁`. -/
theorem schurStepSeq_eq_det_shift {s : ℕ → K} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hs : s (n₁ - 1) ≠ 0) (j : ℕ) :
    schurStepSeq s n₁ j =
      (-1 : K) ^ (j + n₁) / s (n₁ - 1) ^ (j + n₁ + 1) *
        (Matrix.of fun r c : Fin (j + n₁ + 1) ↦
          if c.1 ≤ r.1 + 1 then s (n₁ + r.1 - c.1) else 0).det := by
  rw [schurStepSeq_eq_lowerHessToeplitz hs j]
  congr 2; ext r c
  rw [lowerHessToeplitz_shift_apply, Matrix.of_apply]
  split_ifs with h1 <;> simp

private lemma shiftedHankelDet_pred_first_normal {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) :
    shiftedHankelDet s (ν - 1) =
      (-1 : K) ^ ((ν - 1) * (ν - 2) / 2) * s (ν - 1) ^ (ν - 1) := by
  rcases eq_or_lt_of_le hν with rfl | hν2
  · simp
  · rw [shiftedHankelDet_eq_hankelDet_shift,
      hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hzero (j + 1) (by omega)),
      show ν - 1 - 1 = ν - 2 by omega, show ν - 2 + 1 = ν - 1 by omega]

private lemma sum_cauchyInv_sub_orthog {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) {i : ℕ} (hi : i < ν) :
    ∑ k ∈ Finset.range (ν + 1),
        cauchyInv (fun r ↦ s (ν - 1 + r)) k * s (i + (ν - k)) = 0 := by
  let t : ℕ → K := fun r ↦ s (ν - 1 + r)
  have ht : t 0 ≠ 0 := by simpa [t] using hne
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 2 ≤ ν + 1 by omega)]
  have hlow : ∀ k ∈ Finset.range (i + 2),
      cauchyInv t k * s (i + (ν - k)) = cauchyInv t k * t (i + 1 - k) := fun k hk ↦ by
    have hk_le : k ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 1; simp only [t]; congr 1; omega
  have hhigh : ∑ k ∈ Finset.Ico (i + 2) (ν + 1), cauchyInv t k * s (i + (ν - k)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hk2 := (Finset.mem_Ico.mp hk).2
      rw [hzero (i + (ν - k)) (by omega), mul_zero]
  rw [Finset.sum_congr rfl hlow, hhigh, add_zero, show i + 2 = (i + 1) + 1 by omega,
    cauchyInv_conv ht (i + 1)]
  simp

private lemma eq_hankelOrthoPoly_of_monic_orthog {s : ℕ → K} {n : ℕ}
    (hD : hankelDet s n ≠ 0) {Q : K[X]} (hQ_deg : Q.natDegree ≤ n) (hQ_coeff : Q.coeff n = 1)
    (hQ_orth : ∀ i < n, ∑ j ∈ Finset.range (n + 1), Q.coeff j * s (i + j) = 0) :
    Q = hankelOrthoPoly s n := by
  let R := Q - hankelOrthoPoly s n
  have hR_coeff_ge : ∀ k ≥ n, R.coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have hc1 : (hankelOrthoPoly s n).coeff n = 1 := by
        simpa [Polynomial.leadingCoeff, hankelOrthoPoly_natDegree hD] using
          (hankelOrthoPoly_monic hD).leadingCoeff
      rw [hQ_coeff, hc1, sub_self]
    · have hcQ : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt)
      have hcP : (hankelOrthoPoly s n).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hankelOrthoPoly_natDegree hD).symm ▸ hgt)
      rw [hcQ, hcP, sub_zero]
  have hR_mul : hankelMatrix s n *ᵥ (fun j : Fin n ↦ R.coeff j.1) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
    have hsum1 : ∑ j ∈ Finset.range (n + 1), R.coeff j * s (i.1 + j) = 0 := by
      simp_rw [R, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib,
        hQ_orth i.1 i.isLt, hankelOrthoPoly_orthog s n i.isLt, sub_zero]
    rw [Finset.sum_range_succ, hR_coeff_ge n le_rfl, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range] at hsum1
    simpa [mul_comm] using hsum1
  have hR_vec : (fun j : Fin n ↦ R.coeff j.1) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← hankelDet_def]) hR_mul
  ext k
  by_cases hkn : k < n
  · have hk := congr_fun hR_vec ⟨k, hkn⟩
    simp only [R, Polynomial.coeff_sub, Pi.zero_apply, sub_eq_zero] at hk
    exact hk
  · have hk := hR_coeff_ge k (by omega)
    simp only [R, Polynomial.coeff_sub, sub_eq_zero] at hk
    exact hk

/-- Explicit Cauchy-inverse expansion of the bordered Hankel polynomial `hankelOrthoPoly s n₁`
at the first normal index `n₁` (`\eqref{14.int.th_3}`). -/
theorem hankelOrthoPoly_eq_sum_cauchyInv {s : ℕ → K} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hzero : ∀ j < n₁ - 1, s j = 0) (hne : s (n₁ - 1) ≠ 0) :
    hankelOrthoPoly s n₁ =
      ∑ k ∈ Finset.range (n₁ + 1),
        Polynomial.C (s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) k) *
          Polynomial.X ^ (n₁ - k) := by
  let Q : K[X] := ∑ k ∈ Finset.range (n₁ + 1),
    Polynomial.C (s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) k) * Polynomial.X ^ (n₁ - k)
  have hD : hankelDet s n₁ ≠ 0 := by
    rw [hankelDet_eq_of_forall_lt_eq_zero hzero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  have hcoeff : ∀ j : ℕ, Q.coeff j =
      if j ≤ n₁ then s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) (n₁ - j) else 0 := by
    intro j
    dsimp [Q]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ≤ n₁
    · rw [ite_eq_left hj, Finset.sum_eq_single (n₁ - j)]
      · simp [show n₁ - (n₁ - j) = j by omega]
      · intro k hk hkne
        have hkle : k ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ite_eq_right (by omega)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkle : k ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ite_eq_right (by omega)]
  have hdeg : Q.natDegree ≤ n₁ :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hcoeff k, ite_eq_right (by omega)]
  have hlead : Q.coeff n₁ = 1 := by
    rw [hcoeff n₁, ite_eq_left le_rfl, Nat.sub_self, cauchyInv_zero,
      show n₁ - 1 + 0 = n₁ - 1 by omega, mul_inv_cancel₀ hne]
  have horth : ∀ i < n₁, ∑ j ∈ Finset.range (n₁ + 1), Q.coeff j * s (i + j) = 0 := by
    intro i hi
    have hbij : ∑ j ∈ Finset.range (n₁ + 1), Q.coeff j * s (i + j) =
        s (n₁ - 1) * ∑ k ∈ Finset.range (n₁ + 1),
          cauchyInv (fun r ↦ s (n₁ - 1 + r)) k * s (i + (n₁ - k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ n₁ - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun k hk ↦ ⟨n₁ - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
          by have := Finset.mem_range.mp hk; omega⟩)
        (fun j hj ↦ by
          have hjle : j ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hcoeff j, ite_eq_left hjle, show n₁ - (n₁ - j) = j by omega]; ring)
    rw [hbij, sum_cauchyInv_sub_orthog hn₁ hzero hne hi, mul_zero]
  exact (eq_hankelOrthoPoly_of_monic_orthog hD hdeg hlead horth).symm

/-- The `ν × ν` bordered shifted-Hankel polynomial matrix appearing in `\eqref{eqimnm1:}`. -/
def sFracAtomMMatrix {R : Type*} [CommRing R] (s : ℕ → R) (ν : ℕ) :
    Matrix (Fin ν) (Fin ν) R[X] :=
  Matrix.of fun i j ↦ if i.1 + 1 < ν then Polynomial.C (s (i.1 + j.1 + 1)) else Polynomial.X ^ j.1

theorem sFracAtomMMatrix_def {R : Type*} [CommRing R] (s : ℕ → R) (ν : ℕ) :
    sFracAtomMMatrix s ν =
      Matrix.of fun i j ↦
        if i.1 + 1 < ν then Polynomial.C (s (i.1 + j.1 + 1)) else Polynomial.X ^ j.1 := by
  simp only [sFracAtomMMatrix]

@[simp, grind =]
theorem sFracAtomMMatrix_apply {R : Type*} [CommRing R] (s : ℕ → R) (ν : ℕ) (i j : Fin ν) :
    sFracAtomMMatrix s ν i j =
      if i.1 + 1 < ν then Polynomial.C (s (i.1 + j.1 + 1)) else Polynomial.X ^ j.1 := by
  simp only [sFracAtomMMatrix, Matrix.of_apply]

/-- The first S-fraction polynomial atom `m_1(z)` from `\eqref{eqimnm1:}`:
`(-1)^{ν + 1} / D_ν * det(sFracAtomMMatrix s ν)`. -/
def sFracAtomM (s : ℕ → K) (ν : ℕ) : K[X] :=
  Polynomial.C ((-1 : K) ^ (ν + 1) * (hankelDet s ν)⁻¹) * (sFracAtomMMatrix s ν).det

theorem sFracAtomM_def (s : ℕ → K) (ν : ℕ) :
    sFracAtomM s ν =
      Polynomial.C ((-1 : K) ^ (ν + 1) * (hankelDet s ν)⁻¹) * (sFracAtomMMatrix s ν).det := by
  simp only [sFracAtomM]

private lemma det_sFracAtomMMatrix_eq_sum_monomial (s : ℕ → K) {ν : ℕ} (hν : 1 ≤ ν) :
    (sFracAtomMMatrix s ν).det =
      ∑ j : Fin ν, Polynomial.monomial j.1
        ((-1 : K) ^ (ν - 1 + j.1) *
          (Matrix.of fun r : Fin (ν - 1) ↦ fun c : Fin (ν - 1) ↦
            s (r.1 + ((finCongr (Nat.sub_add_cancel hν).symm j).succAbove c).1 + 1)).det) := by
  let n := ν - 1
  have hν_eq : ν = n + 1 := (Nat.sub_add_cancel hν).symm
  let e : Fin ν ≃ Fin (n + 1) := finCongr hν_eq
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X] :=
    Matrix.of fun i j ↦ (sFracAtomMMatrix s ν) (e.symm i) (e.symm j)
  have hdet_eq : (sFracAtomMMatrix s ν).det = M'.det :=
    (Matrix.det_submatrix_equiv_self e.symm (sFracAtomMMatrix s ν)).symm
  rw [hdet_eq, Matrix.det_succ_row M' (Fin.last n)]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he_symm_last : (e.symm (Fin.last n)).1 = n := rfl
  have hrow : M' (Fin.last n) (e j) = Polynomial.X ^ j.1 := by
    simp only [M', Matrix.of_apply, Equiv.symm_apply_apply, sFracAtomMMatrix_apply, he_symm_last]
    rw [ite_eq_right (by omega)]
  have hsub : M'.submatrix (Fin.last n).succAbove (e j).succAbove =
      (Polynomial.C : K →+* K[X]).mapMatrix
        (Matrix.of fun r c : Fin n ↦ s (r.1 + ((e j).succAbove c).1 + 1)) := by
    ext r c
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, M', Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, sFracAtomMMatrix_apply]
    have hlt : (e.symm r.castSucc).1 + 1 < ν := by
      have : (e.symm r.castSucc).1 = r.1 := rfl
      omega
    rw [ite_eq_left hlt]
    rfl
  rw [hrow, hsub, ← RingHom.map_det, Fin.val_last, show (e j).1 = j.1 from rfl]
  have hpow : (-1 : K[X]) ^ (n + j.1) = Polynomial.C ((-1 : K) ^ (n + j.1)) := by simp
  rw [hpow, mul_right_comm, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

/-- Cauchy-inverse expansion of the first S-fraction polynomial atom `sFracAtomM s ν`
(`\eqref{eqimnm1:}`): `m_1(X) = ∑_{k=0}^{ν-1} q_k X^{ν - 1 - k}`. -/
theorem sFracAtomM_eq_sum_cauchyInv {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    sFracAtomM s ν =
      ∑ k ∈ Finset.range ν,
        Polynomial.C (cauchyInv (fun r ↦ s (ν - 1 + r)) k) * Polynomial.X ^ (ν - 1 - k) := by
  let Q : K[X] := ∑ k ∈ Finset.range ν,
    Polynomial.C (cauchyInv (fun r ↦ s (ν - 1 + r)) k) * Polynomial.X ^ (ν - 1 - k)
  let M := sFracAtomM s ν
  have hD : hankelDet s ν ≠ 0 := by
    rw [hankelDet_eq_of_forall_lt_eq_zero hzero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  have hS_ne : shiftedHankelDet s (ν - 1) ≠ 0 := by
    rw [shiftedHankelDet_pred_first_normal hν hzero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  have hM_deg : M.natDegree ≤ ν - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    dsimp [M]
    rw [sFracAtomM_def, det_sFracAtomMMatrix_eq_sum_monomial s hν, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff]
    have hsum0 : (∑ j : Fin ν, (Polynomial.monomial j.1
        ((-1 : K) ^ (ν - 1 + j.1) *
          (Matrix.of fun r : Fin (ν - 1) ↦ fun c : Fin (ν - 1) ↦
            s (r.1 + ((finCongr (Nat.sub_add_cancel hν).symm j).succAbove c).1 + 1)).det)).coeff
          k) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right (by have := j.isLt; omega)]
    rw [hsum0, mul_zero]
  have hM_top : M.coeff (ν - 1) = (s (ν - 1))⁻¹ := by
    dsimp [M]
    rw [sFracAtomM_def, det_sFracAtomMMatrix_eq_sum_monomial s hν, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff]
    let jLast : Fin ν := ⟨ν - 1, by omega⟩
    have hj_iff : ∀ x : Fin ν, (x.1 = ν - 1) ↔ x = jLast :=
      fun x ↦ ⟨fun hx ↦ Fin.ext hx, fun hx ↦ congrArg Fin.val hx⟩
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply, hj_iff]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ jLast)]
    have hminor : (Matrix.of fun r c : Fin (ν - 1) ↦
        s (r.1 + ((finCongr (Nat.sub_add_cancel hν).symm jLast).succAbove c).1 + 1)) =
        shiftedHankelMatrix s (ν - 1) := by
      ext r c
      have hcast : finCongr (Nat.sub_add_cancel hν).symm jLast = Fin.last (ν - 1) :=
        Fin.ext (by simp [jLast])
      rw [hcast, Fin.succAbove_last]
      simp [shiftedHankelMatrix_apply, Nat.add_assoc]
    rw [hminor, ← shiftedHankelDet_def]
    have hsign_last : (-1 : K) ^ (ν - 1 + jLast.1) = 1 := by
      have : ν - 1 + jLast.1 = 2 * (ν - 1) := by simp [jLast]; omega
      rw [this, pow_mul]; norm_num
    rw [hsign_last, one_mul, shiftedHankelDet_pred_first_normal hν hzero,
      hankelDet_eq_of_forall_lt_eq_zero hzero]
    have hsign_diff : (-1 : K) ^ (ν + 1) * (-1 : K) ^ ((ν - 1) * (ν - 2) / 2) =
        (-1 : K) ^ (ν * (ν - 1) / 2) := by
      have htri : ν * (ν - 1) / 2 = (ν - 1) * (ν - 2) / 2 + (ν - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hν
        cases k with
        | zero => simp
        | succ m =>
          rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega]
          have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
      have hodd : (-1 : K) ^ (ν + 1) = (-1 : K) ^ (ν - 1) := by
        rw [show ν + 1 = (ν - 1) + 2 by omega, pow_add]; norm_num
      rw [hodd, htri, pow_add, mul_comm]
    have hpow_ne1 : (-1 : K) ^ (ν * (ν - 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hne_prev : s (ν - 1) ^ (ν - 1) ≠ 0 := pow_ne_zero _ hne
    have hs_pow : s (ν - 1) ^ ν = s (ν - 1) * s (ν - 1) ^ (ν - 1) := by
      calc
        s (ν - 1) ^ ν = s (ν - 1) ^ ((ν - 1) + 1) := by congr 1; omega
        _ = s (ν - 1) * s (ν - 1) ^ (ν - 1) := pow_succ' _ _
    calc
      (-1 : K) ^ (ν + 1) * ((-1 : K) ^ (ν * (ν - 1) / 2) * s (ν - 1) ^ ν)⁻¹ *
          ((-1 : K) ^ ((ν - 1) * (ν - 2) / 2) * s (ν - 1) ^ (ν - 1))
        = ((-1 : K) ^ (ν + 1) * (-1 : K) ^ ((ν - 1) * (ν - 2) / 2)) *
            (((-1 : K) ^ (ν * (ν - 1) / 2))⁻¹ * (s (ν - 1) ^ (ν - 1) * (s (ν - 1) ^ ν)⁻¹)) := by
          rw [mul_inv]; ring
      _ = s (ν - 1) ^ (ν - 1) * (s (ν - 1) * s (ν - 1) ^ (ν - 1))⁻¹ := by
          rw [hsign_diff, ← mul_assoc _ _ (_ * _), mul_inv_cancel₀ hpow_ne1, one_mul, hs_pow]
      _ = (s (ν - 1))⁻¹ := by field_simp [hne, hne_prev]
  have hM_orth : ∀ i < ν - 1, ∑ j ∈ Finset.range ν, M.coeff j * s (i + j + 1) = 0 := by
    intro i hi
    let A : Matrix (Fin ν) (Fin ν) K :=
      Matrix.of fun r c ↦ if r.1 + 1 < ν then s (r.1 + c.1 + 1) else s (i + c.1 + 1)
    let i₀ : Fin ν := ⟨i, by omega⟩
    let jLast : Fin ν := ⟨ν - 1, by omega⟩
    have hA_det0 : A.det = 0 :=
      Matrix.det_zero_of_row_eq (show i₀ ≠ jLast by
        intro h; have := congrArg Fin.val h; dsimp [i₀, jLast] at this; omega)
        (funext fun c ↦ by
          simp only [A, Matrix.of_apply, i₀, jLast, ite_eq_left (by omega : i + 1 < ν)]
          rw [ite_eq_right (by omega : ¬ (ν - 1 + 1 < ν))])
    have hA_exp : A.det =
        ∑ j : Fin ν, (sFracAtomMMatrix s ν).det.coeff j.1 * s (i + j.1 + 1) := by
      let n := ν - 1
      have hν_eq : ν = n + 1 := (Nat.sub_add_cancel hν).symm
      let e : Fin ν ≃ Fin (n + 1) := finCongr hν_eq
      let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun r c ↦ A (e.symm r) (e.symm c)
      have hdetA' : A.det = A'.det := (Matrix.det_submatrix_equiv_self e.symm A).symm
      rw [hdetA', Matrix.det_succ_row A' (Fin.last n), ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he_symm_last : (e.symm (Fin.last n)).1 = n := rfl
      have hrow : A' (Fin.last n) (e j) = s (i + j.1 + 1) := by
        simp only [A', A, Matrix.of_apply, Equiv.symm_apply_apply, he_symm_last]
        rw [ite_eq_right (by omega : ¬ (n + 1 < ν))]
      have hsub : A'.submatrix (Fin.last n).succAbove (e j).succAbove =
          Matrix.of fun r c : Fin n ↦ s (r.1 + ((e j).succAbove c).1 + 1) := by
        ext r c
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, A', A, Matrix.of_apply]
        have hr : (e.symm r.castSucc).1 + 1 < ν := by
          have : (e.symm r.castSucc).1 = r.1 := rfl; omega
        rw [ite_eq_left hr]; rfl
      have hcoeff_det : (sFracAtomMMatrix s ν).det.coeff j.1 =
          (-1 : K) ^ (ν - 1 + j.1) *
            (Matrix.of fun r c : Fin (ν - 1) ↦
              s (r.1 + ((e j).succAbove c).1 + 1)).det := by
        rw [det_sFracAtomMMatrix_eq_sum_monomial s hν, Polynomial.finsetSum_coeff]
        have hx : ∀ x : Fin ν, (x.1 = j.1) ↔ x = j :=
          fun x ↦ ⟨fun hx ↦ Fin.ext hx, fun hx ↦ congrArg Fin.val hx⟩
        simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply, hx]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
      rw [hrow, hsub, Fin.val_last, hcoeff_det, show (e j).1 = j.1 from rfl]
      ring
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp [M]
    simp_rw [sFracAtomM_def, Polynomial.coeff_C_mul, mul_assoc, ← Finset.mul_sum, ← hA_exp, hA_det0,
      mul_zero]
  have hQ_coeff : ∀ j : ℕ, Q.coeff j =
      if j < ν then cauchyInv (fun r ↦ s (ν - 1 + r)) (ν - 1 - j) else 0 := by
    intro j
    dsimp [Q]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j < ν
    · rw [ite_eq_left hj, Finset.sum_eq_single (ν - 1 - j)]
      · simp [show ν - 1 - (ν - 1 - j) = j by omega]
      · intro k hk hkne
        have hkl : k < ν := Finset.mem_range.mp hk
        rw [ite_eq_right (by omega)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkl : k < ν := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega)]
  have hQ_deg : Q.natDegree ≤ ν - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hQ_coeff k, ite_eq_right (by omega)]
  have hQ_top : Q.coeff (ν - 1) = (s (ν - 1))⁻¹ := by
    rw [hQ_coeff (ν - 1), ite_eq_left (by omega), Nat.sub_self, cauchyInv_zero,
      show ν - 1 + 0 = ν - 1 by omega]
  have hQ_orth : ∀ i < ν - 1, ∑ j ∈ Finset.range ν, Q.coeff j * s (i + j + 1) = 0 := by
    intro i hi
    have hbij : ∑ j ∈ Finset.range ν, Q.coeff j * s (i + j + 1) =
        ∑ k ∈ Finset.range ν, cauchyInv (fun r ↦ s (ν - 1 + r)) k * s (i + (ν - k)) := by
      refine Finset.sum_bij (fun j _ ↦ ν - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun k hk ↦ ⟨ν - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
          by have := Finset.mem_range.mp hk; omega⟩)
        (fun j hj ↦ by
          have hjlt := Finset.mem_range.mp hj
          rw [hQ_coeff j, ite_eq_left hjlt]; congr 2; omega)
    rw [hbij]
    have hfull := sum_cauchyInv_sub_orthog hν hzero hne (show i < ν by omega)
    rw [Finset.sum_range_succ, Nat.sub_self, add_zero, hzero i (by omega), mul_zero,
      add_zero] at hfull
    exact hfull
  let R := Q - M
  have hR_coeff_ge : ∀ k ≥ ν - 1, R.coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [hQ_top, hM_top, sub_self]
    · have hcQ : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt)
      have hcM : M.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hM_deg.trans_lt hgt)
      rw [hcQ, hcM, sub_zero]
  have hR_mul : shiftedHankelMatrix s (ν - 1) *ᵥ (fun j : Fin (ν - 1) ↦ R.coeff j.1) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, shiftedHankelMatrix_apply, Pi.zero_apply]
    have hsum1 : ∑ j ∈ Finset.range ν, R.coeff j * s (i.1 + j + 1) = 0 := by
      simp_rw [R, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib,
        hQ_orth i.1 i.isLt, hM_orth i.1 i.isLt, sub_zero]
    have hrange : Finset.range ν = Finset.range ((ν - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ, hR_coeff_ge (ν - 1) le_rfl, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range] at hsum1
    simpa [mul_comm, Nat.add_assoc] using hsum1
  have hR_vec : (fun j : Fin (ν - 1) ↦ R.coeff j.1) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← shiftedHankelDet_def]) hR_mul
  ext k
  by_cases hk : k < ν - 1
  · have h := congr_fun hR_vec ⟨k, hk⟩
    simp only [R, Polynomial.coeff_sub, Pi.zero_apply, sub_eq_zero] at h
    exact h.symm
  · have h := hR_coeff_ge k (by omega)
    simp only [R, Polynomial.coeff_sub, sub_eq_zero] at h
    exact h.symm

/-- Intermediate `g`-sequence `s^{(2)}_{r-1} = -q_{ν+r}` (`g 0 = s^{(2)}_{-1}`,
`g (i+1) = s^{(2)}_i`) produced after the odd S-fraction step `m_1`. -/
def sFracRemainderG (s : ℕ → K) (ν r : ℕ) : K :=
  -cauchyInv (fun u ↦ s (ν - 1 + u)) (ν + r)

theorem sFracRemainderG_def (s : ℕ → K) (ν r : ℕ) :
    sFracRemainderG s ν r = -cauchyInv (fun u ↦ s (ν - 1 + u)) (ν + r) := by
  simp only [sFracRemainderG]

/-- Second S-fraction polynomial atom `l_1(z)` (`\eqref{eq:l_j0xxx1}`): constant
`(s^{(2)}_{-1})⁻¹` when `μGap = 0` (`ν = μ`), or `(s^{(2)}_{μ-1})⁻¹ * hankelOrthoPoly s^{(2)} μ`
when `μGap ≥ 1` (`ν < μ`). -/
def sFracAtomL (s : ℕ → K) (ν μGap : ℕ) : K[X] :=
  if μGap = 0 then Polynomial.C (sFracRemainderG s ν 0)⁻¹
  else Polynomial.C (sFracRemainderG s ν μGap)⁻¹ *
    hankelOrthoPoly (fun r ↦ sFracRemainderG s ν (r + 1)) μGap

theorem sFracAtomL_def (s : ℕ → K) (ν μGap : ℕ) :
    sFracAtomL s ν μGap =
      if μGap = 0 then Polynomial.C (sFracRemainderG s ν 0)⁻¹
      else Polynomial.C (sFracRemainderG s ν μGap)⁻¹ *
        hankelOrthoPoly (fun r ↦ sFracRemainderG s ν (r + 1)) μGap := by
  simp only [sFracAtomL]

/-- Residual sequence `s^{(3)}` after completing one full `(m_1, l_1)` S-fraction step. -/
def sFracNextSeq (s : ℕ → K) (ν μGap r : ℕ) : K :=
  -cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) (μGap + 1 + r)

theorem sFracNextSeq_def (s : ℕ → K) (ν μGap r : ℕ) :
    sFracNextSeq s ν μGap r =
      -cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) (μGap + 1 + r) := by
  simp only [sFracNextSeq]

/-- Cauchy-inverse expansion of `sFracAtomL s ν μGap` unified across `μGap = 0` and
`μGap ≥ 1`. -/
theorem sFracAtomL_eq_sum_cauchyInv {s : ℕ → K} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) :
    sFracAtomL s ν μGap =
      ∑ k ∈ Finset.range (μGap + 1),
        Polynomial.C (cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) k) *
          Polynomial.X ^ (μGap - k) := by
  by_cases hμ : μGap = 0
  · subst hμ
    simp [sFracAtomL_def]
  · have hμ1 : 1 ≤ μGap := Nat.one_le_iff_ne_zero.mpr hμ
    let s2 : ℕ → K := fun r ↦ sFracRemainderG s ν (r + 1)
    have hs2_zero : ∀ r < μGap - 1, s2 r = 0 := fun r hr ↦ hg0 (r + 1) (by omega)
    have hs2_ne : s2 (μGap - 1) ≠ 0 := by
      simpa [s2, Nat.sub_add_cancel hμ1] using hgne
    rw [sFracAtomL_def, ite_eq_right hμ, hankelOrthoPoly_eq_sum_cauchyInv hμ1 hs2_zero hs2_ne,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hshift : (fun r ↦ s2 (μGap - 1 + r)) = fun u ↦ sFracRemainderG s ν (μGap + u) := by
      ext u; simp only [s2]; congr 1; omega
    rw [← mul_assoc, ← Polynomial.C_mul, hshift]
    have hs_eq : s2 (μGap - 1) = sFracRemainderG s ν μGap := by
      simp [s2, Nat.sub_add_cancel hμ1]
    rw [hs_eq, inv_mul_cancel_left₀ hgne]

end AtomFormulas

/-! ### 3. General-Filter One-Step J-Fraction and S-Fraction Reductions -/

section OneStepAsymptotics

/-- Condition `1 / τ(x) = o(g(x))` on `OnePoint ℂ` along `ℱ` (`\eqref{eq:tau_j}`,
`\eqref{20.4.8}`). -/
def HasInvLittleO {α : Type*} (ℱ : Filter α) (g : α → ℂ) (τ : α → OnePoint ℂ) : Prop :=
  ∃ σ : α → ℂ, (∀ᶠ x in ℱ, τ x = onePointInv (σ x : OnePoint ℂ)) ∧ σ =o[ℱ] g

theorem hasInvLittleO_def {α : Type*} (ℱ : Filter α) (g : α → ℂ) (τ : α → OnePoint ℂ) :
    HasInvLittleO ℱ g τ =
      (∃ σ : α → ℂ, (∀ᶠ x in ℱ, τ x = onePointInv (σ x : OnePoint ℂ)) ∧ σ =o[ℱ] g) := by
  simp only [HasInvLittleO]

@[simp, grind =]
theorem hasInvLittleO_iff {α : Type*} {ℱ : Filter α} {g : α → ℂ} {τ : α → OnePoint ℂ} :
    HasInvLittleO ℱ g τ ↔
      ∃ σ : α → ℂ, (∀ᶠ x in ℱ, τ x = onePointInv (σ x : OnePoint ℂ)) ∧ σ =o[ℱ] g := by
  rfl

private lemma eventually_norm_ge_one_and_ne_zero' {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) : ∀ᶠ x in ℱ, 1 ≤ ‖w x‖ ∧ w x ≠ 0 := by
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
  exact ⟨hx, fun h0 ↦ by simp [h0] at hx; linarith⟩

private lemma aeval_sum_cauchyInv_j {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hzero : ∀ j < n₁ - 1, s j = 0) (hne : s (n₁ - 1) ≠ 0) :
    ∀ᶠ x in ℱ,
      Polynomial.aeval (w x) (hankelOrthoPoly s n₁) =
        ∑ k ∈ Finset.range (n₁ + 1),
          ((s (n₁ - 1) * cauchyInv (fun r ↦ s (n₁ - 1 + r)) k : ℝ) : ℂ) *
            w x ^ n₁ / w x ^ k := by
  filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
  rw [hankelOrthoPoly_eq_sum_cauchyInv hn₁ hzero hne, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Complex.coe_algebraMap]
  rw [eq_div_iff (pow_ne_zero _ hwx), mul_assoc, ← pow_add, show n₁ - k + k = n₁ by omega]

private lemma isLittleO_neg_mul_const_iff {α : Type*} {ℱ : Filter α} {f g : α → ℂ}
    {c : ℂ} (hc : c ≠ 0) :
    ((fun x ↦ -c * f x) =o[ℱ] g) ↔ (f =o[ℱ] g) :=
  ⟨fun h ↦ by
    have h' := h.const_mul_left (-c)⁻¹
    exact h'.congr_left fun x ↦ by simp only [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hc),
      one_mul],
   fun h ↦ h.const_mul_left (-c)⟩

/-- Boundary case (`ℓ = 2 * n₁ - 1`) of the one-step Schur reduction `\label{14p.int.th_ind}`. -/
theorem hasInvPowerAsymptotic_jStep_boundary_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {n₁ : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hn₁ : 1 ≤ n₁) (hzero : ∀ j < n₁ - 1, s j = 0) (hne : s (n₁ - 1) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s (2 * n₁ - 1) F ↔
      (∀ᶠ x in ℱ, F x ≠ 0) ∧
        (fun x ↦ -(s (n₁ - 1) : ℂ) / F x - Polynomial.aeval (w x) (hankelOrthoPoly s n₁)) =o[ℱ]
          (fun _ ↦ (1 : ℂ)) := by
  let t : ℕ → ℝ := fun r ↦ s (n₁ - 1 + r)
  let q := cauchyInv t
  have ht : t 0 ≠ 0 := by simpa [t] using hne
  have hℓ : n₁ - 1 + n₁ = 2 * n₁ - 1 := by omega
  rw [← hℓ, HasInvPowerAsymptotic.inv_expansion_iff hw hn₁ hzero hne
    (fun m _ ↦ cauchyInv_conv ht m)]
  refine and_congr_right fun _ ↦ ?_
  have hb0 : (s (n₁ - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  rw [← isLittleO_neg_mul_const_iff hb0]
  refine Asymptotics.isLittleO_congr ?_ ?_
  · filter_upwards [aeval_sum_cauchyInv_j hw hn₁ hzero hne] with x ha0
    rw [ha0, mul_add, Finset.mul_sum]
    simp only [neg_mul, ← mul_div_assoc]
    rw [show -((s (n₁ - 1) : ℂ) * (F x)⁻¹) = -(s (n₁ - 1) : ℂ) / F x by ring]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [ofReal_mul]; ring
  · filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
    rw [div_self (pow_ne_zero _ hwx)]

/-- **One-Step Schur Reduction** (`\label{14p.int.th_ind}`, corrected
`\eqref{14.int.th_2}`--`\eqref{14.int.th_4}`):
for `2 * n₁ ≤ ℓ`, `F` admits the inverse-power expansion of order `ℓ` for `s` iff `F` is
eventually nonzero and `f₁(x) = -s_{n₁-1} / F(x) - a_0(w(x))` admits the inverse-power
expansion of order `ℓ - 2 * n₁` for `schurStepSeq s n₁`. -/
theorem hasInvPowerAsymptotic_jStep_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {n₁ ℓ : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hn₁ : 1 ≤ n₁) (hℓ : 2 * n₁ ≤ ℓ) (hzero : ∀ j < n₁ - 1, s j = 0)
    (hne : s (n₁ - 1) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s ℓ F ↔
      (∀ᶠ x in ℱ, F x ≠ 0) ∧
        HasInvPowerAsymptotic ℱ w (schurStepSeq s n₁) (ℓ - 2 * n₁)
          (fun x ↦ -(s (n₁ - 1) : ℂ) / F x - Polynomial.aeval (w x) (hankelOrthoPoly s n₁)) := by
  let t : ℕ → ℝ := fun r ↦ s (n₁ - 1 + r)
  let q := cauchyInv t
  have ht : t 0 ≠ 0 := by simpa [t] using hne
  let M := ℓ - (n₁ - 1)
  have hM_eq : n₁ - 1 + M = ℓ := by omega
  have hM_ge : n₁ + 1 ≤ M + 1 := by omega
  rw [← hM_eq, HasInvPowerAsymptotic.inv_expansion_iff hw hn₁ hzero hne
    (fun m _ ↦ cauchyInv_conv ht m)]
  refine and_congr_right fun _ ↦ ?_
  rw [hasInvPowerAsymptotic_iff]
  have hb0 : (s (n₁ - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  rw [← isLittleO_neg_mul_const_iff hb0]
  refine Asymptotics.isLittleO_congr ?_ ?_
  · filter_upwards [aeval_sum_cauchyInv_j hw hn₁ hzero hne,
      eventually_norm_ge_one_and_ne_zero' hw] with x ha0 ⟨_, hwx⟩
    rw [ha0, mul_add, ← Finset.sum_range_add_sum_Ico _ hM_ge, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    have htail : ∑ k ∈ Finset.Ico (n₁ + 1) (M + 1),
        -(s (n₁ - 1) : ℂ) * ((q k : ℂ) * w x ^ n₁ / w x ^ k) =
        -invPowerPartialSum (schurStepSeq s n₁) (n₁ - 1 + M - 2 * n₁) (w x) := by
      rw [invPowerPartialSum_def, neg_neg]
      refine Finset.sum_bij (fun k _ ↦ k - (n₁ + 1))
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have := (Finset.mem_Ico.mp hk₁).1; have := (Finset.mem_Ico.mp hk₂).1; omega)
        (fun j hj ↦ ⟨n₁ + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by
          have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun k hk ↦ ?_)
      have hk1 := (Finset.mem_Ico.mp hk).1
      rw [schurStepSeq_def, show n₁ + 1 + (k - (n₁ + 1)) = k by omega]
      have hpow : w x ^ k = w x ^ n₁ * w x ^ (k - (n₁ + 1) + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, show (-(s (n₁ - 1)) * q k : ℝ) = -(s (n₁ - 1) * q k) by ring, ofReal_neg,
        ofReal_mul]
      field_simp [pow_ne_zero n₁ hwx, pow_ne_zero (k - (n₁ + 1) + 1) hwx]
    rw [htail]
    have hfront : ∑ k ∈ Finset.range (n₁ + 1),
        -(s (n₁ - 1) : ℂ) * ((q k : ℂ) * w x ^ n₁ / w x ^ k) =
        -∑ k ∈ Finset.range (n₁ + 1),
          ((s (n₁ - 1) * q k : ℝ) : ℂ) * w x ^ n₁ / w x ^ k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ofReal_mul]; ring
    rw [hfront]
    simp only [q, t, div_eq_mul_inv]
    ring
  · filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
    have hpow : w x ^ M = w x ^ n₁ * w x ^ (n₁ - 1 + M - 2 * n₁ + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [pow_ne_zero n₁ hwx, pow_ne_zero (n₁ - 1 + M - 2 * n₁ + 1) hwx]

private lemma aeval_sum_cauchyInv_m {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    ∀ᶠ x in ℱ,
      w x * Polynomial.aeval (w x) (sFracAtomM s ν) =
        ∑ k ∈ Finset.range ν,
          ((cauchyInv (fun r ↦ s (ν - 1 + r)) k : ℝ) : ℂ) * w x ^ ν / w x ^ k := by
  filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
  rw [sFracAtomM_eq_sum_cauchyInv hν hzero hne, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < ν := Finset.mem_range.mp hk
  simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Complex.coe_algebraMap]
  rw [eq_div_iff (pow_ne_zero _ hwx)]
  have hpow :
      w x * (((cauchyInv (fun r ↦ s (ν - 1 + r)) k : ℝ) : ℂ) * w x ^ (ν - 1 - k)) * w x ^ k =
        ((cauchyInv (fun r ↦ s (ν - 1 + r)) k : ℝ) : ℂ) *
          (w x * (w x ^ (ν - 1 - k) * w x ^ k)) := by
    ring
  rw [hpow, ← pow_add, ← pow_succ' (w x) (ν - 1 - k + k)]
  congr 2; omega

/-- Base case (`ℓ = 2 * ν - 2`, `N = 1`) of the odd S-fraction reduction in asymptotic form. -/
theorem hasInvPowerAsymptotic_oddSFraction_base_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {ν : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hν : 1 ≤ ν) (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s (2 * ν - 2) F ↔
      (∀ᶠ x in ℱ, F x ≠ 0) ∧
        (fun x ↦ (F x)⁻¹ + w x * Polynomial.aeval (w x) (sFracAtomM s ν)) =o[ℱ] w := by
  let t : ℕ → ℝ := fun r ↦ s (ν - 1 + r)
  have ht : t 0 ≠ 0 := by simpa [t] using hne
  have hℓ : ν - 1 + (ν - 1) = 2 * ν - 2 := by omega
  rw [← hℓ, HasInvPowerAsymptotic.inv_expansion_iff hw hν hzero hne (fun m _ ↦ cauchyInv_conv ht m)]
  refine and_congr_right fun _ ↦ ?_
  refine Asymptotics.isLittleO_congr ?_ ?_
  · filter_upwards [aeval_sum_cauchyInv_m hw hν hzero hne] with x hm
    rw [show ν - 1 + 1 = ν by omega, hm]
  · filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
    have hpow : w x ^ ν = w x * w x ^ (ν - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hν]
      rw [pow_succ' (w x) (ν - 1)]
    rw [hpow]
    field_simp [pow_ne_zero (ν - 1) hwx]

/-- Base case (`ℓ = 2 * ν - 2`, `N = 1`) of the odd S-fraction reduction on `OnePoint ℂ`. -/
theorem hasInvPowerAsymptotic_oddSFraction_one_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {ν : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hν : 1 ≤ ν) (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s (2 * ν - 2) F ↔
      ∃ τ : α → OnePoint ℂ, HasInvLittleO ℱ w τ ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          oddSFraction (fun _ ↦ sFracAtomM s ν) (fun _ ↦ 0) 1 (w x) (τ x) := by
  rw [hasInvPowerAsymptotic_oddSFraction_base_iff hw hν hzero hne]
  constructor
  · rintro ⟨hFne, ho⟩
    let σ : α → ℂ := fun x ↦ (F x)⁻¹ + w x * Polynomial.aeval (w x) (sFracAtomM s ν)
    let τ : α → OnePoint ℂ := fun x ↦ onePointInv (σ x : OnePoint ℂ)
    refine ⟨τ, ⟨σ, Eventually.of_forall fun _ ↦ rfl, ho⟩, ?_⟩
    filter_upwards [hFne] with x hFx
    rw [oddSFraction_one, show onePointInv (τ x) = (σ x : OnePoint ℂ) by simp [τ], onePointAdd_coe]
    have hsum : -w x * Polynomial.aeval (w x) (sFracAtomM s ν) + σ x = (F x)⁻¹ := by
      dsimp [σ]; ring
    rw [hsum, onePointInv_coe_of_ne_zero (inv_ne_zero hFx), inv_inv]
  · rintro ⟨τ, ⟨σ, hτ, ho⟩, hEq⟩
    have hFne : ∀ᶠ x in ℱ, F x ≠ 0 := by
      filter_upwards [hEq, hτ] with x hx hτx hFx0
      rw [oddSFraction_one, hτx, onePointInv_onePointInv, onePointAdd_coe] at hx
      set d := -w x * Polynomial.aeval (w x) (sFracAtomM s ν) + σ x
      by_cases hd0 : d = 0
      · rw [hd0, onePointInv_zero] at hx; simp at hx
      · rw [onePointInv_coe_of_ne_zero hd0, OnePoint.coe_eq_coe] at hx
        exact inv_ne_zero hd0 (hx.symm.trans hFx0)
    refine ⟨hFne, ho.congr' ?_ EventuallyEq.rfl⟩
    filter_upwards [hEq, hτ, hFne] with x hx hτx hFx
    rw [oddSFraction_one, hτx, onePointInv_onePointInv, onePointAdd_coe] at hx
    set d := -w x * Polynomial.aeval (w x) (sFracAtomM s ν) + σ x
    by_cases hd0 : d = 0
    · rw [hd0, onePointInv_zero] at hx; simp at hx
    · rw [onePointInv_coe_of_ne_zero hd0, OnePoint.coe_eq_coe] at hx
      have hinv : (F x)⁻¹ = d := by rw [hx, inv_inv]
      dsimp [d] at hinv
      linear_combination -hinv

private lemma hasInvPowerAsymptotic_sStep_half_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {ν M₂ : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hν : 1 ≤ ν) (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    HasInvPowerAsymptotic ℱ w s (2 * ν - 1 + M₂) F ↔
      (∀ᶠ x in ℱ, F x ≠ 0) ∧
        HasInvPowerAsymptotic ℱ w (sFracRemainderG s ν) M₂
          (fun x ↦ -((w x * Polynomial.aeval (w x) (sFracAtomM s ν) + (F x)⁻¹) / w x)) := by
  let t : ℕ → ℝ := fun r ↦ s (ν - 1 + r)
  have ht : t 0 ≠ 0 := by simpa [t] using hne
  let M := ν + M₂
  have hℓ : ν - 1 + M = 2 * ν - 1 + M₂ := by omega
  rw [← hℓ, HasInvPowerAsymptotic.inv_expansion_iff hw hν hzero hne (fun m _ ↦ cauchyInv_conv ht m)]
  refine and_congr_right fun _ ↦ ?_
  rw [hasInvPowerAsymptotic_iff]
  have heq_main :
      (fun x ↦ (F x)⁻¹ +
          ∑ k ∈ Finset.range (M + 1), ((cauchyInv t k : ℝ) : ℂ) * w x ^ ν / w x ^ k) =ᶠ[ℱ]
        (fun x ↦ (-w x) *
          (-((w x * Polynomial.aeval (w x) (sFracAtomM s ν) + (F x)⁻¹) / w x) -
            invPowerPartialSum (sFracRemainderG s ν) M₂ (w x))) := by
    filter_upwards [aeval_sum_cauchyInv_m hw hν hzero hne,
      eventually_norm_ge_one_and_ne_zero' hw] with x hm ⟨_, hwx⟩
    have hsplit : ∑ k ∈ Finset.range (M + 1), ((cauchyInv t k : ℝ) : ℂ) * w x ^ ν / w x ^ k =
        (∑ k ∈ Finset.range ν, ((cauchyInv t k : ℝ) : ℂ) * w x ^ ν / w x ^ k) +
          ∑ r ∈ Finset.range (M₂ + 1),
            ((cauchyInv t (ν + r) : ℝ) : ℂ) * w x ^ ν / w x ^ (ν + r) := by
      rw [show M + 1 = ν + (M₂ + 1) by omega, Finset.sum_range_add]
    have htail : ∑ r ∈ Finset.range (M₂ + 1),
          ((cauchyInv t (ν + r) : ℝ) : ℂ) * w x ^ ν / w x ^ (ν + r) =
        (-w x) * (-invPowerPartialSum (sFracRemainderG s ν) M₂ (w x)) := by
      rw [invPowerPartialSum_def, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sFracRemainderG_def, ofReal_neg, pow_add]
      dsimp [t]
      field_simp [pow_ne_zero ν hwx, pow_ne_zero (r + 1) hwx]
      rw [pow_succ (w x) r]; ring
    rw [hsplit, ← hm, htail]
    have hcancel : (-w x) * -((w x * Polynomial.aeval (w x) (sFracAtomM s ν) + (F x)⁻¹) / w x) =
        w x * Polynomial.aeval (w x) (sFracAtomM s ν) + (F x)⁻¹ := by
      field_simp [hwx]
    rw [mul_sub, hcancel]
    ring
  have heq_rhs : (fun x ↦ -(w x ^ ν / w x ^ M)) =ᶠ[ℱ]
      (fun x ↦ (-w x) * (1 / w x ^ (M₂ + 1))) := by
    filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
    have hpow : w x ^ M = w x ^ ν * w x ^ M₂ := by rw [← pow_add]
    rw [hpow, pow_succ' (w x) M₂]
    field_simp [pow_ne_zero ν hwx, pow_ne_zero M₂ hwx]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.neg_right.congr' heq_main heq_rhs
    refine isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [h'.def hc, eventually_norm_ge_one_and_ne_zero' hw] with x hnorm ⟨_, hwx⟩
    have hnw : 0 < ‖-w x‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hwx)
    rw [norm_mul, norm_mul, ← mul_assoc, mul_comm c ‖-w x‖, mul_assoc] at hnorm
    exact le_of_mul_le_mul_left hnorm hnw
  · exact ((((isBigO_refl (fun x ↦ -w x) ℱ).mul_isLittleO h).congr'
      heq_main.symm heq_rhs.symm).neg_right).congr_right fun _ ↦ neg_neg _

private lemma aeval_sum_cauchyInv_l {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) :
    ∀ᶠ x in ℱ,
      Polynomial.aeval (w x) (sFracAtomL s ν μGap) =
        ∑ k ∈ Finset.range (μGap + 1),
          ((cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) k : ℝ) : ℂ) *
            w x ^ μGap / w x ^ k := by
  filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
  rw [sFracAtomL_eq_sum_cauchyInv hg0 hgne, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ μGap := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Complex.coe_algebraMap]
  rw [eq_div_iff (pow_ne_zero _ hwx), mul_assoc, ← pow_add, show μGap - k + k = μGap by omega]

private lemma eventually_aeval_sFracAtomL_add_ne_zero {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {s : ℕ → ℝ} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    {τ : α → ℂ} (hτ : τ =o[ℱ] (fun _ ↦ (1 : ℂ))) :
    ∀ᶠ x in ℱ, Polynomial.aeval (w x) (sFracAtomL s ν μGap) + τ x ≠ 0 := by
  let tg : ℕ → ℝ := fun u ↦ sFracRemainderG s ν (μGap + u)
  let qg := cauchyInv tg
  have hq0 : qg 0 ≠ 0 := by simp [qg, tg, cauchyInv_zero, hgne]
  let Q : α → ℂ := fun x ↦ ∑ k ∈ Finset.range (μGap + 1), ((qg k : ℝ) : ℂ) / w x ^ k
  have hQ_tend : Tendsto Q ℱ (𝓝 (qg 0 : ℂ)) := by
    have hsplit : Q = fun x ↦ (qg 0 : ℂ) + ∑ k ∈ Finset.Ico 1 (μGap + 1),
        ((qg k : ℝ) : ℂ) * (w x)⁻¹ ^ k := by
      ext x; dsimp only [Q]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ μGap + 1),
        Finset.sum_range_one, pow_zero, div_one]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_eq_mul_inv, inv_pow]
    rw [hsplit]
    have hsum0 : Tendsto (fun x ↦ ∑ k ∈ Finset.Ico 1 (μGap + 1),
        ((qg k : ℝ) : ℂ) * (w x)⁻¹ ^ k) ℱ (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _ ∈ Finset.Ico 1 (μGap + 1), (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow0 : Tendsto (fun x ↦ (w x)⁻¹ ^ k) ℱ (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun x ↦ ‖w x‖⁻¹ ^ k) ℱ (𝓝 (0 ^ k)) :=
          (tendsto_inv_atTop_zero.comp hw).pow k
        rw [zero_pow (Nat.ne_of_gt hk1)] at h2
        exact h2.congr fun _ ↦ by simp
      simpa using hpow0.const_mul (qg k : ℂ)
    simpa using tendsto_const_nhds.add hsum0
  have hpos4 : 0 < |qg 0| / 4 := by positivity
  have hQ_near := (tendsto_iff_norm_sub_tendsto_zero.mp hQ_tend).eventually (gt_mem_nhds hpos4)
  have hτ_tend : Tendsto τ ℱ (𝓝 0) := (isLittleO_one_iff ℂ).mp hτ
  have hτ_near := (tendsto_iff_norm_sub_tendsto_zero.mp hτ_tend).eventually (gt_mem_nhds hpos4)
  filter_upwards [aeval_sum_cauchyInv_l hw hg0 hgne, eventually_norm_ge_one_and_ne_zero' hw,
    hQ_near, hτ_near] with x hl ⟨hx1, _⟩ hQx hτx
  have hl_eq : Polynomial.aeval (w x) (sFracAtomL s ν μGap) = w x ^ μGap * Q x := by
    rw [hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [qg, tg]; ring
  have hQ_lb : 3 * |qg 0| / 4 ≤ ‖Q x‖ := by
    have htri := norm_sub_norm_le (qg 0 : ℂ) (Q x)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at htri; linarith
  have hpow1 : 1 ≤ ‖w x ^ μGap‖ := by rw [norm_pow]; exact one_le_pow₀ hx1
  have hl_lb : 3 * |qg 0| / 4 ≤ ‖Polynomial.aeval (w x) (sFracAtomL s ν μGap)‖ := by
    rw [hl_eq, norm_mul]
    calc
      3 * |qg 0| / 4 = 1 * (3 * |qg 0| / 4) := (one_mul _).symm
      _ ≤ ‖w x ^ μGap‖ * ‖Q x‖ := mul_le_mul hpow1 hQ_lb (by positivity) (by positivity)
  have hτ_ub : ‖τ x‖ < |qg 0| / 4 := by simpa using hτx
  have hsum_lb : |qg 0| / 2 < ‖Polynomial.aeval (w x) (sFracAtomL s ν μGap) + τ x‖ := by
    have htri := norm_sub_norm_le (Polynomial.aeval (w x) (sFracAtomL s ν μGap)) (-τ x)
    rw [sub_neg_eq_add, norm_neg] at htri; linarith
  intro h0
  rw [h0, norm_zero] at hsum_lb
  linarith

/-- Base case (`ℓ = 2 * (ν + μGap) - 1`, even `N = 1` boundary) of the one-step `(m_1, l_1)`
S-fraction reduction (`\eqref{5p.eq:f1}`). -/
theorem hasInvPowerAsymptotic_sStep_base_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {ν μGap : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hν : 1 ≤ ν) (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) :
    HasInvPowerAsymptotic ℱ w s (2 * (ν + μGap) - 1) F ↔
      ∃ τ : α → ℂ, τ =o[ℱ] (fun _ ↦ (1 : ℂ)) ∧
        ∀ᶠ x in ℱ, (F x : OnePoint ℂ) =
          evenSFraction (fun _ ↦ sFracAtomM s ν) (fun _ ↦ sFracAtomL s ν μGap) 1
            (w x) (τ x : OnePoint ℂ) := by
  let g := sFracRemainderG s ν
  let tg : ℕ → ℝ := fun u ↦ g (μGap + u)
  let qg := cauchyInv tg
  have htg : tg 0 ≠ 0 := by simpa [tg, g] using hgne
  let m₁ := sFracAtomM s ν
  let l₁ := sFracAtomL s ν μGap
  have hℓ : 2 * ν - 1 + (2 * μGap) = 2 * (ν + μGap) - 1 := by omega
  have hhalf := hasInvPowerAsymptotic_sStep_half_iff (M₂ := 2 * μGap) (F := F) hw hν hzero hne
  rw [hℓ] at hhalf
  have hsecond : HasInvPowerAsymptotic ℱ w g (2 * μGap)
        (fun x ↦ -((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x)) ↔
      (∀ᶠ x in ℱ, w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹ ≠ 0) ∧
        (fun x ↦ (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁) =o[ℱ]
          (fun _ ↦ (1 : ℂ)) := by
    have hℓ2 : (μGap + 1) - 1 + μGap = 2 * μGap := by omega
    rw [← hℓ2, HasInvPowerAsymptotic.inv_expansion_iff hw (by omega : 1 ≤ μGap + 1) hg0 hgne
      (fun m _ ↦ cauchyInv_conv htg m)]
    constructor
    · rintro ⟨hf2_ne, ho2⟩
      have hf2_ne' : ∀ᶠ x in ℱ, w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹ ≠ 0 := by
        filter_upwards [hf2_ne, eventually_norm_ge_one_and_ne_zero' hw] with x hx ⟨_, hwx⟩ h0
        exact hx (by simp [h0])
      refine ⟨hf2_ne', ?_⟩
      have heq_l : (fun x ↦ (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ -
            Polynomial.aeval (w x) l₁) =ᶠ[ℱ]
          (fun x ↦ -(w x)⁻¹ *
            ((-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ +
              ∑ k ∈ Finset.range (μGap + 1),
                ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k)) := by
        filter_upwards [aeval_sum_cauchyInv_l hw hg0 hgne,
          eventually_norm_ge_one_and_ne_zero' hw] with x hl ⟨_, hwx⟩
        rw [hl, mul_add, Finset.mul_sum]
        have h1 : -(w x)⁻¹ * (-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ =
            (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ := by field_simp [hwx]
        have h2 : ∑ k ∈ Finset.range (μGap + 1),
              -(w x)⁻¹ * (((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k) =
            -∑ k ∈ Finset.range (μGap + 1), ((qg k : ℝ) : ℂ) * w x ^ μGap / w x ^ k := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ (w x) μGap]
          field_simp [hwx, pow_ne_zero k hwx]
        rw [h1, h2]; ring
      have heq_r : (fun x ↦ -(w x)⁻¹ * (w x ^ (μGap + 1) / w x ^ μGap)) =ᶠ[ℱ]
          (fun _ ↦ (-1 : ℂ)) := by
        filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
        rw [pow_succ (w x) μGap]; field_simp [hwx, pow_ne_zero μGap hwx]
      exact (((isBigO_refl (fun x ↦ -(w x)⁻¹) ℱ).mul_isLittleO ho2).congr'
        heq_l.symm heq_r).trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp))
    · rintro ⟨hf2_ne, ho3⟩
      have hf2_ne' : ∀ᶠ x in ℱ, -((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x) ≠ 0 := by
        filter_upwards [hf2_ne, eventually_norm_ge_one_and_ne_zero' hw] with x hx ⟨_, hwx⟩
        simp [hx, hwx]
      refine ⟨hf2_ne', ?_⟩
      have heq_l : (fun x ↦ (-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ +
            ∑ k ∈ Finset.range (μGap + 1),
              ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k) =ᶠ[ℱ]
          (fun x ↦ (-w x) *
            ((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁)) := by
        filter_upwards [aeval_sum_cauchyInv_l hw hg0 hgne,
          eventually_norm_ge_one_and_ne_zero' hw] with x hl ⟨_, hwx⟩
        rw [hl, mul_sub, Finset.mul_sum]
        have h1 : (-w x) * (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ =
            (-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ := by
          field_simp [hwx]
        have h2 : ∑ k ∈ Finset.range (μGap + 1),
              (-w x) * (((qg k : ℝ) : ℂ) * w x ^ μGap / w x ^ k) =
            -∑ k ∈ Finset.range (μGap + 1), ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ (w x) μGap]
          field_simp [hwx, pow_ne_zero k hwx]
        rw [h1, h2]; ring
      have heq_r : (fun x ↦ (-w x) * (1 : ℂ)) =ᶠ[ℱ] (fun x ↦ -(w x ^ (μGap + 1) / w x ^ μGap)) := by
        filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
        rw [pow_succ (w x) μGap]; field_simp [hwx, pow_ne_zero μGap hwx]
      exact (((isBigO_refl (fun x ↦ -w x) ℱ).mul_isLittleO ho3).congr'
        heq_l.symm heq_r).trans_isBigO (isBigO_refl _ ℱ).neg_left
  rw [hhalf, hsecond]
  constructor
  · rintro ⟨hFne, hf2_ne, ho⟩
    let τ : α → ℂ := fun x ↦
      (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁
    refine ⟨τ, ho, ?_⟩
    filter_upwards [hFne, hf2_ne] with x hFx hf2
    rw [evenSFraction_succ, evenSFraction_zero, onePointAdd_coe]
    have hl_sum : Polynomial.aeval (w x) l₁ + τ x =
        (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ := by dsimp [τ]; ring
    rw [hl_sum, onePointInv_coe_of_ne_zero (inv_ne_zero hf2), inv_inv, onePointAdd_coe]
    have hm_sum : -w x * Polynomial.aeval (w x) m₁ +
        (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) = (F x)⁻¹ := by ring
    rw [hm_sum, onePointInv_coe_of_ne_zero (inv_ne_zero hFx), inv_inv]
  · rintro ⟨τ, hτ, hEq⟩
    have hinv_eq : ∀ᶠ x in ℱ,
        F x ≠ 0 ∧ w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹ ≠ 0 ∧
          (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁ = τ x := by
      filter_upwards [hEq, eventually_aeval_sFracAtomL_add_ne_zero hw hg0 hgne hτ] with x hx hd2
      rw [evenSFraction_succ, evenSFraction_zero, onePointAdd_coe] at hx
      set d2 := Polynomial.aeval (w x) l₁ + τ x
      rw [onePointInv_coe_of_ne_zero hd2, onePointAdd_coe] at hx
      set d1 := -w x * Polynomial.aeval (w x) m₁ + d2⁻¹
      by_cases hd1 : d1 = 0
      · rw [hd1, onePointInv_zero] at hx; simp at hx
      · rw [onePointInv_coe_of_ne_zero hd1, OnePoint.coe_eq_coe] at hx
        have hFx : F x ≠ 0 := by rw [hx]; exact inv_ne_zero hd1
        have hFxinv : (F x)⁻¹ = d1 := by rw [hx, inv_inv]
        have hf2eq : w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹ = d2⁻¹ := by
          rw [hFxinv]; dsimp [d1]; ring
        refine ⟨hFx, by rw [hf2eq]; exact inv_ne_zero hd2, ?_⟩
        rw [hf2eq, inv_inv]; dsimp [d2]; ring
    refine ⟨hinv_eq.mono fun _ h ↦ h.1, hinv_eq.mono fun _ h ↦ h.2.1, ?_⟩
    exact hτ.congr' (hinv_eq.mono fun _ h ↦ h.2.2.symm) EventuallyEq.rfl

/-- Recursive step (`2 * (ν + μGap) ≤ ℓ`) of the one-step `(m_1, l_1)` S-fraction reduction
into `sFracNextSeq s ν μGap` of order `ℓ - 2 * (ν + μGap)`. -/
theorem hasInvPowerAsymptotic_sStep_succ_iff {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    {s : ℕ → ℝ} {ν μGap ℓ : ℕ} {F : α → ℂ} (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop)
    (hν : 1 ≤ ν) (hℓ : 2 * (ν + μGap) ≤ ℓ)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) :
    HasInvPowerAsymptotic ℱ w s ℓ F ↔
      ∃ f₃ : α → ℂ, HasInvPowerAsymptotic ℱ w (sFracNextSeq s ν μGap) (ℓ - 2 * (ν + μGap)) f₃ ∧
        ∀ᶠ x in ℱ,
          F x ≠ 0 ∧ w x * Polynomial.aeval (w x) (sFracAtomM s ν) + (F x)⁻¹ ≠ 0 ∧
            f₃ x = (w x * Polynomial.aeval (w x) (sFracAtomM s ν) + (F x)⁻¹)⁻¹ -
              Polynomial.aeval (w x) (sFracAtomL s ν μGap) := by
  let g := sFracRemainderG s ν
  let tg : ℕ → ℝ := fun u ↦ g (μGap + u)
  let qg := cauchyInv tg
  have htg : tg 0 ≠ 0 := by simpa [tg, g] using hgne
  let m₁ := sFracAtomM s ν
  let l₁ := sFracAtomL s ν μGap
  let s₃ := sFracNextSeq s ν μGap
  let M₂ := ℓ - 2 * ν + 1
  have hℓ1 : 2 * ν - 1 + M₂ = ℓ := by omega
  have hhalf := hasInvPowerAsymptotic_sStep_half_iff (M₂ := M₂) (F := F) hw hν hzero hne
  rw [hℓ1] at hhalf
  let M_inv := M₂ - μGap
  have hℓ2 : (μGap + 1) - 1 + M_inv = M₂ := by omega
  have hM_ge : μGap + 1 ≤ M_inv + 1 := by omega
  have hsecond : HasInvPowerAsymptotic ℱ w g M₂
        (fun x ↦ -((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x)) ↔
      (∀ᶠ x in ℱ, w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹ ≠ 0) ∧
        HasInvPowerAsymptotic ℱ w s₃ (ℓ - 2 * (ν + μGap))
          (fun x ↦ (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁) := by
    rw [← hℓ2, HasInvPowerAsymptotic.inv_expansion_iff hw (by omega : 1 ≤ μGap + 1) hg0 hgne
      (fun m _ ↦ cauchyInv_conv htg m)]
    constructor
    · rintro ⟨hf2_ne, ho2⟩
      have hf2_ne' : ∀ᶠ x in ℱ, w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹ ≠ 0 := by
        filter_upwards [hf2_ne, eventually_norm_ge_one_and_ne_zero' hw] with x hx ⟨_, hwx⟩ h0
        exact hx (by simp [h0])
      refine ⟨hf2_ne', ?_⟩
      rw [hasInvPowerAsymptotic_iff]
      have heq_l : (fun x ↦
            ((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁) -
              invPowerPartialSum s₃ (ℓ - 2 * (ν + μGap)) (w x)) =ᶠ[ℱ]
          (fun x ↦ -(w x)⁻¹ *
            ((-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ +
              ∑ k ∈ Finset.range (M_inv + 1),
                ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k)) := by
        filter_upwards [aeval_sum_cauchyInv_l hw hg0 hgne,
          eventually_norm_ge_one_and_ne_zero' hw] with x hl ⟨_, hwx⟩
        rw [← Finset.sum_range_add_sum_Ico _ hM_ge, mul_add (-(w x)⁻¹), mul_add (-(w x)⁻¹),
          Finset.mul_sum, Finset.mul_sum]
        have h1 : -(w x)⁻¹ * (-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ =
            (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ := by field_simp [hwx]
        have h2 : ∑ k ∈ Finset.range (μGap + 1),
              -(w x)⁻¹ * (((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k) =
            -Polynomial.aeval (w x) l₁ := by
          rw [hl, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ (w x) μGap]
          dsimp [qg, tg, g]; field_simp [hwx, pow_ne_zero k hwx]
        have h3 : ∑ k ∈ Finset.Ico (μGap + 1) (M_inv + 1),
              -(w x)⁻¹ * (((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k) =
            -invPowerPartialSum s₃ (ℓ - 2 * (ν + μGap)) (w x) := by
          rw [invPowerPartialSum_def, neg_neg]
          refine Finset.sum_bij (fun k _ ↦ k - (μGap + 1))
            (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
            (fun k₁ hk₁ k₂ hk₂ heq ↦ by
              have := (Finset.mem_Ico.mp hk₁).1; have := (Finset.mem_Ico.mp hk₂).1; omega)
            (fun r hr ↦ ⟨μGap + 1 + r, Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
            (fun k hk ↦ ?_)
          have hk1 := (Finset.mem_Ico.mp hk).1
          rw [show s₃ (k - (μGap + 1)) = -qg k by
            simp only [s₃, sFracNextSeq_def, qg, tg, g]; congr 2; omega]
          have hpow : w x ^ k = w x ^ μGap * w x ^ (k - (μGap + 1) + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [ofReal_neg, hpow, pow_succ (w x) μGap]
          field_simp [hwx, pow_ne_zero μGap hwx, pow_ne_zero (k - (μGap + 1) + 1) hwx]
        rw [h1, h2, h3]; ring
      have heq_r : (fun x ↦ -(w x)⁻¹ * (w x ^ (μGap + 1) / w x ^ M_inv)) =ᶠ[ℱ]
          (fun x ↦ -(1 / w x ^ (ℓ - 2 * (ν + μGap) + 1))) := by
        filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
        have hpow : w x ^ M_inv = w x ^ μGap * w x ^ (ℓ - 2 * (ν + μGap) + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, pow_succ (w x) μGap]
        field_simp [hwx, pow_ne_zero μGap hwx, pow_ne_zero (ℓ - 2 * (ν + μGap) + 1) hwx]
      exact (((isBigO_refl (fun x ↦ -(w x)⁻¹) ℱ).mul_isLittleO ho2).congr'
        heq_l.symm heq_r).trans_isBigO (isBigO_refl _ ℱ).neg_left
    · rintro ⟨hf2_ne, ho3⟩
      rw [hasInvPowerAsymptotic_iff] at ho3
      have hf2_ne' : ∀ᶠ x in ℱ, -((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x) ≠ 0 := by
        filter_upwards [hf2_ne, eventually_norm_ge_one_and_ne_zero' hw] with x hx ⟨_, hwx⟩
        simp [hx, hwx]
      refine ⟨hf2_ne', ?_⟩
      have heq_l : (fun x ↦ (-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ +
            ∑ k ∈ Finset.range (M_inv + 1),
              ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k) =ᶠ[ℱ]
          (fun x ↦ (-w x) *
            (((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ - Polynomial.aeval (w x) l₁) -
              invPowerPartialSum s₃ (ℓ - 2 * (ν + μGap)) (w x))) := by
        filter_upwards [aeval_sum_cauchyInv_l hw hg0 hgne,
          eventually_norm_ge_one_and_ne_zero' hw] with x hl ⟨_, hwx⟩
        rw [← Finset.sum_range_add_sum_Ico _ hM_ge, mul_sub (-w x), mul_sub (-w x)]
        have h1 : (-w x) * (w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹)⁻¹ =
            (-((w x * Polynomial.aeval (w x) m₁ + (F x)⁻¹) / w x))⁻¹ := by
          field_simp [hwx]
        have h2 : (-w x) * Polynomial.aeval (w x) l₁ =
            -∑ k ∈ Finset.range (μGap + 1), ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k := by
          rw [hl, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ (w x) μGap]; dsimp [qg, tg, g]; field_simp [hwx, pow_ne_zero k hwx]
        have h3 : (-w x) * invPowerPartialSum s₃ (ℓ - 2 * (ν + μGap)) (w x) =
            -∑ k ∈ Finset.Ico (μGap + 1) (M_inv + 1),
              ((qg k : ℝ) : ℂ) * w x ^ (μGap + 1) / w x ^ k := by
          rw [invPowerPartialSum_def, mul_neg, Finset.mul_sum, neg_inj]
          refine Finset.sum_bij (fun r _ ↦ μGap + 1 + r)
            (fun r hr ↦ Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hr; omega⟩)
            (fun r₁ _ r₂ _ heq ↦ by omega)
            (fun k hk ↦ ⟨k - (μGap + 1), Finset.mem_range.mpr (by
              have := Finset.mem_Ico.mp hk; omega), by
              have := (Finset.mem_Ico.mp hk).1; omega⟩)
            (fun r hr ↦ ?_)
          rw [show s₃ r = -qg (μGap + 1 + r) by simp [s₃, sFracNextSeq_def, qg, tg, g]]
          have hpow : w x ^ (μGap + 1 + r) = w x ^ μGap * w x ^ (r + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [ofReal_neg, hpow, pow_succ (w x) μGap]
          field_simp [hwx, pow_ne_zero μGap hwx, pow_ne_zero (r + 1) hwx]
        rw [h1, h2, h3]; ring
      have heq_r : (fun x ↦ (-w x) * (1 / w x ^ (ℓ - 2 * (ν + μGap) + 1))) =ᶠ[ℱ]
          (fun x ↦ -(w x ^ (μGap + 1) / w x ^ M_inv)) := by
        filter_upwards [eventually_norm_ge_one_and_ne_zero' hw] with x ⟨_, hwx⟩
        have hpow : w x ^ M_inv = w x ^ μGap * w x ^ (ℓ - 2 * (ν + μGap) + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, pow_succ (w x) μGap]
        field_simp [hwx, pow_ne_zero μGap hwx, pow_ne_zero (ℓ - 2 * (ν + μGap) + 1) hwx]
      exact (((isBigO_refl (fun x ↦ -w x) ℱ).mul_isLittleO ho3).congr'
        heq_l.symm heq_r).trans_isBigO (isBigO_refl _ ℱ).neg_left
  rw [hhalf, hsecond]
  constructor
  · rintro ⟨hFne, hf2_ne, ho3⟩
    exact ⟨_, ho3, by filter_upwards [hFne, hf2_ne] with x h1 h2; exact ⟨h1, h2, rfl⟩⟩
  · rintro ⟨f₃, hf3, hev⟩
    refine ⟨hev.mono fun _ h ↦ h.1, hev.mono fun _ h ↦ h.2.1, ?_⟩
    exact hf3.eventuallyEq (hev.mono fun _ h ↦ h.2.2)

end OneStepAsymptotics

end Papers.arxiv_2501_05853

end
end
