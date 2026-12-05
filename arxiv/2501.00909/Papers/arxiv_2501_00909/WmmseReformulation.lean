module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan
   Yu, Yasheng Jin, Jiangzhou Wang, "RIS-Aided Integrated Sensing and Communication Systems
   under Dual-polarized Channels", arXiv:2501.00909 (v1), https://arxiv.org/abs/2501.00909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import Papers.arxiv_2501_00909.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# WMMSE Reformulation of the Sum-Rate Maximization Problem

Formalizes Section IV-A (`lines 401–446`, labels `eq:13`–`eq:18`) under standard Lean axioms,
converting the coupled natural-logarithm sum-rate maximization problem into an equivalent weighted
minimum mean-square error (WMMSE) problem via auxiliary receive filters `U_k` and weight matrices
`W_k`.

## Main declarations

* `mseMatrix`, `mseMatrix_eq_totalReceivedCov`, `mseMatrix_eq_integral_properComplexGaussian`,
  `mseMatrix_isHermitian`, `mseMatrix_posDef`: `2 × 2` user MSE matrix `E_k`, covariance form,
  proper complex Gaussian expectation derivation, Hermiticity, and positive definiteness.
* `optFilter`, `mseMatrix_eq_complete_square`, `mseMatrix_optFilter_eq_sub`,
  `mseMatrix_optFilter_eq_woodbury_inv`, `optFilter_trace_optimal`, `optFilter_trace_eq_iff`:
  MMSE filter `U_k^{opt}`, Woodbury identity, and weighted trace optimality.
* `wmmseUserObj`, `wmmseSumRateObj`, `wmmseMinObj`, `optWeight`, `wmmseUserObj_eq_sub_logDetDiv`,
  `wmmseUserObj_le_neg_log_det`: WMMSE surrogates and Stein's-loss optimality of `W_k^{opt}`.
* `neg_log_det_mseMatrix_optFilter_eq_userRateNat`, `wmmseSumRateObj_le_sumRateNat`,
  `wmmseSumRateObj_opt_eq_sumRateNat`, `wmmseSumRateObj_eq_sumRateNat_iff`,
  `sub_sumRateNat_le_wmmseMinObj`, `wmmseMinObj_opt_eq_sub_sumRateNat`: WMMSE–sum-rate
  equivalence (and `sumRateBit` link) and uniqueness of `(optFilter, optWeight)`.

## Source correspondence

* `isac_polarization.tex` (`arXiv:2501.00909v1`), Section IV-A (lines 401–446, labels
  `eq:13`, `eq:14`, `sum_MSE`, `eq:16`, `eq:17`, `eq:18`). Line 404 states `U_k ∈ ℂ^{2×1}`, whereas
  `eq:13`, `eq:14`, and `eq:17` require `U_k ∈ ℂ^{2×2}`; `sum_MSE` and `eq:16a` use natural log
  `Real.log` (`sumRateNat`), linked to `sumRateBit` via `sumRateBit_eq_sumRateNat_div_log_two`.
-/

public section

namespace Papers.arxiv_2501_00909

open Complex Matrix MeasureTheory PaperLib
open scoped Matrix ComplexOrder

section MseMatrix

/-- Mean-square error (MSE) matrix `E_k` for user `k` under linear receive filter `U_k`
(label `eq:14`, lines 411–417). Here `U_k ∈ ℂ^{2×2}` for dimension compatibility with
`y_k, d_k ∈ ℂ^{2×1}`. -/
def mseMatrix {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U_kᴴ * H k * (∑ i, F i * (F i)ᴴ) * (H k)ᴴ * U_k -
    U_kᴴ * H k * F k - (F k)ᴴ * (H k)ᴴ * U_k +
    ((σ k ^ 2 : ℝ) : ℂ) • (U_kᴴ * U_k) + 1

lemma mseMatrix_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    mseMatrix H F σ k U_k =
      U_kᴴ * H k * (∑ i, F i * (F i)ᴴ) * (H k)ᴴ * U_k -
        U_kᴴ * H k * F k - (F k)ᴴ * (H k)ᴴ * U_k +
        ((σ k ^ 2 : ℝ) : ℂ) • (U_kᴴ * U_k) + 1 := by rfl

lemma mseMatrix_eq_totalReceivedCov {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    mseMatrix H F σ k U_k =
      U_kᴴ * totalReceivedCov H F σ k * U_k -
        U_kᴴ * (H k * F k) - (H k * F k)ᴴ * U_k + 1 := by
  have hcov : U_kᴴ * totalReceivedCov H F σ k * U_k =
      ((σ k ^ 2 : ℝ) : ℂ) • (U_kᴴ * U_k) +
        U_kᴴ * H k * (∑ i, F i * (F i)ᴴ) * (H k)ᴴ * U_k := by
    rw [totalReceivedCov_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [mseMatrix_def, hcov, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  abel

lemma mseMatrix_isHermitian {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) : (mseMatrix H F σ k U_k).IsHermitian := by
  rw [mseMatrix_eq_totalReceivedCov]
  have h1 : (U_kᴴ * totalReceivedCov H F σ k * U_k).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul U_k (totalReceivedCov_isHermitian H F σ k)
  have h2 : (U_kᴴ * (H k * F k) + (H k * F k)ᴴ * U_k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hsub : U_kᴴ * totalReceivedCov H F σ k * U_k -
      U_kᴴ * (H k * F k) - (H k * F k)ᴴ * U_k =
      U_kᴴ * totalReceivedCov H F σ k * U_k -
        (U_kᴴ * (H k * F k) + (H k * F k)ᴴ * U_k) := by abel
  rw [hsub]
  exact (h1.sub h2).add Matrix.isHermitian_one

/-- Joint data-and-noise covariance `diag(I_{2K}, σ_k² I₂)` on `(Fin K × Fin 2) ⊕ Fin 2`. -/
def signalNoiseCov (K : ℕ) (σ_k : ℝ) :
    Matrix ((Fin K × Fin 2) ⊕ Fin 2) ((Fin K × Fin 2) ⊕ Fin 2) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ ((σ_k ^ 2 : ℝ) : ℂ)))

lemma signalNoiseCov_def (K : ℕ) (σ_k : ℝ) :
    signalNoiseCov K σ_k =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ ((σ_k ^ 2 : ℝ) : ℂ))) := by rfl

lemma signalNoiseCov_posSemidef (K : ℕ) (σ_k : ℝ) : (signalNoiseCov K σ_k).PosSemidef := by
  rw [signalNoiseCov_def, Matrix.posSemidef_diagonal_iff]
  rintro (p | c)
  · exact zero_le_one
  · simp only [Sum.elim_inr]
    exact RCLike.nonneg_iff.mpr
      ⟨by rw [RCLike.re_eq_complex_re, Complex.ofReal_re]; exact sq_nonneg σ_k,
       by rw [RCLike.im_eq_complex_im, Complex.ofReal_im]⟩

/-- Received signal vector `y_k(z) = ∑_i H_k F_i s_i + n_k` extracted from the joint complex
data-and-noise sample `z : (Fin K × Fin 2) ⊕ Fin 2 → ℂ` (label `eq:13`, line 407). -/
def receivedSignal {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (k : Fin K)
    (z : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) : Fin 2 → ℂ :=
  (∑ i, (H k * F i) *ᵥ fun c ↦ z (Sum.inl (i, c))) + fun c ↦ z (Sum.inr c)

lemma receivedSignal_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (k : Fin K)
    (z : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) :
    receivedSignal H F k z =
      (∑ i, (H k * F i) *ᵥ fun c ↦ z (Sum.inl (i, c))) + fun c ↦ z (Sum.inr c) := by rfl

/-- Symbol estimation error `e_k(z) = U_kᴴ y_k(z) - d_k` at user `k`
(labels `eq:13`–`eq:14`, lines 407–417). -/
def mseError {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) (z : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) : Fin 2 → ℂ :=
  U_kᴴ *ᵥ receivedSignal H F k z - fun c ↦ z (Sum.inl (k, c))

lemma mseError_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) (z : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) :
    mseError H F k U_k z =
      U_kᴴ *ᵥ receivedSignal H F k z - fun c ↦ z (Sum.inl (k, c)) := by rfl

private lemma mseError_eq_sum_coeff {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) (z : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) (a : Fin 2) :
    mseError H F k U_k z a =
      ∑ p : (Fin K × Fin 2) ⊕ Fin 2,
        Sum.elim
          (fun ic : Fin K × Fin 2 ↦
            (U_kᴴ * (H k * F ic.1)) a ic.2 - if ic = (k, a) then (1 : ℂ) else 0)
          (fun c : Fin 2 ↦ U_kᴴ a c) p * z p := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hprod :
      ∑ ic : Fin K × Fin 2, (U_kᴴ * (H k * F ic.1)) a ic.2 * z (Sum.inl ic) =
        ∑ i : Fin K, ((U_kᴴ * (H k * F i)) *ᵥ fun c ↦ z (Sum.inl (i, c))) a := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
  have hlhs : (U_kᴴ *ᵥ receivedSignal H F k z) a =
      (∑ i : Fin K, ((U_kᴴ * (H k * F i)) *ᵥ fun c ↦ z (Sum.inl (i, c))) a) +
        ∑ c : Fin 2, U_kᴴ a c * z (Sum.inr c) := by
    rw [receivedSignal_def, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_mulVec]
    rfl
  rw [mseError_def, Pi.sub_apply, hlhs, hprod]
  ring

theorem mseMatrix_eq_integral_properComplexGaussian {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (σ : Fin K → ℝ) (k : Fin K) (U_k : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    ∫ z, mseError H F k U_k z a * star (mseError H F k U_k z b)
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (signalNoiseCov K (σ k)) =
      mseMatrix H F σ k U_k a b := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure (0 : (Fin K × Fin 2) ⊕ Fin 2 → ℂ)
    (signalNoiseCov K (σ k))
  set C : Fin 2 → (Fin K × Fin 2) ⊕ Fin 2 → ℂ := fun row ↦ Sum.elim
    (fun ic : Fin K × Fin 2 ↦
      (U_kᴴ * (H k * F ic.1)) row ic.2 - if ic = (k, row) then (1 : ℂ) else 0)
    (fun c : Fin 2 ↦ U_kᴴ row c)
  have hint : ∀ p q, Integrable (fun z ↦ z p * star (z q)) μ := fun p q ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) (signalNoiseCov K (σ k)) p q
  have hmom : ∀ p q, ∫ z, z p * star (z q) ∂μ = signalNoiseCov K (σ k) p q := fun p q ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
        (0 : (Fin K × Fin 2) ⊕ Fin 2 → ℂ) (signalNoiseCov_posSemidef K (σ k)) p q
  have hexpr : (fun z ↦ mseError H F k U_k z a * star (mseError H F k U_k z b)) =
      fun z ↦ ∑ p, ∑ q, (C a p * star (C b q)) * (z p * star (z q)) := by
    ext z
    rw [mseError_eq_sum_coeff, mseError_eq_sum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change C a p * z p * star (C b q * z q) = C a p * star (C b q) * (z p * star (z q))
    rw [star_mul']
    ring
  rw [hexpr, integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ (hint p q).const_mul _]
  have hsum : ∑ p, ∫ z, ∑ q, (C a p * star (C b q)) * (z p * star (z q)) ∂μ =
      ∑ p, ∑ q, (C a p * star (C b q)) * signalNoiseCov K (σ k) p q := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ (hint p q).const_mul _]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, hmom p q]
  have hdiag : ∑ p, ∑ q, (C a p * star (C b q)) * signalNoiseCov K (σ k) p q =
      ∑ p, (C a p * star (C b p)) *
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ ((σ k ^ 2 : ℝ) : ℂ)) p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p
      (fun q _ hne ↦ by simp [signalNoiseCov_def, hne.symm])
      (fun h ↦ absurd (Finset.mem_univ p) h)]
    simp [signalNoiseCov_def]
  rw [hsum, hdiag, Fintype.sum_sum_type]
  simp only [C, Sum.elim_inl, Sum.elim_inr, mul_one]
  have hdata :
      ∑ ic : Fin K × Fin 2,
        ((U_kᴴ * (H k * F ic.1)) a ic.2 - if ic = (k, a) then (1 : ℂ) else 0) *
          star ((U_kᴴ * (H k * F ic.1)) b ic.2 - if ic = (k, b) then (1 : ℂ) else 0) =
      (U_kᴴ * H k * (∑ i, F i * (F i)ᴴ) * (H k)ᴴ * U_k) a b -
        (U_kᴴ * H k * F k) a b - ((F k)ᴴ * (H k)ᴴ * U_k) a b +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
    have hsplit : ∀ ic : Fin K × Fin 2,
        ((U_kᴴ * (H k * F ic.1)) a ic.2 - if ic = (k, a) then (1 : ℂ) else 0) *
          star ((U_kᴴ * (H k * F ic.1)) b ic.2 - if ic = (k, b) then (1 : ℂ) else 0) =
        (U_kᴴ * (H k * F ic.1)) a ic.2 * star ((U_kᴴ * (H k * F ic.1)) b ic.2) -
          (if ic = (k, b) then (U_kᴴ * (H k * F ic.1)) a ic.2 else 0) -
          (if ic = (k, a) then star ((U_kᴴ * (H k * F ic.1)) b ic.2) else 0) +
          (if ic = (k, a) then if ic = (k, b) then (1 : ℂ) else 0 else 0) := fun ic ↦ by
      by_cases ha : ic = (k, a) <;> by_cases hb : ic = (k, b) <;>
        simp [ha, hb] <;> split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have h1 :
        ∑ ic : Fin K × Fin 2,
          (U_kᴴ * (H k * F ic.1)) a ic.2 * star ((U_kᴴ * (H k * F ic.1)) b ic.2) =
        (U_kᴴ * H k * (∑ i, F i * (F i)ᴴ) * (H k)ᴴ * U_k) a b := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ((U_kᴴ * (H k * F i)) * (U_kᴴ * (H k * F i))ᴴ) a b =
          (U_kᴴ * H k * (F i * (F i)ᴴ) * (H k)ᴴ * U_k) a b := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← hterm, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.conjTranspose_apply]
    have h2 : (U_kᴴ * (H k * F k)) a b = (U_kᴴ * H k * F k) a b := by
      simp only [Matrix.mul_assoc]
    have h3 : star ((U_kᴴ * (H k * F k)) b a) = ((F k)ᴴ * (H k)ᴴ * U_k) a b := by
      rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h4 : (if (k, a) = (k, b) then (1 : ℂ) else 0) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by simp [Prod.mk.injEq, Matrix.one_apply]
    rw [h1, h2, h3, h4]
  have hnoise :
      ∑ c : Fin 2, U_kᴴ a c * star (U_kᴴ b c) * ((σ k ^ 2 : ℝ) : ℂ) =
        (((σ k ^ 2 : ℝ) : ℂ) • (U_kᴴ * U_k)) a b := by
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose]
  rw [hdata, hnoise, mseMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

end MseMatrix

section OptimalFilterAndWoodbury

/-- Optimal MMSE receive filter `U_k^{opt} = (H_k (∑_i F_i F_iᴴ) H_kᴴ + σ_k² I₂)⁻¹ H_k F_k`
(label `eq:17`, line 436). -/
noncomputable def optFilter {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (totalReceivedCov H F σ k)⁻¹ * (H k * F k)

lemma optFilter_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K) :
    optFilter H F σ k = (totalReceivedCov H F σ k)⁻¹ * (H k * F k) := by rfl

lemma mseMatrix_eq_complete_square {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    mseMatrix H F σ k U_k =
      (U_k - optFilter H F σ k)ᴴ * totalReceivedCov H F σ k * (U_k - optFilter H F σ k) +
        (1 - (H k * F k)ᴴ * (totalReceivedCov H F σ k)⁻¹ * (H k * F k)) := by
  set B := totalReceivedCov H F σ k
  set C := H k * F k
  set U₀ := optFilter H F σ k
  have hB : B.PosDef := totalReceivedCov_posDef H F hσ
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hU₀ : U₀ = B⁻¹ * C := optFilter_def H F σ k
  have hU₀_herm : U₀ᴴ = Cᴴ * B⁻¹ := by
    rw [hU₀, Matrix.conjTranspose_mul, hB.inv.isHermitian.eq]
  have h1 : U_kᴴ * B * U₀ = U_kᴴ * C := by
    rw [hU₀, Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹ C, Matrix.mul_nonsing_inv B hBdet,
      Matrix.one_mul]
  have h2 : U₀ᴴ * B * U_k = Cᴴ * U_k := by
    rw [hU₀_herm, Matrix.mul_assoc Cᴴ B⁻¹ B, Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one]
  have h3 : U₀ᴴ * B * U₀ = Cᴴ * B⁻¹ * C := by
    rw [hU₀_herm, Matrix.mul_assoc Cᴴ B⁻¹ B, Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one, hU₀]
    simp only [Matrix.mul_assoc]
  have hexp : (U_k - U₀)ᴴ * B * (U_k - U₀) =
      U_kᴴ * B * U_k - U_kᴴ * C - Cᴴ * U_k + Cᴴ * B⁻¹ * C := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, h1, h2, h3]
    abel
  rw [mseMatrix_eq_totalReceivedCov, hexp]
  abel

lemma mseMatrix_optFilter_eq_sub {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (k : Fin K)
    (hσ : 0 < σ k) :
    mseMatrix H F σ k (optFilter H F σ k) =
      1 - (H k * F k)ᴴ * (totalReceivedCov H F σ k)⁻¹ * (H k * F k) := by
  rw [mseMatrix_eq_complete_square H F hσ (optFilter H F σ k), sub_self,
    Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add]

lemma mseMatrix_optFilter_eq_woodbury_inv {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (k : Fin K)
    (hσ : 0 < σ k) :
    mseMatrix H F σ k (optFilter H F σ k) =
      (1 + (H k * F k)ᴴ * (interferenceNoiseCov H F σ k)⁻¹ * (H k * F k))⁻¹ := by
  set J := interferenceNoiseCov H F σ k
  set C := H k * F k
  have hJ : J.PosDef := interferenceNoiseCov_posDef H F hσ
  have hCap : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Cᴴ * J⁻¹ * C).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hJ.inv.posSemidef.conjTranspose_mul_mul_same C)
  have hWood : (1 + Cᴴ * J⁻¹ * C)⁻¹ = 1 - Cᴴ * (J + C * 1 * Cᴴ)⁻¹ * C := by
    have h := Matrix.woodbury_capacitance_inv_eq_sub_of_isUnit
      (A₁ := J) (A₂ := C) (A₃ := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (A₄ := Cᴴ)
      hJ.isUnit isUnit_one (by rw [inv_one]; exact hCap.isUnit)
    simpa only [inv_one, Matrix.one_mul, Matrix.mul_one] using h
  have hcov : totalReceivedCov H F σ k = J + C * 1 * Cᴴ := by
    rw [totalReceivedCov_eq_interferenceNoiseCov_add, Matrix.mul_one]
  rw [mseMatrix_optFilter_eq_sub H F k hσ, hWood, hcov]

lemma mseMatrix_posDef {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) (U_k : Matrix (Fin 2) (Fin 2) ℂ) : (mseMatrix H F σ k U_k).PosDef := by
  have hJ : (interferenceNoiseCov H F σ k).PosDef := interferenceNoiseCov_posDef H F hσ
  have hopt_pd : (mseMatrix H F σ k (optFilter H F σ k)).PosDef := by
    rw [mseMatrix_optFilter_eq_woodbury_inv H F k hσ]
    exact (Matrix.PosDef.one.add_posSemidef
      (hJ.inv.posSemidef.conjTranspose_mul_mul_same (H k * F k))).inv
  have hquad : ((U_k - optFilter H F σ k)ᴴ * totalReceivedCov H F σ k *
      (U_k - optFilter H F σ k)).PosSemidef :=
    (totalReceivedCov_posDef H F hσ).posSemidef.conjTranspose_mul_mul_same _
  rw [mseMatrix_eq_complete_square H F hσ U_k, ← mseMatrix_optFilter_eq_sub H F k hσ]
  exact hopt_pd.posSemidef_add hquad

theorem optFilter_trace_optimal {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    ((W * mseMatrix H F σ k (optFilter H F σ k)).trace).re ≤
      ((W * mseMatrix H F σ k U_k).trace).re := by
  set D := U_k - optFilter H F σ k
  set M := Dᴴ * totalReceivedCov H F σ k * D
  have hM : M.PosSemidef :=
    (totalReceivedCov_posDef H F hσ).posSemidef.conjTranspose_mul_mul_same D
  have hdiff : (W * mseMatrix H F σ k U_k).trace.re -
      (W * mseMatrix H F σ k (optFilter H F σ k)).trace.re = (W * M).trace.re := by
    rw [mseMatrix_eq_complete_square H F hσ U_k, ← mseMatrix_optFilter_eq_sub H F k hσ,
      Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    ring
  have hnonneg : 0 ≤ (W * M).trace.re := by
    simpa only [RCLike.re_eq_complex_re] using hW.posSemidef.re_trace_mul_nonneg hM
  linarith

theorem optFilter_trace_eq_iff {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    ((W * mseMatrix H F σ k U_k).trace).re =
      ((W * mseMatrix H F σ k (optFilter H F σ k)).trace).re ↔ U_k = optFilter H F σ k := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; rfl⟩
  set D := U_k - optFilter H F σ k
  set B := totalReceivedCov H F σ k
  set M := Dᴴ * B * D
  have hB : B.PosDef := totalReceivedCov_posDef H F hσ
  have hM : M.PosSemidef := hB.posSemidef.conjTranspose_mul_mul_same D
  have htr : (W * M).trace.re = 0 := by
    have hdiff : (W * mseMatrix H F σ k U_k).trace.re -
        (W * mseMatrix H F σ k (optFilter H F σ k)).trace.re = (W * M).trace.re := by
      rw [mseMatrix_eq_complete_square H F hσ U_k, ← mseMatrix_optFilter_eq_sub H F k hσ,
        Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      ring
    linarith
  have hWM : W * M = 0 :=
    (hW.posSemidef.re_trace_mul_eq_zero_iff hM).mp (by simpa [RCLike.re_eq_complex_re] using htr)
  have hM0 : M = 0 := by
    have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
    calc M = W⁻¹ * (W * M) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul W hWdet, Matrix.one_mul]
      _ = 0 := by rw [hWM, Matrix.mul_zero]
  have hD0 : D = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    by_contra hne
    rw [Matrix.zero_mulVec] at hne
    have hpos : 0 < star (D *ᵥ Pi.single j 1) ⬝ᵥ (B *ᵥ (D *ᵥ Pi.single j 1)) :=
      hB.dotProduct_mulVec_pos hne
    have hzero : star (D *ᵥ Pi.single j 1) ⬝ᵥ (B *ᵥ (D *ᵥ Pi.single j 1)) = 0 := by
      calc star (D *ᵥ Pi.single j 1) ⬝ᵥ (B *ᵥ (D *ᵥ Pi.single j 1))
          = star (Pi.single j (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single j 1) := by
            simp only [M, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hM0, Matrix.zero_mulVec, dotProduct_zero]
    exact hpos.ne' hzero
  exact sub_eq_zero.mp hD0

end OptimalFilterAndWoodbury

section WmmseObjectiveAndWeights

/-- Per-user WMMSE auxiliary objective `ln |W| - tr(W E) + 2` (label `sum_MSE`, line 421). -/
noncomputable def wmmseUserObj (W E : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.log (W.det).re - (W * E).trace.re + 2

lemma wmmseUserObj_def (W E : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W E = Real.log (W.det).re - (W * E).trace.re + 2 := by rfl

/-- System WMMSE sum-rate surrogate `E = ∑_k (ln |W_k| - tr(W_k E_k) + 2)`
(label `sum_MSE`, line 421). -/
noncomputable def wmmseSumRateObj {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ k, wmmseUserObj (W k) (mseMatrix H F σ k (U k))

lemma wmmseSumRateObj_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseSumRateObj H F σ U W = ∑ k, wmmseUserObj (W k) (mseMatrix H F σ k (U k)) := by rfl

/-- Equivalent WMMSE minimization objective `∑_k (tr(W_k E_k) - ln |W_k|)` obtained by
negating `wmmseSumRateObj` and dropping the constant `2K` (label `eq:16a`, line 429). -/
noncomputable def wmmseMinObj {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ k, ((W k * mseMatrix H F σ k (U k)).trace.re - Real.log ((W k).det).re)

lemma wmmseMinObj_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseMinObj H F σ U W =
      ∑ k, ((W k * mseMatrix H F σ k (U k)).trace.re - Real.log ((W k).det).re) := by rfl

theorem wmmseSumRateObj_eq_sub_wmmseMinObj {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseSumRateObj H F σ U W = 2 * (K : ℝ) - wmmseMinObj H F σ U W := by
  rw [wmmseSumRateObj_def, wmmseMinObj_def]
  simp only [wmmseUserObj_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Optimal WMMSE auxiliary weight matrix `W_k^{opt} = E_k⁻¹` (label `eq:18`, line 442). -/
noncomputable def optWeight {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (mseMatrix H F σ k U_k)⁻¹

lemma optWeight_def {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ : Fin K → ℝ) (k : Fin K)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    optWeight H F σ k U_k = (mseMatrix H F σ k U_k)⁻¹ := by rfl

lemma optWeight_posDef {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) (U_k : Matrix (Fin 2) (Fin 2) ℂ) : (optWeight H F σ k U_k).PosDef := by
  rw [optWeight_def]
  exact (mseMatrix_posDef H F hσ U_k).inv

lemma wmmseUserObj_eq_sub_logDetDiv {W E : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W.PosDef) (hE : E.PosDef) :
    wmmseUserObj W E = -Real.log (E.det).re - Matrix.logDetDiv W E⁻¹ := by
  have hEdet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE.isUnit
  have hdiv := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hW hE.inv
  have hdet_inv : (E⁻¹.det).re = ((E.det).re)⁻¹ := by
    simpa only [Matrix.one_mul, Matrix.det_one, RCLike.one_re, RCLike.re_eq_complex_re,
      one_div] using PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div
      (Matrix.PosDef.one (n := Fin 2) (R := ℂ)) hE
  simp only [Fintype.card_fin, Nat.cast_ofNat, RCLike.re_eq_complex_re] at hdiv
  rw [Matrix.nonsing_inv_nonsing_inv E hEdet, hdet_inv, Real.log_inv] at hdiv
  rw [wmmseUserObj_def]
  linarith

theorem wmmseUserObj_le_neg_log_det {W E : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W.PosDef) (hE : E.PosDef) : wmmseUserObj W E ≤ -Real.log (E.det).re := by
  rw [wmmseUserObj_eq_sub_logDetDiv hW hE]
  linarith [PaperLib.Matrix.PosDef.logDetDiv_nonneg hW hE.inv]

theorem wmmseUserObj_eq_neg_log_det_iff {W E : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W.PosDef) (hE : E.PosDef) : wmmseUserObj W E = -Real.log (E.det).re ↔ W = E⁻¹ := by
  rw [wmmseUserObj_eq_sub_logDetDiv hW hE, sub_eq_self,
    PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hW hE.inv]

theorem wmmseUserObj_optWeight {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : E.PosDef) :
    wmmseUserObj E⁻¹ E = -Real.log (E.det).re := by
  rw [wmmseUserObj_eq_sub_logDetDiv hE.inv hE, PaperLib.Matrix.PosDef.logDetDiv_self hE.inv,
    sub_zero]

theorem wmmseUserObj_le_optWeight {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W (mseMatrix H F σ k U_k) ≤
      wmmseUserObj (optWeight H F σ k U_k) (mseMatrix H F σ k U_k) := by
  have hE := mseMatrix_posDef H F hσ U_k
  rw [optWeight_def, wmmseUserObj_optWeight hE]
  exact wmmseUserObj_le_neg_log_det hW hE

theorem wmmseUserObj_eq_optWeight_iff {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W (mseMatrix H F σ k U_k) =
      wmmseUserObj (optWeight H F σ k U_k) (mseMatrix H F σ k U_k) ↔
      W = optWeight H F σ k U_k := by
  have hE := mseMatrix_posDef H F hσ U_k
  rw [optWeight_def, wmmseUserObj_optWeight hE]
  exact wmmseUserObj_eq_neg_log_det_iff hW hE

theorem optFilter_wmmseUserObj_optimal {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W (mseMatrix H F σ k U_k) ≤
      wmmseUserObj W (mseMatrix H F σ k (optFilter H F σ k)) := by
  simp only [wmmseUserObj_def]
  linarith [optFilter_trace_optimal H F hσ hW U_k]

theorem optFilter_wmmseUserObj_eq_iff {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W (mseMatrix H F σ k U_k) =
      wmmseUserObj W (mseMatrix H F σ k (optFilter H F σ k)) ↔ U_k = optFilter H F σ k := by
  simp only [wmmseUserObj_def]
  rw [← optFilter_trace_eq_iff H F hσ hW U_k]
  constructor <;> intro h <;> linarith

end WmmseObjectiveAndWeights

section WmmseEquivalence

theorem neg_log_det_mseMatrix_optFilter_eq_userRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) :
    -Real.log ((mseMatrix H F σ k (optFilter H F σ k)).det).re = userRateNat H F σ k := by
  set J := interferenceNoiseCov H F σ k
  set C := H k * F k
  set M := (1 : Matrix (Fin 2) (Fin 2) ℂ) + Cᴴ * J⁻¹ * C
  have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef
    ((interferenceNoiseCov_posDef H F hσ).inv.posSemidef.conjTranspose_mul_mul_same C)
  have hdet_inv : (M⁻¹.det).re = ((M.det).re)⁻¹ := by
    simpa only [Matrix.one_mul, Matrix.det_one, RCLike.one_re, RCLike.re_eq_complex_re,
      one_div] using PaperLib.Matrix.PosDef.re_det_mul_inv_eq_div
      (Matrix.PosDef.one (n := Fin 2) (R := ℂ)) hM
  have hcomm : M.det = (1 + C * Cᴴ * J⁻¹).det := by
    simpa only [M, Matrix.mul_assoc] using Matrix.det_one_add_mul_comm (Cᴴ * J⁻¹) C
  rw [mseMatrix_optFilter_eq_woodbury_inv H F k hσ]
  change -Real.log ((M⁻¹.det).re) = userRateNat H F σ k
  rw [hdet_inv, Real.log_inv, neg_neg, hcomm, userRateNat_def]

theorem wmmseUserObj_le_userRateNat {K N_t : ℕ} (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W (mseMatrix H F σ k U_k) ≤ userRateNat H F σ k := by
  calc wmmseUserObj W (mseMatrix H F σ k U_k)
      ≤ wmmseUserObj W (mseMatrix H F σ k (optFilter H F σ k)) :=
        optFilter_wmmseUserObj_optimal H F hσ hW U_k
    _ ≤ -Real.log ((mseMatrix H F σ k (optFilter H F σ k)).det).re :=
        wmmseUserObj_le_neg_log_det hW (mseMatrix_posDef H F hσ _)
    _ = userRateNat H F σ k := neg_log_det_mseMatrix_optFilter_eq_userRateNat H F hσ

theorem wmmseUserObj_opt_eq_userRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) :
    wmmseUserObj (optWeight H F σ k (optFilter H F σ k))
      (mseMatrix H F σ k (optFilter H F σ k)) = userRateNat H F σ k := by
  rw [optWeight_def, wmmseUserObj_optWeight (mseMatrix_posDef H F hσ _),
    neg_log_det_mseMatrix_optFilter_eq_userRateNat H F hσ]

theorem wmmseUserObj_eq_userRateNat_iff {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} {k : Fin K}
    (hσ : 0 < σ k) {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W.PosDef)
    (U_k : Matrix (Fin 2) (Fin 2) ℂ) :
    wmmseUserObj W (mseMatrix H F σ k U_k) = userRateNat H F σ k ↔
      U_k = optFilter H F σ k ∧ W = optWeight H F σ k (optFilter H F σ k) := by
  constructor
  · intro heq
    have h1 := optFilter_wmmseUserObj_optimal H F hσ hW U_k
    have h2 := wmmseUserObj_le_neg_log_det hW (mseMatrix_posDef H F hσ (optFilter H F σ k))
    have h3 := neg_log_det_mseMatrix_optFilter_eq_userRateNat H F hσ
    refine ⟨(optFilter_wmmseUserObj_eq_iff H F hσ hW U_k).mp (by linarith), ?_⟩
    rw [optWeight_def]
    exact (wmmseUserObj_eq_neg_log_det_iff hW
      (mseMatrix_posDef H F hσ (optFilter H F σ k))).mp (by linarith)
  · rintro ⟨rfl, rfl⟩
    exact wmmseUserObj_opt_eq_userRateNat H F hσ

theorem wmmseSumRateObj_le_sumRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (U : Fin K → Matrix (Fin 2) (Fin 2) ℂ) {W : Fin K → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ k, (W k).PosDef) : wmmseSumRateObj H F σ U W ≤ sumRateNat H F σ := by
  rw [wmmseSumRateObj_def, sumRateNat_def]
  exact Finset.sum_le_sum fun k _ ↦ wmmseUserObj_le_userRateNat H F (hσ k) (hW k) (U k)

theorem wmmseSumRateObj_opt_eq_sumRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) :
    wmmseSumRateObj H F σ (optFilter H F σ)
      (fun k ↦ optWeight H F σ k (optFilter H F σ k)) = sumRateNat H F σ := by
  rw [wmmseSumRateObj_def, sumRateNat_def]
  exact Finset.sum_congr rfl fun k _ ↦ wmmseUserObj_opt_eq_userRateNat H F (hσ k)

theorem wmmseSumRateObj_eq_sumRateNat_iff {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (U : Fin K → Matrix (Fin 2) (Fin 2) ℂ) {W : Fin K → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ k, (W k).PosDef) :
    wmmseSumRateObj H F σ U W = sumRateNat H F σ ↔
      U = optFilter H F σ ∧ W = fun k ↦ optWeight H F σ k (optFilter H F σ k) := by
  constructor
  · intro heq
    rw [wmmseSumRateObj_def, sumRateNat_def] at heq
    have hall : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        wmmseUserObj (W k) (mseMatrix H F σ k (U k)) = userRateNat H F σ k :=
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦
        wmmseUserObj_le_userRateNat H F (hσ k) (hW k) (U k)).mp heq
    have hpair : ∀ k, U k = optFilter H F σ k ∧ W k = optWeight H F σ k (optFilter H F σ k) :=
      fun k ↦ (wmmseUserObj_eq_userRateNat_iff H F (hσ k) (hW k) (U k)).mp
        (hall k (Finset.mem_univ k))
    exact ⟨funext fun k ↦ (hpair k).1, funext fun k ↦ (hpair k).2⟩
  · rintro ⟨rfl, rfl⟩
    exact wmmseSumRateObj_opt_eq_sumRateNat H F hσ

theorem wmmseSumRateObj_div_log_two_le_sumRateBit {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (U : Fin K → Matrix (Fin 2) (Fin 2) ℂ) {W : Fin K → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ k, (W k).PosDef) :
    wmmseSumRateObj H F σ U W / Real.log 2 ≤ sumRateBit H F σ := by
  rw [sumRateBit_eq_sumRateNat_div_log_two]
  exact div_le_div_of_nonneg_right (wmmseSumRateObj_le_sumRateNat H F hσ U hW)
    (Real.log_pos one_lt_two).le

theorem wmmseSumRateObj_opt_div_log_two_eq_sumRateBit {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) :
    wmmseSumRateObj H F σ (optFilter H F σ)
      (fun k ↦ optWeight H F σ k (optFilter H F σ k)) / Real.log 2 = sumRateBit H F σ := by
  rw [wmmseSumRateObj_opt_eq_sumRateNat H F hσ, sumRateBit_eq_sumRateNat_div_log_two]

theorem sub_sumRateNat_le_wmmseMinObj {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (U : Fin K → Matrix (Fin 2) (Fin 2) ℂ) {W : Fin K → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ k, (W k).PosDef) :
    2 * (K : ℝ) - sumRateNat H F σ ≤ wmmseMinObj H F σ U W := by
  have h := wmmseSumRateObj_le_sumRateNat H F hσ U hW
  rw [wmmseSumRateObj_eq_sub_wmmseMinObj] at h
  linarith

theorem wmmseMinObj_opt_eq_sub_sumRateNat {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) :
    wmmseMinObj H F σ (optFilter H F σ)
      (fun k ↦ optWeight H F σ k (optFilter H F σ k)) = 2 * (K : ℝ) - sumRateNat H F σ := by
  have h := wmmseSumRateObj_opt_eq_sumRateNat H F hσ
  rw [wmmseSumRateObj_eq_sub_wmmseMinObj] at h
  linarith

theorem wmmseMinObj_eq_sub_sumRateNat_iff {K N_t : ℕ}
    (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) {σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (U : Fin K → Matrix (Fin 2) (Fin 2) ℂ) {W : Fin K → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ k, (W k).PosDef) :
    wmmseMinObj H F σ U W = 2 * (K : ℝ) - sumRateNat H F σ ↔
      U = optFilter H F σ ∧ W = fun k ↦ optWeight H F σ k (optFilter H F σ k) := by
  rw [← wmmseSumRateObj_eq_sumRateNat_iff H F hσ U hW, wmmseSumRateObj_eq_sub_wmmseMinObj]
  constructor <;> intro h <;> linarith

end WmmseEquivalence

end Papers.arxiv_2501_00909
