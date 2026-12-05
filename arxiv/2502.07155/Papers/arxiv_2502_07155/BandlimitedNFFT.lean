module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts,
   "Nonequispaced fast Fourier transforms for bandlimited functions", arXiv:2502.07155,
   https://arxiv.org/abs/2502.07155. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07155.ClassicalNFFT
public import Papers.arxiv_2502_07155.WindowFunctions

import Mathlib.Algebra.BigOperators.Pi

/-!
# Nonequispaced Fast Fourier Transform Procedure for Bandlimited Functions

This module formalizes the NFFT-like fast evaluation procedure for bandlimited functions on
$\mathbb{R}^d$, its discrete Fourier inversion and deconvolution foundations, and its sparse
matrix-vector factorization $\boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}}$ under
standard Lean axioms.

Given Fourier transform samples $\hat{f}(\boldsymbol{k})$ on the principal frequency cube
$\mathcal{I}_{\boldsymbol{M}}$ and a compactly supported spatial window function
$\varphi \in \Phi_{m,L}$ with regularized $\mathrm{sinc}$ kernel
$\psi(\boldsymbol{x}) = \mathrm{sinc}(L\pi\boldsymbol{x})\,\varphi(\boldsymbol{x})$, the algorithm
divides $\hat{f}(\boldsymbol{k})$ by the nonvanishing Fourier values $\hat{\psi}(\boldsymbol{k})$ on
$\mathcal{I}_{\boldsymbol{M}}$, applies an oversampled $d$-variate inverse discrete Fourier
transform of size $L \ge M$ to approximate the equispaced samples $f(\boldsymbol{\ell}/L)$ for
$\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}$, and evaluates localized regularized Shannon
sums over $\mathcal{J}_{\boldsymbol{L},m}(\boldsymbol{x}_j)$ containing at most $(2m+1)^d$ terms per
nonequispaced node $\boldsymbol{x}_j$.

## Main declarations

* `Papers.arxiv_2502_07155.truncSampleSeries`,
  `Papers.arxiv_2502_07155.continuous_truncSampleSeries`,
  `Papers.arxiv_2502_07155.truncSampleSeries_periodic`: truncated exponential sample series
  $\hat{\vartheta}(\boldsymbol{v}) = \sum_{\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}}
  f(\boldsymbol{\ell}/L)\,e^{-2\pi i \langle \boldsymbol{\ell}, \boldsymbol{v}\rangle / L}$, its
  continuity on $\mathbb{R}^d$, and its $L\mathbb{Z}^d$-periodicity.
* `Papers.arxiv_2502_07155.sum_freqIndexSet_exp_sub_eq_ite`,
  `Papers.arxiv_2502_07155.invDFT_truncSampleSeries_eq`: discrete Fourier character orthogonality
  on $\mathcal{I}_{\boldsymbol{L}}$ and exact inverse discrete Fourier recovery of the equispaced
  samples $f(\boldsymbol{\ell}/L)$ from $\hat{\vartheta}(\boldsymbol{k})$.
* `Papers.arxiv_2502_07155.le_of_oversampling_param`,
  `Papers.arxiv_2502_07155.pos_of_oversampling_param`: monotonicity $M \le L$ and positivity
  $0 < L$ for the oversampled grid size $L = M(1 + \lambda)$ with $\lambda \ge 0$.
* `Papers.arxiv_2502_07155.regSincFourier_intVec_re_pos`,
  `Papers.arxiv_2502_07155.regSincFourier_intVec_ne_zero`: strict positivity of the real part and
  nonvanishing of the deconvolution denominators $\hat{\psi}(\boldsymbol{k})$ for all
  $\boldsymbol{k} \in \mathcal{I}_{\boldsymbol{M}}$ when $\varphi \in \Phi_{m,L}$, $0 < L$, and
  $M \le L$.
* `Papers.arxiv_2502_07155.bandlimitedNFFTStep1`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTStep2`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTStep3`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTApprox`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTStep2_step1_eq`: the three-step NFFT-like procedure for
  bandlimited functions, its bridge to `nfftStep1` and `nfftStep2`, and exact sample recovery in the
  zero-aliasing regime.
* `Papers.arxiv_2502_07155.bandlimitedMatrixDpsi`,
  `Papers.arxiv_2502_07155.bandlimitedMatrixPsi`,
  `Papers.arxiv_2502_07155.card_filter_bandlimitedMatrixPsi_ne_zero_le`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTStep3_eq_sum_freqIndexSet`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTStep3_eq_sum_freqIndexSet_of_mem_closedCube`,
  `Papers.arxiv_2502_07155.bandlimitedMatrixPsiFDpsi_apply`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTApprox_eq_mulVec`,
  `Papers.arxiv_2502_07155.bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube`: the diagonal
  deconvolution matrix $\boldsymbol{D}_{\hat{\psi}}$, the $(2m+1)^d$-sparse interpolation matrix
  $\boldsymbol{\Psi}$, localized sum equivalence on both the half-open and closed truncated cubes,
  the entrywise exponential approximation kernel, and the exact matrix-vector factorization
  $\boldsymbol{f} = \boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}}\hat{\boldsymbol{f}}$.

## Source correspondence

* Section 4 (`\label{sec:fast_algorithm_FT}`, `doc.tex` lines 680--848):
  - Equation `(4.5)` (`\eqref{eq:def_thetahat}`, line 687) and lines 649--662:
    `truncSampleSeries`, `continuous_truncSampleSeries`, `truncSampleSeries_periodic`.
  - Lines 703--728 and Equation `(4.7)` (`\eqref{eq:def_theta}`, line 719):
    `sum_freqIndexSet_exp_sub_eq_ite`, `invDFT_truncSampleSeries_eq`,
    `regSincFourier_intVec_re_pos`, `regSincFourier_intVec_ne_zero`,
    `bandlimitedNFFTStep2_step1_eq`.
  - Lines 730--767 (`\eqref{eq:indexset_x_nonperiodic}`):
    `bandlimitedNFFTStep3_eq_sum_freqIndexSet`,
    `bandlimitedNFFTStep3_eq_sum_freqIndexSet_of_mem_closedCube`.
  - Algorithm 4.2 (`\label{alg:nfft_generalized}`, lines 770--815):
    `le_of_oversampling_param`, `pos_of_oversampling_param`, `bandlimitedNFFTStep1`,
    `bandlimitedNFFTStep2`, `bandlimitedNFFTStep3`, `bandlimitedNFFTApprox`,
    `bandlimitedNFFTStep2_step1_eq_sum_freqIndexSet_M`,
    `bandlimitedNFFTStep2_step1_eq_nfftStep2`.
  - Equations `(4.9)`--`(4.11)` (`\eqref{eq:matrix_Dpsi}`, `\eqref{eq:matrix_Psi}`,
    `\eqref{eq:function_eval}`, lines 818--847): `bandlimitedMatrixDpsi`,
    `bandlimitedMatrixDpsi_eq_nfftMatrixD`, `bandlimitedMatrixDpsi_apply_same_ne_zero`,
    `bandlimitedMatrixPsi`, `card_filter_bandlimitedMatrixPsi_ne_zero_le`,
    `bandlimitedNFFTApprox_eq_mulVec`, `bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube`.
* Section 5 (`\label{sec:comparisonNFFT}`, `doc.tex` lines 909--920 and 1002--1010):
  - Equation `(5.2)` (`\eqref{eq:approx_exp_nfft_like}`, lines 911--919):
    `bandlimitedMatrixPsiFDpsi_apply`.
  - Example 5.1 (`\label{ex:nfft_generalized}`, lines 1002--1008): closed truncated cube support via
    `bandlimitedNFFTStep3_eq_sum_freqIndexSet_of_mem_closedCube` and
    `bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2502_07155

/-! ### 1. Truncated Sample Series and Exact Discrete Fourier Inversion -/

/-- Truncated exponential sample series
$\hat{\vartheta}(\boldsymbol{v}) = \sum_{\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}}
f(\boldsymbol{\ell}/L)\,e^{-2\pi i \langle \boldsymbol{\ell}, \boldsymbol{v}\rangle / L}$
associated with equispaced grid evaluations of `f`. -/
def truncSampleSeries {d : ℕ} (L : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ ℓ ∈ freqIndexSet d L,
    f (gridPoint L ℓ) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ))

/-- Unfolds `truncSampleSeries` into its finite exponential sum over `freqIndexSet d L`. -/
theorem truncSampleSeries_def {d : ℕ} (L : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    truncSampleSeries L f v =
      ∑ ℓ ∈ freqIndexSet d L,
        f (gridPoint L ℓ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ)) := by
  rfl

/-- `truncSampleSeries L f` is continuous on `EuclideanSpace ℝ (Fin d)` for any function `f`. -/
@[fun_prop]
theorem continuous_truncSampleSeries {d : ℕ} (L : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    Continuous (truncSampleSeries L f) := by
  unfold truncSampleSeries
  have hterm : ∀ ℓ : Fin d → ℤ,
      Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        f (gridPoint L ℓ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ)) := fun ℓ ↦ by
    have hinner : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ (⟪intVec ℓ, v⟫_ℝ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    exact continuous_const.mul
      (Complex.continuous_exp.comp ((continuous_const.mul hinner).div_const _))
  fun_prop

/-- For `0 < L`, the truncated sample series `truncSampleSeries L f` is periodic with respect to
the scaled integer lattice $L\mathbb{Z}^d$. -/
theorem truncSampleSeries_periodic {d : ℕ} {L : ℕ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (v : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    truncSampleSeries L f (v + (L : ℝ) • intVec z) = truncSampleSeries L f v := by
  rw [truncSampleSeries_def, truncSampleSeries_def]
  have hLc : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hL).ne'
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1
  have hinner : ⟪intVec ℓ, v + (L : ℝ) • intVec z⟫_ℝ =
      ⟪intVec ℓ, v⟫_ℝ + (L : ℝ) * ((∑ i : Fin d, ℓ i * z i : ℤ) : ℝ) := by
    rw [inner_add_right, real_inner_smul_right, inner_intVec_apply]
    push_cast
    simp
  have hexp_split :
      -2 * Real.pi * Complex.I * (⟪intVec ℓ, v + (L : ℝ) • intVec z⟫_ℝ : ℂ) / (L : ℝ) =
        -2 * Real.pi * Complex.I * (⟪intVec ℓ, v⟫_ℝ : ℂ) / (L : ℝ) +
          ((-(∑ i : Fin d, ℓ i * z i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hinner]
    have hcast : ((⟪intVec ℓ, v⟫_ℝ + (L : ℝ) * ((∑ i : Fin d, ℓ i * z i : ℤ) : ℝ) : ℝ) : ℂ) =
        (⟪intVec ℓ, v⟫_ℝ : ℂ) + ((L : ℝ) : ℂ) * ((∑ i : Fin d, ℓ i * z i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Int.cast_neg]
    field_simp [hLc]
    ring
  rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_Ico_zpow_mul_sub_one {a : ℤ} {L : ℕ} (r : ℂ) (hr0 : r ≠ 0) :
    (∑ k ∈ Finset.Ico a (a + (L : ℤ)), r ^ k) * (r - 1) = r ^ a * (r ^ L - 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + (n : ℤ)) (Finset.Ico a (a + (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : a + (n : ℤ) ∉ Finset.Ico a (a + (n : ℤ)) := by simp
    rw [hsplit, Finset.sum_insert hnot, add_mul, ih]
    have hpow : r ^ (a + (n : ℤ)) = r ^ a * r ^ n := by
      rw [zpow_add₀ hr0, zpow_natCast]
    rw [hpow, pow_succ]
    ring

private lemma sum_freqWindow1D_cexp_eq_ite {L : ℕ} (hL : 0 < L) {m m' : ℤ}
    (hm : -(L : ℝ) / 2 ≤ (m : ℝ) ∧ (m : ℝ) < (L : ℝ) / 2)
    (hm' : -(L : ℝ) / 2 ≤ (m' : ℝ) ∧ (m' : ℝ) < (L : ℝ) / 2) :
    (∑ k ∈ Finset.Ico (-((L : ℤ) / 2)) (((L + 1 : ℕ) : ℤ) / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((m : ℝ) - (m' : ℝ)) / (L : ℝ)))) =
      if m = m' then (L : ℂ) else 0 := by
  set a : ℤ := -((L : ℤ) / 2)
  have htop : (((L + 1 : ℕ) : ℤ) / 2) = a + (L : ℤ) := by simp only [a]; omega
  rw [htop]
  split_ifs with hmeq
  · subst hmeq
    have hcard : (Finset.Ico a (a + (L : ℤ))).card = L := by rw [Int.card_Ico]; omega
    simp [hcard]
  · let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) - (m' : ℝ)) / (L : ℝ)))
    have hr0 : r ≠ 0 := Complex.exp_ne_zero _
    have hterm : ∀ k : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((m : ℝ) - (m' : ℝ)) / (L : ℝ))) =
          r ^ k := fun k ↦ by
      simp only [r, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hrL : r ^ L = 1 := by
      simp only [r, ← Complex.exp_nat_mul]
      have hLn : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have harg :
          (L : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
              ((((m : ℝ) : ℂ) - ((m' : ℝ) : ℂ)) / ((L : ℝ) : ℂ))) =
            ((m - m' : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Complex.ofReal_intCast, Complex.ofReal_intCast, Complex.ofReal_natCast, Int.cast_sub]
        field_simp [hLn]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hr1 : r ≠ 1 := by
      intro hr_eq
      rw [Complex.exp_eq_one_iff] at hr_eq
      obtain ⟨n, hn⟩ := hr_eq
      have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hpi0 : (2 * (Real.pi : ℂ)) * Complex.I ≠ 0 := mul_ne_zero hpi_ne Complex.I_ne_zero
      have hdiv : (((m : ℝ) - (m' : ℝ)) / (L : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi0
        calc
          (2 * (Real.pi : ℂ)) * Complex.I * (((m : ℝ) - (m' : ℝ)) / (L : ℝ) : ℂ)
            = 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) - (m' : ℝ)) / (L : ℝ) : ℂ) := by ring
          _ = ↑n * (2 * (Real.pi : ℂ) * Complex.I) := by simpa using hn
          _ = (2 * (Real.pi : ℂ)) * Complex.I * ↑n := by ring
      have hreal : ((m : ℝ) - (m' : ℝ)) / (L : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hm_sub_lt : (m : ℝ) - (m' : ℝ) < (L : ℝ) := by linarith [hm.2, hm'.1]
      have hm_sub_gt : -(L : ℝ) < (m : ℝ) - (m' : ℝ) := by linarith [hm.1, hm'.2]
      have hn_lt : (n : ℝ) < 1 := by
        rw [← hreal, div_lt_one hLpos]
        exact hm_sub_lt
      have hn_gt : (-1 : ℝ) < (n : ℝ) := by
        rw [← hreal, lt_div_iff₀ hLpos]
        linarith
      have hn0 : n = 0 := by
        have h1 : n < 1 := by exact_mod_cast hn_lt
        have h2 : -1 < n := by exact_mod_cast hn_gt
        omega
      have hsub0 : (m : ℝ) - (m' : ℝ) = 0 := by
        rw [hn0, Int.cast_zero, div_eq_zero_iff] at hreal
        exact hreal.resolve_right hLpos.ne'
      have hmeq' : (m : ℝ) = (m' : ℝ) := sub_eq_zero.mp hsub0
      exact hmeq (by exact_mod_cast hmeq')
    have hmul := sum_Ico_zpow_mul_sub_one (a := a) (L := L) r hr0
    rw [hrL, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

/-- **Discrete Fourier character orthogonality on `freqIndexSet d L`**: for `0 < L` and grid
multi-indices `ℓ, ℓ' ∈ freqIndexSet d L`, summing $\exp(2\pi i \langle \boldsymbol{k},
(\boldsymbol{\ell} - \boldsymbol{\ell}') / L \rangle)$ over $\boldsymbol{k} \in
\mathcal{I}_{\boldsymbol{L}}$ yields $|\mathcal{I}_{\boldsymbol{L}}|$ when `ℓ = ℓ'` and `0`
otherwise. -/
theorem sum_freqIndexSet_exp_sub_eq_ite {d L : ℕ} (hL : 0 < L) {ℓ ℓ' : Fin d → ℤ}
    (hℓ : ℓ ∈ freqIndexSet d L) (hℓ' : ℓ' ∈ freqIndexSet d L) :
    (∑ k ∈ freqIndexSet d L,
        Complex.exp (2 * Real.pi * Complex.I *
          (⟪intVec k, gridPoint L ℓ - gridPoint L ℓ'⟫_ℝ : ℂ))) =
      if ℓ = ℓ' then ((freqIndexSet d L).card : ℂ) else 0 := by
  have hprod_term : ∀ k : Fin d → ℤ,
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪intVec k, gridPoint L ℓ - gridPoint L ℓ'⟫_ℝ : ℂ)) =
        ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          ((k i : ℝ) * ((ℓ i : ℝ) - (ℓ' i : ℝ)) / (L : ℝ))) := fun k ↦ by
    rw [← Complex.exp_sum, inner_intVec_apply, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, gridPoint_apply]
    push_cast
    ring
  simp_rw [hprod_term]
  have hpi :
      (∑ k ∈ freqIndexSet d L,
          ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
            ((k i : ℝ) * ((ℓ i : ℝ) - (ℓ' i : ℝ)) / (L : ℝ)))) =
        ∏ i : Fin d,
          ∑ k_i ∈ Finset.Ico (-((L : ℤ) / 2)) (((L + 1 : ℕ) : ℤ) / 2),
            Complex.exp (2 * Real.pi * Complex.I *
              ((k_i : ℝ) * ((ℓ i : ℝ) - (ℓ' i : ℝ)) / (L : ℝ))) := by
    rw [freqIndexSet_def]
    exact (Finset.prod_univ_sum (fun _ : Fin d ↦
      Finset.Ico (-((L : ℤ) / 2)) (((L + 1 : ℕ) : ℤ) / 2))
      (fun i k_i ↦ Complex.exp (2 * Real.pi * Complex.I *
        ((k_i : ℝ) * ((ℓ i : ℝ) - (ℓ' i : ℝ)) / (L : ℝ))))).symm
  rw [hpi]
  have h1D : ∀ i : Fin d,
      (∑ k_i ∈ Finset.Ico (-((L : ℤ) / 2)) (((L + 1 : ℕ) : ℤ) / 2),
          Complex.exp (2 * Real.pi * Complex.I *
            ((k_i : ℝ) * ((ℓ i : ℝ) - (ℓ' i : ℝ)) / (L : ℝ)))) =
        if ℓ i = ℓ' i then (L : ℂ) else 0 := fun i ↦
    sum_freqWindow1D_cexp_eq_ite hL (mem_freqIndexSet_iff.mp hℓ i) (mem_freqIndexSet_iff.mp hℓ' i)
  simp_rw [h1D]
  split_ifs with heq
  · subst heq
    simp [card_freqIndexSet]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Exact inverse discrete Fourier sample recovery**: for `0 < L` and every
`ℓ ∈ freqIndexSet d L`, applying the normalized inverse discrete Fourier transform on
`freqIndexSet d L` to `truncSampleSeries L f` recovers the exact grid sample `f (gridPoint L ℓ)`. -/
theorem invDFT_truncSampleSeries_eq {d L : ℕ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) {ℓ : Fin d → ℤ} (hℓ : ℓ ∈ freqIndexSet d L) :
    ((freqIndexSet d L).card : ℂ)⁻¹ *
      (∑ k ∈ freqIndexSet d L,
        truncSampleSeries L f (intVec k) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ))) =
      f (gridPoint L ℓ) := by
  simp_rw [truncSampleSeries_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hexp_combine : ∀ (ℓ' k : Fin d → ℤ),
      (f (gridPoint L ℓ') *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ', intVec k⟫_ℝ : ℂ) / (L : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) =
      f (gridPoint L ℓ') *
        Complex.exp (2 * Real.pi * Complex.I *
          (⟪intVec k, gridPoint L ℓ - gridPoint L ℓ'⟫_ℝ : ℂ)) := fun ℓ' k ↦ by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have hinner_eq :
        -(⟪intVec ℓ', intVec k⟫_ℝ / (L : ℝ)) + ⟪intVec k, gridPoint L ℓ⟫_ℝ =
          ⟪intVec k, gridPoint L ℓ - gridPoint L ℓ'⟫_ℝ := by
      rw [inner_intVec_apply, inner_intVec_apply, inner_intVec_apply,
        Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply, gridPoint_apply, intVec_apply]
      ring
    calc
      -2 * (Real.pi : ℂ) * Complex.I * (⟪intVec ℓ', intVec k⟫_ℝ : ℂ) / ((L : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I *
            (-((⟪intVec ℓ', intVec k⟫_ℝ : ℂ) / ((L : ℝ) : ℂ)) +
              (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            ((-(⟪intVec ℓ', intVec k⟫_ℝ / (L : ℝ)) + ⟪intVec k, gridPoint L ℓ⟫_ℝ : ℝ) : ℂ) := by
          push_cast; rfl
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (⟪intVec k, gridPoint L ℓ - gridPoint L ℓ'⟫_ℝ : ℂ) := by rw [hinner_eq]
  have hsum_inner : ∀ ℓ' ∈ freqIndexSet d L,
      (∑ k ∈ freqIndexSet d L,
        (f (gridPoint L ℓ') *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec ℓ', intVec k⟫_ℝ : ℂ) / (L : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ))) =
      if ℓ = ℓ' then f (gridPoint L ℓ') * ((freqIndexSet d L).card : ℂ) else 0 := by
    intro ℓ' hℓ'
    simp_rw [hexp_combine ℓ', ← Finset.mul_sum]
    rw [sum_freqIndexSet_exp_sub_eq_ite hL hℓ hℓ']
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hsum_inner]
  simp only [Finset.sum_ite_eq, hℓ, ↓reduceIte]
  have hcard_ne : ((freqIndexSet d L).card : ℂ) ≠ 0 := by
    rw [card_freqIndexSet]
    exact_mod_cast pow_ne_zero d hL.ne'
  rw [← mul_assoc, mul_comm (((freqIndexSet d L).card : ℂ)⁻¹), mul_assoc,
    inv_mul_cancel₀ hcard_ne, mul_one]

/-! ### 2. Oversampling Parameter Relations -/

/-- When the oversampled grid size satisfies $L = M(1 + \lambda)$ with oversampling parameter
$\lambda \ge 0$, we have `M ≤ L`. -/
theorem le_of_oversampling_param {M L : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hL : (L : ℝ) = (M : ℝ) * (1 + lam)) : M ≤ L := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hle : (M : ℝ) ≤ (L : ℝ) := by nlinarith
  exact Nat.cast_le.mp hle

/-- When $0 < M$ and $L = M(1 + \lambda)$ with $\lambda \ge 0$, the oversampled grid size `L` is
strictly positive. -/
theorem pos_of_oversampling_param {M L : ℕ} {lam : ℝ} (hM : 0 < M) (hlam : 0 ≤ lam)
    (hL : (L : ℝ) = (M : ℝ) * (1 + lam)) : 0 < L :=
  hM.trans_le (le_of_oversampling_param hlam hL)

/-! ### 3. NFFT-Like Procedure for Bandlimited Functions -/

/-- **Positivity of deconvolution denominators**: for every window function $\varphi \in \Phi_{m,L}$
with $0 < L$, $M \le L$, and $\boldsymbol{k} \in \mathcal{I}_{\boldsymbol{M}}$, the real part of
$\hat{\psi}(\boldsymbol{k})$ is strictly positive. -/
theorem regSincFourier_intVec_re_pos {d m M L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) (hML : M ≤ L) {k : Fin d → ℤ} (hk : k ∈ freqIndexSet d M) :
    0 < (regSincFourier L φ (intVec k)).re := by
  have hkL : intVec k ∈ closedCube d ((L : ℝ) / 2) :=
    intVec_mem_closedCube_of_mem_freqIndexSet (freqIndexSet_mono hML hk)
  refine regSincFourier_re_pos hφ hL fun i ↦ ?_
  obtain ⟨hlo, hhi⟩ := mem_closedCube_iff.mp hkL i
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- **Nonvanishing deconvolution denominator guarantee**: for every window function
$\varphi \in \Phi_{m,L}$ with $0 < L$, $M \le L$, and $\boldsymbol{k} \in
\mathcal{I}_{\boldsymbol{M}}$, the Fourier transform value $\hat{\psi}(\boldsymbol{k})$ is
nonzero. -/
theorem regSincFourier_intVec_ne_zero {d m M L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) (hML : M ≤ L) {k : Fin d → ℤ} (hk : k ∈ freqIndexSet d M) :
    regSincFourier L φ (intVec k) ≠ 0 := by
  have hkL : intVec k ∈ closedCube d ((L : ℝ) / 2) :=
    intVec_mem_closedCube_of_mem_freqIndexSet (freqIndexSet_mono hML hk)
  refine regSincFourier_ne_zero hφ hL fun i ↦ ?_
  obtain ⟨hlo, hhi⟩ := mem_closedCube_iff.mp hkL i
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Deconvolution step of the NFFT-like procedure for bandlimited functions, setting
$\hat{\vartheta}(\boldsymbol{k}) = \hat{f}(\boldsymbol{k}) / \hat{\psi}(\boldsymbol{k})$ on
$\mathcal{I}_{\boldsymbol{M}}$ and zero-padding outside $\mathcal{I}_{\boldsymbol{M}}$. -/
def bandlimitedNFFTStep1 {d : ℕ} (M L : ℕ) (φ : ℝ → ℝ) (fhat : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) : ℂ :=
  if k ∈ freqIndexSet d M then fhat k / regSincFourier L φ (intVec k) else 0

/-- Unfolds `bandlimitedNFFTStep1`. -/
theorem bandlimitedNFFTStep1_def {d : ℕ} (M L : ℕ) (φ : ℝ → ℝ) (fhat : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    bandlimitedNFFTStep1 M L φ fhat k =
      if k ∈ freqIndexSet d M then fhat k / regSincFourier L φ (intVec k) else 0 := by
  rfl

/-- On `freqIndexSet d M`, `bandlimitedNFFTStep1` divides `fhat k` by
`regSincFourier L φ (intVec k)`. -/
@[simp, grind =]
theorem bandlimitedNFFTStep1_of_mem {d M L : ℕ} (φ : ℝ → ℝ) (fhat : (Fin d → ℤ) → ℂ)
    {k : Fin d → ℤ} (hk : k ∈ freqIndexSet d M) :
    bandlimitedNFFTStep1 M L φ fhat k = fhat k / regSincFourier L φ (intVec k) := by
  simp [bandlimitedNFFTStep1, hk]

/-- Outside `freqIndexSet d M`, `bandlimitedNFFTStep1` vanishes. -/
@[simp, grind =]
theorem bandlimitedNFFTStep1_of_notMem {d M L : ℕ} (φ : ℝ → ℝ) (fhat : (Fin d → ℤ) → ℂ)
    {k : Fin d → ℤ} (hk : k ∉ freqIndexSet d M) :
    bandlimitedNFFTStep1 M L φ fhat k = 0 := by
  simp [bandlimitedNFFTStep1, hk]

/-- `bandlimitedNFFTStep1` coincides with `nfftStep1` instantiated at the regularized
$\mathrm{sinc}$ Fourier weights `k ↦ regSincFourier L φ (intVec k)`. -/
theorem bandlimitedNFFTStep1_eq_nfftStep1 {d M L : ℕ} (φ : ℝ → ℝ) (fhat : (Fin d → ℤ) → ℂ) :
    bandlimitedNFFTStep1 M L φ fhat =
      nfftStep1 M (fun k ↦ regSincFourier L φ (intVec k)) fhat := by
  ext k
  rw [bandlimitedNFFTStep1_def, nfftStep1_def]

/-- Inverse discrete Fourier transform step of the NFFT-like procedure for bandlimited functions,
computing $\vartheta_{\boldsymbol{\ell}} = |\mathcal{I}_{\boldsymbol{L}}|^{-1}
\sum_{\boldsymbol{k} \in \mathcal{I}_{\boldsymbol{L}}} \hat{\vartheta}(\boldsymbol{k})\,
e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{\ell}/L\rangle}$. -/
def bandlimitedNFFTStep2 {d : ℕ} (L : ℕ) (thetahat : (Fin d → ℤ) → ℂ) (ℓ : Fin d → ℤ) : ℂ :=
  ((freqIndexSet d L).card : ℂ)⁻¹ *
    ∑ k ∈ freqIndexSet d L,
      thetahat k * Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ))

/-- Unfolds `bandlimitedNFFTStep2`. -/
theorem bandlimitedNFFTStep2_def {d : ℕ} (L : ℕ) (thetahat : (Fin d → ℤ) → ℂ)
    (ℓ : Fin d → ℤ) :
    bandlimitedNFFTStep2 L thetahat ℓ =
      ((freqIndexSet d L).card : ℂ)⁻¹ *
        ∑ k ∈ freqIndexSet d L,
          thetahat k *
            Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) := by
  rfl

/-- When `M ≤ L`, the zero-padded inverse discrete Fourier sum in `bandlimitedNFFTStep2` reduces to
summing `(fhat k / regSincFourier L φ (intVec k)) * exp(...)` over `freqIndexSet d M`. -/
theorem bandlimitedNFFTStep2_step1_eq_sum_freqIndexSet_M {d M L : ℕ} (hML : M ≤ L) (φ : ℝ → ℝ)
    (fhat : (Fin d → ℤ) → ℂ) (ℓ : Fin d → ℤ) :
    bandlimitedNFFTStep2 L (bandlimitedNFFTStep1 M L φ fhat) ℓ =
      ((freqIndexSet d L).card : ℂ)⁻¹ *
        ∑ k ∈ freqIndexSet d M,
          (fhat k / regSincFourier L φ (intVec k)) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) := by
  rw [bandlimitedNFFTStep2_def]
  congr 1
  rw [← Finset.sum_subset (freqIndexSet_mono hML) fun k _ hk ↦ by simp [hk]]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

/-- When `M ≤ L`, composing `bandlimitedNFFTStep1` and `bandlimitedNFFTStep2` coincides with
composing `nfftStep1` and `nfftStep2` with Fourier weights `k ↦ regSincFourier L φ (intVec k)`. -/
theorem bandlimitedNFFTStep2_step1_eq_nfftStep2 {d M L : ℕ} (hML : M ≤ L) (φ : ℝ → ℝ)
    (fhat : (Fin d → ℤ) → ℂ) :
    bandlimitedNFFTStep2 L (bandlimitedNFFTStep1 M L φ fhat) =
      nfftStep2 L M (nfftStep1 M (fun k ↦ regSincFourier L φ (intVec k)) fhat) := by
  ext ℓ
  rw [bandlimitedNFFTStep1_eq_nfftStep1, nfftStep2_eq_sum_freqIndexSet_oversampled hML,
    bandlimitedNFFTStep2_def]

/-- Short localized regularized-sinc summation step of the NFFT-like procedure for bandlimited
functions, computing
$f_j = \sum_{\boldsymbol{\ell} \in \mathcal{J}_{\boldsymbol{L},m}(\boldsymbol{x}_j)}
\vartheta_{\boldsymbol{\ell}}\,\psi(\boldsymbol{x}_j - \boldsymbol{\ell}/L)$. -/
def bandlimitedNFFTStep3 {d N : ℕ} (L m : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (theta : (Fin d → ℤ) → ℂ) (j : Fin N) : ℂ :=
  ∑ ℓ ∈ nonperiodicIndexSet L m (x j),
    theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ)

/-- Unfolds `bandlimitedNFFTStep3`. -/
theorem bandlimitedNFFTStep3_def {d N : ℕ} (L m : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (theta : (Fin d → ℤ) → ℂ) (j : Fin N) :
    bandlimitedNFFTStep3 L m φ x theta j =
      ∑ ℓ ∈ nonperiodicIndexSet L m (x j),
        theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ) := by
  rfl

/-- Full three-step output vector $\boldsymbol{f} = (f_j)_{j=1}^N$ of the NFFT-like procedure for
bandlimited functions with oversampled grid size `L`, bandwidth `M`, and window parameter `m`. -/
def bandlimitedNFFTApprox {d N : ℕ} (L M m : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (fhat : (Fin d → ℤ) → ℂ) : Fin N → ℂ :=
  bandlimitedNFFTStep3 L m φ x (bandlimitedNFFTStep2 L (bandlimitedNFFTStep1 M L φ fhat))

/-- Unfolds `bandlimitedNFFTApprox` into the composition of its three steps. -/
theorem bandlimitedNFFTApprox_def {d N : ℕ} (L M m : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (fhat : (Fin d → ℤ) → ℂ) :
    bandlimitedNFFTApprox L M m φ x fhat =
      bandlimitedNFFTStep3 L m φ x (bandlimitedNFFTStep2 L (bandlimitedNFFTStep1 M L φ fhat)) := by
  rfl

/-- **Exact zero-aliasing deconvolution recovery**: if `0 < L`, `M ≤ L`, `φ ∈ Φ_{m,L}`, the input
coefficients satisfy $\hat{f}(\boldsymbol{k}) = \hat{\vartheta}(\boldsymbol{k})\,
\hat{\psi}(\boldsymbol{k})$ on $\mathcal{I}_{\boldsymbol{M}}$, and $\hat{\vartheta}(\boldsymbol{k})
= 0$ on $\mathcal{I}_{\boldsymbol{L}} \setminus \mathcal{I}_{\boldsymbol{M}}$, then the second step
recovers the exact equispaced samples $f(\boldsymbol{\ell}/L)$ for all
$\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}$. -/
theorem bandlimitedNFFTStep2_step1_eq {d m M L : ℕ} (hL : 0 < L) (hML : M ≤ L)
    {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (fhat : (Fin d → ℤ) → ℂ)
    (hfhat : ∀ k ∈ freqIndexSet d M,
      fhat k = truncSampleSeries L f (intVec k) * regSincFourier L φ (intVec k))
    (hzero : ∀ k ∈ freqIndexSet d L \ freqIndexSet d M,
      truncSampleSeries L f (intVec k) = 0)
    {ℓ : Fin d → ℤ} (hℓ : ℓ ∈ freqIndexSet d L) :
    bandlimitedNFFTStep2 L (bandlimitedNFFTStep1 M L φ fhat) ℓ = f (gridPoint L ℓ) := by
  have hstep1 : ∀ k ∈ freqIndexSet d L,
      bandlimitedNFFTStep1 M L φ fhat k = truncSampleSeries L f (intVec k) := by
    intro k hkL
    by_cases hkM : k ∈ freqIndexSet d M
    · rw [bandlimitedNFFTStep1_of_mem φ fhat hkM, hfhat k hkM,
        mul_div_cancel_right₀ _ (regSincFourier_intVec_ne_zero hφ hL hML hkM)]
    · rw [bandlimitedNFFTStep1_of_notMem φ fhat hkM,
        hzero k (Finset.mem_sdiff.mpr ⟨hkL, hkM⟩)]
  rw [bandlimitedNFFTStep2_def]
  have hsum :
      (∑ k ∈ freqIndexSet d L,
        bandlimitedNFFTStep1 M L φ fhat k *
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ))) =
      ∑ k ∈ freqIndexSet d L,
        truncSampleSeries L f (intVec k) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hstep1 k hk]
  rw [hsum]
  exact invDFT_truncSampleSeries_eq hL f hℓ

/-! ### 4. Sparse Matrix Factorization -/

/-- Diagonal deconvolution matrix $\boldsymbol{D}_{\hat{\psi}} \in
\mathbb{C}^{|\mathcal{I}_{\boldsymbol{M}}| \times |\mathcal{I}_{\boldsymbol{M}}|}$ with diagonal
entries $(|\mathcal{I}_{\boldsymbol{L}}| \cdot \hat{\psi}(\boldsymbol{k}))^{-1}$. -/
def bandlimitedMatrixDpsi (d L M : ℕ) (φ : ℝ → ℝ) :
    Matrix (freqIndexSet d M) (freqIndexSet d M) ℂ :=
  Matrix.diagonal fun k ↦ (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1))⁻¹

/-- Unfolds `bandlimitedMatrixDpsi`. -/
theorem bandlimitedMatrixDpsi_def (d L M : ℕ) (φ : ℝ → ℝ) :
    bandlimitedMatrixDpsi d L M φ =
      Matrix.diagonal fun k ↦
        (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1))⁻¹ := by
  rfl

/-- Diagonal entry evaluation for `bandlimitedMatrixDpsi`. -/
@[simp, grind =]
theorem bandlimitedMatrixDpsi_apply_same {d L M : ℕ} (φ : ℝ → ℝ) (k : freqIndexSet d M) :
    bandlimitedMatrixDpsi d L M φ k k =
      (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1))⁻¹ := by
  simp [bandlimitedMatrixDpsi]

/-- `bandlimitedMatrixDpsi` coincides with `nfftMatrixD` instantiated at the regularized
$\mathrm{sinc}$ Fourier weights `k ↦ regSincFourier L φ (intVec k)`. -/
theorem bandlimitedMatrixDpsi_eq_nfftMatrixD (d L M : ℕ) (φ : ℝ → ℝ) :
    bandlimitedMatrixDpsi d L M φ =
      nfftMatrixD d L M (fun k ↦ regSincFourier L φ (intVec k)) := by
  rw [bandlimitedMatrixDpsi_def, nfftMatrixD_def]

/-- Every diagonal entry of `bandlimitedMatrixDpsi` is nonzero when $\varphi \in \Phi_{m,L}$,
`0 < L`, and `M ≤ L`. -/
theorem bandlimitedMatrixDpsi_apply_same_ne_zero {d m L M : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (hML : M ≤ L) (k : freqIndexSet d M) :
    bandlimitedMatrixDpsi d L M φ k k ≠ 0 := by
  rw [bandlimitedMatrixDpsi_apply_same]
  refine inv_ne_zero (mul_ne_zero ?_ (regSincFourier_intVec_ne_zero hφ hL hML k.2))
  rw [card_freqIndexSet]
  exact_mod_cast pow_ne_zero d hL.ne'

/-- Non-periodic regularized-sinc interpolation matrix
$\boldsymbol{\Psi} \in \mathbb{R}^{N \times |\mathcal{I}_{\boldsymbol{L}}|}$ with entries
$\psi(\boldsymbol{x}_j - \boldsymbol{\ell}/L)$. -/
def bandlimitedMatrixPsi {d N : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (freqIndexSet d L) ℝ :=
  Matrix.of fun j ℓ ↦ regSinc L φ (x j - gridPoint L ℓ.1)

/-- Unfolds `bandlimitedMatrixPsi`. -/
theorem bandlimitedMatrixPsi_def {d N : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    bandlimitedMatrixPsi L φ x =
      Matrix.of fun j ℓ ↦ regSinc L φ (x j - gridPoint L ℓ.1) := by
  rfl

/-- Entry evaluation of `bandlimitedMatrixPsi`. -/
@[simp, grind =]
theorem bandlimitedMatrixPsi_apply {d N : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (ℓ : freqIndexSet d L) :
    bandlimitedMatrixPsi L φ x j ℓ = regSinc L φ (x j - gridPoint L ℓ.1) := by
  rfl

private lemma regSinc_sub_gridPoint_eq_zero_of_notMem_nonperiodicIndexSet {d m L : ℕ}
    {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    {y : EuclideanSpace ℝ (Fin d)} {ℓ : Fin d → ℤ} (hnot : ℓ ∉ nonperiodicIndexSet L m y) :
    regSinc L φ (y - gridPoint L ℓ) = 0 := by
  rw [mem_nonperiodicIndexSet_iff] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine regSinc_eq_zero_of_abs_gt hφ (i := i) ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, gridPoint_apply]
  rw [div_lt_iff₀ hLpos]
  by_cases hlow : -(m : ℝ) + (L : ℝ) * y i ≤ (ℓ i : ℝ)
  · have hhigh : (m : ℝ) + (L : ℝ) * y i < (ℓ i : ℝ) := hi hlow
    have hdiff : (y i - (ℓ i : ℝ) / (L : ℝ)) * (L : ℝ) = (L : ℝ) * y i - (ℓ i : ℝ) := by
      field_simp [hLpos.ne']
    have hneg : y i - (ℓ i : ℝ) / (L : ℝ) < 0 := by
      nlinarith [div_lt_div_of_pos_right hhigh hLpos]
    rw [abs_of_neg hneg]
    linarith
  · push Not at hlow
    have hdiff : (y i - (ℓ i : ℝ) / (L : ℝ)) * (L : ℝ) = (L : ℝ) * y i - (ℓ i : ℝ) := by
      field_simp [hLpos.ne']
    have hpos : 0 < y i - (ℓ i : ℝ) / (L : ℝ) := by
      nlinarith [div_lt_div_of_pos_right hlow hLpos]
    rw [abs_of_pos hpos]
    linarith

/-- **Row sparsity of $\boldsymbol{\Psi}$**: for $\varphi \in \Phi_{m,L}$ and $0 < L$, each row of
`bandlimitedMatrixPsi L φ x` contains at most `(2 * m + 1) ^ d` nonzero entries. -/
theorem card_filter_bandlimitedMatrixPsi_ne_zero_le {d N m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    (Finset.univ.filter fun ℓ : freqIndexSet d L ↦ bandlimitedMatrixPsi L φ x j ℓ ≠ 0).card ≤
      (2 * m + 1) ^ d := by
  let s := Finset.univ.filter fun ℓ : freqIndexSet d L ↦ bandlimitedMatrixPsi L φ x j ℓ ≠ 0
  have hsub : s.image Subtype.val ⊆ nonperiodicIndexSet L m (x j) := by
    intro ℓ hℓ
    obtain ⟨ℓs, hℓs, rfl⟩ := Finset.mem_image.mp hℓ
    by_contra hnot
    exact (Finset.mem_filter.mp hℓs).2
      (regSinc_sub_gridPoint_eq_zero_of_notMem_nonperiodicIndexSet hφ hL hnot)
  exact (Finset.card_image_of_injective s Subtype.val_injective).symm.le.trans
    ((Finset.card_le_card hsub).trans (card_nonperiodicIndexSet_le (x j)))

/-- **Localized sum equivalence on the half-open truncated cube**: when
`x j ∈ halfOpenCube d (1 / 2 - m / L)`, $\varphi \in \Phi_{m,L}$, and `0 < L`, summing over the
short index set `nonperiodicIndexSet L m (x j)` agrees with summing over `freqIndexSet d L`. -/
theorem bandlimitedNFFTStep3_eq_sum_freqIndexSet {d N m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (theta : (Fin d → ℤ) → ℂ) {j : Fin N}
    (hx : x j ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    bandlimitedNFFTStep3 L m φ x theta j =
      ∑ ℓ ∈ freqIndexSet d L, theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ) := by
  rw [bandlimitedNFFTStep3_def]
  refine Finset.sum_subset (nonperiodicIndexSet_subset_freqIndexSet hL hx) fun ℓ _ hnot ↦ ?_
  rw [regSinc_sub_gridPoint_eq_zero_of_notMem_nonperiodicIndexSet hφ hL hnot]
  simp

/-- **Localized sum equivalence on the closed truncated cube**: when
`x j ∈ closedCube d (1 / 2 - m / L)`, $\varphi \in \Phi_{m,L}$, and `0 < L`, summing over
`nonperiodicIndexSet L m (x j)` also agrees with summing over `freqIndexSet d L` because
$\psi$ vanishes on the cutoff boundary $|x_{j,i} - \ell_i / L| = m / L$. -/
theorem bandlimitedNFFTStep3_eq_sum_freqIndexSet_of_mem_closedCube {d N m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (theta : (Fin d → ℤ) → ℂ) {j : Fin N}
    (hx : x j ∈ closedCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    bandlimitedNFFTStep3 L m φ x theta j =
      ∑ ℓ ∈ freqIndexSet d L, theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ) := by
  classical
  rw [bandlimitedNFFTStep3_def]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLm : (L : ℝ) * ((m : ℝ) / (L : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hLpos.ne'
  have hleft :
      (∑ ℓ ∈ nonperiodicIndexSet L m (x j),
        theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ)) =
      ∑ ℓ ∈ nonperiodicIndexSet L m (x j) ∩ freqIndexSet d L,
        theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ) := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun ℓ hℓJ hnot ↦ ?_
    have hnotL : ℓ ∉ freqIndexSet d L := fun hLmem ↦ hnot (Finset.mem_inter.mpr ⟨hℓJ, hLmem⟩)
    rw [mem_freqIndexSet_iff] at hnotL
    push Not at hnotL
    obtain ⟨i, hi⟩ := hnotL
    obtain ⟨hxlo, hxhi⟩ := mem_closedCube_iff.mp hx i
    obtain ⟨hJlo, hJhi⟩ := mem_nonperiodicIndexSet_iff.mp hℓJ i
    have hLx_lo : -(L : ℝ) / 2 + (m : ℝ) ≤ (L : ℝ) * x j i := by
      linarith [mul_le_mul_of_nonneg_left hxlo hLpos.le]
    have hLx_hi : (L : ℝ) * x j i ≤ (L : ℝ) / 2 - (m : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hxhi hLpos.le]
    have hℓ_lo : -(L : ℝ) / 2 ≤ (ℓ i : ℝ) := by linarith
    have hℓ_ge : (L : ℝ) / 2 ≤ (ℓ i : ℝ) := hi hℓ_lo
    have hcoord_le : x j i - (ℓ i : ℝ) / (L : ℝ) ≤ -((m : ℝ) / (L : ℝ)) := by
      rw [← neg_div, le_div_iff₀ hLpos]
      have hdiff : (x j i - (ℓ i : ℝ) / (L : ℝ)) * (L : ℝ) = (L : ℝ) * x j i - (ℓ i : ℝ) := by
        field_simp [hLpos.ne']
      linarith
    have habs_ge : (m : ℝ) / (L : ℝ) ≤ |(x j - gridPoint L ℓ) i| := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, gridPoint_apply]
      exact (le_neg.mpr hcoord_le).trans (neg_le_abs _)
    rw [regSinc_eq_zero_of_abs_ge hφ hL habs_ge]
    simp
  have hright :
      (∑ ℓ ∈ freqIndexSet d L,
        theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ)) =
      ∑ ℓ ∈ nonperiodicIndexSet L m (x j) ∩ freqIndexSet d L,
        theta ℓ * (regSinc L φ (x j - gridPoint L ℓ) : ℂ) := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun ℓ hℓL hnot ↦ ?_
    have hnotJ : ℓ ∉ nonperiodicIndexSet L m (x j) :=
      fun hJmem ↦ hnot (Finset.mem_inter.mpr ⟨hJmem, hℓL⟩)
    rw [regSinc_sub_gridPoint_eq_zero_of_notMem_nonperiodicIndexSet hφ hL hnotJ]
    simp
  exact hleft.trans hright.symm

/-- **Entrywise kernel expansion of $\boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}}$**:
the `(j, k)`-entry of the sparse product matrix equals $(|\mathcal{I}_{\boldsymbol{L}}| \cdot
\hat{\psi}(\boldsymbol{k}))^{-1} \sum_{\boldsymbol{\ell} \in \mathcal{I}_{\boldsymbol{L}}}
e^{2\pi i \langle \boldsymbol{k}, \boldsymbol{\ell}/L\rangle}\,
\psi(\boldsymbol{x}_j - \boldsymbol{\ell}/L)$. -/
theorem bandlimitedMatrixPsiFDpsi_apply {d N L M : ℕ} (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) (k : freqIndexSet d M) :
    (((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
        bandlimitedMatrixDpsi d L M φ) j k) =
      (((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1))⁻¹ *
        ∑ ℓ ∈ freqIndexSet d L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k.1, gridPoint L ℓ⟫_ℝ : ℂ)) *
            (regSinc L φ (x j - gridPoint L ℓ) : ℂ) := by
  rw [bandlimitedMatrixDpsi_def, Matrix.mul_diagonal, Matrix.mul_apply,
    mul_comm _ ((((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k.1))⁻¹)]
  congr 1
  rw [Finset.univ_eq_attach, ← Finset.sum_attach (freqIndexSet d L)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [mul_comm]

private lemma sum_freqIndexSet_step2_step1_eq_mulVec_apply {d N L M : ℕ} (hML : M ≤ L)
    (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (fhat : (Fin d → ℤ) → ℂ) (j : Fin N) :
    (∑ ℓ ∈ freqIndexSet d L,
        bandlimitedNFFTStep2 L (bandlimitedNFFTStep1 M L φ fhat) ℓ *
          (regSinc L φ (x j - gridPoint L ℓ) : ℂ)) =
      (((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
          bandlimitedMatrixDpsi d L M φ) *ᵥ
        fun k : freqIndexSet d M ↦ fhat k.1) j := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [bandlimitedMatrixPsiFDpsi_apply φ x j,
    bandlimitedNFFTStep2_step1_eq_sum_freqIndexSet_M hML]
  rw [Finset.univ_eq_attach, Finset.sum_attach (freqIndexSet d M) (fun k ↦
    ((((freqIndexSet d L).card : ℂ) * regSincFourier L φ (intVec k))⁻¹ *
      ∑ ℓ ∈ freqIndexSet d L,
        Complex.exp (2 * Real.pi * Complex.I * (⟪intVec k, gridPoint L ℓ⟫_ℝ : ℂ)) *
          (regSinc L φ (x j - gridPoint L ℓ) : ℂ)) * fhat k)]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **Sparse matrix-vector factorization on the half-open truncated cube**: when all nodes satisfy
`x j ∈ halfOpenCube d (1 / 2 - m / L)`, $\varphi \in \Phi_{m,L}$, `0 < L`, and `M ≤ L`, the output
`bandlimitedNFFTApprox` equals
$(\boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}})\hat{\boldsymbol{f}}$. -/
theorem bandlimitedNFFTApprox_eq_mulVec {d N L M m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (hML : M ≤ L)
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin N, x j ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ)))
    (fhat : (Fin d → ℤ) → ℂ) :
    bandlimitedNFFTApprox L M m φ x fhat =
      ((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
          bandlimitedMatrixDpsi d L M φ) *ᵥ
        fun k : freqIndexSet d M ↦ fhat k.1 := by
  ext j
  rw [bandlimitedNFFTApprox_def, bandlimitedNFFTStep3_eq_sum_freqIndexSet hφ hL _ (hx j)]
  exact sum_freqIndexSet_step2_step1_eq_mulVec_apply hML φ x fhat j

/-- **Sparse matrix-vector factorization on the closed truncated cube**: when all nodes satisfy
`x j ∈ closedCube d (1 / 2 - m / L)` (including endpoint nodes such as scaled Chebyshev points),
$\varphi \in \Phi_{m,L}$, `0 < L`, and `M ≤ L`, the output `bandlimitedNFFTApprox` equals
$(\boldsymbol{\Psi}\boldsymbol{F}\boldsymbol{D}_{\hat{\psi}})\hat{\boldsymbol{f}}$. -/
theorem bandlimitedNFFTApprox_eq_mulVec_of_mem_closedCube {d N L M m : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (hML : M ≤ L)
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin N, x j ∈ closedCube d (1 / 2 - (m : ℝ) / (L : ℝ)))
    (fhat : (Fin d → ℤ) → ℂ) :
    bandlimitedNFFTApprox L M m φ x fhat =
      ((bandlimitedMatrixPsi L φ x).map Complex.ofReal * nfftMatrixF d L M *
          bandlimitedMatrixDpsi d L M φ) *ᵥ
        fun k : freqIndexSet d M ↦ fhat k.1 := by
  ext j
  rw [bandlimitedNFFTApprox_def,
    bandlimitedNFFTStep3_eq_sum_freqIndexSet_of_mem_closedCube hφ hL _ (hx j)]
  exact sum_freqIndexSet_step2_step1_eq_mulVec_apply hML φ x fhat j

end Papers.arxiv_2502_07155
