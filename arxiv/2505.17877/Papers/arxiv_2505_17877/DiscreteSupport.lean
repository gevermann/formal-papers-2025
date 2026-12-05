module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Data.ZMod.FinEquiv

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Discrete FFT Frequency-Bin Support Metric and Canonical `ZMod.dft` Bridge

This module formalizes the thresholded discrete $N$-bin FFT frequency support metric from Appendix
A.2 (`\label{sec:sup_appendix_sec}`, lines 436–439) of `arXiv:2505.17877v1` and bridges the
finite impulse-response DFT spectrum to Mathlib's canonical `ZMod.dft` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.discreteFreqSupport`,
  `Papers.arxiv_2505_17877.discreteUncancelableSupport`,
  `Papers.arxiv_2505_17877.discreteSupportRatio`,
  `Papers.arxiv_2505_17877.discreteSupportBoundDB`: thresholded discrete $N$-bin FFT support
  $\mathrm{supp}_{\tau}(P)$, uncancelable bin difference
  $\mathrm{supp}_{\tau}(P) \setminus \mathrm{supp}_{\tau}(S)$, proportion
  $|\mathrm{supp}_{\tau}(P) \setminus \mathrm{supp}_{\tau}(S)| / |\mathrm{supp}_{\tau}(P)|$,
  and decibel-scaled boundary score $10 \log_{10}(\mathrm{discreteSupportRatio})$.
- `Papers.arxiv_2505_17877.dftSpectrum`,
  `Papers.arxiv_2505_17877.dftMagnitude`,
  `Papers.arxiv_2505_17877.dftMagnitudeDB`: $N$-point DFT spectrum, magnitude $|H[k]|$, and
  decibel magnitude $20 \log_{10}(|H[k]|)$.
- `Papers.arxiv_2505_17877.dftSpectrum_eq_zmod_dft`,
  `Papers.arxiv_2505_17877.dftMagnitude_eq_norm_zmod_dft`: canonical bridge theorems identifying
  `dftSpectrum h k` and `dftMagnitude h k` with Mathlib's `ZMod.dft` over `ZMod N` via
  `ZMod.finEquiv N`.

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`, Appendix A.2
(`\label{sec:sup_appendix_sec}`, lines 436–439).
-/

public section

open Finset

namespace Papers.arxiv_2505_17877

/-! ### 1. Thresholded Discrete FFT Frequency-Bin Support Metric -/

section DiscreteSupportMetric

/-- Discrete $N$-bin frequency support $\{k \in \mathrm{Fin}\,N \mid \tau < P(k)\}$ of an FFT
magnitude spectrum $P : \mathrm{Fin}\,N \to \mathbb{R}$ above threshold $\tau \in \mathbb{R}$. -/
@[expose] noncomputable def discreteFreqSupport {N : ℕ} (P : Fin N → ℝ) (τ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun k ↦ τ < P k)

/-- Definitional equality for `discreteFreqSupport`. -/
lemma discreteFreqSupport_def {N : ℕ} (P : Fin N → ℝ) (τ : ℝ) :
    discreteFreqSupport P τ = Finset.univ.filter (fun k ↦ τ < P k) := rfl

/-- Membership characterization for `discreteFreqSupport`. -/
@[simp, grind =]
lemma mem_discreteFreqSupport_iff {N : ℕ} {P : Fin N → ℝ} {τ : ℝ} {k : Fin N} :
    k ∈ discreteFreqSupport P τ ↔ τ < P k := by
  simp [discreteFreqSupport]

/-- Discrete uncancelable frequency-bin support
$\mathrm{supp}_{\tau}(P) \setminus \mathrm{supp}_{\tau}(S)$ consisting of FFT bins where the primary
path magnitude exceeds $\tau$ while the secondary path magnitude is at most $\tau$. -/
@[expose] noncomputable def discreteUncancelableSupport {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    Finset (Fin N) :=
  discreteFreqSupport P τ \ discreteFreqSupport S τ

/-- Definitional equality for `discreteUncancelableSupport`. -/
lemma discreteUncancelableSupport_def {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteUncancelableSupport P S τ = discreteFreqSupport P τ \ discreteFreqSupport S τ := rfl

/-- Membership characterization for `discreteUncancelableSupport`. -/
@[simp, grind =]
lemma mem_discreteUncancelableSupport_iff {N : ℕ} {P S : Fin N → ℝ} {τ : ℝ} {k : Fin N} :
    k ∈ discreteUncancelableSupport P S τ ↔ τ < P k ∧ S k ≤ τ := by
  simp [discreteUncancelableSupport]

/-- The discrete uncancelable frequency-bin set is a subset of the primary discrete frequency
support. -/
theorem discreteUncancelableSupport_subset {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteUncancelableSupport P S τ ⊆ discreteFreqSupport P τ := Finset.sdiff_subset

/-- The cardinality of `discreteUncancelableSupport P S τ` does not exceed the cardinality of
`discreteFreqSupport P τ`. -/
theorem card_discreteUncancelableSupport_le {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    (discreteUncancelableSupport P S τ).card ≤ (discreteFreqSupport P τ).card :=
  Finset.card_le_card (discreteUncancelableSupport_subset P S τ)

/-- Proportion $|\mathrm{supp}_{\tau}(P) \setminus \mathrm{supp}_{\tau}(S)| /
|\mathrm{supp}_{\tau}(P)|$ of primary-support FFT bins that do not overlap with the secondary path's
thresholded support. -/
@[expose] noncomputable def discreteSupportRatio {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) : ℝ :=
  ((discreteUncancelableSupport P S τ).card : ℝ) / ((discreteFreqSupport P τ).card : ℝ)

/-- Definitional equality for `discreteSupportRatio`. -/
lemma discreteSupportRatio_def {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteSupportRatio P S τ =
      ((discreteUncancelableSupport P S τ).card : ℝ) / ((discreteFreqSupport P τ).card : ℝ) := rfl

/-- Evaluation lemma for `discreteSupportRatio`. -/
@[simp, grind =]
lemma discreteSupportRatio_apply {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteSupportRatio P S τ =
      ((discreteUncancelableSupport P S τ).card : ℝ) / ((discreteFreqSupport P τ).card : ℝ) := rfl

/-- Decibel-scaled discrete support boundary score
$10 \log_{10}(\mathrm{discreteSupportRatio}(P, S, \tau))$. -/
@[expose] noncomputable def discreteSupportBoundDB {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) : ℝ :=
  10 * Real.logb 10 (discreteSupportRatio P S τ)

/-- Definitional equality for `discreteSupportBoundDB`. -/
lemma discreteSupportBoundDB_def {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteSupportBoundDB P S τ = 10 * Real.logb 10 (discreteSupportRatio P S τ) := rfl

/-- Evaluation lemma for `discreteSupportBoundDB`. -/
@[simp, grind =]
lemma discreteSupportBoundDB_apply {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteSupportBoundDB P S τ = 10 * Real.logb 10 (discreteSupportRatio P S τ) := rfl

/-- The discrete support ratio is always non-negative. -/
theorem discreteSupportRatio_nonneg {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    0 ≤ discreteSupportRatio P S τ := by
  rw [discreteSupportRatio_apply]; positivity

/-- The discrete support ratio is at most $1$. -/
theorem discreteSupportRatio_le_one {N : ℕ} (P S : Fin N → ℝ) (τ : ℝ) :
    discreteSupportRatio P S τ ≤ 1 := by
  rw [discreteSupportRatio_apply]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_discreteUncancelableSupport_le P S τ))
    (Nat.cast_nonneg _)

/-- When every primary-support frequency bin is also in the secondary path's support, the discrete
support ratio vanishes. -/
theorem discreteSupportRatio_eq_zero_of_subset {N : ℕ} {P S : Fin N → ℝ} {τ : ℝ}
    (hsub : discreteFreqSupport P τ ⊆ discreteFreqSupport S τ) :
    discreteSupportRatio P S τ = 0 := by
  rw [discreteSupportRatio_apply, discreteUncancelableSupport_def,
    Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty, Nat.cast_zero, zero_div]

/-- When there is at least one uncancelable primary-support FFT bin, the discrete support ratio is
strictly positive. -/
theorem discreteSupportRatio_pos_of_card_pos {N : ℕ} {P S : Fin N → ℝ} {τ : ℝ}
    (hpos : 0 < (discreteUncancelableSupport P S τ).card) :
    0 < discreteSupportRatio P S τ := by
  have hP_pos : 0 < (discreteFreqSupport P τ).card :=
    hpos.trans_le (card_discreteUncancelableSupport_le P S τ)
  rw [discreteSupportRatio_apply]
  exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hP_pos)

/-- When there is at least one uncancelable primary-support FFT bin, the decibel-scaled discrete
support boundary score is non-positive ($\le 0$ dB). -/
theorem discreteSupportBoundDB_nonpos {N : ℕ} {P S : Fin N → ℝ} {τ : ℝ}
    (hpos : 0 < (discreteUncancelableSupport P S τ).card) :
    discreteSupportBoundDB P S τ ≤ 0 := by
  have hlog : Real.logb 10 (discreteSupportRatio P S τ) ≤ Real.logb 10 1 :=
    Real.logb_le_logb_of_le (by norm_num) (discreteSupportRatio_pos_of_card_pos hpos)
      (discreteSupportRatio_le_one P S τ)
  rw [Real.logb_one] at hlog
  rw [discreteSupportBoundDB_apply]
  linarith

end DiscreteSupportMetric

/-! ### 2. N-Point DFT Spectrum, Magnitude, Decibel Scale, and Canonical `ZMod.dft` Bridge -/

section DiscreteFourierTransform

/-- Discrete $N$-point Fourier transform (DFT)
$H[k] = \sum_{n=0}^{N-1} h(n) e^{-j 2\pi k n / N}$ of a finite real impulse response
$h : \mathrm{Fin}\,N \to \mathbb{R}$ at frequency bin $k \in \mathrm{Fin}\,N$. -/
@[expose] noncomputable def dftSpectrum {N : ℕ} (h : Fin N → ℝ) (k : Fin N) : ℂ :=
  ∑ n : Fin N, (h n : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ))

/-- Definitional equality for `dftSpectrum`. -/
lemma dftSpectrum_def {N : ℕ} (h : Fin N → ℝ) :
    dftSpectrum h = fun k : Fin N ↦
      ∑ n : Fin N, (h n : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ)) := rfl

/-- Pointwise evaluation of `dftSpectrum` at frequency bin $k$. -/
@[simp, grind =]
lemma dftSpectrum_apply {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    dftSpectrum h k = ∑ n : Fin N, (h n : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ)) := rfl

/-- **Canonical `ZMod.dft` Bridge.**
For any positive length $N$ (`[NeZero N]`), real impulse response $h : \mathrm{Fin}\,N \to
\mathbb{R}$, and frequency bin $k \in \mathrm{Fin}\,N$, `dftSpectrum h k` coincides with Mathlib's
canonical discrete Fourier transform `ZMod.dft` applied to the complexified sequence on `ZMod N`
via `ZMod.finEquiv N`. -/
theorem dftSpectrum_eq_zmod_dft {N : ℕ} [NeZero N] (h : Fin N → ℝ) (k : Fin N) :
    dftSpectrum h k =
      ZMod.dft (fun j : ZMod N ↦ (h ((ZMod.finEquiv N).symm j) : ℂ))
        (ZMod.finEquiv N k) := by
  rw [dftSpectrum_apply, ZMod.dft_apply, ← (ZMod.finEquiv N).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.symm_apply_apply, smul_eq_mul,
    mul_comm _ (h n : ℂ)]
  congr 1
  have hcast : -(ZMod.finEquiv N n * ZMod.finEquiv N k) =
      (((-((n.1 : ℤ) * (k.1 : ℤ)) : ℤ)) : ZMod N) := by
    simp only [ZMod.finEquiv_apply]
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Magnitude $|H[k]|$ of the $N$-point DFT spectrum of $h : \mathrm{Fin}\,N \to \mathbb{R}$ at
frequency bin $k \in \mathrm{Fin}\,N$. -/
@[expose] noncomputable def dftMagnitude {N : ℕ} (h : Fin N → ℝ) (k : Fin N) : ℝ :=
  ‖dftSpectrum h k‖

/-- Definitional equality for `dftMagnitude`. -/
lemma dftMagnitude_def {N : ℕ} (h : Fin N → ℝ) :
    dftMagnitude h = fun k : Fin N ↦ ‖dftSpectrum h k‖ := rfl

/-- Pointwise evaluation of `dftMagnitude` at frequency bin $k$. -/
@[simp, grind =]
lemma dftMagnitude_apply {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    dftMagnitude h k = ‖dftSpectrum h k‖ := rfl

/-- Canonical `ZMod.dft` norm bridge for `dftMagnitude`. -/
theorem dftMagnitude_eq_norm_zmod_dft {N : ℕ} [NeZero N] (h : Fin N → ℝ) (k : Fin N) :
    dftMagnitude h k =
      ‖ZMod.dft (fun j : ZMod N ↦ (h ((ZMod.finEquiv N).symm j) : ℂ)) (ZMod.finEquiv N k)‖ := by
  rw [dftMagnitude_apply, dftSpectrum_eq_zmod_dft]

/-- The DFT magnitude $|H[k]|$ is always non-negative. -/
theorem dftMagnitude_nonneg {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    0 ≤ dftMagnitude h k :=
  norm_nonneg _

/-- Decibel-scaled DFT magnitude $20 \log_{10}(|H[k]|)$ at frequency bin $k \in \mathrm{Fin}\,N$. -/
@[expose] noncomputable def dftMagnitudeDB {N : ℕ} (h : Fin N → ℝ) (k : Fin N) : ℝ :=
  20 * Real.logb 10 (dftMagnitude h k)

/-- Definitional equality for `dftMagnitudeDB`. -/
lemma dftMagnitudeDB_def {N : ℕ} (h : Fin N → ℝ) :
    dftMagnitudeDB h = fun k : Fin N ↦ 20 * Real.logb 10 (dftMagnitude h k) := rfl

/-- Pointwise evaluation of `dftMagnitudeDB` at frequency bin $k$. -/
@[simp, grind =]
lemma dftMagnitudeDB_apply {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    dftMagnitudeDB h k = 20 * Real.logb 10 (dftMagnitude h k) := rfl

/-- The $N$-point DFT spectrum of the zero impulse response vanishes identically. -/
theorem dftSpectrum_zero {N : ℕ} (k : Fin N) :
    dftSpectrum (0 : Fin N → ℝ) k = 0 := by
  simp [dftSpectrum_apply]

/-- The $N$-point DFT magnitude of the zero impulse response vanishes identically. -/
theorem dftMagnitude_zero {N : ℕ} (k : Fin N) :
    dftMagnitude (0 : Fin N → ℝ) k = 0 := by
  simp [dftMagnitude_apply]

/-- When the DFT spectrum bin $H[k]$ is nonzero, its magnitude $|H[k]|$ is strictly positive. -/
theorem dftMagnitude_pos_of_ne_zero {N : ℕ} {h : Fin N → ℝ} {k : Fin N}
    (hk : dftSpectrum h k ≠ 0) : 0 < dftMagnitude h k :=
  norm_pos_iff.mpr hk

/-- Each DFT magnitude bin $|H[k]|$ is bounded above by the $\ell^1$ sum $\sum_{n=0}^{N-1} |h(n)|$.
-/
theorem dftMagnitude_le_sum_abs {N : ℕ} (h : Fin N → ℝ) (k : Fin N) :
    dftMagnitude h k ≤ ∑ n : Fin N, |h n| := by
  calc
    dftMagnitude h k
        = ‖∑ n : Fin N, (h n : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ))‖ := rfl
    _ ≤ ∑ n : Fin N, ‖(h n : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ n : Fin N, |h n| := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre :
            (-2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ)).re = 0 := by
          simp [Complex.div_re, Complex.mul_re]
        rw [hre, Real.exp_zero, mul_one]

/-- The $N$-point DFT spectrum of the unit impulse $\delta[n] = \mathbf{1}_{n=0}$ equals $1$ at
every frequency bin $k \in \mathrm{Fin}\,N$. -/
theorem dftSpectrum_unitImpulse {N : ℕ} (k : Fin N) :
    dftSpectrum (fun n : Fin N ↦ if n.1 = 0 then (1 : ℝ) else 0) k = 1 := by
  rw [dftSpectrum_apply, Finset.sum_eq_single ⟨0, k.pos⟩]
  · simp
  · intro n _ hn
    have hn0 : n.1 ≠ 0 := fun h0 ↦ hn (Fin.ext h0)
    simp [hn0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- The $N$-point DFT magnitude of the unit impulse equals $1$ at every frequency bin. -/
theorem dftMagnitude_unitImpulse {N : ℕ} (k : Fin N) :
    dftMagnitude (fun n : Fin N ↦ if n.1 = 0 then (1 : ℝ) else 0) k = 1 := by
  rw [dftMagnitude_apply, dftSpectrum_unitImpulse, norm_one]

/-- The decibel-scaled DFT magnitude of the unit impulse equals $0$ dB at every frequency bin. -/
theorem dftMagnitudeDB_unitImpulse {N : ℕ} (k : Fin N) :
    dftMagnitudeDB (fun n : Fin N ↦ if n.1 = 0 then (1 : ℝ) else 0) k = 0 := by
  rw [dftMagnitudeDB_apply, dftMagnitude_unitImpulse, Real.logb_one, mul_zero]

/-- Monotonicity of decibel-scaled DFT magnitude `dftMagnitudeDB` on strictly positive bins. -/
theorem dftMagnitudeDB_mono {N₁ N₂ : ℕ} {h₁ : Fin N₁ → ℝ} {h₂ : Fin N₂ → ℝ}
    {k₁ : Fin N₁} {k₂ : Fin N₂} (hpos : 0 < dftMagnitude h₁ k₁)
    (hle : dftMagnitude h₁ k₁ ≤ dftMagnitude h₂ k₂) :
    dftMagnitudeDB h₁ k₁ ≤ dftMagnitudeDB h₂ k₂ := by
  rw [dftMagnitudeDB_apply, dftMagnitudeDB_apply]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hpos hle) (by norm_num)

/-- Equivalence between a decibel upper bound $20 \log_{10}|H[k]| \le \tau$ and the linear
magnitude bound $|H[k]| \le 10^{\tau / 20}$ for a positive DFT bin. -/
theorem dftMagnitudeDB_le_iff {N : ℕ} {h : Fin N → ℝ} {k : Fin N} {τ : ℝ}
    (hpos : 0 < dftMagnitude h k) :
    dftMagnitudeDB h k ≤ τ ↔ dftMagnitude h k ≤ (10 : ℝ) ^ (τ / 20) := by
  rw [dftMagnitudeDB_apply]
  constructor
  · intro hle
    exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp (by linarith)
  · intro hle
    have hlog := (Real.logb_le_iff_le_rpow (b := 10) (by norm_num) hpos).mpr hle
    linarith

/-- Equivalence between a strict decibel threshold $\tau < 20 \log_{10}|H[k]|$ and the linear
magnitude threshold $10^{\tau / 20} < |H[k]|$ for a positive DFT bin. -/
theorem lt_dftMagnitudeDB_iff {N : ℕ} {h : Fin N → ℝ} {k : Fin N} {τ : ℝ}
    (hpos : 0 < dftMagnitude h k) :
    τ < dftMagnitudeDB h k ↔ (10 : ℝ) ^ (τ / 20) < dftMagnitude h k := by
  rw [dftMagnitudeDB_apply]
  constructor
  · intro hlt
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).mp (by linarith)
  · intro hlt
    have hlog := (Real.lt_logb_iff_rpow_lt (b := 10) (by norm_num) hpos).mpr hlt
    linarith

/-- Thresholding `dftMagnitudeDB h` at $\tau$ dB yields the same discrete frequency support as
thresholding `dftMagnitude h` at $10^{\tau / 20}$ when all DFT bins are positive. -/
theorem discreteFreqSupport_dftMagnitudeDB_eq {N : ℕ} {h : Fin N → ℝ} (τ : ℝ)
    (hpos : ∀ k : Fin N, 0 < dftMagnitude h k) :
    discreteFreqSupport (dftMagnitudeDB h) τ =
      discreteFreqSupport (dftMagnitude h) ((10 : ℝ) ^ (τ / 20)) := by
  ext k
  simp only [mem_discreteFreqSupport_iff]
  exact lt_dftMagnitudeDB_iff (hpos k)

/-- For nonzero primary and secondary DFT spectra, the discrete support ratio at decibel threshold
$\tau$ dB agrees with the discrete support ratio of linear magnitudes at threshold $10^{\tau / 20}$.
-/
theorem discreteSupportRatio_dftMagnitudeDB_eq {N : ℕ} {P S : Fin N → ℝ} (τ : ℝ)
    (hP : ∀ k : Fin N, 0 < dftMagnitude P k) (hS : ∀ k : Fin N, 0 < dftMagnitude S k) :
    discreteSupportRatio (dftMagnitudeDB P) (dftMagnitudeDB S) τ =
      discreteSupportRatio (dftMagnitude P) (dftMagnitude S) ((10 : ℝ) ^ (τ / 20)) := by
  rw [discreteSupportRatio_apply, discreteSupportRatio_apply,
    discreteUncancelableSupport_def, discreteUncancelableSupport_def,
    discreteFreqSupport_dftMagnitudeDB_eq τ hP, discreteFreqSupport_dftMagnitudeDB_eq τ hS]

end DiscreteFourierTransform

end Papers.arxiv_2505_17877
