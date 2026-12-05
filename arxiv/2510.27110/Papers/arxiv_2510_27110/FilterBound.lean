module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shtendel, Ayush Bhandari, "Unlimited
   Sampling of Multiband Signals: Single-Channel Acquisition and Recovery", arXiv:2510.27110
   (v1), https://arxiv.org/abs/2510.27110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BandLimitedBernstein
public import Papers.arxiv_2510_27110.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multiband Demodulation Filter $\Psi_{\Omega_{\mathsf{C}}}$, Supplementary Material, and Lemma 1

This module formalizes Section II-A (§II-A, lines 130–217, Equations (6)–(12), Lemma 1) and
Section V (Supplementary Material, lines 333–393, Equations (S1)–(S6)) of Gal Shtendel and
Ayush Bhandari, *"Unlimited Sampling of Multiband Signals: Single-Channel Acquisition and
Recovery"*, IEEE Signal Processing Letters (2025), `arXiv:2510.27110v1`:

1. **Single-band Bernstein finite-difference shrinkage bound** (§II, line 128):
   `norm_seqConv_filterPow_deltaFilter_sampleSeq_le` and
   `norm_seqConv_filterPow_singleBandFilter_le`.
2. **Multiband FIR filter $\Psi_{\Omega_{\mathsf{C}}}$ and $N$-th order filter
   $\Psi_{\Omega_{\mathsf{C}}}^N$** (Equation (6) / (S1), `\label{eq:psi}`):
   `multibandFilter`, `fullMultibandFilter`, `puncturedMultibandFilter`, and convolution
   factorization `filterPow_multibandFilter_eq_filterConv_erase`.
3. **Elementary symmetric polynomial representation and frequency response**
   (Supplementary Material line 351 and Equation (S3), `\label{eq:Psi_elem_a}`):
   `freqElemSymm`, `freqElemSymm_eq_esymm`, Pascal/Newton recursion `freqElemSymm_insert` and
   `freqElemSymm_eq_add_erase`, coefficient identity `multibandFilter_natCast`, binomial
   magnitude bound `norm_freqElemSymm_le_choose`, and frequency response
   `multibandFilter_freqResponse` / `multibandFilter_freqResponse_neg`.
4. **Composition vectors $\mathcal{V}(N, k)$ and $N$-th order filter expansion**
   (Equation (10) / (S5), `\label{eq:Psi_Na}`):
   `compVectors`, `filterPow_multibandFilter_natCast`, support bounds, leading tap
   `filterPow_multibandFilter_zero`, and trailing tap `filterPow_multibandFilter_top`.
5. **Supplementary Material demodulation identity** (Equation (8) / (S2),
   `\label{eq:Psi_vphi}` / `\label{eq:Psi_vphi_a}`):
   base case $N = 1$ (`seqConv_multibandFilter_modulatedBasebandSeq`), inductive step
   $N \implies N + 1$ (`seqConv_filterPow_succ_multibandFilter_modulatedBasebandSeq`), and general
   theorem `seqConv_filterPow_multibandFilter_modulatedBasebandSeq` /
   `seqConv_filterPow_fullMultibandFilter_modulatedBasebandSeq`.
6. **Equation (9), $N$-fold Vandermonde identity, Equation (11), Lemma 1 (Equation (7)), and
   sampling rate regimes (Equation (12))** (`\label{eq:normPsiPhi}`, `\label{eq:psiN_mag}`,
   `\label{lem:1}`, `\label{eq:psi_bound}`, `\label{eq:bp}`).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27110

/-! ## Section 1: Single-Band Bernstein Finite-Difference Shrinkage (§II, line 128) -/

/-- Bernstein finite-difference shrinkage bound for a uniformly sampled
$\Omega_{\mathsf{B}}$-bandlimited signal $\varphi_0 \in \mathcal{B}_{\Omega_{\mathsf{B}}}$ with
$\|\varphi_0\|_\infty \le M$ (§II, line 128, citing [Bhandari et al. 2020]):
$$\|(\Delta^N \ast \varphi_0)[k]\| \le (T_{\mathsf{S}} \Omega_{\mathsf{B}} e)^N M.$$ -/
theorem norm_seqConv_filterPow_deltaFilter_sampleSeq_le
    {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S) {φ₀ : ℝ → ℂ}
    (hbl : MeasureTheory.IsBandLimited Ω_B φ₀) (hcont : Continuous φ₀)
    (hM : ∀ t : ℝ, ‖φ₀ t‖ ≤ M) (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow deltaFilter N) (sampleSeq T_S φ₀) k‖ ≤
      (T_S * Ω_B * Real.exp 1) ^ N * M := by
  rw [seqConv_filterPow_deltaFilter_apply]
  have hrew : (∑ j ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ j * (N.choose j : ℂ) * sampleSeq T_S φ₀ (k - (j : ℤ))) =
      ∑ j ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ j * (N.choose j : ℂ) * φ₀ (((k : ℝ) - (j : ℝ)) * T_S) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sampleSeq_apply]
  rw [hrew]
  exact hbl.norm_sum_choose_sample_le hΩ hT hcont hM N k

/-- Carrier-frequency-independent shrinkage bound for the single-band modulated filter $\psi^N$
applied to
$\widetilde{\varphi}_0[k] = \varphi_0(k T_{\mathsf{S}}) e^{-\jmath \omega_0 k T_{\mathsf{S}}}$
(§II, line 128):
$$\|(\psi^N \ast \widetilde{\varphi}_0)[k]\| \le (T_{\mathsf{S}} \Omega_{\mathsf{B}} e)^N M.$$ -/
theorem norm_seqConv_filterPow_singleBandFilter_le
    (ω₀ : ℝ) {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S) {φ₀ : ℝ → ℂ}
    (hbl : MeasureTheory.IsBandLimited Ω_B φ₀) (hcont : Continuous φ₀)
    (hM : ∀ t : ℝ, ‖φ₀ t‖ ≤ M) (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (singleBandFilter ω₀ T_S) N) (modulatedBasebandSeq T_S ω₀ φ₀) k‖ ≤
      (T_S * Ω_B * Real.exp 1) ^ N * M := by
  rw [norm_seqConv_filterPow_singleBandFilter_eq]
  exact norm_seqConv_filterPow_deltaFilter_sampleSeq_le hΩ hT hbl hcont hM N k

private theorem iteratedDeriv_comp_ofReal_local {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∀ (N : ℕ) (x : ℝ), iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x = iteratedDeriv N F (x : ℂ)
  | 0, x => by simp
  | N + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : (iteratedDeriv N fun t : ℝ ↦ F (t : ℂ)) =
        fun t : ℝ ↦ iteratedDeriv N F (t : ℂ) :=
      funext (iteratedDeriv_comp_ofReal_local hF N)
    rw [heq]
    have hdiff : Differentiable ℂ (iteratedDeriv N F) := by
      clear heq
      induction N with
      | zero => simpa using hF
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact (hdiff (x : ℂ)).hasDerivAt.comp_ofReal.deriv

/-- Strict uniform Cauchy–Bernstein derivative bound for entire functions of exponential type
when $N \ge 1$, $\sigma > 0$, and $M > 0$: on the Cauchy circle of radius $R = N / \sigma$,
the factor $\exp(\sigma |R \sin \theta|) = \exp(N |\sin \theta|)$ is strictly smaller than
$\exp(N)$ away from $\sin \theta = \pm 1$, yielding a uniform bound
$B < (\sigma e)^N M$ independent of $x \in \mathbb{R}$. -/
private theorem exists_uniform_iteratedDeriv_bound_lt_of_exp_type
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (hbound : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|))
    {N : ℕ} (hN : 0 < N) :
    ∃ B : ℝ, B < (σ * Real.exp 1) ^ N * M ∧
      ∀ x : ℝ, ‖iteratedDeriv N (fun t : ℝ ↦ F (t : ℂ)) x‖ ≤ B := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let R : ℝ := (N : ℝ) / σ
  have hR_pos : 0 < R := div_pos hN_pos hσ
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let Ival : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((N : ℝ) * |Real.sin θ|)
  let B : ℝ := ((N.factorial : ℝ) / (2 * Real.pi)) * (R⁻¹ ^ N * M * Ival)
  refine ⟨B, ?_, ?_⟩
  · have hI_lt : Ival < (2 * Real.pi) * Real.exp (N : ℝ) := by
      have h : Ival < ∫ _θ in (0 : ℝ)..(2 * Real.pi), Real.exp (N : ℝ) :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h2pi_pos
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_abs.comp Real.continuous_sin))).continuousOn
          continuousOn_const
          (fun θ _ ↦ Real.exp_le_exp.mpr (by nlinarith [Real.abs_sin_le_one θ]))
          ⟨0, ⟨le_rfl, le_of_lt h2pi_pos⟩, by simp [Real.one_lt_exp_iff, hN_pos]⟩
      simpa [intervalIntegral.integral_const] using h
    have hpref_pos : 0 < ((N.factorial : ℝ) / (2 * Real.pi)) * (R⁻¹ ^ N * M) := by positivity
    have hB_lt : B < ((N.factorial : ℝ) / (2 * Real.pi)) *
        (R⁻¹ ^ N * M * ((2 * Real.pi) * Real.exp (N : ℝ))) := by
      dsimp only [B]; nlinarith
    have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have hexpN : Real.exp (N : ℝ) = Real.exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
    have hle : ((N.factorial : ℝ) / (2 * Real.pi)) *
        (R⁻¹ ^ N * M * ((2 * Real.pi) * Real.exp (N : ℝ))) ≤ (σ * Real.exp 1) ^ N * M := by
      have hsimp : ((N.factorial : ℝ) / (2 * Real.pi)) *
          (R⁻¹ ^ N * M * ((2 * Real.pi) * Real.exp (N : ℝ))) =
          ((N.factorial : ℝ) / (N : ℝ) ^ N) * ((σ * Real.exp 1) ^ N * M) := by
        dsimp only [R]; rw [inv_div, div_pow, hexpN, mul_pow]
        field_simp [h2pi_pos.ne', hN_pos.ne', hσ.ne']
      rw [hsimp]
      have hratio : (N.factorial : ℝ) / (N : ℝ) ^ N ≤ 1 :=
        (div_le_one (pow_pos hN_pos N)).mpr hfac
      nlinarith [mul_pos (pow_pos (mul_pos hσ (Real.exp_pos 1)) N) hM]
    exact lt_of_lt_of_le hB_lt hle
  · intro x
    rw [iteratedDeriv_comp_ofReal_local hF N x]
    have hcauchy :=
      hF.diffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR_pos N (c := (x : ℂ))
    have hnorm_lhs :
        ‖∮ z in C((x : ℂ), R), (1 / (z - (x : ℂ)) ^ (N + 1)) • F z‖ ≤
          R⁻¹ ^ N * M * Ival := by
      rw [circleIntegral]
      have hint_rhs : IntervalIntegrable
          (fun θ : ℝ ↦ (R⁻¹ ^ N * M) * Real.exp ((N : ℝ) * |Real.sin θ|))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_abs.comp Real.continuous_sin)))).intervalIntegrable _ _
      refine (intervalIntegral.norm_integral_le_of_norm_le (le_of_lt h2pi_pos)
        (Filter.Eventually.of_forall fun θ _ ↦ ?_) hint_rhs).trans_eq
        (intervalIntegral.integral_const_mul _ _)
      have hderiv_norm : ‖deriv (circleMap (x : ℂ) R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
          abs_of_pos hR_pos]
      have hsub_norm : ‖circleMap (x : ℂ) R θ - (x : ℂ)‖ = R := by
        rw [show circleMap (x : ℂ) R θ - (x : ℂ) = circleMap 0 R θ by simp [circleMap],
          norm_circleMap_zero, abs_of_pos hR_pos]
      have him : (circleMap (x : ℂ) R θ).im = R * Real.sin θ := by
        simp [circleMap, Complex.exp_mul_I, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
      have hσR : σ * |(circleMap (x : ℂ) R θ).im| = (N : ℝ) * |Real.sin θ| := by
        rw [him, abs_mul, abs_of_pos hR_pos, ← mul_assoc]
        dsimp only [R]; rw [mul_div_cancel₀ _ hσ.ne']
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hderiv_norm, one_div, norm_inv,
        norm_pow, hsub_norm, ← mul_assoc]
      have hF_bd : ‖F (circleMap (x : ℂ) R θ)‖ ≤ M * Real.exp ((N : ℝ) * |Real.sin θ|) := by
        simpa [hσR] using hbound (circleMap (x : ℂ) R θ)
      have hRpow : R * (R ^ (N + 1))⁻¹ = R⁻¹ ^ N := by
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul, inv_pow]
      calc
        R * (R ^ (N + 1))⁻¹ * ‖F (circleMap (x : ℂ) R θ)‖
          = R⁻¹ ^ N * ‖F (circleMap (x : ℂ) R θ)‖ := by rw [hRpow]
        _ ≤ R⁻¹ ^ N * (M * Real.exp ((N : ℝ) * |Real.sin θ|)) :=
          mul_le_mul_of_nonneg_left hF_bd (by positivity)
        _ = (R⁻¹ ^ N * M) * Real.exp ((N : ℝ) * |Real.sin θ|) := by ring
    rw [hcauchy, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_natCast] at hnorm_lhs
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hstep := mul_le_mul_of_nonneg_left hnorm_lhs (le_of_lt (div_pos hfac_pos h2pi_pos))
    have hcancel : ((N.factorial : ℝ) / (2 * Real.pi)) *
        ((2 * Real.pi / (N.factorial : ℝ)) * ‖iteratedDeriv N F (x : ℂ)‖) =
        ‖iteratedDeriv N F (x : ℂ)‖ := by field_simp [h2pi_pos.ne', hfac_pos.ne']
    simpa [B, hcancel] using hstep

/-- Strict Bernstein finite-difference shrinkage bound for $N \ge 1$, $\Omega_{\mathsf{B}} > 0$,
$T_{\mathsf{S}} > 0$, and $M > 0$:
$$\|(\Delta^N \ast \varphi_0)[k]\| < (T_{\mathsf{S}} \Omega_{\mathsf{B}} e)^N M.$$ -/
theorem norm_seqConv_filterPow_deltaFilter_sampleSeq_lt
    {Ω_B T_S M : ℝ} (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hM_pos : 0 < M) {φ₀ : ℝ → ℂ}
    (hbl : MeasureTheory.IsBandLimited Ω_B φ₀) (hcont : Continuous φ₀)
    (hM : ∀ t : ℝ, ‖φ₀ t‖ ≤ M) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ‖seqConv (filterPow deltaFilter N) (sampleSeq T_S φ₀) k‖ <
      (T_S * Ω_B * Real.exp 1) ^ N * M := by
  obtain ⟨F, hF_diff, hF_eq, hF_bd⟩ :=
    hbl.exists_entire_tight_exp_bound (le_of_lt hΩ) hcont hM
  obtain ⟨B, hB_lt, hB_le⟩ :=
    exists_uniform_iteratedDeriv_bound_lt_of_exp_type hF_diff hΩ hM_pos hF_bd hN
  have hfeq : φ₀ = fun t : ℝ ↦ F (t : ℂ) := funext fun t ↦ (hF_eq t).symm
  have hB_le' : ∀ t : ℝ, ‖iteratedDeriv N φ₀ t‖ ≤ B := by
    rw [hfeq]; exact hB_le
  have hrew : seqConv (filterPow deltaFilter N) (sampleSeq T_S φ₀) k =
      (MeasureTheory.bwdDiff T_S)^[N] φ₀ ((k : ℝ) * T_S) := by
    rw [seqConv_filterPow_deltaFilter_apply, MeasureTheory.iteratedBwdDiff_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sampleSeq_apply, sub_mul]
  rw [hrew]
  have hdiff_le :=
    MeasureTheory.norm_iteratedBwdDiff_le_of_norm_iteratedDeriv_le
      (hbl.contDiff_top_of_continuous hcont) N hB_le' T_S ((k : ℝ) * T_S)
  rw [abs_of_pos hT] at hdiff_le
  calc
    ‖(MeasureTheory.bwdDiff T_S)^[N] φ₀ ((k : ℝ) * T_S)‖
      ≤ T_S ^ N * B := hdiff_le
    _ < T_S ^ N * ((Ω_B * Real.exp 1) ^ N * M) :=
      mul_lt_mul_of_pos_left hB_lt (pow_pos hT N)
    _ = (T_S * Ω_B * Real.exp 1) ^ N * M := by
      rw [mul_pow, mul_pow]
      ring

/-! ## Section 2: Multiband Filter $\Psi_{\Omega_{\mathsf{C}}}$ and $N$-th Order Filter (Eq. (6)) -/

instance instCommutativeFilterConv : Std.Commutative filterConv :=
  ⟨filterConv_comm⟩

instance instAssociativeFilterConv : Std.Associative filterConv :=
  ⟨filterConv_assoc⟩

/-- Convolution power distributes over `filterConv`: $(h_1 \ast h_2)^N = h_1^N \ast h_2^N$. -/
theorem filterPow_filterConv (h₁ h₂ : ℤ →₀ ℂ) (N : ℕ) :
    filterPow (filterConv h₁ h₂) N = filterConv (filterPow h₁ N) (filterPow h₂ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [filterPow_succ, ih, filterPow_succ, filterPow_succ]
    calc
      filterConv (filterConv h₁ h₂) (filterConv (filterPow h₁ N) (filterPow h₂ N))
        = filterConv h₁ (filterConv h₂ (filterConv (filterPow h₁ N) (filterPow h₂ N))) :=
        filterConv_assoc _ _ _
      _ = filterConv h₁ (filterConv (filterConv h₂ (filterPow h₁ N)) (filterPow h₂ N)) := by
        rw [← filterConv_assoc h₂ (filterPow h₁ N) (filterPow h₂ N)]
      _ = filterConv h₁ (filterConv (filterConv (filterPow h₁ N) h₂) (filterPow h₂ N)) := by
        rw [filterConv_comm h₂ (filterPow h₁ N)]
      _ = filterConv h₁ (filterConv (filterPow h₁ N) (filterConv h₂ (filterPow h₂ N))) := by
        rw [filterConv_assoc (filterPow h₁ N) h₂ (filterPow h₂ N)]
      _ = filterConv (filterConv h₁ (filterPow h₁ N)) (filterConv h₂ (filterPow h₂ N)) := by
        rw [← filterConv_assoc h₁ (filterPow h₁ N) (filterConv h₂ (filterPow h₂ N))]

/-- Multiband annihilating FIR filter $\Psi_S = \bigast_{p \in S} \psi_p$ over a finite set of
band indices $S \subseteq \mathbb{I}_P$ (Lemma 1, Equation (6), `\label{eq:psi}`;
Supplementary Material Equation (S1)). -/
def multibandFilter {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) : ℤ →₀ ℂ :=
  Finset.fold filterConv deltaZeroFilter (fun p ↦ singleBandFilter (ω p) T_S) S

theorem multibandFilter_def {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) :
    multibandFilter T_S S ω =
      Finset.fold filterConv deltaZeroFilter (fun p ↦ singleBandFilter (ω p) T_S) S := by
  unfold multibandFilter; rfl

@[simp]
theorem multibandFilter_empty {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) :
    multibandFilter T_S ∅ ω = deltaZeroFilter := by
  unfold multibandFilter
  exact Finset.fold_empty

theorem multibandFilter_insert {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    {p : Fin P} (hp : p ∉ S) :
    multibandFilter T_S (insert p S) ω =
      filterConv (singleBandFilter (ω p) T_S) (multibandFilter T_S S ω) := by
  unfold multibandFilter
  exact Finset.fold_insert hp

@[simp]
theorem multibandFilter_singleton {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (p : Fin P) :
    multibandFilter T_S {p} ω = singleBandFilter (ω p) T_S := by
  change multibandFilter T_S (insert p ∅) ω = singleBandFilter (ω p) T_S
  rw [multibandFilter_insert T_S ∅ ω (Finset.notMem_empty p),
    multibandFilter_empty, filterConv_deltaZeroFilter]

/-- Factoring out the $p$-th single-band filter $\psi_p$ from $\Psi_S$:
for $p \in S$, $\Psi_S = \Psi_{S \setminus \{p\}} \ast \psi_p$. -/
theorem multibandFilter_eq_filterConv_erase {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) {p : Fin P} (hp : p ∈ S) :
    multibandFilter T_S S ω =
      filterConv (multibandFilter T_S (S.erase p) ω) (singleBandFilter (ω p) T_S) := by
  conv_lhs => rw [← Finset.insert_erase hp]
  rw [multibandFilter_insert T_S (S.erase p) ω (Finset.notMem_erase p S), filterConv_comm]

/-- $N$-th order power factorization: for $p \in S$,
$\Psi_S^N = \Psi_{S \setminus \{p\}}^N \ast \psi_p^N$. -/
theorem filterPow_multibandFilter_eq_filterConv_erase {P : ℕ} (T_S : ℝ)
    (S : Finset (Fin P)) (ω : Fin P → ℝ) {p : Fin P} (hp : p ∈ S) (N : ℕ) :
    filterPow (multibandFilter T_S S ω) N =
      filterConv (filterPow (multibandFilter T_S (S.erase p) ω) N)
        (filterPow (singleBandFilter (ω p) T_S) N) := by
  rw [multibandFilter_eq_filterConv_erase T_S S ω hp, filterPow_filterConv]

/-- Full $P$-band multiband filter $\Psi_{\Omega_{\mathsf{C}}} = \psi_0 \ast \dots \ast \psi_{P-1}$
(Lemma 1, Equation (6), `\label{eq:psi}`). -/
def fullMultibandFilter {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) : ℤ →₀ ℂ :=
  multibandFilter T_S Finset.univ ω

theorem fullMultibandFilter_def {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) :
    fullMultibandFilter T_S ω = multibandFilter T_S Finset.univ ω := by
  unfold fullMultibandFilter; rfl

/-- Punctured multiband filter $\Psi_{\Omega_{\mathsf{C}}^{[p]}}$ excluding band $p$, corresponding
to $\Omega_{\mathsf{C}}^{[p]} = \Omega_{\mathsf{C}} \setminus \{\omega_p\}$ (§II-A, line 158;
Supplementary Material line 338). -/
def puncturedMultibandFilter {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (p : Fin P) : ℤ →₀ ℂ :=
  multibandFilter T_S (Finset.univ.erase p) ω

theorem puncturedMultibandFilter_def {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (p : Fin P) :
    puncturedMultibandFilter T_S ω p = multibandFilter T_S (Finset.univ.erase p) ω := by
  unfold puncturedMultibandFilter; rfl

theorem fullMultibandFilter_eq_filterConv_punctured {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ)
    (p : Fin P) :
    fullMultibandFilter T_S ω =
      filterConv (puncturedMultibandFilter T_S ω p) (singleBandFilter (ω p) T_S) :=
  multibandFilter_eq_filterConv_erase T_S Finset.univ ω (Finset.mem_univ p)

theorem filterPow_fullMultibandFilter_eq_filterConv_punctured {P : ℕ} (T_S : ℝ)
    (ω : Fin P → ℝ) (p : Fin P) (N : ℕ) :
    filterPow (fullMultibandFilter T_S ω) N =
      filterConv (filterPow (puncturedMultibandFilter T_S ω p) N)
        (filterPow (singleBandFilter (ω p) T_S) N) :=
  filterPow_multibandFilter_eq_filterConv_erase T_S Finset.univ ω (Finset.mem_univ p) N

/-! ## Section 3: Elementary Symmetric Polynomial Representation & Frequency Response (Eq. (S3)) -/

/-- Degree-$k$ elementary symmetric polynomial $a_S^k$ in the carrier exponentials
$\{e^{-\jmath \omega_q T_{\mathsf{S}}}\}_{q \in S}$ (§II-A, lines 168–173; Supplementary Material
Equation (S3), `\label{eq:Psi_elem_a}`):
$$a_S^k = \sum_{\substack{A \subseteq S \\ \#A = k}}
  \prod_{q \in A} e^{-\jmath \omega_q T_{\mathsf{S}}}.$$ -/
def freqElemSymm {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) (k : ℕ) : ℂ :=
  ∑ A ∈ S.powersetCard k, ∏ q ∈ A, Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ))

theorem freqElemSymm_def {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) (k : ℕ) :
    freqElemSymm T_S S ω k =
      ∑ A ∈ S.powersetCard k, ∏ q ∈ A, Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ)) := by
  unfold freqElemSymm; rfl

/-- Bridge between `freqElemSymm` and Mathlib's `Multiset.esymm` via `Finset.esymm_map_val`. -/
theorem freqElemSymm_eq_esymm {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (k : ℕ) :
    freqElemSymm T_S S ω k =
      (S.val.map fun q ↦ Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ))).esymm k := by
  unfold freqElemSymm
  exact (Finset.esymm_map_val
    (fun q ↦ Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ))) S k).symm

@[simp]
theorem freqElemSymm_zero {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) :
    freqElemSymm T_S S ω 0 = 1 := by
  simp [freqElemSymm]

theorem freqElemSymm_of_card_lt {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    {k : ℕ} (hk : S.card < k) :
    freqElemSymm T_S S ω k = 0 := by
  rw [freqElemSymm_def, Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty]

@[simp]
theorem freqElemSymm_empty_succ {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (k : ℕ) :
    freqElemSymm T_S (∅ : Finset (Fin P)) ω (k + 1) = 0 :=
  freqElemSymm_of_card_lt T_S ∅ ω (by simp)

theorem freqElemSymm_card {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) :
    freqElemSymm T_S S ω S.card =
      ∏ q ∈ S, Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ)) := by
  rw [freqElemSymm_def, Finset.powersetCard_self, Finset.sum_singleton]

@[simp]
theorem norm_freqElemSymm_card {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) :
    ‖freqElemSymm T_S S ω S.card‖ = 1 := by
  rw [freqElemSymm_card, norm_prod]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  exact norm_exp_neg_I_mul_ofReal (ω q) T_S

/-- Pascal/Newton recursion for `freqElemSymm` under `insert p S` ($p \notin S$,
Supplementary Material line 356):
$$a_{S \cup \{p\}}^{k+1} = a_S^k e^{-\jmath \omega_p T_{\mathsf{S}}} + a_S^{k+1}.$$ -/
theorem freqElemSymm_insert {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    {p : Fin P} (hp : p ∉ S) (k : ℕ) :
    freqElemSymm T_S (insert p S) ω (k + 1) =
      freqElemSymm T_S S ω k * Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) +
        freqElemSymm T_S S ω (k + 1) := by
  rw [freqElemSymm_def, Finset.powersetCard_succ_insert hp k]
  have hdisj : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert p)) := by
    rw [Finset.disjoint_left]
    intro A hA hA_img
    rcases Finset.mem_image.mp hA_img with ⟨B, _, rfl⟩
    have hpA : p ∈ insert p B := Finset.mem_insert_self p B
    exact hp ((Finset.mem_powersetCard.mp hA).1 hpA)
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert p) (S.powersetCard k : Set (Finset (Fin P))) := by
    intro A hA B hB hAB
    have hpA : p ∉ A := fun h ↦ hp ((Finset.mem_powersetCard.mp hA).1 h)
    have hpB : p ∉ B := fun h ↦ hp ((Finset.mem_powersetCard.mp hB).1 h)
    have h1 := congrArg (fun C : Finset (Fin P) ↦ C.erase p) hAB
    rwa [Finset.erase_insert hpA, Finset.erase_insert hpB] at h1
  rw [Finset.sum_image hinj]
  have hprod : (∑ A ∈ S.powersetCard k,
      ∏ q ∈ insert p A, Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ))) =
      freqElemSymm T_S S ω k * Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) := by
    rw [freqElemSymm_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hpA : p ∉ A := fun h ↦ hp ((Finset.mem_powersetCard.mp hA).1 h)
    rw [Finset.prod_insert hpA, mul_comm]
  rw [hprod, ← freqElemSymm_def, add_comm]

/-- Recursive decomposition of `freqElemSymm` with respect to erasing $p \in S$
(Supplementary Material line 356):
$$a_S^{k+1} =
  a_{S \setminus \{p\}}^k e^{-\jmath \omega_p T_{\mathsf{S}}} + a_{S \setminus \{p\}}^{k+1}.$$ -/
theorem freqElemSymm_eq_add_erase {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    {p : Fin P} (hp : p ∈ S) (k : ℕ) :
    freqElemSymm T_S S ω (k + 1) =
      freqElemSymm T_S (S.erase p) ω k * Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) +
        freqElemSymm T_S (S.erase p) ω (k + 1) := by
  conv_lhs => rw [← Finset.insert_erase hp]
  exact freqElemSymm_insert T_S (S.erase p) ω (Finset.notMem_erase p S) k

alias freqElemSymm_erase_add := freqElemSymm_eq_add_erase

theorem filterConv_singleBandFilter_apply (ω₀ T_S : ℝ) (h : ℤ →₀ ℂ) (k : ℤ) :
    filterConv (singleBandFilter ω₀ T_S) h k =
      h k - Complex.exp (-Complex.I * (ω₀ : ℂ) * (T_S : ℂ)) * h (k - 1) := by
  rw [singleBandFilter_eq_add_single, filterConv_add_left, Finsupp.add_apply,
    filterConv_single_left, filterConv_single_left, sub_zero]
  ring

/-- Vanishing of $\Psi_S[k]$ for negative indices $k < 0$. -/
theorem multibandFilter_of_neg {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    {k : ℤ} (hk : k < 0) :
    multibandFilter T_S S ω k = 0 := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    have hne : k ≠ 0 := by omega
    simp [hne]
  | @insert p S hp ih =>
    rw [multibandFilter_insert T_S S ω hp, filterConv_singleBandFilter_apply,
      ih hk, ih (by omega : k - 1 < 0), mul_zero, sub_zero]

/-- **Equation (S3)** (`\label{eq:Psi_elem_a}`, §II-A, line 168; Supplementary Material line 354):
Filter coefficients of $\Psi_S$ in terms of the elementary symmetric polynomials $a_S^k$:
$$\Psi_S[k] = (-1)^k a_S^k \quad (k \in \mathbb{N}).$$ -/
@[simp]
theorem multibandFilter_natCast {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    (k : ℕ) :
    multibandFilter T_S S ω (k : ℤ) = (-1 : ℂ) ^ k * freqElemSymm T_S S ω k := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ m =>
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [multibandFilter_empty, deltaZeroFilter_apply, hne, ↓reduceIte,
        freqElemSymm_empty_succ, mul_zero]
  | @insert p S hp ih =>
    rw [multibandFilter_insert T_S S ω hp, filterConv_singleBandFilter_apply]
    cases k with
    | zero =>
      have hneg : multibandFilter T_S S ω (((0 : ℕ) : ℤ) - 1) = 0 :=
        multibandFilter_of_neg T_S S ω (by omega)
      rw [hneg, ih 0]
      simp
    | succ m =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hsub, ih (m + 1), ih m, freqElemSymm_insert T_S S ω hp m, pow_succ]
      ring

@[simp]
theorem multibandFilter_zero {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ) :
    multibandFilter T_S S ω 0 = 1 := by
  simpa using multibandFilter_natCast T_S S ω 0

/-- Vanishing of $\Psi_S[k]$ for indices $k > \#S$. -/
theorem multibandFilter_of_card_lt {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    {k : ℤ} (hk : (S.card : ℤ) < k) :
    multibandFilter T_S S ω k = 0 := by
  have hk_nonneg : 0 ≤ k := by omega
  have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hlt : S.card < k.toNat := by omega
  rw [← hcast, multibandFilter_natCast, freqElemSymm_of_card_lt T_S S ω hlt, mul_zero]

theorem multibandFilter_support_subset {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) :
    (multibandFilter T_S S ω).support ⊆
      (Finset.range (S.card + 1)).image (fun j : ℕ ↦ (j : ℤ)) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  by_cases hneg : k < 0
  · exact False.elim (hk (multibandFilter_of_neg T_S S ω hneg))
  · by_cases hgt : (S.card : ℤ) < k
    · exact False.elim (hk (multibandFilter_of_card_lt T_S S ω hgt))
    · have hk0 : 0 ≤ k := not_lt.mp hneg
      have hkle : k.toNat ≤ S.card := by omega
      exact Finset.mem_image.mpr
        ⟨k.toNat, Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), Int.toNat_of_nonneg hk0⟩

/-- **Equation (S3) magnitude bound** (`\label{eq:Psi_elem_a}`, §II-A, line 184; Supplementary
Material line 354):
$$\|a_S^k\| \le \binom{\#S}{k}.$$ -/
theorem norm_freqElemSymm_le_choose {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (k : ℕ) :
    ‖freqElemSymm T_S S ω k‖ ≤ (S.card.choose k : ℝ) := by
  rw [freqElemSymm_def]
  calc
    ‖∑ A ∈ S.powersetCard k, ∏ q ∈ A, Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ))‖
      ≤ ∑ A ∈ S.powersetCard k, ‖∏ q ∈ A, Complex.exp (-Complex.I * (ω q : ℂ) * (T_S : ℂ))‖ :=
      norm_sum_le _ _
    _ = ∑ _A ∈ S.powersetCard k, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [norm_prod]
      exact Finset.prod_eq_one fun q _ ↦ norm_exp_neg_I_mul_ofReal (ω q) T_S
    _ = (S.card.choose k : ℝ) := by
      simp [Finset.card_powersetCard]

theorem norm_multibandFilter_natCast_le_choose {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (k : ℕ) :
    ‖multibandFilter T_S S ω (k : ℤ)‖ ≤ (S.card.choose k : ℝ) := by
  rw [multibandFilter_natCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_freqElemSymm_le_choose T_S S ω k

/-- Frequency response of $\Psi_S$ evaluated on $e^{-\jmath \xi k T_{\mathsf{S}}}$
(Supplementary Material line 351):
$$\sum_{k=0}^{\#S} \Psi_S[k] e^{-\jmath \xi k T_{\mathsf{S}}} =
  \prod_{p \in S} \left(1 - e^{-\jmath (\xi + \omega_p) T_{\mathsf{S}}}\right).$$ -/
theorem multibandFilter_freqResponse_neg {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (ξ : ℝ) :
    (∑ k ∈ Finset.range (S.card + 1),
      multibandFilter T_S S ω (k : ℤ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (k : ℂ) * (T_S : ℂ))) =
      ∏ p ∈ S, (1 - Complex.exp (-Complex.I * ((ξ : ℂ) + (ω p : ℂ)) * (T_S : ℂ))) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.card_insert_of_notMem hp, Finset.prod_insert hp, ← ih]
    let E : ℕ → ℂ := fun k ↦
      multibandFilter T_S S ω (k : ℤ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (k : ℂ) * (T_S : ℂ))
    have hE_top : multibandFilter T_S S ω ((S.card + 1 : ℕ) : ℤ) = 0 :=
      multibandFilter_of_card_lt T_S S ω (by omega)
    rw [Finset.sum_range_succ' _ (S.card + 1)]
    have hzero : multibandFilter T_S (insert p S) ω ((0 : ℕ) : ℤ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * ((0 : ℕ) : ℂ) * (T_S : ℂ)) = E 0 := by
      simp [E]
    rw [hzero]
    have hstep : (∑ k ∈ Finset.range (S.card + 1),
        multibandFilter T_S (insert p S) ω ((k + 1 : ℕ) : ℤ) *
          Complex.exp (-Complex.I * (ξ : ℂ) * ((k + 1 : ℕ) : ℂ) * (T_S : ℂ))) =
        (∑ k ∈ Finset.range (S.card + 1), E (k + 1)) -
          Complex.exp (-Complex.I * ((ξ : ℂ) + (ω p : ℂ)) * (T_S : ℂ)) *
            ∑ k ∈ Finset.range (S.card + 1), E k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multibandFilter_insert T_S S ω hp, filterConv_singleBandFilter_apply]
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [hsub]
      dsimp only [E]
      have hexp :
          Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * ((k + 1 : ℕ) : ℂ) * (T_S : ℂ)) =
          Complex.exp (-Complex.I * ((ξ : ℂ) + (ω p : ℂ)) * (T_S : ℂ)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (multibandFilter T_S S ω ((k + 1 : ℕ) : ℤ) -
            Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) *
              multibandFilter T_S S ω (k : ℤ)) *
            Complex.exp (-Complex.I * (ξ : ℂ) * ((k + 1 : ℕ) : ℂ) * (T_S : ℂ))
          = multibandFilter T_S S ω ((k + 1 : ℕ) : ℤ) *
              Complex.exp (-Complex.I * (ξ : ℂ) * ((k + 1 : ℕ) : ℂ) * (T_S : ℂ)) -
            multibandFilter T_S S ω (k : ℤ) *
              (Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) *
                Complex.exp (-Complex.I * (ξ : ℂ) * ((k + 1 : ℕ) : ℂ) * (T_S : ℂ))) := by
          ring
        _ = multibandFilter T_S S ω ((k + 1 : ℕ) : ℤ) *
              Complex.exp (-Complex.I * (ξ : ℂ) * ((k + 1 : ℕ) : ℂ) * (T_S : ℂ)) -
            Complex.exp (-Complex.I * ((ξ : ℂ) + (ω p : ℂ)) * (T_S : ℂ)) *
              (multibandFilter T_S S ω (k : ℤ) *
                Complex.exp (-Complex.I * (ξ : ℂ) * (k : ℂ) * (T_S : ℂ))) := by
          rw [hexp]; ring
    rw [hstep]
    have hshift : (∑ k ∈ Finset.range (S.card + 1), E (k + 1)) + E 0 =
        ∑ k ∈ Finset.range (S.card + 1), E k := by
      have h1 := Finset.sum_range_succ' E (S.card + 1)
      have h2 := Finset.sum_range_succ E (S.card + 1)
      have hE_top' : E (S.card + 1) = 0 := by
        dsimp only [E]
        rw [hE_top, zero_mul]
      rw [hE_top', add_zero] at h2
      exact h1.symm.trans h2
    change (∑ k ∈ Finset.range (S.card + 1), E (k + 1)) -
        Complex.exp (-Complex.I * ((ξ : ℂ) + (ω p : ℂ)) * (T_S : ℂ)) *
          (∑ k ∈ Finset.range (S.card + 1), E k) + E 0 =
      (1 - Complex.exp (-Complex.I * ((ξ : ℂ) + (ω p : ℂ)) * (T_S : ℂ))) *
        ∑ k ∈ Finset.range (S.card + 1), E k
    linear_combination hshift

/-- Frequency response of $\Psi_S$ to a negative-frequency carrier
$x[k] = e^{-\jmath \xi k T_{\mathsf{S}}}$ evaluated at $k = 0$ (Supplementary Material line 351),
vanishing at every $\xi = \omega_p$ ($p \in S$):
$$\sum_{k=0}^{\#S} \Psi_S[k] e^{\jmath \xi k T_{\mathsf{S}}} =
  \prod_{p \in S} \left(1 - e^{-\jmath (\omega_p - \xi) T_{\mathsf{S}}}\right).$$ -/
theorem multibandFilter_freqResponse {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (ξ : ℝ) :
    (∑ k ∈ Finset.range (S.card + 1),
      multibandFilter T_S S ω (k : ℤ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (k : ℂ) * (T_S : ℂ))) =
      ∏ p ∈ S, (1 - Complex.exp (-Complex.I * ((ω p : ℂ) - (ξ : ℂ)) * (T_S : ℂ))) := by
  have h := multibandFilter_freqResponse_neg T_S S ω (-ξ)
  push_cast at h
  convert h using 2 with k _ p _ <;> ring_nf

/-! ## Section 4: Composition Vectors $\mathcal{V}(N, k)$ and $N$-th Order Filter (Eq. (10)) -/

/-- Set of length-$N$ composition vectors $\mathcal{V}(N, k)$ with entries in $\{0, \dots, M\}$
summing to $k$ (§II-A, line 178; Supplementary Material Equation (S5), `\label{eq:Psi_Na}`):
$$\mathcal{V}(N, k) = \left\{\mathbf{v} \in \{0, \dots, M\}^N \;\middle|\;
  \sum_{i=0}^{N-1} v_i = k\right\}.$$ -/
def compVectors (N M k : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (M + 1)).filter fun v ↦ ∑ i : Fin N, v i = k

theorem mem_compVectors {N M k : ℕ} {v : Fin N → ℕ} :
    v ∈ compVectors N M k ↔ (∀ i : Fin N, v i ≤ M) ∧ ∑ i : Fin N, v i = k := by
  simp only [compVectors, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

@[simp]
theorem compVectors_zero_zero (M : ℕ) :
    compVectors 0 M 0 = {Fin.elim0} := by
  ext v
  simp only [mem_compVectors, IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.sum_empty,
    true_and, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim v Fin.elim0, fun _ ↦ trivial⟩

theorem compVectors_zero_of_pos (M : ℕ) {k : ℕ} (hk : 0 < k) :
    compVectors 0 M k = ∅ := by
  ext v
  simp only [mem_compVectors, Finset.univ_eq_empty, Finset.sum_empty, Finset.notMem_empty,
    iff_false, not_and]
  intro _
  omega

theorem compVectors_eq_empty_of_gt {N M k : ℕ} (hk : N * M < k) :
    compVectors N M k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_compVectors] at hv
  have hle : ∑ i : Fin N, v i ≤ N * M := by
    calc
      ∑ i : Fin N, v i ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ ↦ hv.1 i
      _ = N * M := by simp
  omega

/-- General recursive decomposition of $\sum_{\mathbf{v} \in \mathcal{V}(N+1, k)} \prod_i f(v_i)$
by splitting off the head coordinate $j = v_0 \in \{0, \dots, k\}$ whenever $f(j) = 0$ for
$j > M$. -/
theorem sum_compVectors_succ_prod_eq_sum_range {R : Type*} [CommSemiring R]
    (f : ℕ → R) (N M k : ℕ) (hf : ∀ j, M < j → f j = 0) :
    (∑ v ∈ compVectors (N + 1) M k, ∏ i : Fin (N + 1), f (v i)) =
      ∑ j ∈ Finset.range (k + 1),
        f j * ∑ w ∈ compVectors N M (k - j), ∏ i : Fin N, f (w i) := by
  let J : Finset ℕ := (Finset.range (M + 1)).filter (· ≤ k)
  have hbij : (∑ v ∈ compVectors (N + 1) M k, ∏ i : Fin (N + 1), f (v i)) =
      ∑ p ∈ J.sigma (fun j ↦ compVectors N M (k - j)),
        f p.1 * ∏ i : Fin N, f (p.2 i) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨j, w⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        mem_compVectors] at hp
      dsimp only at hp
      rw [mem_compVectors]
      refine ⟨fun i ↦ Fin.cases hp.1.1 (fun idx ↦ hp.2.1 idx) i, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hj_le : j ≤ k := hp.1.2
      have hw_sum : ∑ i : Fin N, w i = k - j := hp.2.2
      omega
    · rintro ⟨j₁, w₁⟩ _ ⟨j₂, w₂⟩ _ hEq
      have hj : j₁ = j₂ := by
        simpa using congrFun hEq 0
      subst hj
      refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      simpa using congrFun hEq i.succ
    · intro v hv
      rw [mem_compVectors] at hv
      refine ⟨⟨v 0, Fin.tail v⟩, ?_, Fin.cons_self_tail v⟩
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        mem_compVectors]
      dsimp only [Fin.tail]
      have hsum : v 0 + ∑ i : Fin N, v i.succ = k := by
        rw [← Fin.sum_univ_succ, hv.2]
      refine ⟨⟨hv.1 0, by omega⟩, ⟨fun i ↦ hv.1 i.succ, by omega⟩⟩
    · rintro ⟨j, w⟩ _
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
  rw [hbij, Finset.sum_sigma]
  simp_rw [← Finset.mul_sum]
  have hsub : J ⊆ Finset.range (k + 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
  refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
  have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hj_gt : M < j := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)), hj_le⟩)
  rw [hf j hj_gt, zero_mul]

/-- Vanishing of $\Psi_S^N[k]$ for negative indices $k < 0$. -/
theorem filterPow_multibandFilter_of_neg {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N : ℕ) {k : ℤ} (hk : k < 0) :
    filterPow (multibandFilter T_S S ω) N k = 0 := by
  induction N generalizing k with
  | zero =>
    have hne : k ≠ 0 := by omega
    simp [hne]
  | succ N ih =>
    rw [filterPow_succ,
      filterConv_apply_of_subset _ _ (multibandFilter_support_subset T_S S ω)]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rcases Finset.mem_image.mp hn with ⟨j, _, rfl⟩
    rw [ih (by omega : k - (j : ℤ) < 0), mul_zero]

/-- **Equation (10) / (S5)** (`\label{eq:Psi_Na}`, §II-A, line 176; Supplementary Material
line 376):
Closed-form expansion of the $N$-th order multiband filter coefficients $\Psi_S^N[k]$ in terms of
elementary symmetric polynomials $a_S^{v_i}$ over composition vectors
$\mathbf{v} \in \mathcal{V}(N, k)$:
$$\Psi_S^N[k] = (-1)^k \sum_{\mathbf{v} \in \mathcal{V}(N, k)} \prod_{i=0}^{N-1} a_S^{v_i}.$$ -/
theorem filterPow_multibandFilter_natCast {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N k : ℕ) :
    filterPow (multibandFilter T_S S ω) N (k : ℤ) =
      (-1 : ℂ) ^ k *
        ∑ v ∈ compVectors N S.card k, ∏ i : Fin N, freqElemSymm T_S S ω (v i) := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ m =>
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [filterPow_zero, deltaZeroFilter_apply, hne, ↓reduceIte,
        compVectors_zero_of_pos S.card (Nat.succ_pos m), Finset.sum_empty, mul_zero]
  | succ N ih =>
    rw [filterPow_succ,
      filterConv_apply_of_subset _ _ (multibandFilter_support_subset T_S S ω),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    have htrunc :
        (∑ j ∈ Finset.range (S.card + 1),
          multibandFilter T_S S ω (j : ℤ) *
            filterPow (multibandFilter T_S S ω) N ((k : ℤ) - (j : ℤ))) =
        ∑ j ∈ Finset.range (k + 1),
          multibandFilter T_S S ω (j : ℤ) *
            filterPow (multibandFilter T_S S ω) N (((k - j : ℕ) : ℤ)) := by
      let J : Finset ℕ := (Finset.range (S.card + 1)).filter (· ≤ k)
      have hsub₁ : J ⊆ Finset.range (S.card + 1) := Finset.filter_subset _ _
      have hsub₂ : J ⊆ Finset.range (k + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      rw [← Finset.sum_subset hsub₁, ← Finset.sum_subset hsub₂]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := (Finset.mem_filter.mp hj).2
        have hcast : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) :=
          (Int.ofNat_sub hj_le).symm
        rw [hcast]
      · intro j hj hnot
        have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hj_gt : S.card < j := by
          by_contra hle
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)), hj_le⟩)
        rw [multibandFilter_of_card_lt T_S S ω (by exact_mod_cast hj_gt), zero_mul]
      · intro j hj hnot
        have hj_gt : k < j := by
          by_contra hle
          exact hnot (Finset.mem_filter.mpr ⟨hj, not_lt.mp hle⟩)
        rw [filterPow_multibandFilter_of_neg T_S S ω N (by omega : (k : ℤ) - (j : ℤ) < 0),
          mul_zero]
    rw [htrunc, sum_compVectors_succ_prod_eq_sum_range (freqElemSymm T_S S ω) N S.card k
      (fun _ h ↦ freqElemSymm_of_card_lt T_S S ω h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [multibandFilter_natCast, ih (k - j)]
    have hpow : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - j) = (-1 : ℂ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc
      ((-1 : ℂ) ^ j * freqElemSymm T_S S ω j) *
          ((-1 : ℂ) ^ (k - j) *
            ∑ w ∈ compVectors N S.card (k - j), ∏ i : Fin N, freqElemSymm T_S S ω (w i))
        = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - j)) *
          (freqElemSymm T_S S ω j *
            ∑ w ∈ compVectors N S.card (k - j), ∏ i : Fin N, freqElemSymm T_S S ω (w i)) := by
        ring
      _ = (-1 : ℂ) ^ k *
          (freqElemSymm T_S S ω j *
            ∑ w ∈ compVectors N S.card (k - j), ∏ i : Fin N, freqElemSymm T_S S ω (w i)) := by
        rw [hpow]

/-- Vanishing of $\Psi_S^N[k]$ for indices $k > N \cdot \#S$. -/
theorem filterPow_multibandFilter_of_gt {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N : ℕ) {k : ℤ} (hk : (N * S.card : ℤ) < k) :
    filterPow (multibandFilter T_S S ω) N k = 0 := by
  have hnonneg : (0 : ℤ) ≤ (N * S.card : ℤ) := by positivity
  have hk_nonneg : 0 ≤ k := le_of_lt (lt_of_le_of_lt hnonneg hk)
  have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hgt : N * S.card < k.toNat := by
    have hk' : ((N * S.card : ℕ) : ℤ) < ((k.toNat : ℕ) : ℤ) := by
      push_cast
      rwa [hcast]
    exact Nat.cast_lt.mp hk'
  rw [← hcast, filterPow_multibandFilter_natCast, compVectors_eq_empty_of_gt hgt,
    Finset.sum_empty, mul_zero]

/-- Support of $\Psi_S^N$ is contained in $\{0, \dots, N \cdot \#S\}$. -/
theorem filterPow_multibandFilter_support_subset {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N : ℕ) :
    (filterPow (multibandFilter T_S S ω) N).support ⊆
      (Finset.range (N * S.card + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  by_cases hneg : k < 0
  · exact False.elim (hk (filterPow_multibandFilter_of_neg T_S S ω N hneg))
  · by_cases hgt : (N * S.card : ℤ) < k
    · exact False.elim (hk (filterPow_multibandFilter_of_gt T_S S ω N hgt))
    · have hk0 : 0 ≤ k := not_lt.mp hneg
      have hkle : k.toNat ≤ N * S.card := by
        have hle : ((k.toNat : ℕ) : ℤ) ≤ ((N * S.card : ℕ) : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg hk0]
          exact not_lt.mp hgt
        exact Nat.cast_le.mp hle
      rw [Finset.mem_map]
      exact ⟨k.toNat, Finset.mem_range.mpr (Nat.lt_succ_of_le hkle),
        Int.toNat_of_nonneg hk0⟩

/-- Leading tap of $\Psi_S^N$: $\Psi_S^N[0] = 1$. -/
@[simp]
theorem filterPow_multibandFilter_zero {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N : ℕ) :
    filterPow (multibandFilter T_S S ω) N 0 = 1 := by
  have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  rw [h0, filterPow_multibandFilter_natCast]
  have hcomp : compVectors N S.card 0 = {fun _ : Fin N ↦ 0} := by
    ext v
    rw [mem_compVectors, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    constructor
    · rintro ⟨_, h2⟩
      funext i
      exact h2 i (Finset.mem_univ i)
    · rintro rfl
      exact ⟨fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl⟩
  rw [hcomp]
  simp

/-- Top composition vector set $\mathcal{V}(N, N M) = \{(M, \dots, M)\}$. -/
theorem compVectors_top (N M : ℕ) :
    compVectors N M (N * M) = {fun _ : Fin N ↦ M} := by
  ext v
  rw [mem_compVectors, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hsum⟩
    have hM : N * M = ∑ _i : Fin N, M := by simp
    rw [hM] at hsum
    have hEq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum
    funext i
    exact hEq i (Finset.mem_univ i)
  · rintro rfl
    refine ⟨fun _ ↦ le_rfl, by simp⟩

/-- Trailing tap of $\Psi_S^N$ at $k = N \cdot \#S$:
$\Psi_S^N[N \cdot \#S] = (-1)^{N \cdot \#S} (a_S^{\#S})^N$. -/
theorem filterPow_multibandFilter_top {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N : ℕ) :
    filterPow (multibandFilter T_S S ω) N (N * S.card : ℤ) =
      (-1 : ℂ) ^ (N * S.card) * (freqElemSymm T_S S ω S.card) ^ N := by
  have hcast : (N * S.card : ℤ) = ((N * S.card : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, filterPow_multibandFilter_natCast, compVectors_top]
  simp

/-- The trailing tap $\Psi_S^N[N \cdot \#S]$ has unit magnitude (guaranteeing non-zero division in
Algorithm 1 normalization). -/
@[simp]
theorem norm_filterPow_multibandFilter_top {P : ℕ} (T_S : ℝ) (S : Finset (Fin P))
    (ω : Fin P → ℝ) (N : ℕ) :
    ‖filterPow (multibandFilter T_S S ω) N (N * S.card : ℤ)‖ = 1 := by
  rw [filterPow_multibandFilter_top]
  simp

/-! ## Section 5: Supplementary Material Demodulation Identity (Eq. (8) / (S2)) -/

/-- **Equation (8) / (S2)** (`\label{eq:Psi_vphi}` / `\label{eq:Psi_vphi_a}`, §II-A, line 161;
Supplementary Material line 348):
For any $p \in S$ and filter order $N \in \mathbb{N}$, convolving $\Psi_S^N$ with the $p$-th
modulated baseband sequence
$\widetilde{\varphi}_p[k] = \varphi_p(k T_{\mathsf{S}}) e^{-\jmath \omega_p k T_{\mathsf{S}}}$
factors out $\psi_p^N$ as an $N$-th order baseband finite difference $\Delta^N \ast \varphi_p$
re-modulated to $\omega_p$:
$$(\Psi_S^N \ast \widetilde{\varphi}_p)[k] =
  \left(\Psi_{S \setminus \{p\}}^N \ast
    \left[(\Delta^N \ast \varphi_p)[m]\,
      e^{-\jmath \omega_p m T_{\mathsf{S}}}\right]\right)[k].$$ -/
theorem seqConv_filterPow_multibandFilter_modulatedBasebandSeq
    {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    (φ : Fin P → ℝ → ℂ) {p : Fin P} (hp : p ∈ S) (N : ℕ) (k : ℤ) :
    seqConv (filterPow (multibandFilter T_S S ω) N)
      (modulatedBasebandSeq T_S (ω p) (φ p)) k =
      seqConv (filterPow (multibandFilter T_S (S.erase p) ω) N)
        (fun m : ℤ ↦ seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) m *
          Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ))) k := by
  rw [filterPow_multibandFilter_eq_filterConv_erase T_S S ω hp N, seqConv_filterConv]
  congr 2
  funext m
  rw [seqConv_filterPow_singleBandFilter, mul_comm]

/-- **Base case $N = 1$** of the Supplementary Material demodulation identity
(Supplementary Material lines 357–362):
$$(\Psi_S \ast \widetilde{\varphi}_p)[k] =
  \left(\Psi_{S \setminus \{p\}} \ast
    \left[(\Delta \ast \varphi_p)[m]\, e^{-\jmath \omega_p m T_{\mathsf{S}}}\right]\right)[k].$$ -/
theorem seqConv_multibandFilter_modulatedBasebandSeq
    {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    (φ : Fin P → ℝ → ℂ) {p : Fin P} (hp : p ∈ S) (k : ℤ) :
    seqConv (multibandFilter T_S S ω) (modulatedBasebandSeq T_S (ω p) (φ p)) k =
      seqConv (multibandFilter T_S (S.erase p) ω)
        (fun m : ℤ ↦ seqConv deltaFilter (sampleSeq T_S (φ p)) m *
          Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ))) k := by
  simpa using seqConv_filterPow_multibandFilter_modulatedBasebandSeq T_S S ω φ hp 1 k

/-- **Inductive step $N \implies N + 1$** of the Supplementary Material demodulation identity
(Supplementary Material Equations (S4), (S6), lines 364–392):
Assuming Equation (S2) holds at order $N$, convolving with $\Psi_S$ at order $N + 1$ advances
$\Psi_{S \setminus \{p\}}^N \to \Psi_{S \setminus \{p\}}^{N+1}$ and
$\Delta^N \ast \varphi_p \to \Delta^{N+1} \ast \varphi_p$. -/
theorem seqConv_filterPow_succ_multibandFilter_modulatedBasebandSeq
    {P : ℕ} (T_S : ℝ) (S : Finset (Fin P)) (ω : Fin P → ℝ)
    (φ : Fin P → ℝ → ℂ) {p : Fin P} (hp : p ∈ S) (N : ℕ)
    (ih : ∀ m : ℤ,
      seqConv (filterPow (multibandFilter T_S S ω) N)
        (modulatedBasebandSeq T_S (ω p) (φ p)) m =
        seqConv (filterPow (multibandFilter T_S (S.erase p) ω) N)
          (fun l : ℤ ↦ seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) l *
            Complex.exp (-Complex.I * (ω p : ℂ) * (l : ℂ) * (T_S : ℂ))) m)
    (k : ℤ) :
    seqConv (filterPow (multibandFilter T_S S ω) (N + 1))
      (modulatedBasebandSeq T_S (ω p) (φ p)) k =
      seqConv (filterPow (multibandFilter T_S (S.erase p) ω) (N + 1))
        (fun m : ℤ ↦ seqConv (filterPow deltaFilter (N + 1)) (sampleSeq T_S (φ p)) m *
          Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ))) k := by
  rw [filterPow_succ, seqConv_filterConv]
  have hih : seqConv (filterPow (multibandFilter T_S S ω) N)
      (modulatedBasebandSeq T_S (ω p) (φ p)) =
      seqConv (filterPow (multibandFilter T_S (S.erase p) ω) N)
        (fun l : ℤ ↦ seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) l *
          Complex.exp (-Complex.I * (ω p : ℂ) * (l : ℂ) * (T_S : ℂ))) :=
    funext ih
  rw [hih, ← seqConv_filterConv, multibandFilter_eq_filterConv_erase T_S S ω hp,
    filterConv_assoc, filterConv_comm (singleBandFilter (ω p) T_S),
    ← filterConv_assoc, ← filterPow_succ, seqConv_filterConv]
  congr 1
  funext m
  rw [seqConv_singleBandFilter_apply, filterPow_succ, seqConv_filterConv,
    seqConv_deltaFilter_apply]
  have hexp :
      Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) *
        Complex.exp (-Complex.I * (ω p : ℂ) * ((m - 1 : ℤ) : ℂ) * (T_S : ℂ)) =
        Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) m *
        Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ)) -
      Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) *
        (seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (m - 1) *
          Complex.exp (-Complex.I * (ω p : ℂ) * ((m - 1 : ℤ) : ℂ) * (T_S : ℂ)))
      = seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) m *
          Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ)) -
        seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (m - 1) *
          (Complex.exp (-Complex.I * (ω p : ℂ) * (T_S : ℂ)) *
            Complex.exp (-Complex.I * (ω p : ℂ) * ((m - 1 : ℤ) : ℂ) * (T_S : ℂ))) := by
        ring
    _ = (seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) m -
          seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (m - 1)) *
          Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ)) := by
        rw [hexp]; ring

/-- Full-band specialization of **Equation (8) / (S2)** (`\label{eq:Psi_vphi}`):
$$(\Psi_{\Omega_{\mathsf{C}}}^N \ast \widetilde{\varphi}_p)[k] =
  \left(\Psi_{\Omega_{\mathsf{C}}^{[p]}}^N \ast
    \left[(\Delta^N \ast \varphi_p)[m]\,
      e^{-\jmath \omega_p m T_{\mathsf{S}}}\right]\right)[k].$$ -/
theorem seqConv_filterPow_fullMultibandFilter_modulatedBasebandSeq
    {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (p : Fin P)
    (N : ℕ) (k : ℤ) :
    seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (modulatedBasebandSeq T_S (ω p) (φ p)) k =
      seqConv (filterPow (puncturedMultibandFilter T_S ω p) N)
        (fun m : ℤ ↦ seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) m *
          Complex.exp (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ))) k :=
  seqConv_filterPow_multibandFilter_modulatedBasebandSeq
    T_S Finset.univ ω φ (Finset.mem_univ p) N k

/-! ## Section 6: Equation (9), Vandermonde Identity, Equation (11), and Lemma 1 -/

/-- **Equation (9)** (`\label{eq:normPsiPhi}`, §II-A, line 166):
Pointwise magnitude bound factoring out the $\ell^1$ norm of the punctured filter
$\Psi_{\Omega_{\mathsf{C}}^{[p]}}^N$ and the uniform bound
$B \ge \|\Delta^N \ast \varphi_p\|_\infty$:
$$\left|(\Psi_{\Omega_{\mathsf{C}}}^N \ast \widetilde{\varphi}_p)[k]\right| \le
  \left\|\Psi_{\Omega_{\mathsf{C}}^{[p]}}^N\right\|_1 B.$$ -/
theorem norm_seqConv_fullMultibandFilter_modulatedBasebandSeq_le
    {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (p : Fin P)
    (N : ℕ) {B : ℝ}
    (hB : ∀ m : ℤ, ‖seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) m‖ ≤ B)
    (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (modulatedBasebandSeq T_S (ω p) (φ p)) k‖ ≤
      filterL1Norm (filterPow (puncturedMultibandFilter T_S ω p) N) * B := by
  rw [seqConv_filterPow_fullMultibandFilter_modulatedBasebandSeq]
  refine norm_seqConv_le_filterL1Norm_mul _ (fun m ↦ ?_) k
  have hcast : (-Complex.I * (ω p : ℂ) * (m : ℂ) * (T_S : ℂ)) =
      (-Complex.I * (ω p : ℂ) * ((m : ℝ) : ℂ) * (T_S : ℂ)) := by
    simp
  rw [norm_mul, hcast, norm_exp_neg_I_mul_three_ofReal, mul_one]
  exact hB m

alias norm_seqConv_multibandFilter_modulatedBasebandSeq_le :=
  norm_seqConv_fullMultibandFilter_modulatedBasebandSeq_le

/-- **$N$-fold Vandermonde identity** over `compVectors` (§II-A, lines 182–191):
$$\sum_{\mathbf{v} \in \mathcal{V}(N, k)} \prod_{i=0}^{N-1} \binom{M}{v_i} = \binom{N M}{k}.$$ -/
theorem sum_compVectors_prod_choose (N M k : ℕ) :
    (∑ v ∈ compVectors N M k, ∏ i : Fin N, M.choose (v i)) = (N * M).choose k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ m =>
      rw [compVectors_zero_of_pos M (Nat.succ_pos m)]
      simp [Nat.choose_zero_succ]
  | succ N ih =>
    rw [sum_compVectors_succ_prod_eq_sum_range M.choose N M k
      (fun _ h ↦ Nat.choose_eq_zero_of_lt h)]
    have hrew : (∑ j ∈ Finset.range (k + 1),
        M.choose j * ∑ w ∈ compVectors N M (k - j), ∏ i : Fin N, M.choose (w i)) =
        ∑ j ∈ Finset.range (k + 1), M.choose j * (N * M).choose (k - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih (k - j)]
    rw [hrew, Nat.succ_mul, Nat.add_comm (N * M) M, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Bound on each coefficient magnitude $\|\Psi_S^N[k]\| \le \binom{N \cdot \#S}{k}$ (§II-A,
lines 180–190). -/
theorem norm_filterPow_multibandFilter_natCast_le_choose {P : ℕ} (T_S : ℝ)
    (S : Finset (Fin P)) (ω : Fin P → ℝ) (N k : ℕ) :
    ‖filterPow (multibandFilter T_S S ω) N (k : ℤ)‖ ≤ ((N * S.card).choose k : ℝ) := by
  rw [filterPow_multibandFilter_natCast, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  calc
    ‖∑ v ∈ compVectors N S.card k, ∏ i : Fin N, freqElemSymm T_S S ω (v i)‖
      ≤ ∑ v ∈ compVectors N S.card k, ‖∏ i : Fin N, freqElemSymm T_S S ω (v i)‖ :=
      norm_sum_le _ _
    _ = ∑ v ∈ compVectors N S.card k, ∏ i : Fin N, ‖freqElemSymm T_S S ω (v i)‖ := by
      refine Finset.sum_congr rfl fun v _ ↦ norm_prod _ _
    _ ≤ ∑ v ∈ compVectors N S.card k, ∏ i : Fin N, (S.card.choose (v i) : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦
        Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
          (fun i _ ↦ norm_freqElemSymm_le_choose T_S S ω (v i))
    _ = ((∑ v ∈ compVectors N S.card k, ∏ i : Fin N, S.card.choose (v i) : ℕ) : ℝ) := by
      push_cast; rfl
    _ = ((N * S.card).choose k : ℝ) := by
      rw [sum_compVectors_prod_choose]

/-- Binomial sum identity in $\mathbb{R}$:
$\sum_{n=0}^{M} \binom{M}{n} = 2^M$ (§II-A, Equation (11), line 190). -/
theorem sum_range_choose_real (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1), (M.choose n : ℝ)) = (2 : ℝ) ^ M := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose M)
  simpa using h

/-- **Equation (11)** (`\label{eq:psiN_mag}`, §II-A, lines 188–191) for general subset $S$:
$$\|\Psi_S^N\|_1 \le \sum_{n=0}^{N \cdot \#S} \binom{N \cdot \#S}{n} = 2^{N \cdot \#S}.$$ -/
theorem filterL1Norm_filterPow_multibandFilter_le {P : ℕ} (T_S : ℝ)
    (S : Finset (Fin P)) (ω : Fin P → ℝ) (N : ℕ) :
    filterL1Norm (filterPow (multibandFilter T_S S ω) N) ≤ (2 : ℝ) ^ (N * S.card) := by
  rw [filterL1Norm_eq_sum_of_subset _
    (filterPow_multibandFilter_support_subset T_S S ω N), Finset.sum_map]
  calc
    (∑ n ∈ Finset.range (N * S.card + 1),
        ‖filterPow (multibandFilter T_S S ω) N (n : ℤ)‖)
      ≤ ∑ n ∈ Finset.range (N * S.card + 1), ((N * S.card).choose n : ℝ) :=
      Finset.sum_le_sum fun n _ ↦
        norm_filterPow_multibandFilter_natCast_le_choose T_S S ω N n
    _ = (2 : ℝ) ^ (N * S.card) := sum_range_choose_real (N * S.card)

/-- **Equation (11)** (`\label{eq:psiN_mag}`, §II-A, line 190) for the punctured filter
$\Psi_{\Omega_{\mathsf{C}}^{[p]}}^N$:
$$\left\|\Psi_{\Omega_{\mathsf{C}}^{[p]}}^N\right\|_1 \le
  \sum_{n=0}^{N(P-1)} \binom{N(P-1)}{n} = 2^{N(P-1)}.$$ -/
theorem filterL1Norm_filterPow_puncturedMultibandFilter_le
    {P : ℕ} (T_S : ℝ) (ω : Fin P → ℝ) (p : Fin P) (N : ℕ) :
    filterL1Norm (filterPow (puncturedMultibandFilter T_S ω p) N) ≤
      (2 : ℝ) ^ (N * (P - 1)) := by
  have hcard : (Finset.univ.erase p).card = P - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
  simpa [puncturedMultibandFilter, hcard] using
    filterL1Norm_filterPow_multibandFilter_le T_S (Finset.univ.erase p) ω N

alias filterL1Norm_puncturedMultibandFilter_pow_le :=
  filterL1Norm_filterPow_puncturedMultibandFilter_le

/-- Single-band component bound under $\Psi_{\Omega_{\mathsf{C}}}^N$ (§II-A, line 194):
$$\left|(\Psi_{\Omega_{\mathsf{C}}}^N \ast \widetilde{\varphi}_p)[k]\right| \le
  2^{N(P-1)} (T_{\mathsf{S}} \Omega_{\mathsf{B}} e)^N M =
  \left(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\right)^N M.$$ -/
theorem norm_seqConv_fullMultibandFilter_component_le
    {P : ℕ} {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S)
    (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (p : Fin P)
    (hbl : MeasureTheory.IsBandLimited Ω_B (φ p)) (hcont : Continuous (φ p))
    (hM : ∀ t : ℝ, ‖φ p t‖ ≤ M) (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (modulatedBasebandSeq T_S (ω p) (φ p)) k‖ ≤
      (2 : ℝ) ^ (N * (P - 1)) * (T_S * Ω_B * Real.exp 1) ^ N * M := by
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (φ p 0)) (hM 0)
  have hB_nonneg : 0 ≤ (T_S * Ω_B * Real.exp 1) ^ N * M := by positivity
  calc
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
        (modulatedBasebandSeq T_S (ω p) (φ p)) k‖
      ≤ filterL1Norm (filterPow (puncturedMultibandFilter T_S ω p) N) *
          ((T_S * Ω_B * Real.exp 1) ^ N * M) :=
      norm_seqConv_fullMultibandFilter_modulatedBasebandSeq_le T_S ω φ p N
        (fun m ↦ norm_seqConv_filterPow_deltaFilter_sampleSeq_le hΩ hT hbl hcont hM N m) k
    _ ≤ (2 : ℝ) ^ (N * (P - 1)) * ((T_S * Ω_B * Real.exp 1) ^ N * M) :=
      mul_le_mul_of_nonneg_right
        (filterL1Norm_filterPow_puncturedMultibandFilter_le T_S ω p N) hB_nonneg
    _ = (2 : ℝ) ^ (N * (P - 1)) * (T_S * Ω_B * Real.exp 1) ^ N * M := by ring

/-- Strict single-band component bound under $\Psi_{\Omega_{\mathsf{C}}}^N$ for $N \ge 1$,
$\Omega_{\mathsf{B}} > 0$, $T_{\mathsf{S}} > 0$, and $M > 0$. -/
theorem norm_seqConv_fullMultibandFilter_component_lt
    {P : ℕ} {Ω_B T_S M : ℝ} (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hM_pos : 0 < M)
    (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (p : Fin P)
    (hbl : MeasureTheory.IsBandLimited Ω_B (φ p)) (hcont : Continuous (φ p))
    (hM : ∀ t : ℝ, ‖φ p t‖ ≤ M) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (modulatedBasebandSeq T_S (ω p) (φ p)) k‖ <
      (2 : ℝ) ^ (N * (P - 1)) * (T_S * Ω_B * Real.exp 1) ^ N * M := by
  let h : ℤ →₀ ℂ := filterPow (puncturedMultibandFilter T_S ω p) N
  let C : ℝ := (T_S * Ω_B * Real.exp 1) ^ N * M
  have hC_pos : 0 < C := by positivity
  have h0_mem : (0 : ℤ) ∈ h.support := by
    rw [Finsupp.mem_support_iff]
    dsimp only [h, puncturedMultibandFilter]
    rw [filterPow_multibandFilter_zero]
    exact one_ne_zero
  rw [seqConv_filterPow_fullMultibandFilter_modulatedBasebandSeq, seqConv_apply]
  have hlt_l1 :
      ‖∑ n ∈ h.support, h n *
          (seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (k - n) *
            Complex.exp (-Complex.I * (ω p : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)))‖ <
        filterL1Norm h * C := by
    calc
      ‖∑ n ∈ h.support, h n *
          (seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (k - n) *
            Complex.exp (-Complex.I * (ω p : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)))‖
        ≤ ∑ n ∈ h.support, ‖h n *
            (seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (k - n) *
              Complex.exp (-Complex.I * (ω p : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)))‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ h.support,
            ‖h n‖ * ‖seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (k - n)‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hcast : (-Complex.I * (ω p : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)) =
            (-Complex.I * (ω p : ℂ) * (((k - n : ℤ) : ℝ) : ℂ) * (T_S : ℂ)) := by simp
        rw [norm_mul, norm_mul, hcast, norm_exp_neg_I_mul_three_ofReal, mul_one]
      _ < ∑ n ∈ h.support, ‖h n‖ * C := by
        refine Finset.sum_lt_sum_of_nonempty ⟨0, h0_mem⟩ fun n hn ↦ ?_
        have hn_pos : 0 < ‖h n‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hn)
        exact mul_lt_mul_of_pos_left
          (norm_seqConv_filterPow_deltaFilter_sampleSeq_lt hΩ hT hM_pos hbl hcont hM hN (k - n))
          hn_pos
      _ = filterL1Norm h * C := by
        rw [filterL1Norm_def, Finset.sum_mul]
  calc
    ‖∑ n ∈ h.support, h n *
        (seqConv (filterPow deltaFilter N) (sampleSeq T_S (φ p)) (k - n) *
          Complex.exp (-Complex.I * (ω p : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)))‖
      < filterL1Norm h * C := hlt_l1
    _ ≤ (2 : ℝ) ^ (N * (P - 1)) * C :=
      mul_le_mul_of_nonneg_right
        (filterL1Norm_filterPow_puncturedMultibandFilter_le T_S ω p N) (le_of_lt hC_pos)
    _ = (2 : ℝ) ^ (N * (P - 1)) * (T_S * Ω_B * Real.exp 1) ^ N * M := by
      dsimp only [C]; ring

/-- **Lemma 1** (`\label{lem:1}`, Equation (7), `\label{eq:psi_bound}`, §II-A, lines 140–155):
For any $P$-band multiband signal $x(t) = \sum_{p=0}^{P-1} \varphi_p(t) e^{-\jmath \omega_p t}$
with $\varphi_p \in \mathcal{B}_{\Omega_{\mathsf{B}}}$ and $\|\varphi_p\|_\infty \le M$
(`IsMultibandBaseband Ω_B M φ`, $0 \le \Omega_{\mathsf{B}}$, $0 \le T_{\mathsf{S}}$),
the $N$-th order multiband filter $\Psi_{\Omega_{\mathsf{C}}}^N$ shrinks the uniform samples
$x[k] = x(k T_{\mathsf{S}})$ according to:
$$\forall k \in \mathbb{Z},\quad
  \left|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k]\right| \le
    P \left(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\right)^N M.$$ -/
theorem lemma1_multiband_filter_bound
    {P : ℕ} {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S)
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ ≤
      (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
  have hdecomp : sampleSeq T_S (multibandSignal ω φ) =
      fun m : ℤ ↦ ∑ p : Fin P, modulatedBasebandSeq T_S (ω p) (φ p) m :=
    funext (sampleSeq_multibandSignal_eq_sum_modulatedBasebandSeq T_S ω φ)
  rw [hdecomp, seqConv_finset_sum]
  have hpow_eq :
      (2 : ℝ) ^ (N * (P - 1)) * (T_S * Ω_B * Real.exp 1) ^ N =
        (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N := by
    rw [mul_comm N (P - 1), pow_mul, ← mul_pow]
    congr 1
    ring
  calc
    ‖∑ p : Fin P, seqConv (filterPow (fullMultibandFilter T_S ω) N)
        (modulatedBasebandSeq T_S (ω p) (φ p)) k‖
      ≤ ∑ p : Fin P, ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
          (modulatedBasebandSeq T_S (ω p) (φ p)) k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _p : Fin P, (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← hpow_eq]
      exact norm_seqConv_fullMultibandFilter_component_le hΩ hT ω φ p
        (hφ.isBandLimited p) (hφ.continuous p) (hφ.norm_le p) N k
    _ = (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
      simp [mul_assoc]

/-- **Strict Lemma 1** for $P > 0$, $\Omega_{\mathsf{B}} > 0$, $T_{\mathsf{S}} > 0$, $M > 0$,
and $N \ge 1$:
$$\forall k \in \mathbb{Z},\quad
  \left|(\Psi_{\Omega_{\mathsf{C}}}^N \ast x)[k]\right| <
    P \left(T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e\right)^N M.$$ -/
theorem lemma1_multiband_filter_bound_lt
    {P : ℕ} (hP : 0 < P) {Ω_B T_S M : ℝ} (hΩ : 0 < Ω_B) (hT : 0 < T_S) (hM_pos : 0 < M)
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ <
      (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
  have hdecomp : sampleSeq T_S (multibandSignal ω φ) =
      fun m : ℤ ↦ ∑ p : Fin P, modulatedBasebandSeq T_S (ω p) (φ p) m :=
    funext (sampleSeq_multibandSignal_eq_sum_modulatedBasebandSeq T_S ω φ)
  rw [hdecomp, seqConv_finset_sum]
  have hpow_eq :
      (2 : ℝ) ^ (N * (P - 1)) * (T_S * Ω_B * Real.exp 1) ^ N =
        (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N := by
    rw [mul_comm N (P - 1), pow_mul, ← mul_pow]
    congr 1
    ring
  have huniv : (Finset.univ : Finset (Fin P)).Nonempty :=
    ⟨⟨0, hP⟩, Finset.mem_univ _⟩
  calc
    ‖∑ p : Fin P, seqConv (filterPow (fullMultibandFilter T_S ω) N)
        (modulatedBasebandSeq T_S (ω p) (φ p)) k‖
      ≤ ∑ p : Fin P, ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
          (modulatedBasebandSeq T_S (ω p) (φ p)) k‖ :=
      norm_sum_le _ _
    _ < ∑ _p : Fin P, (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
      refine Finset.sum_lt_sum_of_nonempty huniv fun p _ ↦ ?_
      rw [← hpow_eq]
      exact norm_seqConv_fullMultibandFilter_component_lt hΩ hT hM_pos ω φ p
        (hφ.isBandLimited p) (hφ.continuous p) (hφ.norm_le p) hN k
    _ = (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
      simp [mul_assoc]

/-- **Lemma 1** stated directly on a signal $x : \mathbb{R} \to \mathbb{C}$ satisfying
`IsMultibandSignal Ω_B M ω φ x` (which bundles `IsMultibandBaseband Ω_B M φ`,
`HasDisjointBands Ω_B ω` implying $\#\Omega_{\mathsf{C}} = P$, and
$x = \mathrm{multibandSignal}\;\omega\;\varphi$). -/
theorem IsMultibandSignal.norm_seqConv_fullMultibandFilter_le
    {P : ℕ} {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S)
    {ω : Fin P → ℝ} {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ}
    (hx : IsMultibandSignal Ω_B M ω φ x) (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N) (sampleSeq T_S x) k‖ ≤
      (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := by
  rw [hx.eq_multibandSignal]
  exact lemma1_multiband_filter_bound hΩ hT ω hx.baseband N k

/-! ## Section 7: Sampling Rate Regimes ($P = 1$, $P = 2$ Eq. (12), and $P > 2$) -/

/-- Asymptotic shrinkage of the Lemma 1 upper bound as $N \to \infty$ whenever
$T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e < 1$ (§II-A, line 199; Theorem 1, Equation (14)). -/
theorem tendsto_lemma1_bound_zero {P : ℕ} {Ω_B T_S M : ℝ}
    (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S)
    (hrate : T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 < 1) :
    Tendsto (fun N : ℕ ↦ (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M)
      atTop (𝓝 0) := by
  have hnonneg : 0 ≤ T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
  have hpow : Tendsto (fun N : ℕ ↦ (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N)
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hrate
  simpa using (hpow.const_mul (P : ℝ)).mul_const M

/-- **Bandlimited / one-sided bandpass specialization ($P = 1$)** (§II-A, lines 201–202):
For $P = 1$, $(2 : \mathbb{R})^{1 - 1} = 1$, so Lemma 1 yields the $\omega_0$-independent bound
$(T_{\mathsf{S}} \Omega_{\mathsf{B}} e)^N M$. -/
theorem lemma1_one_band_bound
    {Ω_B T_S M : ℝ} (hΩ : 0 ≤ Ω_B) (hT : 0 ≤ T_S)
    (ω : Fin 1 → ℝ) {φ : Fin 1 → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ ≤
      (T_S * Ω_B * Real.exp 1) ^ N * M := by
  simpa using lemma1_multiband_filter_bound hΩ hT ω hφ N k

/-- **USF Bandpass Sampling Condition ($P = 2$, Equation (12), `\label{eq:bp}`, §II-A, line 206)**:
Combines the classical bandpass alias-free wedge [Vaughan et al. 1991] with the USF shrinkage
threshold $T_{\mathsf{S}} \le \frac{1}{4 \Omega_{\mathsf{B}} e}$:
$$\frac{\pi (m - 1)}{\omega_0 - \Omega_{\mathsf{B}}} \le T_{\mathsf{S}} \le
  \min\left\{\frac{\pi m}{\omega_0 + \Omega_{\mathsf{B}}},\;
    \frac{1}{4 \Omega_{\mathsf{B}} e}\right\}, \quad m \in \mathbb{Z}.$$ -/
def IsUsfBandpassSamplingPeriod (ω₀ Ω_B : ℝ) (m : ℤ) (T_S : ℝ) : Prop :=
  Real.pi * ((m : ℝ) - 1) / (ω₀ - Ω_B) ≤ T_S ∧
    T_S ≤ min (Real.pi * (m : ℝ) / (ω₀ + Ω_B)) (1 / (4 * Ω_B * Real.exp 1))

theorem isUsfBandpassSamplingPeriod_def (ω₀ Ω_B : ℝ) (m : ℤ) (T_S : ℝ) :
    IsUsfBandpassSamplingPeriod ω₀ Ω_B m T_S =
      (Real.pi * ((m : ℝ) - 1) / (ω₀ - Ω_B) ≤ T_S ∧
        T_S ≤ min (Real.pi * (m : ℝ) / (ω₀ + Ω_B)) (1 / (4 * Ω_B * Real.exp 1))) := by
  unfold IsUsfBandpassSamplingPeriod; rfl

@[simp]
theorem isUsfBandpassSamplingPeriod_iff {ω₀ Ω_B : ℝ} {m : ℤ} {T_S : ℝ} :
    IsUsfBandpassSamplingPeriod ω₀ Ω_B m T_S ↔
      Real.pi * ((m : ℝ) - 1) / (ω₀ - Ω_B) ≤ T_S ∧
        T_S ≤ min (Real.pi * (m : ℝ) / (ω₀ + Ω_B)) (1 / (4 * Ω_B * Real.exp 1)) := by
  unfold IsUsfBandpassSamplingPeriod; rfl

theorem IsUsfBandpassSamplingPeriod.le_one_div_four_mul_exp
    {ω₀ Ω_B : ℝ} {m : ℤ} {T_S : ℝ} (h : IsUsfBandpassSamplingPeriod ω₀ Ω_B m T_S) :
    T_S ≤ 1 / (4 * Ω_B * Real.exp 1) :=
  le_trans h.2 (min_le_right _ _)

/-- Under the $P = 2$ USF bandpass rate bound $T_{\mathsf{S}} \le \frac{1}{4 \Omega_{\mathsf{B}} e}$
(§II-A, lines 203–207), the contraction factor $T_{\mathsf{S}} 2^{2-1} \Omega_{\mathsf{B}} e$ is at
most $1/2$, so Lemma 1 guarantees geometric decay $2 (1/2)^N M$. -/
theorem lemma1_two_band_bound_of_usf_rate
    {Ω_B T_S M : ℝ} (hΩ : 0 < Ω_B) (hT : 0 ≤ T_S)
    (hrate : T_S ≤ 1 / (4 * Ω_B * Real.exp 1))
    (ω : Fin 2 → ℝ) {φ : Fin 2 → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ ≤
      2 * ((1 / 2 : ℝ) ^ N) * M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (φ 0 0)) (hφ.norm_le 0 0)
  have h1 := lemma1_multiband_filter_bound (le_of_lt hΩ) hT ω hφ N k
  have hbase_nonneg : 0 ≤ T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1 := by positivity
  have hbase_le : T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1 ≤ 1 / 2 := by
    have hpos : 0 < 2 * Ω_B * Real.exp 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hrate (le_of_lt hpos)
    have h4 : (1 / (4 * Ω_B * Real.exp 1)) * (2 * Ω_B * Real.exp 1) = 1 / 2 := by
      have hne1 : Ω_B ≠ 0 := ne_of_gt hΩ
      have hne2 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp
      ring
    have h2 : T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1 =
        T_S * (2 * Ω_B * Real.exp 1) := by
      norm_num; ring
    linarith
  have hpow : (T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1) ^ N ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_left₀ hbase_nonneg hbase_le N
  calc
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
        (sampleSeq T_S (multibandSignal ω φ)) k‖
      ≤ ((2 : ℕ) : ℝ) * (T_S * (2 : ℝ) ^ (2 - 1) * Ω_B * Real.exp 1) ^ N * M := h1
    _ ≤ 2 * ((1 / 2 : ℝ) ^ N) * M := by
      have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2cast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) hM

/-- Corollary connecting the Equation (12) USF bandpass sampling condition
`IsUsfBandpassSamplingPeriod` directly to geometric decay $2 (1/2)^N M$. -/
theorem IsUsfBandpassSamplingPeriod.lemma1_two_band_bound
    {ω₀ Ω_B T_S M : ℝ} {m : ℤ} (hΩ : 0 < Ω_B) (hT : 0 ≤ T_S)
    (hbp : IsUsfBandpassSamplingPeriod ω₀ Ω_B m T_S)
    (ω : Fin 2 → ℝ) {φ : Fin 2 → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ ≤
      2 * ((1 / 2 : ℝ) ^ N) * M :=
  lemma1_two_band_bound_of_usf_rate hΩ hT hbp.le_one_div_four_mul_exp ω hφ N k

/-- **General multiband half-rate regime ($P \ge 1$)** (§II-A, lines 199 and 216):
Choosing $T_{\mathsf{S}} \le \frac{1}{2^P \Omega_{\mathsf{B}} e}$ makes the contraction factor
$T_{\mathsf{S}} 2^{P-1} \Omega_{\mathsf{B}} e \le 1/2$, yielding geometric decay
$P (1/2)^N M$. -/
theorem lemma1_multiband_bound_of_half_rate
    {P : ℕ} (hP : 0 < P) {Ω_B T_S M : ℝ} (hΩ : 0 < Ω_B) (hT : 0 ≤ T_S)
    (hrate : T_S ≤ 1 / ((2 : ℝ) ^ P * Ω_B * Real.exp 1))
    (ω : Fin P → ℝ) {φ : Fin P → ℝ → ℂ} (hφ : IsMultibandBaseband Ω_B M φ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
      (sampleSeq T_S (multibandSignal ω φ)) k‖ ≤
      (P : ℝ) * ((1 / 2 : ℝ) ^ N) * M := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (φ ⟨0, hP⟩ 0)) (hφ.norm_le ⟨0, hP⟩ 0)
  have h1 := lemma1_multiband_filter_bound (le_of_lt hΩ) hT ω hφ N k
  have hbase_nonneg : 0 ≤ T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
  have hpowP : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
    cases P with
    | zero => omega
    | succ P' => simp [pow_succ, mul_comm]
  have hbase_le : T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 ≤ 1 / 2 := by
    have hpos : 0 < (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hrate (le_of_lt hpos)
    have hcancel : (1 / ((2 : ℝ) ^ P * Ω_B * Real.exp 1)) *
        ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) = 1 / 2 := by
      rw [hpowP]
      have hne1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
      have hne2 : Ω_B ≠ 0 := ne_of_gt hΩ
      have hne3 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp
    have hrew : T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1 =
        T_S * ((2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) := by ring
    linarith
  have hpow : (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_left₀ hbase_nonneg hbase_le N
  calc
    ‖seqConv (filterPow (fullMultibandFilter T_S ω) N)
        (sampleSeq T_S (multibandSignal ω φ)) k‖
      ≤ (P : ℝ) * (T_S * (2 : ℝ) ^ (P - 1) * Ω_B * Real.exp 1) ^ N * M := h1
    _ ≤ (P : ℝ) * ((1 / 2 : ℝ) ^ N) * M := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg P)) hM

end Papers.arxiv_2510_27110

end
