module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.CoefficientWeights

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Sufficient Coefficient Condition and Operator Univalence (Theorem 1)

This module formalizes Theorem 1 from Section 2 of Altınkaya and Yalçın, *On the inclusion
properties for harmonic error functions* (`arXiv:2510.20710`):

* The membership conclusion $f \in \mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ from
  condition `(2'1)` (`isInClassESH_of_coeffSumLeTwo`), proved directly via the criterion
  $\Re(w) \ge \gamma \iff |1 + \gamma - w| \le |1 - \gamma + w|$.
* The Clunie–Sheil-Small / Jahangiri coefficient sufficiency theorem for $\mathcal{SH}$
  (`isInClassSH_of_deriv_coeff_sum_le_one`).
* The repaired univalence and sense-preserving conclusion of Theorem 1 showing that the
  operator image $C_\lambda^k \mathcal{ERF}$ belongs to $\mathcal{SH}$ whenever `(2'1)` and
  $|b_1| < 1$ hold (automatically when $0 < \gamma < 1$).

## Main declarations

* `Papers.arxiv_2510_20710.re_ge_iff_norm_sub_le_norm_add`: complex half-plane criterion
  $\Re(w) \ge \gamma \iff |1 + \gamma - w| \le |1 - \gamma + w|$.
* `Papers.arxiv_2510_20710.isInClassESH_of_coeffSumLeTwo`: Theorem 1 (membership in
  $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$).
* `Papers.arxiv_2510_20710.isInClassSH_of_deriv_coeff_sum_le_one`: Clunie–Sheil-Small /
  Jahangiri sufficient condition for $\mathcal{SH}$.
* `Papers.arxiv_2510_20710.alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo`: repaired Theorem 1
  univalence and sense-preserving conclusion for $C_\lambda^k \mathcal{ERF}$.

## Source correspondence

Corresponds to Theorem 1 of `SA_SY_2023_Harmonik.tex`
(`arXiv:2510.20710`).

## Formalization Notes

Condition `(2'1)` implies $f \in \mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ and implies
that $C_\lambda^k \mathcal{ERF} \in \mathcal{SH}$ (when $|b_1| < 1$), but does not imply that $f$
itself is univalent or sense-preserving on $\mathbb{U}$; see
`Papers/arxiv_2510_20710/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

/-! ### Theorem 1: Membership in $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ -/

section Membership

/-- Complex-number criterion used in Theorem 1:
$\Re(w) \ge \gamma \iff |1 + \gamma - w| \le |1 - \gamma + w|$. -/
theorem re_ge_iff_norm_sub_le_norm_add (w : ℂ) (γ : ℝ) :
    γ ≤ w.re ↔ ‖((1 + γ : ℝ) : ℂ) - w‖ ≤ ‖((1 - γ : ℝ) : ℂ) + w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub, zero_add]
  constructor <;> intro h <;> nlinarith

/-- Theorem 1 (membership part): if $f \in \mathcal{H}$ satisfies `(2'1)` for $0 \le \gamma < 1$,
then $f \in \mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$. -/
theorem isInClassESH_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ} (hf : IsInClassH f) (hc : CoeffSumLeTwo k lam γ f) :
    IsInClassESH k lam γ f := by
  obtain ⟨hsa, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf).mp hc
  rw [isInClassESH_iff]
  refine ⟨hf, fun z hz hFz ↦ ?_⟩
  rw [re_ge_iff_norm_sub_le_norm_add]
  have h1γ : 0 < 1 - γ := by linarith
  have hnormFz_pos : 0 < ‖alShaqsiDarusErF k lam f z‖ := norm_pos_iff.mpr hFz
  let F := alShaqsiDarusErF k lam f z
  let N := z * Complex.planarWirtingerDeriv (alShaqsiDarusErF k lam f) z -
    starRingEnd ℂ z * Complex.planarWirtingerDerivBar (alShaqsiDarusErF k lam f) z
  have hratio : harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z = N / F :=
    harmonicStarlikeRatio_def (alShaqsiDarusErF k lam f) z
  have hsub_eq : (((1 + γ : ℝ) : ℂ) - harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z) * F =
      ((1 + γ : ℝ) : ℂ) * F - N := by
    rw [hratio, sub_mul, div_mul_cancel₀ _ hFz]
  have hadd_eq : (((1 - γ : ℝ) : ℂ) + harmonicStarlikeRatio (alShaqsiDarusErF k lam f) z) * F =
      ((1 - γ : ℝ) : ℂ) * F + N := by
    rw [hratio, add_mul, div_mul_cancel₀ _ hFz]
  suffices hdiff : ‖((1 + γ : ℝ) : ℂ) * F - N‖ ≤ ‖((1 - γ : ℝ) : ℂ) * F + N‖ by
    refine le_of_mul_le_mul_right ?_ hnormFz_pos
    rw [← norm_mul, ← norm_mul, hsub_eq, hadd_eq]
    exact hdiff
  have hh_diff := hf.isNormalizedAnalytic_analyticPart.differentiableOn
  have hg_diff := hf.differentiableOn_coanalyticPart
  have hSh := hasSum_alShaqsiDarusErAnalytic k lam hh_diff hz
  have hSg := hasSum_alShaqsiDarusErAnalytic k lam hg_diff hz
  have hDh := (hasSum_deriv_alShaqsiDarusErAnalytic k lam hh_diff hz).mul_left z
  have hDg := (hasSum_deriv_alShaqsiDarusErAnalytic k lam hg_diff hz).mul_left z
  have hSg_conj : HasSum (fun m : ℕ ↦
      starRingEnd ℂ (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
        harmonicCoeffB f (m + 1) * z ^ (m + 1)))
      (starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z)) :=
    hSg.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  have hDg_conj : HasSum (fun m : ℕ ↦
      starRingEnd ℂ (z * (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
        harmonicCoeffB f (m + 1) * ((m + 1 : ℕ) : ℂ) * z ^ m)))
      (starRingEnd ℂ (z * deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) z)) :=
    hDg.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  have hN_eq : N = z * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z -
      starRingEnd ℂ (z * deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) z) := by
    dsimp only [N]
    rw [hf.planarWirtingerDeriv_alShaqsiDarusErF k lam hz,
      hf.planarWirtingerDerivBar_alShaqsiDarusErF k lam hz, map_mul]
  have hF_eq : F = alShaqsiDarusErAnalytic k lam (analyticPart f) z +
      starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z) :=
    alShaqsiDarusErF_apply k lam f z
  let thPlus : ℕ → ℂ := fun m ↦
    (((m + 2 : ℕ) : ℝ) - γ : ℂ) * (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
      harmonicCoeffA f (m + 1) * z ^ (m + 1))
  let tgPlus : ℕ → ℂ := fun m ↦
    -(((m : ℝ) + γ : ℝ) : ℂ) * starRingEnd ℂ (alShaqsiDarusFactor k lam (m + 1) *
      normErrorCoeff (m + 1) * harmonicCoeffB f (m + 1) * z ^ (m + 1))
  have hPlus_h : HasSum thPlus (((1 - γ : ℝ) : ℂ) *
      alShaqsiDarusErAnalytic k lam (analyticPart f) z +
      z * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z) := by
    refine ((hSh.mul_left ((1 - γ : ℝ) : ℂ)).add hDh).congr_fun fun m ↦ ?_
    dsimp only [thPlus]
    rw [harmonicCoeffA_def, pow_succ]
    push_cast
    ring
  have hPlus_g : HasSum tgPlus (((1 - γ : ℝ) : ℂ) *
      starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z) -
      starRingEnd ℂ (z * deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) z)) := by
    refine ((hSg_conj.mul_left ((1 - γ : ℝ) : ℂ)).sub hDg_conj).congr_fun fun m ↦ ?_
    dsimp only [tgPlus]
    rw [harmonicCoeffB_def]
    simp only [map_mul, map_pow, map_natCast, pow_succ]
    push_cast
    ring
  have hPlus_h_shift : HasSum (fun m ↦ thPlus (m + 1))
      ((((1 - γ : ℝ) : ℂ) * alShaqsiDarusErAnalytic k lam (analyticPart f) z +
        z * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z) -
        (((2 - γ : ℝ) : ℂ) * z)) := by
    have hs := (hasSum_nat_add_iff' (f := thPlus) 1).mpr hPlus_h
    rw [Finset.sum_range_one] at hs
    have h0 : thPlus 0 = ((2 - γ : ℝ) : ℂ) * z := by
      dsimp only [thPlus]
      rw [alShaqsiDarusFactor_one, normErrorCoeff_one, hf.harmonicCoeffA_one]
      push_cast
      ring
    rwa [h0] at hs
  have hPlus_eq : ((1 - γ : ℝ) : ℂ) * F + N =
      ((2 - γ : ℝ) : ℂ) * z + (∑' m, thPlus (m + 1)) + ∑' m, tgPlus m := by
    rw [hPlus_h_shift.tsum_eq, hPlus_g.tsum_eq, hF_eq, hN_eq]
    ring
  let thMinus : ℕ → ℂ := fun m ↦
    ((γ - (m : ℝ) : ℝ) : ℂ) * (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
      harmonicCoeffA f (m + 1) * z ^ (m + 1))
  let tgMinus : ℕ → ℂ := fun m ↦
    (((m + 2 : ℕ) : ℝ) + γ : ℂ) * starRingEnd ℂ (alShaqsiDarusFactor k lam (m + 1) *
      normErrorCoeff (m + 1) * harmonicCoeffB f (m + 1) * z ^ (m + 1))
  have hMinus_h : HasSum thMinus (((1 + γ : ℝ) : ℂ) *
      alShaqsiDarusErAnalytic k lam (analyticPart f) z -
      z * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z) := by
    refine ((hSh.mul_left ((1 + γ : ℝ) : ℂ)).sub hDh).congr_fun fun m ↦ ?_
    dsimp only [thMinus]
    rw [harmonicCoeffA_def, pow_succ]
    push_cast
    ring
  have hMinus_g : HasSum tgMinus (((1 + γ : ℝ) : ℂ) *
      starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) z) +
      starRingEnd ℂ (z * deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) z)) := by
    refine ((hSg_conj.mul_left ((1 + γ : ℝ) : ℂ)).add hDg_conj).congr_fun fun m ↦ ?_
    dsimp only [tgMinus]
    rw [harmonicCoeffB_def]
    simp only [map_mul, map_pow, map_natCast, pow_succ]
    push_cast
    ring
  have hMinus_h_shift : HasSum (fun m ↦ thMinus (m + 1))
      ((((1 + γ : ℝ) : ℂ) * alShaqsiDarusErAnalytic k lam (analyticPart f) z -
        z * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) z) - ((γ : ℂ) * z)) := by
    have hs := (hasSum_nat_add_iff' (f := thMinus) 1).mpr hMinus_h
    rw [Finset.sum_range_one] at hs
    have h0 : thMinus 0 = (γ : ℂ) * z := by
      dsimp only [thMinus]
      rw [alShaqsiDarusFactor_one, normErrorCoeff_one, hf.harmonicCoeffA_one]
      push_cast
      ring
    rwa [h0] at hs
  have hMinus_eq : ((1 + γ : ℝ) : ℂ) * F - N =
      (γ : ℂ) * z + (∑' m, thMinus (m + 1)) + ∑' m, tgMinus m := by
    rw [hMinus_h_shift.tsum_eq, hMinus_g.tsum_eq, hF_eq, hN_eq]
    ring
  have hz_le1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hA_term : ∀ m : ℕ,
      ‖thPlus (m + 1)‖ = (((m : ℝ) + 3 - γ)) * erOpWeight k lam (m + 2) *
        ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2) := by
    intro m
    dsimp only [thPlus]
    have hpos : 0 ≤ (m : ℝ) + 3 - γ := by linarith
    have hcast : (((m + 1 + 2 : ℕ) : ℝ) - γ : ℂ) = (((m : ℝ) + 3 - γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
      norm_alShaqsiDarusFactor_mul_normErrorCoeff, norm_pow]
    ring
  have hAm_term : ∀ m : ℕ,
      ‖thMinus (m + 1)‖ = (((m : ℝ) + 1 - γ)) * erOpWeight k lam (m + 2) *
        ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2) := by
    intro m
    dsimp only [thMinus]
    have hpos : 0 ≤ (m : ℝ) + 1 - γ := by linarith
    have hneg : ((γ - ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) = -(((m : ℝ) + 1 - γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hneg, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hpos, norm_alShaqsiDarusFactor_mul_normErrorCoeff, norm_pow]
    ring
  have hB_term : ∀ m : ℕ,
      ‖tgPlus m‖ = ((m : ℝ) + γ) * erOpWeight k lam (m + 1) *
        ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1) := by
    intro m
    dsimp only [tgPlus]
    have hpos : 0 ≤ (m : ℝ) + γ := by linarith
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos, Complex.norm_conj,
      norm_mul, norm_mul, norm_alShaqsiDarusFactor_mul_normErrorCoeff, norm_pow]
    ring
  have hBm_term : ∀ m : ℕ,
      ‖tgMinus m‖ = ((m : ℝ) + 2 + γ) * erOpWeight k lam (m + 1) *
        ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1) := by
    intro m
    dsimp only [tgMinus]
    have hpos : 0 ≤ (m : ℝ) + 2 + γ := by linarith
    have hcast : (((m + 2 : ℕ) : ℝ) + γ : ℂ) = (((m : ℝ) + 2 + γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, Complex.norm_conj,
      norm_mul, norm_mul, norm_alShaqsiDarusFactor_mul_normErrorCoeff, norm_pow]
    ring
  have hsumm_thPlus : Summable (fun m ↦ ‖thPlus (m + 1)‖) := by
    refine (hsa.mul_left (2 * (1 - γ) * ‖z‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [hA_term m, coeffWeightA_succ, show (m + 1 + 1 : ℕ) = m + 2 from rfl]
    have hpow : ‖z‖ ^ (m + 2) ≤ ‖z‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz_le1)
    have hlin : (m : ℝ) + 3 - γ ≤ 2 * (((m + 2 : ℕ) : ℝ) - γ) := by push_cast; linarith
    have hpos_m : 0 ≤ ((m + 2 : ℕ) : ℝ) - γ := by push_cast; linarith
    have hw := erOpWeight_nonneg k lam (m + 2)
    have h1γne : 1 - γ ≠ 0 := h1γ.ne'
    have hstep1 : ((m : ℝ) + 3 - γ) * erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ *
        ‖z‖ ^ (m + 2) ≤ (2 * (((m + 2 : ℕ) : ℝ) - γ)) * erOpWeight k lam (m + 2) *
        ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2) := by
      gcongr
    have hstep2 : (2 * (((m + 2 : ℕ) : ℝ) - γ)) * erOpWeight k lam (m + 2) *
        ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2) ≤
        (2 * (((m + 2 : ℕ) : ℝ) - γ)) * erOpWeight k lam (m + 2) *
        ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ := by
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      ((m : ℝ) + 3 - γ) * erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2)
          ≤ (2 * (((m + 2 : ℕ) : ℝ) - γ)) * erOpWeight k lam (m + 2) *
              ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ := hstep1.trans hstep2
      _ = 2 * (1 - γ) * ‖z‖ *
            (erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) / (1 - γ) *
              ‖harmonicCoeffA f (m + 2)‖) := by field_simp [h1γne]
  have hsumm_thMinus : Summable (fun m ↦ ‖thMinus (m + 1)‖) := by
    refine hsumm_thPlus.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [hA_term m, hAm_term m]
    have hw := erOpWeight_nonneg k lam (m + 2)
    gcongr
    linarith
  have hsumm_tgMinus : Summable (fun m ↦ ‖tgMinus m‖) := by
    refine (hsb.mul_left (2 * (1 - γ) * ‖z‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [hBm_term m, coeffWeightB_succ]
    have hpow : ‖z‖ ^ (m + 1) ≤ ‖z‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz_le1)
    have hlin : (m : ℝ) + 2 + γ ≤ 2 * (((m + 1 : ℕ) : ℝ) + γ) := by push_cast; linarith
    have hpos_m : 0 ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
    have hw := erOpWeight_nonneg k lam (m + 1)
    have h1γne : 1 - γ ≠ 0 := h1γ.ne'
    have hstep1 : ((m : ℝ) + 2 + γ) * erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ *
        ‖z‖ ^ (m + 1) ≤ (2 * (((m + 1 : ℕ) : ℝ) + γ)) * erOpWeight k lam (m + 1) *
        ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1) := by
      gcongr
    have hstep2 : (2 * (((m + 1 : ℕ) : ℝ) + γ)) * erOpWeight k lam (m + 1) *
        ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1) ≤
        (2 * (((m + 1 : ℕ) : ℝ) + γ)) * erOpWeight k lam (m + 1) *
        ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ := by
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      ((m : ℝ) + 2 + γ) * erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1)
          ≤ (2 * (((m + 1 : ℕ) : ℝ) + γ)) * erOpWeight k lam (m + 1) *
              ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ := hstep1.trans hstep2
      _ = 2 * (1 - γ) * ‖z‖ *
            (erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) / (1 - γ) *
              ‖harmonicCoeffB f (m + 1)‖) := by field_simp [h1γne]
  have hsumm_tgPlus : Summable (fun m ↦ ‖tgPlus m‖) := by
    refine hsumm_tgMinus.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [hB_term m, hBm_term m]
    have hw := erOpWeight_nonneg k lam (m + 1)
    gcongr
    linarith
  have hPlus_lb : (2 - γ) * ‖z‖ - (∑' m, ‖thPlus (m + 1)‖) - (∑' m, ‖tgPlus m‖) ≤
      ‖((1 - γ : ℝ) : ℂ) * F + N‖ := by
    rw [hPlus_eq, add_assoc]
    have h1 := norm_add_le (∑' m, thPlus (m + 1)) (∑' m, tgPlus m)
    have h2 := norm_tsum_le_tsum_norm hsumm_thPlus
    have h3 := norm_tsum_le_tsum_norm hsumm_tgPlus
    have h4 := norm_sub_norm_le (((2 - γ : ℝ) : ℂ) * z)
      (-((∑' m, thPlus (m + 1)) + ∑' m, tgPlus m))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - γ)] at h4
    linarith
  have hMinus_ub : ‖((1 + γ : ℝ) : ℂ) * F - N‖ ≤
      γ * ‖z‖ + (∑' m, ‖thMinus (m + 1)‖) + (∑' m, ‖tgMinus m‖) := by
    rw [hMinus_eq]
    have h1 := norm_add_le (((γ : ℂ) * z) + ∑' m, thMinus (m + 1)) (∑' m, tgMinus m)
    have h2 := norm_add_le ((γ : ℂ) * z) (∑' m, thMinus (m + 1))
    have h3 := norm_tsum_le_tsum_norm hsumm_thMinus
    have h4 := norm_tsum_le_tsum_norm hsumm_tgMinus
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ0] at h2
    linarith
  have hsumA_le :
      (∑' m, ‖thPlus (m + 1)‖) + (∑' m, ‖thMinus (m + 1)‖) ≤
        2 * (1 - γ) * ‖z‖ *
          ∑' m, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ := by
    rw [← hsumm_thPlus.tsum_add hsumm_thMinus, ← tsum_mul_left]
    refine (hsumm_thPlus.add hsumm_thMinus).tsum_le_tsum (fun m ↦ ?_) (hsa.mul_left _)
    rw [hA_term m, hAm_term m, coeffWeightA_succ, show (m + 1 + 1 : ℕ) = m + 2 from rfl]
    have hpow : ‖z‖ ^ (m + 2) ≤ ‖z‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz_le1)
    have hw := erOpWeight_nonneg k lam (m + 2)
    have h1γne : 1 - γ ≠ 0 := h1γ.ne'
    calc
      ((m : ℝ) + 3 - γ) * erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2) +
          ((m : ℝ) + 1 - γ) * erOpWeight k lam (m + 2) *
            ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2)
          = 2 * (((m + 2 : ℕ) : ℝ) - γ) * erOpWeight k lam (m + 2) *
              ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 2) := by push_cast; ring
      _ ≤ 2 * (((m + 2 : ℕ) : ℝ) - γ) * erOpWeight k lam (m + 2) *
              ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ := by
            have hnn : 0 ≤ 2 * (((m + 2 : ℕ) : ℝ) - γ) * erOpWeight k lam (m + 2) *
                ‖harmonicCoeffA f (m + 2)‖ := by
              have hpos : 0 ≤ ((m + 2 : ℕ) : ℝ) - γ := by push_cast; linarith
              positivity
            exact mul_le_mul_of_nonneg_left hpow hnn
      _ = 2 * (1 - γ) * ‖z‖ *
            (erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) / (1 - γ) *
              ‖harmonicCoeffA f (m + 2)‖) := by field_simp [h1γne]
  have hsumB_le :
      (∑' m, ‖tgPlus m‖) + (∑' m, ‖tgMinus m‖) ≤
        2 * (1 - γ) * ‖z‖ *
          ∑' m, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ := by
    rw [← hsumm_tgPlus.tsum_add hsumm_tgMinus, ← tsum_mul_left]
    refine (hsumm_tgPlus.add hsumm_tgMinus).tsum_le_tsum (fun m ↦ ?_) (hsb.mul_left _)
    rw [hB_term m, hBm_term m, coeffWeightB_succ]
    have hpow : ‖z‖ ^ (m + 1) ≤ ‖z‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz_le1)
    have hw := erOpWeight_nonneg k lam (m + 1)
    have h1γne : 1 - γ ≠ 0 := h1γ.ne'
    calc
      ((m : ℝ) + γ) * erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1) +
          ((m : ℝ) + 2 + γ) * erOpWeight k lam (m + 1) *
            ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1)
          = 2 * (((m + 1 : ℕ) : ℝ) + γ) * erOpWeight k lam (m + 1) *
              ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ ^ (m + 1) := by push_cast; ring
      _ ≤ 2 * (((m + 1 : ℕ) : ℝ) + γ) * erOpWeight k lam (m + 1) *
              ‖harmonicCoeffB f (m + 1)‖ * ‖z‖ := by
            have hnn : 0 ≤ 2 * (((m + 1 : ℕ) : ℝ) + γ) * erOpWeight k lam (m + 1) *
                ‖harmonicCoeffB f (m + 1)‖ := by
              have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
              positivity
            exact mul_le_mul_of_nonneg_left hpow hnn
      _ = 2 * (1 - γ) * ‖z‖ *
            (erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) / (1 - γ) *
              ‖harmonicCoeffB f (m + 1)‖) := by field_simp [h1γne]
  have hcombine :
      (∑' m, ‖thPlus (m + 1)‖) + (∑' m, ‖thMinus (m + 1)‖) +
        ((∑' m, ‖tgPlus m‖) + (∑' m, ‖tgMinus m‖)) ≤ 2 * (1 - γ) * ‖z‖ := by
    have h2 : 0 ≤ 2 * (1 - γ) * ‖z‖ := by positivity
    nlinarith
  linarith

end Membership

/-! ### Clunie–Sheil-Small criterion and repaired Theorem 1 for $C_\lambda^k \mathcal{ERF}$ -/

section Univalence

private lemma norm_pow_sub_pow_le {z₁ z₂ : ℂ} {M : ℝ} (h1 : ‖z₁‖ ≤ M) (h2 : ‖z₂‖ ≤ M)
    (hM1 : M ≤ 1) (m : ℕ) :
    ‖z₁ ^ (m + 2) - z₂ ^ (m + 2)‖ ≤ ‖z₁ - z₂‖ * (((m + 2 : ℕ) : ℝ) * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg z₁).trans h1
  have hgeom : z₁ ^ (m + 2) - z₂ ^ (m + 2) =
      (z₁ - z₂) * ∑ j ∈ Finset.range (m + 2), z₁ ^ j * z₂ ^ (m + 1 - j) := by
    have h := geom_sum₂_mul z₁ z₂ (m + 2)
    simpa [mul_comm] using h.symm
  rw [hgeom, norm_mul]
  gcongr
  calc
    ‖∑ j ∈ Finset.range (m + 2), z₁ ^ j * z₂ ^ (m + 1 - j)‖
        ≤ ∑ j ∈ Finset.range (m + 2), ‖z₁ ^ j * z₂ ^ (m + 1 - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (m + 2), M ^ (m + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < m + 2 := Finset.mem_range.mp hj
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖z₁‖ ^ j * ‖z₂‖ ^ (m + 1 - j) ≤ M ^ j * M ^ (m + 1 - j) := by gcongr
            _ = M ^ (j + (m + 1 - j)) := (pow_add M j (m + 1 - j)).symm
            _ = M ^ (m + 1) := by rw [Nat.add_sub_of_le (by omega)]
    _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m + 2 : ℕ) : ℝ) * M := by
          gcongr
          rw [pow_succ']
          exact mul_le_of_le_one_right hM0 (pow_le_one₀ hM0 hM1)

private lemma hasSum_deriv_taylor {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero h (m + 1) * z ^ m)
      (deriv h z) := by
  have hfps := Complex.hasFPowerSeriesOnBall_taylorCoeffZero hh
  have hz_e : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)
  have hder : deriv h z =
      ∑' n : ℕ, (n.descFactorial 1 : ℂ) * Complex.taylorCoeffZero h n * z ^ (n - 1) := by
    rw [← iteratedDeriv_one]
    exact hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_e 1
  have hsumm : Summable (fun n : ℕ ↦
      (n.descFactorial 1 : ℂ) * Complex.taylorCoeffZero h n * z ^ (n - 1)) := by
    have hnorm : Summable (fun m : ℕ ↦
        ‖((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero h (m + 1) * z ^ m‖) := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      let ρ : ℝ := (‖z‖ + 1) / 2
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [norm_nonneg z]
      have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
      have hz_lt_ρ : ‖z‖ < ρ := by dsimp only [ρ]; linarith
      let r₀ : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
      have hr₀_lt : (r₀ : ℝ≥0∞) < 1 := by exact_mod_cast hρ_lt
      obtain ⟨C, -, hC⟩ :=
        (FormalMultilinearSeries.ofScalars ℂ
          (Complex.taylorCoeffZero h)).norm_mul_pow_le_of_lt_radius
          (hr₀_lt.trans_le hfps.r_le)
      have hq_nn : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg z) hρ_pos.le
      have hq_lt : ‖z‖ / ρ < 1 := (div_lt_one hρ_pos).mpr hz_lt_ρ
      have hq_norm : ‖‖z‖ / ρ‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
      have hpoly : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (‖z‖ / ρ) ^ m) := by
        have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
        have h2 := summable_geometric_of_lt_one hq_nn hq_lt
        refine (h1.add h2).congr fun m ↦ ?_
        push_cast; ring
      refine (hpoly.mul_left (C / ρ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hcoeff := hC (m + 1)
      rw [FormalMultilinearSeries.ofScalars_norm] at hcoeff
      have hcoeff' : ‖Complex.taylorCoeffZero h (m + 1)‖ * ρ ^ (m + 1) ≤ C := hcoeff
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hpow_eq : ‖z‖ ^ m = ρ ^ m * (‖z‖ / ρ) ^ m := by
        rw [← mul_pow, mul_div_cancel₀ _ hρ_pos.ne']
      calc
        ((m + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (m + 1)‖ * ‖z‖ ^ m
            = ((m + 1 : ℕ) : ℝ) * (‖Complex.taylorCoeffZero h (m + 1)‖ * ρ ^ (m + 1)) / ρ *
                (‖z‖ / ρ) ^ m := by
              rw [hpow_eq, pow_succ]
              field_simp [hρ_pos.ne']
        _ ≤ ((m + 1 : ℕ) : ℝ) * C / ρ * (‖z‖ / ρ) ^ m := by gcongr
        _ = C / ρ * (((m + 1 : ℕ) : ℝ) * (‖z‖ / ρ) ^ m) := by ring
    refine (summable_nat_add_iff 1).mp ?_
    refine hnorm.of_norm.congr fun m ↦ ?_
    simp
  have hs := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
    (n.descFactorial 1 : ℂ) * Complex.taylorCoeffZero h n * z ^ (n - 1)) 1).mpr
    (hder ▸ hsumm.hasSum)
  rw [Finset.sum_range_one] at hs
  simp only [Nat.descFactorial_one, Nat.cast_zero, zero_mul, sub_zero] at hs
  refine hs.congr_fun fun m ↦ ?_
  simp

/-- The Clunie–Sheil-Small / Jahangiri coefficient sufficiency theorem for $\mathcal{SH}$:
if $f \in \mathcal{H}$ satisfies $|b_1| < 1$ and
$\sum_{n=2}^{\infty} n |a_n| + \sum_{n=1}^{\infty} n |b_n| \le 1$, then $f \in \mathcal{SH}$
(i.e. $f$ is univalent and sense-preserving on $\mathbb{U}$). -/
theorem isInClassSH_of_deriv_coeff_sum_le_one {f : ℂ → ℂ} (hf : IsInClassH f)
    (hb1 : ‖harmonicCoeffB f 1‖ < 1)
    (hsa : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖))
    (hsb : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 1)‖))
    (hle : (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) +
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 1)‖) ≤ 1) :
    IsInClassSH f := by
  have hsb2 : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsb
  have htail_le :
      (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) +
        (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) ≤
        1 - ‖harmonicCoeffB f 1‖ := by
    have hsplit : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 1)‖) =
        ‖harmonicCoeffB f 1‖ + ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ := by
      rw [hsb.tsum_eq_zero_add]
      simp [Nat.add_assoc]
    linarith
  rw [isInClassSH_iff]
  refine ⟨hf, ?_, ?_⟩
  · -- Injectivity on `Metric.ball 0 1`
    intro z₁ hz₁ z₂ hz₂ hfeq
    by_contra hne
    have hdiff_pos : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.mpr hne
    let M : ℝ := max ‖z₁‖ ‖z₂‖
    have hM_lt : M < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
    have hM_nn : 0 ≤ M := (norm_nonneg z₁).trans (le_max_left _ _)
    have h1 := hf.hasSum_harmonicCoeffA hz₁
    have h2 := hf.hasSum_harmonicCoeffA hz₂
    have g1 := hf.hasSum_harmonicCoeffB hz₁
    have g2 := hf.hasSum_harmonicCoeffB hz₂
    have hdiff_h : HasSum (fun m : ℕ ↦
        harmonicCoeffA f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2)))
        (analyticPart f z₁ - analyticPart f z₂ - (z₁ - z₂)) := by
      have hs := (hasSum_nat_add_iff' (f := fun n ↦ harmonicCoeffA f n * (z₁ ^ n - z₂ ^ n)) 2).mpr
        ((h1.sub h2).congr_fun fun n ↦ mul_sub _ _ _)
      rw [Finset.sum_range_succ, Finset.sum_range_one, hf.harmonicCoeffA_zero,
        hf.harmonicCoeffA_one] at hs
      simpa using hs
    have hdiff_g : HasSum (fun m : ℕ ↦
        harmonicCoeffB f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2)))
        (coanalyticPart f z₁ - coanalyticPart f z₂ - harmonicCoeffB f 1 * (z₁ - z₂)) := by
      have hs := (hasSum_nat_add_iff' (f := fun n ↦ harmonicCoeffB f n * (z₁ ^ n - z₂ ^ n)) 2).mpr
        ((g1.sub g2).congr_fun fun n ↦ mul_sub _ _ _)
      rw [Finset.sum_range_succ, Finset.sum_range_one, hf.harmonicCoeffB_zero] at hs
      simpa using hs
    have hsumm_dh : Summable (fun m : ℕ ↦
        ‖harmonicCoeffA f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2))‖) := by
      refine (hsa.mul_left (‖z₁ - z₂‖ * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul]
      calc
        ‖harmonicCoeffA f (m + 2)‖ * ‖z₁ ^ (m + 2) - z₂ ^ (m + 2)‖
            ≤ ‖harmonicCoeffA f (m + 2)‖ * (‖z₁ - z₂‖ * (((m + 2 : ℕ) : ℝ) * M)) := by
              gcongr
              exact norm_pow_sub_pow_le (le_max_left _ _) (le_max_right _ _) hM_lt.le m
        _ = ‖z₁ - z₂‖ * M * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) := by ring
    have hsumm_dg : Summable (fun m : ℕ ↦
        ‖harmonicCoeffB f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2))‖) := by
      refine (hsb2.mul_left (‖z₁ - z₂‖ * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul]
      calc
        ‖harmonicCoeffB f (m + 2)‖ * ‖z₁ ^ (m + 2) - z₂ ^ (m + 2)‖
            ≤ ‖harmonicCoeffB f (m + 2)‖ * (‖z₁ - z₂‖ * (((m + 2 : ℕ) : ℝ) * M)) := by
              gcongr
              exact norm_pow_sub_pow_le (le_max_left _ _) (le_max_right _ _) hM_lt.le m
        _ = ‖z₁ - z₂‖ * M * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) := by ring
    have hnorm_h_tail :
        ‖analyticPart f z₁ - analyticPart f z₂ - (z₁ - z₂)‖ ≤
          ‖z₁ - z₂‖ * M * ∑' m, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ := by
      rw [← hdiff_h.tsum_eq]
      calc
        ‖∑' m, harmonicCoeffA f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2))‖
            ≤ ∑' m, ‖harmonicCoeffA f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2))‖ :=
              norm_tsum_le_tsum_norm hsumm_dh
        _ ≤ ∑' m, ‖z₁ - z₂‖ * M * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) := by
              refine hsumm_dh.tsum_le_tsum (fun m ↦ ?_) (hsa.mul_left _)
              rw [norm_mul]
              calc
                ‖harmonicCoeffA f (m + 2)‖ * ‖z₁ ^ (m + 2) - z₂ ^ (m + 2)‖
                    ≤ ‖harmonicCoeffA f (m + 2)‖ * (‖z₁ - z₂‖ * (((m + 2 : ℕ) : ℝ) * M)) := by
                      gcongr
                      exact norm_pow_sub_pow_le (le_max_left _ _) (le_max_right _ _) hM_lt.le m
                _ = ‖z₁ - z₂‖ * M * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) := by ring
        _ = ‖z₁ - z₂‖ * M * ∑' m, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ :=
              tsum_mul_left
    have hnorm_g_tail :
        ‖coanalyticPart f z₁ - coanalyticPart f z₂ - harmonicCoeffB f 1 * (z₁ - z₂)‖ ≤
          ‖z₁ - z₂‖ * M * ∑' m, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ := by
      rw [← hdiff_g.tsum_eq]
      calc
        ‖∑' m, harmonicCoeffB f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2))‖
            ≤ ∑' m, ‖harmonicCoeffB f (m + 2) * (z₁ ^ (m + 2) - z₂ ^ (m + 2))‖ :=
              norm_tsum_le_tsum_norm hsumm_dg
        _ ≤ ∑' m, ‖z₁ - z₂‖ * M * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) := by
              refine hsumm_dg.tsum_le_tsum (fun m ↦ ?_) (hsb2.mul_left _)
              rw [norm_mul]
              calc
                ‖harmonicCoeffB f (m + 2)‖ * ‖z₁ ^ (m + 2) - z₂ ^ (m + 2)‖
                    ≤ ‖harmonicCoeffB f (m + 2)‖ * (‖z₁ - z₂‖ * (((m + 2 : ℕ) : ℝ) * M)) := by
                      gcongr
                      exact norm_pow_sub_pow_le (le_max_left _ _) (le_max_right _ _) hM_lt.le m
                _ = ‖z₁ - z₂‖ * M * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) := by ring
        _ = ‖z₁ - z₂‖ * M * ∑' m, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ :=
              tsum_mul_left
    have hfeq' : analyticPart f z₁ - analyticPart f z₂ =
        -(starRingEnd ℂ (coanalyticPart f z₁ - coanalyticPart f z₂)) := by
      have h1' := hf.eqOn_analyticPart_add_conj hz₁
      have h2' := hf.eqOn_analyticPart_add_conj hz₂
      rw [h1', h2'] at hfeq
      rw [map_sub]
      linear_combination hfeq
    have hnorms_eq : ‖analyticPart f z₁ - analyticPart f z₂‖ =
        ‖coanalyticPart f z₁ - coanalyticPart f z₂‖ := by
      rw [hfeq', norm_neg, Complex.norm_conj]
    have hlb_h : ‖z₁ - z₂‖ - ‖analyticPart f z₁ - analyticPart f z₂ - (z₁ - z₂)‖ ≤
        ‖analyticPart f z₁ - analyticPart f z₂‖ := by
      have h := norm_sub_norm_le (z₁ - z₂) (-(analyticPart f z₁ - analyticPart f z₂ - (z₁ - z₂)))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at h
      linarith
    have hub_g : ‖coanalyticPart f z₁ - coanalyticPart f z₂‖ ≤
        ‖harmonicCoeffB f 1‖ * ‖z₁ - z₂‖ +
          ‖coanalyticPart f z₁ - coanalyticPart f z₂ - harmonicCoeffB f 1 * (z₁ - z₂)‖ := by
      have h := norm_add_le (harmonicCoeffB f 1 * (z₁ - z₂))
        (coanalyticPart f z₁ - coanalyticPart f z₂ - harmonicCoeffB f 1 * (z₁ - z₂))
      rw [add_sub_cancel, norm_mul] at h
      exact h
    have htail_mul := mul_le_mul_of_nonneg_left htail_le (mul_nonneg hdiff_pos.le hM_nn)
    have hpos : 0 < ‖z₁ - z₂‖ * ((1 - M) * (1 - ‖harmonicCoeffB f 1‖)) := by
      have h1M : 0 < 1 - M := by linarith
      have h1b : 0 < 1 - ‖harmonicCoeffB f 1‖ := by linarith
      positivity
    linarith
  · -- Sense-preserving on `Metric.ball 0 1`
    rw [Complex.isSensePreservingOn_iff]
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have heq : (fun w ↦ analyticPart f w + starRingEnd ℂ (coanalyticPart f w)) =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        (hf.eqOn_analyticPart_add_conj hw).symm
    have hd_h : DifferentiableAt ℂ (analyticPart f) z :=
      hf.isNormalizedAnalytic_analyticPart.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)
    have hd_g : DifferentiableAt ℂ (coanalyticPart f) z :=
      hf.differentiableOn_coanalyticPart.differentiableAt (isOpen_ball.mem_nhds hz)
    have hw1 : Complex.planarWirtingerDeriv f z = deriv (analyticPart f) z := by
      have hc : Complex.planarWirtingerDeriv
          (fun w ↦ analyticPart f w + starRingEnd ℂ (coanalyticPart f w)) z =
          Complex.planarWirtingerDeriv f z := by
        rw [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv,
          heq.fderiv_eq]
      rw [← hc, Complex.planarWirtingerDeriv_add_conj hd_h hd_g]
    have hw2 : Complex.planarWirtingerDerivBar f z =
        starRingEnd ℂ (deriv (coanalyticPart f) z) := by
      have hc : Complex.planarWirtingerDerivBar
          (fun w ↦ analyticPart f w + starRingEnd ℂ (coanalyticPart f w)) z =
          Complex.planarWirtingerDerivBar f z := by
        rw [Complex.planarWirtingerDerivBar_eq_fderiv, Complex.planarWirtingerDerivBar_eq_fderiv,
          heq.fderiv_eq]
      rw [← hc, Complex.planarWirtingerDerivBar_add_conj hd_h hd_g]
    rw [hw1, hw2, Complex.norm_conj]
    have hdh := hasSum_deriv_taylor hf.isNormalizedAnalytic_analyticPart.differentiableOn hz
    have hdg := hasSum_deriv_taylor hf.differentiableOn_coanalyticPart hz
    have hdh_tail : HasSum (fun m : ℕ ↦
        ((m + 2 : ℕ) : ℂ) * harmonicCoeffA f (m + 2) * z ^ (m + 1))
        (deriv (analyticPart f) z - 1) := by
      have hs := (hasSum_nat_add_iff' (f := fun m : ℕ ↦
        ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero (analyticPart f) (m + 1) * z ^ m) 1).mpr hdh
      rw [Finset.sum_range_one] at hs
      have h0 : ((0 + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero (analyticPart f) 1 * z ^ 0 = 1 := by
        rw [← harmonicCoeffA_def, hf.harmonicCoeffA_one]
        simp
      rw [h0] at hs
      refine hs.congr_fun fun m ↦ ?_
      rw [harmonicCoeffA_def]
    have hdg_tail : HasSum (fun m : ℕ ↦
        ((m + 2 : ℕ) : ℂ) * harmonicCoeffB f (m + 2) * z ^ (m + 1))
        (deriv (coanalyticPart f) z - harmonicCoeffB f 1) := by
      have hs := (hasSum_nat_add_iff' (f := fun m : ℕ ↦
        ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero (coanalyticPart f) (m + 1) * z ^ m) 1).mpr hdg
      rw [Finset.sum_range_one] at hs
      have h0 : ((0 + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero (coanalyticPart f) 1 * z ^ 0 =
          harmonicCoeffB f 1 := by
        rw [← harmonicCoeffB_def]
        simp
      rw [h0] at hs
      refine hs.congr_fun fun m ↦ ?_
      rw [harmonicCoeffB_def]
    have hpow_le : ∀ m : ℕ, ‖z‖ ^ (m + 1) ≤ ‖z‖ := fun m ↦ by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz_lt.le)
    have hsumm_dh : Summable (fun m : ℕ ↦
        ‖((m + 2 : ℕ) : ℂ) * harmonicCoeffA f (m + 2) * z ^ (m + 1)‖) := by
      refine (hsa.mul_left ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 1)
            ≤ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ :=
              mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
        _ = ‖z‖ * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) := by ring
    have hsumm_dg : Summable (fun m : ℕ ↦
        ‖((m + 2 : ℕ) : ℂ) * harmonicCoeffB f (m + 2) * z ^ (m + 1)‖) := by
      refine (hsb2.mul_left ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ * ‖z‖ ^ (m + 1)
            ≤ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ * ‖z‖ :=
              mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
        _ = ‖z‖ * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) := by ring
    have hnorm_dh : ‖deriv (analyticPart f) z - 1‖ ≤
        ‖z‖ * ∑' m, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ := by
      rw [← hdh_tail.tsum_eq, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hsumm_dh).trans
        (hsumm_dh.tsum_le_tsum (fun m ↦ ?_) (hsa.mul_left ‖z‖))
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ ^ (m + 1)
            ≤ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖ * ‖z‖ :=
              mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
        _ = ‖z‖ * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA f (m + 2)‖) := by ring
    have hnorm_dg : ‖deriv (coanalyticPart f) z - harmonicCoeffB f 1‖ ≤
        ‖z‖ * ∑' m, ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ := by
      rw [← hdg_tail.tsum_eq, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hsumm_dg).trans
        (hsumm_dg.tsum_le_tsum (fun m ↦ ?_) (hsb2.mul_left ‖z‖))
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ * ‖z‖ ^ (m + 1)
            ≤ ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖ * ‖z‖ :=
              mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
        _ = ‖z‖ * (((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffB f (m + 2)‖) := by ring
    have hlb : 1 - ‖deriv (analyticPart f) z - 1‖ ≤ ‖deriv (analyticPart f) z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-(deriv (analyticPart f) z - 1))
      rw [sub_neg_eq_add, add_sub_cancel, norm_neg, norm_one] at h
      linarith
    have hub : ‖deriv (coanalyticPart f) z‖ ≤
        ‖harmonicCoeffB f 1‖ + ‖deriv (coanalyticPart f) z - harmonicCoeffB f 1‖ := by
      have h := norm_add_le (harmonicCoeffB f 1) (deriv (coanalyticPart f) z - harmonicCoeffB f 1)
      rw [add_sub_cancel] at h
      exact h
    have htail_mul := mul_le_mul_of_nonneg_left htail_le (norm_nonneg z)
    have hpos : 0 < (1 - ‖z‖) * (1 - ‖harmonicCoeffB f 1‖) := by
      have h1z : 0 < 1 - ‖z‖ := by linarith
      have h1b : 0 < 1 - ‖harmonicCoeffB f 1‖ := by linarith
      positivity
    linarith

/-- Repaired Theorem 1 (univalence and sense-preserving part): under `(2'1)` and `|b_1| < 1`,
the operator image $C_\lambda^k \mathcal{ERF}$ belongs to $\mathcal{SH}$ (it is harmonic,
univalent, and sense-preserving on $\mathbb{U}$). -/
theorem alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) (hb1 : ‖harmonicCoeffB f 1‖ < 1) :
    IsInClassSH (alShaqsiDarusErF k lam f) := by
  obtain ⟨hsa, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf).mp hc
  have h1γ : 0 < 1 - γ := by linarith
  have hb1' : ‖harmonicCoeffB (alShaqsiDarusErF k lam f) 1‖ < 1 := by
    rw [hf.harmonicCoeffB_alShaqsiDarusErF k lam 1, alShaqsiDarusFactor_one, normErrorCoeff_one,
      mul_one, one_mul]
    exact hb1
  have hleA : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA (alShaqsiDarusErF k lam f) (m + 2)‖ ≤
        coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ := by
    intro m
    rw [hf.harmonicCoeffA_alShaqsiDarusErF k lam (m + 2), norm_mul,
      norm_alShaqsiDarusFactor_mul_normErrorCoeff, coeffWeightA_succ,
      show (m + 1 + 1 : ℕ) = m + 2 from rfl]
    have hw := erOpWeight_nonneg k lam (m + 2)
    have hcoeff : ((m + 2 : ℕ) : ℝ) ≤ (((m + 2 : ℕ) : ℝ) - γ) / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff hw) (norm_nonneg (harmonicCoeffA f (m + 2)))
    simpa [mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hleB : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * ‖harmonicCoeffB (alShaqsiDarusErF k lam f) (m + 1)‖ ≤
        coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ := by
    intro m
    rw [hf.harmonicCoeffB_alShaqsiDarusErF k lam (m + 1), norm_mul,
      norm_alShaqsiDarusFactor_mul_normErrorCoeff, coeffWeightB_succ]
    have hw := erOpWeight_nonneg k lam (m + 1)
    have hcoeff : ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + γ) / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff hw) (norm_nonneg (harmonicCoeffB f (m + 1)))
    have hrhs : (((m + 1 : ℕ) : ℝ) + γ) / (1 - γ) * erOpWeight k lam (m + 1) *
        ‖harmonicCoeffB f (m + 1)‖ =
        erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) / (1 - γ) *
          ‖harmonicCoeffB f (m + 1)‖ := by ring
    linarith [hrhs]
  have hsa' : Summable (fun m : ℕ ↦
      ((m + 2 : ℕ) : ℝ) * ‖harmonicCoeffA (alShaqsiDarusErF k lam f) (m + 2)‖) :=
    hsa.of_nonneg_of_le (fun _ ↦ by positivity) hleA
  have hsb' : Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * ‖harmonicCoeffB (alShaqsiDarusErF k lam f) (m + 1)‖) :=
    hsb.of_nonneg_of_le (fun _ ↦ by positivity) hleB
  refine isInClassSH_of_deriv_coeff_sum_le_one (hf.isInClassH_alShaqsiDarusErF k lam)
    hb1' hsa' hsb' ?_
  have h1 := hsa'.tsum_le_tsum hleA hsa
  have h2 := hsb'.tsum_le_tsum hleB hsb
  linarith

/-- Corollary of repaired Theorem 1 when `0 < γ < 1`: `|b_1| < 1` holds automatically. -/
theorem alShaqsiDarusErF_isInClassSH_of_pos {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) :
    IsInClassSH (alShaqsiDarusErF k lam f) :=
  alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo hγ0.le hγ1 hf hc
    (norm_harmonicCoeffB_one_lt_one_of_pos hγ0 hγ1 hf hc)

end Univalence

end Papers.arxiv_2510_20710
