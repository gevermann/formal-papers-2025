module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CommutingPermutations
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2506_06894.ContourLogConcavity
public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.FiniteDifferences
public import Papers.arxiv_2506_06894.MainTheorems
public import Papers.arxiv_2506_06894.SaddlePatchBounds
public import Papers.arxiv_2506_06894.StaircaseZ

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Papers.arxiv_2506_06894.LogConvexity
import Papers.arxiv_2506_06894.SaddleParams

/-!
# Strict Log-Concavity, Errata Disproofs, and Joint Non-Vacuity Witnesses

This module proves Corollary 1.4 of Abdelmalek Abdesselam, *Proof of a
conjecture by Starr and log-concavity for random commuting permutations* (`arXiv:2506.06894v1`),
under standard Lean axioms, together with explicit counterexamples to the typographical errata in
the v1 preprint and joint non-vacuity witnesses instantiating all main theorems simultaneously.

## Main declarations

- `Papers.arxiv_2506_06894.logConcavityDiff`,
  `Papers.arxiv_2506_06894.tendsto_rpow_mul_logConcavityDiff`,
  `Papers.arxiv_2506_06894.tendsto_logConcavityDiff_div`,
  `Papers.arxiv_2506_06894.logConcavityDiff_isEquivalent`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_logConcave_eventually`: exact asymptotic
  $\Upsilon_n \sim \ell s^{-1} n^{-(\ell - 1)/\ell}$ and eventual strict log-concavity
  $A(\ell, n, k_n)^2 > A(\ell, n, k_n - 1) A(\ell, n, k_n + 1)$.
- `Papers.arxiv_2506_06894.deriv_realZeta_neg_one`,
  `Papers.arxiv_2506_06894.neg_deriv_realZeta_two_eq_tsum`,
  `Papers.arxiv_2506_06894.realZeta_three_le`,
  `Papers.arxiv_2506_06894.neg_deriv_realZeta_two_le`,
  `Papers.arxiv_2506_06894.constJ2_lt_constJ2Printed`,
  `Papers.arxiv_2506_06894.constJ2Printed_neg`,
  `Papers.arxiv_2506_06894.constJ2_neg`: exact functional-equation identity for $\zeta'(-1)$ and
  rigorous sign proofs $J_2 < J_{2,\mathrm{printed}} < 0$.
- `Papers.arxiv_2506_06894.not_isEquivalent_starrThree_printed_linear`,
  `Papers.arxiv_2506_06894.not_isEquivalent_starrThree_printed_constJ2Printed`,
  `Papers.arxiv_2506_06894.staircaseZCoeff_two_two_zero_one_ne_printed_cup`,
  `Papers.arxiv_2506_06894.not_minorSeriesW_re_ge_printed_line1079`,
  `Papers.arxiv_2506_06894.deriv_sin_div_sub_cos_ne_printed_line1092`: formal counterexamples
  for the typographical errata recorded in `README.md#formalization-notes`.
- `Papers.arxiv_2506_06894.canonicalOrbitSeq`,
  `Papers.arxiv_2506_06894.canonicalOrbitSeq_mem_Icc`,
  `Papers.arxiv_2506_06894.tendsto_canonicalOrbitSeq_div_rpow`,
  `Papers.arxiv_2506_06894.nonvacuity_mainTheorems_and_logConcavity`: joint non-vacuity
  witnesses for Theorems 1.1--1.3 and Corollary 1.4.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 123--131, 1603--1679 (Section 6):
  `Papers.arxiv_2506_06894.logConcavityDiff`,
  `Papers.arxiv_2506_06894.tendsto_rpow_mul_logConcavityDiff`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_logConcave_eventually`.
- Lines 115, 266--269, 568, 1079, 1092: errata counterexamples.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Filter Finset Topology

/-! ### Section 6 Log-Concavity Gap and Corollary 1.4 -/

/-- Logarithmic second difference
$$\Upsilon_n(\ell, k) := 2\ln A(\ell, n, k) - \ln A(\ell, n, k - 1) - \ln A(\ell, n, k + 1).$$ -/
noncomputable def logConcavityDiff (ℓ n k : ℕ) : ℝ :=
  2 * Real.log (Equiv.Perm.commutingOrbitCount ℓ n k : ℝ) -
    Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k - 1) : ℝ) -
    Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k + 1) : ℝ)

theorem logConcavityDiff_def (ℓ n k : ℕ) :
    logConcavityDiff ℓ n k =
      2 * Real.log (Equiv.Perm.commutingOrbitCount ℓ n k : ℝ) -
        Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k - 1) : ℝ) -
        Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k + 1) : ℝ) := by rfl

@[simp]
theorem logConcavityDiff_apply (ℓ n k : ℕ) :
    logConcavityDiff ℓ n k =
      2 * Real.log (Equiv.Perm.commutingOrbitCount ℓ n k : ℝ) -
        Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k - 1) : ℝ) -
        Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k + 1) : ℝ) := by rfl

private lemma eventually_succ_le_of_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n + 1 ≤ n := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hexp_le : ((ℓ : ℝ) - 1) / (ℓ : ℝ) ≤ 1 := by rw [div_le_one hℓ_pos]; linarith
  have hk_succ := tendsto_kn_succ_div_rpow hℓ hk
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk,
    eventually_ge_atTop 1, hk_succ.eventually (Iio_mem_nhds hs1)] with n ⟨hk_pos, _⟩ hn hlt
  refine ⟨hk_pos, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hrpow_le : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      _ = (n : ℝ) := Real.rpow_one _
  have hk_lt_rpow : ((k n + 1 : ℕ) : ℝ) < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
    (div_lt_one hrpow_pos).mp hlt
  have hk_lt_n : ((k n + 1 : ℕ) : ℝ) < (n : ℝ) := hk_lt_rpow.trans_le hrpow_le
  exact (Nat.cast_lt.mp hk_lt_n).le

/-- Exact asymptotic $\lim_{n \to \infty} n^{(\ell - 1)/\ell}\,\Upsilon_n = \ell s^{-1}$
along $k_n \sim s\, n^{(\ell - 1)/\ell}$ for $\ell \ge 2$ and $s \in (0, 1)$, deduced from the
common-contour saddle-point ratio gap (`tendsto_rpow_mul_saddleRatioGap`). -/
theorem tendsto_rpow_mul_logConcavityDiff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * logConcavityDiff ℓ n (k n))
      atTop (𝓝 ((ℓ : ℝ) * s⁻¹)) := by
  have hgap := tendsto_rpow_mul_saddleRatioGap hℓ hs0 hs1 hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 1) / (ℓ : ℝ) :=
    div_pos (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]) hℓ_pos
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  let g : ℕ → ℝ := fun n ↦
    1 - saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
        saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
      saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ^ 2
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    refine (hgap.2.div_atTop hrpow_top).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_ne : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    dsimp only [g]
    rw [mul_div_cancel_left₀ _ hrpow_ne]
  have hlim_val_pos : 0 < (ℓ : ℝ) * s⁻¹ := mul_pos hℓ_pos (inv_pos.mpr hs0)
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n := by
    filter_upwards [eventually_ge_atTop 1, hgap.2.eventually (Ioi_mem_nhds hlim_val_pos)] with
      n hn hpos
    have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    exact (mul_pos_iff_of_pos_left hrpow_pos).mp hpos
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 :=
      (h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)).congr_deriv (by ring)
    exact h2.fun_neg.congr_deriv (by ring)
  have hslope_lim : Tendsto (fun n : ℕ ↦ -Real.log (1 - g n) / g n) atTop (𝓝 1) := by
    have hs0_lim := hlog_deriv.tendsto_slope_zero
    have hg_nhds : Tendsto g atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hg_lim, hg_pos.mono fun _ h ↦ h.ne'⟩
    refine (hs0_lim.comp hg_nhds).congr' ?_
    filter_upwards [hg_pos] with n hn
    simp only [Function.comp_def, zero_add, sub_zero, Real.log_one, neg_zero, smul_eq_mul,
      inv_mul_eq_div]
  have hprod := hgap.2.mul hslope_lim
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_succ_le_of_tendsto hℓ hs0 hs1 hk,
    hgap.1, hg_pos] with n hn ⟨hk1, hk_succ⟩ ⟨hIm_pos, hI0_pos, hIp_pos⟩ hgn_pos
  have ht_pos : 0 < saddleT ℓ n (k n) :=
    saddleT_pos hℓ hk1 (lt_of_lt_of_le (Nat.lt_succ_self _) hk_succ)
  have hρ_pos : 0 < saddleRho ℓ n (k n) :=
    saddleRho_pos hℓ hk1 (lt_of_lt_of_le (Nat.lt_succ_self _) hk_succ)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hM_eq : ∀ m : ℕ, 0 < contourMaxModulus ℓ n m (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) :=
    fun m ↦ by
      rw [contourMaxModulus_eq ℓ n m ht_pos hρ_pos]
      exact Real.exp_pos _
  have hA_eq : ∀ m : ℕ, m ≤ n →
      (Equiv.Perm.commutingOrbitCount ℓ n m : ℝ) =
        (n.factorial : ℝ) * contourMaxModulus ℓ n m (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
          saddleReIntegral ℓ n m (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) := fun m hm ↦ by
    have hc := congrArg Complex.re
      (commutingOrbitCount_div_factorial_eq_mul_saddleIntegral (by omega : 1 ≤ ℓ) hm ht_pos hρ_pos)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.re_ofReal_mul, ← saddleReIntegral_def] at hc
    exact (div_eq_iff hfac_pos.ne').mp hc |>.trans (by ring)
  have hAm := hA_eq (k n - 1) (le_trans (Nat.sub_le _ _) (le_trans (Nat.le_succ _) hk_succ))
  have hA0 := hA_eq (k n) (le_trans (Nat.le_succ _) hk_succ)
  have hAp := hA_eq (k n + 1) hk_succ
  have hMm_pos := hM_eq (k n - 1)
  have hM0_pos := hM_eq (k n)
  have hMp_pos := hM_eq (k n + 1)
  have hM_mul := contourMaxModulus_shifted_mul_eq (ℓ := ℓ) (n := n) hk1 ht_pos hρ_pos
  have hAm_pos : 0 < (Equiv.Perm.commutingOrbitCount ℓ n (k n - 1) : ℝ) := by
    rw [hAm]; exact mul_pos (mul_pos hfac_pos hMm_pos) hIm_pos
  have hA0_pos : 0 < (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) := by
    rw [hA0]; exact mul_pos (mul_pos hfac_pos hM0_pos) hI0_pos
  have hAp_pos : 0 < (Equiv.Perm.commutingOrbitCount ℓ n (k n + 1) : ℝ) := by
    rw [hAp]; exact mul_pos (mul_pos hfac_pos hMp_pos) hIp_pos
  have hratio_eq :
      (Equiv.Perm.commutingOrbitCount ℓ n (k n - 1) : ℝ) *
          (Equiv.Perm.commutingOrbitCount ℓ n (k n + 1) : ℝ) /
          (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) ^ 2 =
        1 - g n := by
    rw [hAm, hA0, hAp]
    dsimp only [g]
    have hnum : (n.factorial : ℝ) *
          contourMaxModulus ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
          saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
        ((n.factorial : ℝ) *
          contourMaxModulus ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
          saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) =
        (n.factorial : ℝ) ^ 2 *
          contourMaxModulus ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ^ 2 *
          (saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
            saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) := by
      calc _ = (n.factorial : ℝ) ^ 2 *
            (contourMaxModulus ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
              contourMaxModulus ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) *
            (saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
              saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) := by
            ring
        _ = _ := by rw [hM_mul]
    rw [hnum]
    field_simp [hfac_pos.ne', hM0_pos.ne', hI0_pos.ne']
    ring
  have hlog_eq : logConcavityDiff ℓ n (k n) = -Real.log (1 - g n) := by
    rw [← hratio_eq, logConcavityDiff_apply,
      Real.log_div (mul_pos hAm_pos hAp_pos).ne' (sq_pos_of_pos hA0_pos).ne',
      Real.log_mul hAm_pos.ne' hAp_pos.ne', Real.log_pow, Nat.cast_ofNat]
    ring
  change ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * g n) * (-Real.log (1 - g n) / g n) =
    (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * logConcavityDiff ℓ n (k n)
  rw [hlog_eq, mul_assoc, mul_div_cancel₀ _ hgn_pos.ne']

/-- Ratio limit $\Upsilon_n / (\ell s^{-1} n^{-(\ell - 1)/\ell}) \to 1$. -/
theorem tendsto_logConcavityDiff_div {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      logConcavityDiff ℓ n (k n) /
        ((ℓ : ℝ) * s⁻¹ * (n : ℝ) ^ (-(((ℓ : ℝ) - 1) / (ℓ : ℝ))))) atTop (𝓝 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hlim_ne : (ℓ : ℝ) * s⁻¹ ≠ 0 := mul_ne_zero hℓ_pos.ne' (inv_ne_zero hs0.ne')
  have hdiv := (tendsto_rpow_mul_logConcavityDiff hℓ hs0 hs1 hk).div_const ((ℓ : ℝ) * s⁻¹)
  rw [div_self hlim_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_neg hn_pos.le]
  field_simp [hlim_ne, (Real.rpow_pos_of_pos hn_pos (((ℓ : ℝ) - 1) / (ℓ : ℝ))).ne']

/-- Asymptotic equivalence form $\Upsilon_n \sim \ell s^{-1} n^{-(\ell - 1)/\ell}$. -/
theorem logConcavityDiff_isEquivalent {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    (fun n : ℕ ↦ logConcavityDiff ℓ n (k n)) ~[atTop]
      (fun n : ℕ ↦ (ℓ : ℝ) * s⁻¹ * (n : ℝ) ^ (-(((ℓ : ℝ) - 1) / (ℓ : ℝ)))) :=
  isEquivalent_of_tendsto_one (tendsto_logConcavityDiff_div hℓ hs0 hs1 hk)

/-- Corollary 1.4: for every $\ell \ge 2$, $s \in (0, 1)$, and sequence
$(k_n)_{n \ge 1}$ with $k_n \sim s\,n^{(\ell - 1)/\ell}$, we have strict log-concavity
$$A(\ell, n, k_n)^2 > A(\ell, n, k_n - 1) A(\ell, n, k_n + 1)$$
for all sufficiently large $n$. -/
theorem commutingOrbitCount_logConcave_eventually {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop,
      Equiv.Perm.commutingOrbitCount ℓ n (k n) ^ 2 >
        Equiv.Perm.commutingOrbitCount ℓ n (k n - 1) *
          Equiv.Perm.commutingOrbitCount ℓ n (k n + 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hc_pos : 0 < (ℓ : ℝ) * s⁻¹ := mul_pos hℓ_pos (inv_pos.mpr hs0)
  have hdiff_lim := tendsto_rpow_mul_logConcavityDiff hℓ hs0 hs1 hk
  have hpos_m := commutingOrbitCount_eventually_pos hℓ hs0 hs1 (tendsto_kn_pred_div_rpow hℓ hs0 hk)
  have hpos_0 := commutingOrbitCount_eventually_pos hℓ hs0 hs1 hk
  have hpos_p := commutingOrbitCount_eventually_pos hℓ hs0 hs1 (tendsto_kn_succ_div_rpow hℓ hk)
  filter_upwards [eventually_ge_atTop 1, hdiff_lim.eventually (Ioi_mem_nhds hc_pos),
    hpos_m, hpos_0, hpos_p] with n hn hdiff_pos hm h0 hp
  have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hlog_pos : 0 < logConcavityDiff ℓ n (k n) := (mul_pos_iff_of_pos_left hrpow_pos).mp hdiff_pos
  have hAm : (0 : ℝ) < (Equiv.Perm.commutingOrbitCount ℓ n (k n - 1) : ℝ) := Nat.cast_pos.mpr hm
  have hA0 : (0 : ℝ) < (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) := Nat.cast_pos.mpr h0
  have hAp : (0 : ℝ) < (Equiv.Perm.commutingOrbitCount ℓ n (k n + 1) : ℝ) := Nat.cast_pos.mpr hp
  have hlog_lt :
      Real.log ((Equiv.Perm.commutingOrbitCount ℓ n (k n - 1) : ℝ) *
          (Equiv.Perm.commutingOrbitCount ℓ n (k n + 1) : ℝ)) <
        Real.log ((Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) ^ 2) := by
    rw [Real.log_mul hAm.ne' hAp.ne', Real.log_pow, Nat.cast_ofNat]
    rw [logConcavityDiff_apply] at hlog_pos
    linarith
  have hr_lt :
      (Equiv.Perm.commutingOrbitCount ℓ n (k n - 1) : ℝ) *
          (Equiv.Perm.commutingOrbitCount ℓ n (k n + 1) : ℝ) <
        (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) ^ 2 :=
    (Real.log_lt_log_iff (mul_pos hAm hAp) (sq_pos_of_pos hA0)).mp hlog_lt
  exact_mod_cast hr_lt

/-! ### Exact $\zeta'(-1)$ Functional Equation and Quantitative Bounds for $J_2$ -/

/-- Exact functional-equation identity for $\zeta'(-1)$:
$$\zeta'(-1) = \frac{1 - \gamma - \ln(2\pi)}{12} + \frac{\zeta'(2)}{2\pi^2}.$$ -/
theorem deriv_realZeta_neg_one :
    deriv realZeta (-1) =
      (1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 12 +
        deriv realZeta 2 / (2 * Real.pi ^ 2) := by
  let A : ℂ → ℂ := fun s ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-s)
  let B : ℂ → ℂ := Complex.Gamma
  let C : ℂ → ℂ := fun s ↦ Complex.cos ((Real.pi : ℂ) * s / 2)
  let D : ℂ → ℂ := riemannZeta
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_c : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; ring
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    rw [h2pi_c]
    exact Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have hA : HasDerivAt A
      (2 * ((2 * (Real.pi : ℂ)) ^ (-2 : ℂ) * Complex.log (2 * (Real.pi : ℂ)) * (-1))) 2 := by
    have hpow := ((hasDerivAt_id (2 : ℂ)).neg).const_cpow (Or.inl h2pi_ne)
    exact hpow.const_mul 2
  have hB : HasDerivAt B (-Real.eulerMascheroniConstant + 1) 2 := by
    rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num]
    refine (Complex.hasDerivAt_Gamma_nat 1).congr_deriv ?_
    simp [harmonic_succ, harmonic_zero]
  have hC : HasDerivAt C 0 2 := by
    have harg : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s / 2) ((Real.pi : ℂ) / 2) 2 :=
      (((hasDerivAt_id (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by ring)
    have hc := (Complex.hasDerivAt_cos _).comp 2 harg
    have hsin : Complex.sin ((Real.pi : ℂ) * 2 / 2) = 0 := by
      rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, Complex.sin_pi]
    exact hc.congr_deriv (by rw [hsin]; ring)
  have hD : HasDerivAt D (deriv riemannZeta 2) 2 :=
    (differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).hasDerivAt
  have hLHS : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (-deriv riemannZeta (-1)) 2 := by
    have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 2 :=
      ((hasDerivAt_const (2 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (2 : ℂ))).congr_deriv
        (by ring)
    have hz : HasDerivAt riemannZeta (deriv riemannZeta (-1)) ((1 : ℂ) - 2) := by
      rw [show (1 : ℂ) - 2 = -1 by ring]
      exact (differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) ≠ 1)).hasDerivAt
    exact (hz.comp 2 hsub).congr_deriv (by ring)
  have heq : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 (2 : ℂ)]
      fun s ↦ A s * B s * C s * D s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with s hs
    have hsn : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
      have hr := congrArg Complex.re h
      simp at hr
      linarith [hs, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hs1 : s ≠ 1 := fun h ↦ by have hr := congrArg Complex.re h; simp at hr; linarith
    exact riemannZeta_one_sub hsn hs1
  have hRHS := ((hA.mul hB).mul hC).mul hD
  have hd_eq := (hLHS.congr_of_eventuallyEq heq.symm).unique hRHS
  have hA2 : A 2 = 1 / (2 * (Real.pi : ℂ) ^ 2) := by
    dsimp only [A]
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    ring
  have hB2 : B 2 = 1 := by simp [B]
  have hC2 : C 2 = -1 := by
    dsimp only [C]
    rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, Complex.cos_pi]
  have hD2 : D 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hA2_deriv : (2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-2 : ℂ) *
      Complex.log (2 * (Real.pi : ℂ)) * (-1)) =
      -((Real.log (2 * Real.pi) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2) := by
    have hpow2 : (2 * (Real.pi : ℂ)) ^ (-2 : ℂ) = (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      ring
    rw [hpow2, h2pi_c, ← Complex.ofReal_log h2pi_pos.le]
    ring
  simp only [Pi.mul_apply, hA2, hB2, hC2, hD2, hA2_deriv, mul_zero] at hd_eq
  have hdz1 : deriv riemannZeta (-1) = ((deriv realZeta (-1) : ℝ) : ℂ) := by
    simpa using (ofReal_deriv_realZeta (by norm_num : (-1 : ℝ) ≠ 1)).symm
  have hdz2 : deriv riemannZeta 2 = ((deriv realZeta 2 : ℝ) : ℂ) := by
    simpa using (ofReal_deriv_realZeta (by norm_num : (2 : ℝ) ≠ 1)).symm
  rw [hdz1, hdz2] at hd_eq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhd : -((deriv realZeta (-1) : ℝ) : ℂ) =
      -((1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi) : ℝ) : ℂ) / 12 -
        ((deriv realZeta 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2) := by
    rw [hd_eq]
    push_cast
    field_simp [hpi_ne]
    ring
  have hc_eq : ((deriv realZeta (-1) : ℝ) : ℂ) =
      (((1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 12 +
        deriv realZeta 2 / (2 * Real.pi ^ 2) : ℝ) : ℂ) := by
    calc ((deriv realZeta (-1) : ℝ) : ℂ) = -(-((deriv realZeta (-1) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hhd]; push_cast; ring
  exact Complex.ofReal_injective hc_eq

/-- Series formula $-\zeta'(2) = \sum_{n=0}^\infty \frac{\ln n}{n^2}$ together with summability. -/
theorem neg_deriv_realZeta_two_eq_tsum :
    Summable (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) ∧
      -deriv realZeta 2 = ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
  have habs : LSeries.abscissaOfAbsConv 1 < (2 : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    norm_cast
  have hsum_c : LSeriesSummable (LSeries.logMul 1) 2 := LSeriesSummable_logMul_of_lt_re habs
  have hterm_re : ∀ n : ℕ, (LSeries.term (LSeries.logMul 1) 2 n).re =
      Real.log (n : ℝ) / (n : ℝ) ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, Pi.one_apply, mul_one,
        ← Complex.natCast_log]
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_re]
  have hsum_r : Summable (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
    (Complex.reCLM.summable hsum_c).congr hterm_re
  refine ⟨hsum_r, ?_⟩
  have heq : LSeries 1 =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with s hs
    exact LSeries_one_eq_riemannZeta hs
  have hd_eq : deriv riemannZeta 2 = -LSeries (LSeries.logMul 1) 2 := by
    rw [← heq.deriv_eq, LSeries_deriv habs]
  have hre_deriv : deriv realZeta 2 = (deriv riemannZeta 2).re := by
    simpa using (congrArg Complex.re (ofReal_deriv_realZeta (by norm_num : (2 : ℝ) ≠ 1)))
  rw [hre_deriv, hd_eq, Complex.neg_re, neg_neg, LSeries, ← Complex.reCLM_apply,
    ContinuousLinearMap.map_tsum Complex.reCLM hsum_c]
  exact tsum_congr hterm_re

/-- Elementary upper bound $\zeta(3) \le 5 / 4$. -/
theorem realZeta_three_le : realZeta 3 ≤ 5 / 4 := by
  have hsum_c : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ)) := by
    refine Summable.of_norm ?_
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    refine ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ ?_
    have heq : ((n : ℂ) + 1) ^ (3 : ℂ) = ((((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
    rw [heq, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast; rfl
  have hreal : ∀ n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ)).re =
      1 / ((n : ℝ) + 1) ^ 3 := fun n ↦ by
    have heq : ((n : ℂ) + 1) ^ (3 : ℂ) = ((((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
    rw [heq, show (1 : ℂ) / ((((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) =
      (((1 / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]
  have hsum_r : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3) :=
    (Complex.reCLM.summable hsum_c).congr hreal
  have hzeta3 : realZeta 3 = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
    have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
    rw [realZeta_apply, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, congrArg Complex.re hz,
      ← Complex.reCLM_apply, ContinuousLinearMap.map_tsum Complex.reCLM hsum_c]
    exact tsum_congr hreal
  rw [hzeta3]
  refine hsum_r.tsum_le_of_sum_range_le fun N ↦ ?_
  have hmono : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 3 ≤
      ∑ n ∈ Finset.range (N + 1), 1 / ((n : ℝ) + 1) ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
      fun _ _ _ ↦ by positivity
  refine hmono.trans ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, one_pow, div_one]
  have htele : ∀ m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
      (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) - (1 / 4 : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) :=
    fun m ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hineq : 4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ ((m : ℝ) + 2) ^ 3 := by
        nlinarith [mul_nonneg hm2.le (sq_nonneg (m : ℝ))]
      rw [show (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) - (1 / 4 : ℝ) * (1 / ((m : ℝ) + 2)) =
          1 / (4 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) by field_simp [hm1.ne', hm2.ne']; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hineq
  have hsum_le : ∑ m ∈ Finset.range N, 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
      ∑ m ∈ Finset.range N,
        ((1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) - (1 / 4 : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) + 1))) :=
    Finset.sum_le_sum fun m _ ↦ htele m
  have hsum_sub :
      (∑ m ∈ Finset.range N,
        ((1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) - (1 / 4 : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) + 1)))) =
        (1 / 4 : ℝ) * (1 / ((0 : ℝ) + 1)) - (1 / 4 : ℝ) * (1 / ((N : ℝ) + 1)) := by
    simpa using Finset.sum_range_sub' (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1))) N
  have htail_nn : 0 ≤ (1 / 4 : ℝ) * (1 / ((N : ℝ) + 1)) := by positivity
  linarith

/-- Elementary upper bound $-\zeta'(2) \le \frac{1}{4} + \frac{2}{9} + \frac{4}{\sqrt{3}}$. -/
theorem neg_deriv_realZeta_two_le :
    -deriv realZeta 2 ≤ 1 / 4 + 2 / 9 + 4 / Real.sqrt 3 := by
  obtain ⟨hsum, heq⟩ := neg_deriv_realZeta_two_eq_tsum
  rw [heq]
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  have hnn : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      exact div_nonneg (Real.log_nonneg hn1) (sq_nonneg _)
  have hmono : ∑ n ∈ Finset.range N, Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.range (N + 4), Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ ↦ hnn n
  refine hmono.trans ?_
  rw [show N + 4 = 4 + N by omega, Finset.sum_range_add]
  have hhead : ∑ n ∈ Finset.range 4, Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 4 + 2 / 9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, Real.log_zero, zero_div, Nat.cast_one, Real.log_one, zero_add]
    have h2 : Real.log (2 : ℝ) / (2 : ℝ) ^ 2 ≤ 1 / 4 := by
      have hl : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      linarith
    have h3 : Real.log (3 : ℝ) / (3 : ℝ) ^ 2 ≤ 2 / 9 := by
      have hl : Real.log (3 : ℝ) ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  have htail : ∀ m : ℕ, Real.log ((4 + m : ℕ) : ℝ) / ((4 + m : ℕ) : ℝ) ^ 2 ≤
      4 / Real.sqrt ((m : ℝ) + 3) - 4 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 3) := fun m ↦ by
    have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hm4 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    have hcast4 : ((4 + m : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
    have hcast1 : (((m + 1 : ℕ) : ℝ) + 3) = (m : ℝ) + 4 := by push_cast; ring
    rw [hcast4, hcast1]
    set a : ℝ := Real.sqrt ((m : ℝ) + 3)
    set b : ℝ := Real.sqrt ((m : ℝ) + 4)
    have ha : 0 < a := Real.sqrt_pos.mpr hm3
    have hb : 0 < b := Real.sqrt_pos.mpr hm4
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha_sq : a ^ 2 = (m : ℝ) + 3 := Real.sq_sqrt hm3.le
    have hb_sq : b ^ 2 = (m : ℝ) + 4 := Real.sq_sqrt hm4.le
    have hlog_bd : Real.log ((m : ℝ) + 4) ≤ 2 * b := by
      rw [← hb_sq, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hb]
    have hdiff_id : 4 / a - 4 / b = 4 / (a * b * (b + a)) := by
      rw [div_sub_div _ _ ha.ne' hb.ne',
        div_eq_div_iff (mul_ne_zero ha.ne' hb.ne') (by positivity)]
      linear_combination 4 * a * b * (hb_sq - ha_sq)
    have hden_le : a * b * (b + a) ≤ 2 * b ^ 3 := by
      have ha1 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb.le
      have ha2 : b + a ≤ 2 * b := by linarith
      calc a * b * (b + a) ≤ (b * b) * (2 * b) := mul_le_mul ha1 ha2 (by positivity) (by positivity)
        _ = 2 * b ^ 3 := by ring
    have hle_rhs : 2 / b ^ 3 ≤ 4 / a - 4 / b := by
      rw [hdiff_id, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlhs : Real.log ((m : ℝ) + 4) / ((m : ℝ) + 4) ^ 2 ≤ 2 / b ^ 3 := by
      calc Real.log ((m : ℝ) + 4) / ((m : ℝ) + 4) ^ 2
          ≤ (2 * b) / (b ^ 2) ^ 2 := by
            rw [hb_sq]
            exact div_le_div_of_nonneg_right hlog_bd (by positivity)
        _ = 2 / b ^ 3 := by field_simp [hb.ne']
    exact hlhs.trans hle_rhs
  have hsum_tail : ∑ m ∈ Finset.range N, Real.log ((4 + m : ℕ) : ℝ) / ((4 + m : ℕ) : ℝ) ^ 2 ≤
      4 / Real.sqrt 3 := by
    calc ∑ m ∈ Finset.range N, Real.log ((4 + m : ℕ) : ℝ) / ((4 + m : ℕ) : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.range N,
            (4 / Real.sqrt ((m : ℝ) + 3) - 4 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 3)) :=
          Finset.sum_le_sum fun m _ ↦ htail m
      _ = 4 / Real.sqrt ((0 : ℝ) + 3) - 4 / Real.sqrt ((N : ℝ) + 3) := by
          simpa using Finset.sum_range_sub' (fun m : ℕ ↦ 4 / Real.sqrt ((m : ℝ) + 3)) N
      _ ≤ 4 / Real.sqrt 3 := by
          have hnn_end : 0 ≤ 4 / Real.sqrt ((N : ℝ) + 3) := by positivity
          rw [zero_add]; linarith
  linarith

/-- Strict inequality $J_2 < J_{2,\mathrm{printed}}$: repairing $-2(\ln 2)$ to $-4(\ln 2)$ in
`BivariateAsymptoticsV1.tex:267` strictly decreases $J_2$. -/
theorem constJ2_lt_constJ2Printed : constJ2 < constJ2Printed := by
  rw [constJ2_def, constJ2Printed_def, realZeta_neg_one, realZeta_zero]
  have hz2_pos : 0 < realZeta 2 := realZeta_nat_pos (by decide)
  have hz3_pos : 0 < realZeta 3 := realZeta_nat_pos (by decide)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : constJ2Printed - constJ2 = Real.log 2 / (12 * realZeta 2 * realZeta 3) := by
    rw [constJ2_def, constJ2Printed_def, realZeta_neg_one, realZeta_zero]
    field_simp [hz2_pos.ne', hz3_pos.ne']
    ring
  rw [constJ2_def, constJ2Printed_def, realZeta_neg_one, realZeta_zero] at hdiff
  have hdiff_pos : 0 < Real.log 2 / (12 * realZeta 2 * realZeta 3) :=
    div_pos hlog2_pos (by positivity)
  linarith

/-- Strict negativity $J_{2,\mathrm{printed}} < 0$ (hence $J_2 \ne J_{2,\mathrm{printed}}$ and
both constants are nonzero). -/
theorem constJ2Printed_neg : constJ2Printed < 0 := by
  have hz2_pos : 0 < realZeta 2 := realZeta_nat_pos (by decide)
  have hz3_pos : 0 < realZeta 3 := realZeta_nat_pos (by decide)
  have hz3_ge1 : 1 ≤ realZeta 3 := one_le_realZeta_nat (by decide)
  have hz3_le : realZeta 3 ≤ 5 / 4 := realZeta_three_le
  have hdz2_le : -deriv realZeta 2 ≤ 1 / 4 + 2 / 9 + 4 / Real.sqrt 3 := neg_deriv_realZeta_two_le
  have hsqrt3 : 1.7 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2_lo : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2pi_hi : Real.log (2 * Real.pi) < 2 := by
    have he1 : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : 2 * Real.pi < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    calc Real.log (2 * Real.pi) < Real.log (Real.exp 2) := Real.log_lt_log (by positivity) he2
      _ = 2 := Real.log_exp 2
  have hgamma : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hdz2_div : -deriv realZeta 2 / Real.pi ^ 2 < 0.287 := by
    have h4sqrt : 4 / Real.sqrt 3 < 4 / 1.7 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt3
    have hnum : -deriv realZeta 2 < 2.826 := by linarith
    have hden : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    calc -deriv realZeta 2 / Real.pi ^ 2
        < 2.826 / Real.pi ^ 2 := div_lt_div_of_pos_right hnum (sq_pos_of_pos Real.pi_pos)
      _ ≤ 2.826 / (3.14 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden.le
      _ < 0.287 := by norm_num
  have hbracket :
      ((Real.eulerMascheroniConstant - 1 + 2 * Real.log (2 * Real.pi) - Real.log 2 / 2) / 6 +
        -deriv realZeta 2 / Real.pi ^ 2) < 0.85 := by linarith
  have hmul_z3 :
      realZeta 3 *
          ((Real.eulerMascheroniConstant - 1 + 2 * Real.log (2 * Real.pi) - Real.log 2 / 2) / 6 +
            -deriv realZeta 2 / Real.pi ^ 2) < 1.07 := by
    nlinarith
  have hnum_eq :
      -3 * realZeta 0 ^ 2 * realZeta 2 -
          2 * Real.log 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
          4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
          4 * realZeta (-1) * deriv realZeta 0 * realZeta 3 =
        -Real.pi ^ 2 / 8 + realZeta 3 *
          ((Real.eulerMascheroniConstant - 1 + 2 * Real.log (2 * Real.pi) - Real.log 2 / 2) / 6 +
            -deriv realZeta 2 / Real.pi ^ 2) := by
    rw [realZeta_zero, realZeta_neg_one, realZeta_two, deriv_realZeta_zero, deriv_realZeta_neg_one]
    field_simp [Real.pi_ne_zero]
    ring
  have hnum_neg :
      -3 * realZeta 0 ^ 2 * realZeta 2 -
          2 * Real.log 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
          4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
          4 * realZeta (-1) * deriv realZeta 0 * realZeta 3 < 0 := by
    rw [hnum_eq]
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    linarith
  rw [constJ2Printed_def]
  exact mul_neg_of_pos_of_neg (div_pos one_pos (mul_pos hz2_pos (sq_pos_of_pos hz3_pos))) hnum_neg

/-- Strict negativity $J_2 < 0$. -/
theorem constJ2_neg : constJ2 < 0 :=
  constJ2_lt_constJ2Printed.trans constJ2Printed_neg

/-! ### Formal Counterexamples to Printed Typos (`README.md#formalization-notes`) -/

/-- Counterexample for `BivariateAsymptoticsV1.tex:115, 267`: replacing $+ J_2 u^2$ by a linear
term $+ c u$ with $c < 0$ (covering both $c = J_2$ from line 115 alone and
$c = J_{2,\mathrm{printed}}$ from lines 115 and 267) violates Theorem 1.3 for
every valid $(s, k_n)$. -/
theorem not_isEquivalent_starrThree_printed_linear {c : ℝ} (hc : c < 0) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    ¬ ((fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ)) ~[atTop]
        (fun n : ℕ ↦
          (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) *
            Real.exp (starrMainTerm 3 n (k n) +
              (k n : ℝ) * (constJ1 * ((k n : ℝ) / (n : ℝ)) +
                constJ2Log * ((k n : ℝ) / (n : ℝ)) ^ 2 * Real.log ((k n : ℝ) / (n : ℝ)) +
                c * ((k n : ℝ) / (n : ℝ)))))) := by
  intro heqv
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ)))
      atTop (𝓝 s) := by
    simpa [show ((3 : ℝ) - 1) / (3 : ℝ) = (2 / 3 : ℝ) by norm_num] using hk
  have hA_pos := commutingOrbitCount_eventually_pos (by decide : 2 ≤ 3) hs0 hs1 hk'
  have hratio := (isEquivalent_iff_tendsto_one (by
    have h1 : 0 < 1 / (Real.pi * Real.sqrt 2) := by positivity
    filter_upwards with n
    exact mul_ne_zero (mul_ne_zero h1.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Real.exp_ne_zero _))).mp heqv
  have htrue := tendsto_commutingOrbitCount_div_starrThree hs0 hs1 hk
  have hdiv : Tendsto (fun n : ℕ ↦
      Real.exp ((k n : ℝ) * (constJ2 * ((k n : ℝ) / (n : ℝ)) ^ 2 -
        c * ((k n : ℝ) / (n : ℝ))))) atTop (𝓝 1) := by
    have hq := hratio.div htrue one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hA_pos] with n hAn
    have hA_ne : (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr hAn).ne'
    have hexp_mul :
        Real.exp (starrMainTerm 3 n (k n) +
          (k n : ℝ) * starrCorrThree ((k n : ℝ) / (n : ℝ))) =
        Real.exp (starrMainTerm 3 n (k n) +
          (k n : ℝ) * (constJ1 * ((k n : ℝ) / (n : ℝ)) +
            constJ2Log * ((k n : ℝ) / (n : ℝ)) ^ 2 * Real.log ((k n : ℝ) / (n : ℝ)) +
            c * ((k n : ℝ) / (n : ℝ)))) *
          Real.exp ((k n : ℝ) * (constJ2 * ((k n : ℝ) / (n : ℝ)) ^ 2 -
            c * ((k n : ℝ) / (n : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      simp only [starrCorrThree_apply]
      ring
    have hpre_ne : (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [Pi.div_apply, Pi.div_apply, hexp_mul]
    field_simp [hA_ne, hpre_ne, Real.exp_ne_zero]
  have hku_top : Tendsto (fun n : ℕ ↦ (k n : ℝ) * ((k n : ℝ) / (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (hk.pow 2).pos_mul_atTop (sq_pos_of_pos hs0)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1
      norm_num
    rw [div_pow, hrpow]
    field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ)).ne']
  have hu_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 (s * 0)) :=
      hk.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos,
      show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
      ← div_eq_mul_inv]
  have harg_top : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (constJ2 * ((k n : ℝ) / (n : ℝ)) ^ 2 -
      c * ((k n : ℝ) / (n : ℝ)))) atTop atTop := by
    have hcoeff : Tendsto (fun n : ℕ ↦ constJ2 * ((k n : ℝ) / (n : ℝ)) - c) atTop
        (𝓝 (constJ2 * 0 - c)) := ((tendsto_const_nhds.mul hu_lim).sub_const c)
    rw [mul_zero, zero_sub] at hcoeff
    have hmul := hcoeff.pos_mul_atTop (neg_pos.mpr hc) hku_top
    refine hmul.congr fun n ↦ by ring
  have hexp_top : Tendsto (fun n : ℕ ↦ Real.exp ((k n : ℝ) *
      (constJ2 * ((k n : ℝ) / (n : ℝ)) ^ 2 - c * ((k n : ℝ) / (n : ℝ))))) atTop atTop :=
    Real.tendsto_exp_atTop.comp harg_top
  obtain ⟨n, hlt2, hge2⟩ := ((hdiv.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
    (hexp_top.eventually_ge_atTop 2)).exists
  linarith

/-- Counterexample for `BivariateAsymptoticsV1.tex:266--269`: even after repairing $+ J_2 u$ to
$+ J_2 u^2$ on line 115, using the printed constant $J_{2,\mathrm{printed}}$ (with $-2(\ln 2)$ in
place of $-4(\ln 2)$) violates Theorem 1.3 for every valid $(s, k_n)$. -/
theorem not_isEquivalent_starrThree_printed_constJ2Printed {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    ¬ ((fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ)) ~[atTop]
        (fun n : ℕ ↦
          (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) *
            Real.exp (starrMainTerm 3 n (k n) +
              (k n : ℝ) * (constJ1 * ((k n : ℝ) / (n : ℝ)) +
                constJ2Log * ((k n : ℝ) / (n : ℝ)) ^ 2 * Real.log ((k n : ℝ) / (n : ℝ)) +
                constJ2Printed * ((k n : ℝ) / (n : ℝ)) ^ 2)))) := by
  intro heqv
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ)))
      atTop (𝓝 s) := by
    simpa [show ((3 : ℝ) - 1) / (3 : ℝ) = (2 / 3 : ℝ) by norm_num] using hk
  have hA_pos := commutingOrbitCount_eventually_pos (by decide : 2 ≤ 3) hs0 hs1 hk'
  have hratio := (isEquivalent_iff_tendsto_one (by
    have h1 : 0 < 1 / (Real.pi * Real.sqrt 2) := by positivity
    filter_upwards with n
    exact mul_ne_zero (mul_ne_zero h1.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Real.exp_ne_zero _))).mp heqv
  have htrue := tendsto_commutingOrbitCount_div_starrThree hs0 hs1 hk
  have hdiv : Tendsto (fun n : ℕ ↦
      Real.exp ((k n : ℝ) * ((constJ2 - constJ2Printed) * ((k n : ℝ) / (n : ℝ)) ^ 2)))
      atTop (𝓝 1) := by
    have hq := hratio.div htrue one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hA_pos] with n hAn
    have hA_ne : (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr hAn).ne'
    have hexp_mul :
        Real.exp (starrMainTerm 3 n (k n) +
          (k n : ℝ) * starrCorrThree ((k n : ℝ) / (n : ℝ))) =
        Real.exp (starrMainTerm 3 n (k n) +
          (k n : ℝ) * (constJ1 * ((k n : ℝ) / (n : ℝ)) +
            constJ2Log * ((k n : ℝ) / (n : ℝ)) ^ 2 * Real.log ((k n : ℝ) / (n : ℝ)) +
            constJ2Printed * ((k n : ℝ) / (n : ℝ)) ^ 2)) *
          Real.exp ((k n : ℝ) * ((constJ2 - constJ2Printed) * ((k n : ℝ) / (n : ℝ)) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [starrCorrThree_apply]
      ring
    have hpre_ne : (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [Pi.div_apply, Pi.div_apply, hexp_mul]
    field_simp [hA_ne, hpre_ne, Real.exp_ne_zero]
  have hcube : Tendsto (fun n : ℕ ↦ (k n : ℝ) * ((k n : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 (s ^ 3)) := by
    refine (hk.pow 3).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, hrpow]
    ring
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp ((k n : ℝ) * ((constJ2 - constJ2Printed) * ((k n : ℝ) / (n : ℝ)) ^ 2)))
      atTop (𝓝 (Real.exp ((constJ2 - constJ2Printed) * s ^ 3))) := by
    have harg : Tendsto (fun n : ℕ ↦
        (k n : ℝ) * ((constJ2 - constJ2Printed) * ((k n : ℝ) / (n : ℝ)) ^ 2))
        atTop (𝓝 ((constJ2 - constJ2Printed) * s ^ 3)) := by
      refine (hcube.const_mul (constJ2 - constJ2Printed)).congr fun n ↦ by ring
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  have heq : Real.exp ((constJ2 - constJ2Printed) * s ^ 3) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact tendsto_nhds_unique hexp_lim hdiv
  have hzero := Real.exp_injective heq
  have hneg : (constJ2 - constJ2Printed) * s ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr constJ2_lt_constJ2Printed) (pow_pos hs0 3)
  linarith

/-- Counterexample for `BivariateAsymptoticsV1.tex:568`: applying the
$\mathbb{N} \cap S_{\ell, m}$ branch formula for $\mathscr{C}_{a, 1}^{[\ell]}$ to all
$a \in \mathbb{N} \cup S_{\ell, m}$ fails at $(\ell, m, a, b) = (2, 2, 0, 1)$, where
$0 \in \mathbb{N} \setminus S_{2, 2}$ gives $\mathscr{C}_{0, 1}^{[2]}(2, 1) = 0$ while the
printed expression evaluates to $1 / 24$. -/
theorem staircaseZCoeff_two_two_zero_one_ne_printed_cup :
    staircaseZCoeff 2 2 0 1 ≠
      ((-1 : ℝ) ^ (0 : ℕ) / ((0 : ℕ).factorial : ℝ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (j : ℤ) ≠ 0 + 2),
          realZeta ((-(0 + 2) + (j : ℤ) + 1 : ℤ) : ℝ) := by
  have ha : (0 : ℤ) ≤ 0 := le_rfl
  have hnot : (0 : ℤ) ∉ staircasePoleSet 2 2 := by rw [mem_staircasePoleSet]; decide
  have hlhs : staircaseZCoeff 2 2 0 1 = 0 := by
    rw [staircaseZCoeff_of_nonneg_not_mem ha hnot 1]
    simp
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℤ) ≠ 0 + 2) = {0, 1} := by decide
  rw [hlhs, hfilt, Finset.prod_pair (by decide)]
  norm_num [realZeta_neg_one, realZeta_zero]

/-- Counterexample for `BivariateAsymptoticsV1.tex:1079`: omitting $|\cdot|$ around $\sin\theta$
in the minor-patch Case 1 lower bound fails at $(t, \theta, \omega) = (1, -\pi/2, 2\pi/3) \in
\mathcal{D}_{\mathrm{min}}(1)$ (which satisfies Case 1's hypothesis $|\omega| > \pi / 2$). -/
theorem not_minorSeriesW_re_ge_printed_line1079 :
    (-Real.pi / 2, 2 * Real.pi / 3) ∈ minorPatch 1 ∧
      Real.pi / 2 < |2 * Real.pi / 3| ∧ |2 * Real.pi / 3| ≤ Real.pi ∧
      ¬ ((Real.exp 1 - 1)⁻¹ - 1 / 2 -
          Real.exp 1 * Real.sin (-Real.pi / 2) / minorDenY 1 (-Real.pi / 2) ≤
        (minorSeriesW 1 (-Real.pi / 2) (2 * Real.pi / 3)).re) := by
  have hpi := Real.pi_pos
  have habs_ω : |2 * Real.pi / 3| = 2 * Real.pi / 3 := abs_of_pos (by positivity)
  have hmem : (-Real.pi / 2, 2 * Real.pi / 3) ∈ minorPatch 1 := by
    rw [mem_minorPatch, habs_ω]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
  refine ⟨hmem, by rw [habs_ω]; linarith, by rw [habs_ω]; linarith, ?_⟩
  intro hle
  rw [re_minorSeriesW_eq zero_lt_one (-Real.pi / 2) (2 * Real.pi / 3)] at hle
  have hcos_θ : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hsin_θ : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hcos_ω : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hcos_sum : Real.cos (2 * Real.pi / 3 + -Real.pi / 2) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 + -Real.pi / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hY : minorDenY 1 (-Real.pi / 2) = Real.exp 1 ^ 2 + 1 := by
    rw [minorDenY_def, hcos_θ, mul_zero, sub_zero, show (2 : ℝ) * 1 = 1 + 1 by norm_num,
      Real.exp_add, sq]
  have hY_pos : 0 < Real.exp 1 ^ 2 + 1 := by positivity
  rw [hsin_θ, hcos_ω, hcos_sum, hY] at hle
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsqrt3 : 1.7 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum_lt : -1 / 2 - Real.exp 1 * (Real.sqrt 3 / 2) <
      -(1 / 2) * (Real.exp 1 ^ 2 + 1) - Real.exp 1 * (-1) := by nlinarith
  have hdiv_lt : (-1 / 2 - Real.exp 1 * (Real.sqrt 3 / 2)) / (Real.exp 1 ^ 2 + 1) <
      -(1 / 2) - Real.exp 1 * (-1) / (Real.exp 1 ^ 2 + 1) := by
    rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hY_pos]
    linarith
  linarith

/-- Counterexample for `BivariateAsymptoticsV1.tex:1092`: the printed derivative formula for
$f(\theta) = \sin\theta / (c - \cos\theta)$ omits the factor $c$ in the numerator, failing at
$c = 2 > 1$ and $\theta = 0$ where $f'(0) = 1 \ne 0$. -/
theorem deriv_sin_div_sub_cos_ne_printed_line1092 :
    (1 : ℝ) < 2 ∧
      deriv (fun θ : ℝ ↦ Real.sin θ / (2 - Real.cos θ)) 0 ≠
        (Real.cos 0 - 1) / (2 - Real.cos 0) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  have hnum : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
  have hden : HasDerivAt (fun θ : ℝ ↦ 2 - Real.cos θ) (0 - (-Real.sin 0)) 0 :=
    (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub (Real.hasDerivAt_cos 0)
  have hq := (hnum.fun_div hden (by norm_num [Real.cos_zero])).deriv
  rw [hq]
  norm_num [Real.sin_zero, Real.cos_zero]

/-! ### Joint Non-Vacuity Witnesses -/

/-- Canonical sequence $k_n := \max\bigl(1, \lfloor s\, n^{(\ell - 1)/\ell}\rfloor\bigr)$ realizing
the hypotheses of Theorems 1.1--1.3 and Corollary 1.4 for all $\ell \ge 2$ and $s \in (0, 1)$. -/
noncomputable def canonicalOrbitSeq (ℓ : ℕ) (s : ℝ) (n : ℕ) : ℕ :=
  max 1 (Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))))

theorem canonicalOrbitSeq_def (ℓ : ℕ) (s : ℝ) (n : ℕ) :
    canonicalOrbitSeq ℓ s n = max 1 (Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))) := by
  rfl

@[simp]
theorem canonicalOrbitSeq_apply (ℓ : ℕ) (s : ℝ) (n : ℕ) :
    canonicalOrbitSeq ℓ s n = max 1 (Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))) := by
  rfl

/-- For $\ell \ge 2$, $s \in (0, 1)$, and all $n \ge 1$, `canonicalOrbitSeq ℓ s n` satisfies
$1 \le k_n \le n$. -/
theorem canonicalOrbitSeq_mem_Icc {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ canonicalOrbitSeq ℓ s n ∧ canonicalOrbitSeq ℓ s n ≤ n := by
  refine ⟨le_max_left _ _, max_le hn ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hexp_le : ((ℓ : ℝ) - 1) / (ℓ : ℝ) ≤ 1 := by rw [div_le_one hℓ_pos]; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      _ = (n : ℝ) := Real.rpow_one _
  have hprod_lt : s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) < (n : ℝ) :=
    (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos (by linarith) _) hs1).trans_le hrpow_le
  have hfl_nn : 0 ≤ s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := by
    exact mul_nonneg hs0.le (Real.rpow_nonneg (by linarith) _)
  exact Nat.le_of_lt ((Nat.cast_lt (α := ℝ)).mp ((Nat.floor_le hfl_nn).trans_lt hprod_lt))

/-- Limit $k_n / n^{(\ell - 1)/\ell} \to s$ for `canonicalOrbitSeq ℓ s` when $\ell \ge 2$ and
$s > 0$. -/
theorem tendsto_canonicalOrbitSeq_div_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) :
    Tendsto (fun n : ℕ ↦
      (canonicalOrbitSeq ℓ s n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 1) / (ℓ : ℝ) :=
    div_pos (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]) hℓ_pos
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hprod_top : Tendsto (fun n : ℕ ↦ s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop atTop :=
    hrpow_top.const_mul_atTop hs0
  have hlo : Tendsto (fun n : ℕ ↦ s - ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))⁻¹) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub (tendsto_inv_atTop_zero.comp hrpow_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hprod_top.eventually_ge_atTop 1] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hfl_ge1 : 1 ≤ Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) :=
      Nat.le_floor (by simpa using hge)
    have hmax : canonicalOrbitSeq ℓ s n = Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) := by
      rw [canonicalOrbitSeq_apply, max_eq_right hfl_ge1]
    rw [hmax]
    have hlt := Nat.lt_floor_add_one (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))
    have hdiv_lt : s - ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))⁻¹ <
        ((Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) : ℝ) /
          (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) := by
      rw [sub_lt_iff_lt_add, inv_eq_one_div, ← add_div, lt_div_iff₀ hrpow_pos]
      linarith
    exact hdiv_lt.le
  · filter_upwards [eventually_ge_atTop 1, hprod_top.eventually_ge_atTop 1] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hfl_ge1 : 1 ≤ Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) :=
      Nat.le_floor (by simpa using hge)
    have hmax : canonicalOrbitSeq ℓ s n = Nat.floor (s * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) := by
      rw [canonicalOrbitSeq_apply, max_eq_right hfl_ge1]
    rw [hmax, div_le_iff₀ hrpow_pos]
    exact Nat.floor_le (by linarith)

/-- Joint non-vacuity witness at $s = 1 / 2$ instantiating Theorems 1.1--1.3, Corollary 1.4, and
the Theorem 1.3
errata disproofs simultaneously on canonical orbit counts `Equiv.Perm.commutingOrbitCount`. -/
theorem nonvacuity_mainTheorems_and_logConcavity :
    (∀ ℓ : ℕ, 2 ≤ ℓ →
      (∀ n : ℕ, 1 ≤ n →
        1 ≤ canonicalOrbitSeq ℓ (1 / 2) n ∧ canonicalOrbitSeq ℓ (1 / 2) n ≤ n) ∧
      (∀ᶠ n : ℕ in atTop,
        Equiv.Perm.commutingOrbitCount ℓ n (canonicalOrbitSeq ℓ (1 / 2) n) ^ 2 >
          Equiv.Perm.commutingOrbitCount ℓ n (canonicalOrbitSeq ℓ (1 / 2) n - 1) *
            Equiv.Perm.commutingOrbitCount ℓ n (canonicalOrbitSeq ℓ (1 / 2) n + 1))) ∧
    ((fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 2 n (canonicalOrbitSeq 2 (1 / 2) n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 2 n (canonicalOrbitSeq 2 (1 / 2) n) +
            (canonicalOrbitSeq 2 (1 / 2) n : ℝ) *
              starrCorrTwo ((canonicalOrbitSeq 2 (1 / 2) n : ℝ) / (n : ℝ))))) ∧
    ((fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 3 n (canonicalOrbitSeq 3 (1 / 2) n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 3 n (canonicalOrbitSeq 3 (1 / 2) n) +
            (canonicalOrbitSeq 3 (1 / 2) n : ℝ) *
              starrCorrThree ((canonicalOrbitSeq 3 (1 / 2) n : ℝ) / (n : ℝ))))) ∧
    ((fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 4 n (canonicalOrbitSeq 4 (1 / 2) n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (Real.sqrt ((4 : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 4 n (canonicalOrbitSeq 4 (1 / 2) n) +
            (canonicalOrbitSeq 4 (1 / 2) n : ℝ) *
              starrCorrHigh 4 ((canonicalOrbitSeq 4 (1 / 2) n : ℝ) / (n : ℝ))))) ∧
    ¬ ((fun n : ℕ ↦
          (Equiv.Perm.commutingOrbitCount 3 n (canonicalOrbitSeq 3 (1 / 2) n) : ℝ)) ~[atTop]
        (fun n : ℕ ↦
          (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) *
            Real.exp (starrMainTerm 3 n (canonicalOrbitSeq 3 (1 / 2) n) +
              (canonicalOrbitSeq 3 (1 / 2) n : ℝ) *
                (constJ1 * ((canonicalOrbitSeq 3 (1 / 2) n : ℝ) / (n : ℝ)) +
                  constJ2Log * ((canonicalOrbitSeq 3 (1 / 2) n : ℝ) / (n : ℝ)) ^ 2 *
                    Real.log ((canonicalOrbitSeq 3 (1 / 2) n : ℝ) / (n : ℝ)) +
                  constJ2Printed * ((canonicalOrbitSeq 3 (1 / 2) n : ℝ) / (n : ℝ)) ^ 2)))) := by
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hk2 : Tendsto (fun n : ℕ ↦
      (canonicalOrbitSeq 2 (1 / 2) n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine (tendsto_canonicalOrbitSeq_div_rpow (by decide : 2 ≤ 2) hs0).congr fun n ↦ ?_
    rw [show (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
  have hk3 : Tendsto (fun n : ℕ ↦
      (canonicalOrbitSeq 3 (1 / 2) n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine (tendsto_canonicalOrbitSeq_div_rpow (by decide : 2 ≤ 3) hs0).congr fun n ↦ ?_
    rw [show (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) by norm_num]
  have hk4 := tendsto_canonicalOrbitSeq_div_rpow (by decide : 2 ≤ 4) hs0
  refine ⟨fun ℓ hℓ ↦ ⟨fun _ hn ↦ canonicalOrbitSeq_mem_Icc hℓ hs0 hs1 hn,
      commutingOrbitCount_logConcave_eventually hℓ hs0 hs1
        (tendsto_canonicalOrbitSeq_div_rpow hℓ hs0)⟩,
    commutingOrbitCount_isEquivalent_starrTwo hs0 hs1 hk2,
    commutingOrbitCount_isEquivalent_starrThree hs0 hs1 hk3,
    commutingOrbitCount_isEquivalent_starrHigh (by decide : 4 ≤ 4) hs0 hs1 hk4,
    not_isEquivalent_starrThree_printed_constJ2Printed hs0 hs1 hk3⟩

end Papers.arxiv_2506_06894
