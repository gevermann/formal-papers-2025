module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.TruncatedSamplingCounterexample
public import «Papers».arxiv_2507_08108.TruncatedSamplingDP

/-!
# FPTAS for $L_\alpha$-Mallows Partition Function and Sampling (`arXiv:2507.08108v1`)

This module combines the logarithmic bandwidth approximation (`TruncatedSamplingBound`) with the
banded dynamic programming permanent and backward sequential sampler (`TruncatedSamplingTable` and
`TruncatedSamplingDP`), and re-exports `TruncatedSamplingCounterexample`, to formalize Theorem 3.1
(`\label{thm:main sampling}`) together with the Lemma 3.3 bandwidth counterexample and concrete
non-degenerate joint witnesses under standard Lean axioms:

1. **Lemma 3.3 unshifted bandwidth counterexample** (re-exported from
   `TruncatedSamplingCounterexample`): `counterexample_lemma33_unshifted_bandwidth` shows on
   `Fin 8` at $\alpha = 1, \beta = 2, \varepsilon = 13/1250$ that the unshifted formula
   $k = \log(n/\varepsilon) / \log((1 + e^{-2\beta})/(2 e^{-2\beta}))$ lies in $(1, 2)$, giving
   integer bandwidth $1$ where $\mathrm{tvDist}(\mathbb{P}_{1, 2}, \mathbb{P}_{1, 2}^{(1)}) >
   \varepsilon$.
2. **Theorem 3.1 (`\label{thm:main sampling}`, `exists_mallows_fptas`)**: for every
   $\alpha \ge 1$ and $\beta > 0$, there exist constants $C_{\mathrm{exp}}, C_{\mathrm{coef}} > 0$
   (depending only on $(\alpha, \beta)$) and a bandwidth schedule $k(n, \varepsilon) \in \mathbb{N}$
   such that for all $n \ge 1$ and $\varepsilon \in (0, 1)$, the DP table entry
   $\hat{Z}_n = \mathrm{dpTable}\, n\, k\, \alpha\, \beta\, (\mathrm{last}\, n)\, s_{\mathrm{init}}$
   satisfies $(1 - \varepsilon) Z_n \le \hat{Z}_n \le Z_n$, the backward sampler
   `dpSampleMeasure` satisfies
   $\mathrm{tvDist}(\mathbb{P}_{\alpha, \beta}, \mathrm{dpSampleMeasure}\, n\, k\, \alpha\, \beta)
   \le \varepsilon$, and both forward DP table construction and backward sampling inspect at most
   $C_{\mathrm{coef}} (n / \varepsilon)^{C_{\mathrm{exp}}}$ transitions.
3. **Explicit $\alpha = 1$ polynomial complexity and `Fin 4` witness**: `mallows_fptas_alpha_eq_one`
   and `witness_truncated_sampling_fin4` verifying all main invariants on `Fin 4` at
   $\alpha = 2, \beta = 1, k = 2$.

## Main declarations

* `Papers.«arxiv-2507.08108».exists_mallows_fptas`,
  `Papers.«arxiv-2507.08108».mallows_fptas_alpha_eq_one`.
* `Papers.«arxiv-2507.08108».witness_truncated_sampling_fin4`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/sampling.tex` (`\label{thm:main sampling}`, lines 11–13, 136–138): FPTAS for partition
  function estimation and $\varepsilon$-TV sampling for $\alpha \ge 1, \beta > 0$.
* `text/sampling.tex` (`\label{lm:tv_distance}`, lines 103–108) and `text/appendix.tex`
  (lines 1215–1228, 1366–1373): logarithmic bandwidth and polynomial-time runtime analysis.

## Formalization notes

* In `text/sampling.tex` (`\label{lm:tv_distance}`, line 104), the unshifted formula
  $k = \log(n/\varepsilon) \bigl(\log\frac{1 + e^{-2\beta}}{2 e^{-2\beta}}\bigr)^{-1}$ lacks the
  additive offset from the geometric tail factor $\frac{4}{1 - c}$ (as well as the
  $\alpha$-dependent threshold/rate). At $n = 8, \alpha = 1, \beta = 2, \varepsilon = 13/1250$,
  this formula produces bandwidth $1 < k_{\mathrm{raw}} < 2$, whose truncated distribution
  $\mathbb{P}_{1, 2}^{(1)}$ exceeds $\varepsilon$ in total variation distance from
  $\mathbb{P}_{1, 2}$ (`counterexample_lemma33_unshifted_bandwidth`). Adding the $(\alpha,
  \beta)$-dependent offset $C_2$ resolves the bound across all $n \ge 1, \varepsilon > 0$
  (`exists_truncatedMallows_log_bandwidth`, `exists_mallows_fptas`).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory

/-! ### FPTAS Theorem (`\label{thm:main sampling}`) and `Fin 4` Joint Witness -/

/-- **Fully polynomial-time approximation scheme (FPTAS)** for $L_\alpha$-Mallows partition
function estimation and sampling. For any $\alpha \ge 1$ and $\beta > 0$, there exist polynomial
complexity constants $C_{\mathrm{exp}}, C_{\mathrm{coef}} > 0$ (depending only on $\alpha, \beta$)
and a logarithmic bandwidth schedule $k : \mathbb{N} \to \mathbb{R} \to \mathbb{N}$ such that for
all $n \ge 1$ and $\varepsilon \in (0, 1)$:
1. the forward DP table entry `dpTable n k α β (Fin.last n) (dpInitState k)` estimates
   $Z_n(\alpha, \beta)$ within multiplicative factor $[1 - \varepsilon, 1]$;
2. the backward DP sampler `dpSampleMeasure n k α β` lies within total variation distance
   $\varepsilon$ of `mallowsMeasure n α β 1`;
3. both the forward DP transition count and backward candidate evaluations are bounded by
   $C_{\mathrm{coef}} (n / \varepsilon)^{C_{\mathrm{exp}}}$. -/
theorem exists_mallows_fptas {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) :
    ∃ (C_exp C_coef : ℝ) (kOf : ℕ → ℝ → ℕ),
      0 < C_exp ∧ 0 < C_coef ∧
      (∀ (n : ℕ) {ε : ℝ}, 1 ≤ n → 0 < ε → ε < 1 →
        let k := kOf n ε
        let Zhat := dpTable n k α β (Fin.last n) (dpInitState k)
        (1 - ε) * mallowsPartition n α β 1 ≤ Zhat ∧
          Zhat ≤ mallowsPartition n α β 1 ∧
          MeasureTheory.tvDist (mallowsMeasure n α β 1) (dpSampleMeasure n k α β) ≤ ε ∧
          (dpForwardTransitionCount n k : ℝ) ≤ C_coef * ((n : ℝ) / ε) ^ C_exp ∧
          ∀ trace : ℕ → DPState k,
            ((∑ i ∈ Finset.range n, (dpPredTransitions n k i (trace i)).card : ℕ) : ℝ) ≤
              C_coef * ((n : ℝ) / ε) ^ C_exp) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, _, hbd⟩ := exists_truncatedMallows_log_bandwidth hα hβ
  let kOf : ℕ → ℝ → ℕ := fun n ε ↦ Nat.ceil (C₁ * Real.log ((n : ℝ) / ε) + C₂)
  let C_exp : ℝ := 1 + C₁ * Real.log 16
  let C_coef : ℝ := (16 : ℝ) ^ (C₂ + 1)
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hCexp_pos : 0 < C_exp := by dsimp [C_exp]; positivity
  have hCcoef_pos : 0 < C_coef := by dsimp [C_coef]; positivity
  refine ⟨C_exp, C_coef, kOf, hCexp_pos, hCcoef_pos, ?_⟩
  intro n ε hn hε hε_lt
  dsimp only
  set k := kOf n ε
  have hk_ge : C₁ * Real.log ((n : ℝ) / ε) + C₂ ≤ (k : ℝ) := Nat.le_ceil _
  have happrox := hbd n hn hε (Nat.cast_nonneg k) hk_ge
  have hZ_eq : dpTable n k α β (Fin.last n) (dpInitState k) =
      (truncatedMallowsMatrix n (k : ℝ) α β).permanent :=
    dpTable_last_eq_permanent n k α β
  have hZ_le : (truncatedMallowsMatrix n (k : ℝ) α β).permanent ≤ mallowsPartition n α β 1 := by
    rw [← permanent_mallowsMatrix]
    exact permanent_truncatedMallowsMatrix_le n (k : ℝ) α β
  have hZ_rel : (1 - ε) * mallowsPartition n α β 1 ≤
      (truncatedMallowsMatrix n (k : ℝ) α β).permanent := by
    have hpos := mallowsPartition_pos n α β 1
    have hdiff : |(mallowsMatrix n α β).permanent -
          (truncatedMallowsMatrix n (k : ℝ) α β).permanent| /
        (mallowsMatrix n α β).permanent ≤ ε := happrox.2
    rw [permanent_mallowsMatrix] at hdiff
    have hsub_nn : 0 ≤ mallowsPartition n α β 1 -
        (truncatedMallowsMatrix n (k : ℝ) α β).permanent := sub_nonneg.mpr hZ_le
    rw [abs_of_nonneg hsub_nn, div_le_iff₀ hpos] at hdiff
    linarith
  have htv : MeasureTheory.tvDist (mallowsMeasure n α β 1) (dpSampleMeasure n k α β) ≤ ε := by
    rw [dpSampleMeasure_eq_truncatedMallowsMeasure]
    exact happrox.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne_ge_one : 1 ≤ (n : ℝ) / ε := by
    rw [one_le_div hε]
    linarith
  have hk_lt_add : (k : ℝ) < C₁ * Real.log ((n : ℝ) / ε) + C₂ + 1 := by
    have hpos_rhs : 0 < C₁ * Real.log ((n : ℝ) / ε) + C₂ := by
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ε) := Real.log_nonneg hne_ge_one
      have hc1_nn : 0 ≤ C₁ * Real.log ((n : ℝ) / ε) := mul_nonneg hC₁_pos.le hlog_nn
      linarith
    exact Nat.ceil_lt_add_one hpos_rhs.le
  have hk_pow : ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k ≤ (16 : ℝ) ^ (k : ℝ) := by
    have hk1_le : (k + 1 : ℝ) ≤ (4 : ℝ) ^ k := by
      have hnat : k + 1 ≤ 4 ^ k := by
        induction k with
        | zero => norm_num
        | succ m ih =>
          calc
            m + 1 + 1 ≤ 2 * (m + 1) := by omega
            _ ≤ 4 * 4 ^ m := Nat.mul_le_mul (by norm_num) ih
            _ = 4 ^ (m + 1) := by ring
      exact_mod_cast hnat
    calc
      ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k
        = (k + 1 : ℝ) * (4 : ℝ) ^ k := by push_cast; rfl
      _ ≤ (4 : ℝ) ^ k * (4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk1_le (by positivity)
      _ = (16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ = (16 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 16 k).symm
  have hpoly : (n : ℝ) * ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k ≤
      C_coef * ((n : ℝ) / ε) ^ C_exp := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h16_rpow : (16 : ℝ) ^ (k : ℝ) ≤
        C_coef * ((n : ℝ) / ε) ^ (C₁ * Real.log 16) := by
      have h1 : (16 : ℝ) ^ (k : ℝ) ≤ (16 : ℝ) ^ (C₁ * Real.log ((n : ℝ) / ε) + C₂ + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lt_add.le
      refine h1.trans (le_of_eq ?_)
      dsimp [C_coef]
      rw [show C₁ * Real.log ((n : ℝ) / ε) + C₂ + 1 =
          (C₂ + 1) + C₁ * Real.log ((n : ℝ) / ε) by ring,
        Real.rpow_add (by norm_num)]
      congr 1
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < 16 by norm_num),
        Real.rpow_def_of_pos (show (0 : ℝ) < (n : ℝ) / ε by positivity)]
      congr 1
      ring
    have hn_le_ratio : (n : ℝ) ≤ (n : ℝ) / ε := le_div_self hn_pos.le hε hε_lt.le
    calc
      (n : ℝ) * ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k
        = (n : ℝ) * (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k) := by ring
      _ ≤ (n : ℝ) * (16 : ℝ) ^ (k : ℝ) := mul_le_mul_of_nonneg_left hk_pow hn_pos.le
      _ ≤ ((n : ℝ) / ε) * (C_coef * ((n : ℝ) / ε) ^ (C₁ * Real.log 16)) :=
          mul_le_mul hn_le_ratio h16_rpow (by positivity) (by positivity)
      _ = C_coef * (((n : ℝ) / ε) ^ (1 : ℝ) * ((n : ℝ) / ε) ^ (C₁ * Real.log 16)) := by
          rw [Real.rpow_one]; ring
      _ = C_coef * ((n : ℝ) / ε) ^ C_exp := by
          dsimp [C_exp]
          rw [← Real.rpow_add (by positivity)]
  have hfwd : (dpForwardTransitionCount n k : ℝ) ≤ C_coef * ((n : ℝ) / ε) ^ C_exp := by
    have hnat : (dpForwardTransitionCount n k : ℝ) ≤ ((n * (k + 1) * 4 ^ k : ℕ) : ℝ) := by
      exact_mod_cast dpForwardTransitionCount_le_four_pow n k
    refine hnat.trans ?_
    simpa [Nat.cast_mul, Nat.cast_pow] using hpoly
  have hbwd : ∀ trace : ℕ → DPState k,
      ((∑ i ∈ Finset.range n, (dpPredTransitions n k i (trace i)).card : ℕ) : ℝ) ≤
        C_coef * ((n : ℝ) / ε) ^ C_exp := by
    intro trace
    have hnat : ((∑ i ∈ Finset.range n, (dpPredTransitions n k i (trace i)).card : ℕ) : ℝ) ≤
        ((n * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast dpBackwardTransitionCount_le n k trace
    refine hnat.trans ?_
    have hle_nat : n * (k + 1) ≤ n * (k + 1) * 4 ^ k :=
      Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) k)
    have hle_fwd : ((n * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) * ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ k := by
      have hcast : ((n * (k + 1) : ℕ) : ℝ) ≤ ((n * (k + 1) * 4 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    exact hle_fwd.trans hpoly
  refine ⟨hZ_eq ▸ hZ_rel, hZ_eq ▸ hZ_le, htv, hfwd, hbwd⟩

/-- Explicit $\alpha = 1$ polynomial FPTAS guarantee using the sharp rate
$c = \frac{2 e^{-2\beta}}{1 + e^{-4\beta}}$: choosing $k = \lceil \log(4 n / (\varepsilon (1 - c)))
/ \log(1 / c) \rceil$ achieves relative partition error $\le \varepsilon$, total variation
distance $\le \varepsilon$, and forward DP transition bound $n (k + 1) \binom{2k}{k}$. -/
theorem mallows_fptas_alpha_eq_one {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    let c := marginalDecayRate 1 β
    let k := Nat.ceil (Real.log (4 * (n : ℝ) / (ε * (1 - c))) / Real.log (1 / c))
    let Zhat := dpTable n k 1 β (Fin.last n) (dpInitState k)
    (1 - ε) * mallowsPartition n 1 β 1 ≤ Zhat ∧
      Zhat ≤ mallowsPartition n 1 β 1 ∧
      MeasureTheory.tvDist (mallowsMeasure n 1 β 1) (dpSampleMeasure n k 1 β) ≤ ε ∧
      dpForwardTransitionCount n k ≤ n * (k + 1) * Nat.choose (2 * k) k := by
  dsimp only
  set c := marginalDecayRate 1 β
  set k := Nat.ceil (Real.log (4 * (n : ℝ) / (ε * (1 - c))) / Real.log (1 / c))
  have hk_ge : Real.log (4 * (n : ℝ) / (ε * (1 - c))) / Real.log (1 / c) ≤ (k : ℝ) :=
    Nat.le_ceil _
  have happrox := truncatedMallows_approx_of_alpha_eq_one hn hβ hε (Nat.cast_nonneg k) hk_ge
  have hZ_eq : dpTable n k 1 β (Fin.last n) (dpInitState k) =
      (truncatedMallowsMatrix n (k : ℝ) 1 β).permanent :=
    dpTable_last_eq_permanent n k 1 β
  have hZ_le : (truncatedMallowsMatrix n (k : ℝ) 1 β).permanent ≤ mallowsPartition n 1 β 1 := by
    rw [← permanent_mallowsMatrix]
    exact permanent_truncatedMallowsMatrix_le n (k : ℝ) 1 β
  have hZ_rel : (1 - ε) * mallowsPartition n 1 β 1 ≤
      (truncatedMallowsMatrix n (k : ℝ) 1 β).permanent := by
    have hpos := mallowsPartition_pos n 1 β 1
    have hdiff := happrox.2
    rw [permanent_mallowsMatrix] at hdiff
    have hsub_nn : 0 ≤ mallowsPartition n 1 β 1 -
        (truncatedMallowsMatrix n (k : ℝ) 1 β).permanent := sub_nonneg.mpr hZ_le
    rw [abs_of_nonneg hsub_nn, div_le_iff₀ hpos] at hdiff
    linarith
  have htv : MeasureTheory.tvDist (mallowsMeasure n 1 β 1) (dpSampleMeasure n k 1 β) ≤ ε := by
    rw [dpSampleMeasure_eq_truncatedMallowsMeasure]
    exact happrox.1
  exact ⟨hZ_eq ▸ hZ_rel, hZ_eq ▸ hZ_le, htv, dpForwardTransitionCount_le n k⟩

/-- Concrete non-degenerate joint witness on `Fin 4` at $\alpha = 2, \beta = 1, k = 2$,
demonstrating DP permanent identity, exact backward sampler equivalence, total variation deficit
identity, and transition complexity bounds simultaneously. -/
theorem witness_truncated_sampling_fin4 :
    let α : ℝ := 2
    let β : ℝ := 1
    let k : ℕ := 2
    dpTable 4 k α β (Fin.last 4) (dpInitState k) =
        (truncatedMallowsMatrix 4 (k : ℝ) α β).permanent ∧
      dpSampleMeasure 4 k α β =
        truncatedMallowsMeasure 4 (k : ℝ) α β (Nat.cast_nonneg k) ∧
      dpForwardTransitionCount 4 k ≤ 4 * (k + 1) * Nat.choose (2 * k) k ∧
      MeasureTheory.tvDist (mallowsMeasure 4 α β 1) (dpSampleMeasure 4 k α β) =
        2 * (mallowsMeasure 4 α β 1).real (outOfBandSet 4 (k : ℝ)) := by
  refine ⟨dpTable_last_eq_permanent 4 2 2 1,
    dpSampleMeasure_eq_truncatedMallowsMeasure 4 2 2 1,
    dpForwardTransitionCount_le 4 2, ?_⟩
  rw [dpSampleMeasure_eq_truncatedMallowsMeasure]
  exact tvDist_mallowsMeasure_truncatedMallowsMeasure 4 2 1 (Nat.cast_nonneg 2)

end Papers.arxiv_2507_08108

end
