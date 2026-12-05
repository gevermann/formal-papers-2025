module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2512_15501.ErdosFortet.Basic
public import Papers.arxiv_2512_15501.ErdosFortet.Case4
public import Papers.arxiv_2512_15501.ErdosFortet.Case33
public import Papers.arxiv_2512_15501.ErdosFortet.Case51
public import Papers.arxiv_2512_15501.ErdosFortet.Case42
public import Papers.arxiv_2512_15501.IndependentModel

import PaperLib.Probability.Moments.CumulantPartition
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem B: Non-Linear Growth of Cumulants for the Erdős–Fortet Sequence

This module formalizes Theorem B and Section 4 of Aistleitner, Kabluchko, and
Prochno (`arXiv:2512.15501v1`) for the Erdős–Fortet sequence $a_k = 2^k + 1$ ($k \ge 1$):

1. **Sixth-order zero-sum count**: combines the `(5, 1)`, `(4, 2)`, and `(3, 3)` split counts to
   prove `zeroSumCount erdosFortetSeq 6 n = 120 * n^3 + 3200 * n - 7500` for $n \ge 7$.
2. **Exact moments of $S_n$**: bridges `moment (lacunarySum a n) m (uniformMeasure 0 1)` to
   `zeroSumCount a m n / 2^m`, obtaining exact formulas for odd $m$ and for $m \in \{2, 4, 6\}$.
3. **Theorem B (`cumulant_lacunarySum_erdosFortet_*`)**: for $S_n(\omega) = \sum_{k=1}^n
   \cos(2\pi (2^k + 1) \omega)$ under `uniformMeasure 0 1`:
   - $\kappa_m(S_n) = 0$ for all odd $m \in \mathbb{N}$ and all $n \in \mathbb{N}$,
   - $\kappa_2(S_n) = n / 2$ for all $n \in \mathbb{N}$,
   - $\kappa_4(S_n) = (-3 n + 28) / 8$ for all $n \ge 4$,
   - $\kappa_6(S_n) = (45 n^2 + 380 n - 1875) / 16$ for all $n \ge 7$.
4. **Algebraic ratio limit and quadratic blow-up**: proves $a_{k+1} / a_k \to 2$ (algebraic),
   $\kappa_6(S_n) / n^2 \to 45 / 16$, and $\kappa_6(S_n) - n \widetilde{\kappa}_6 \ne
   \mathcal{O}(1)$.

## Main declarations

- `Papers.arxiv_2512_15501.zeroSumCount_erdosFortet_six`
- `Papers.arxiv_2512_15501.moment_lacunarySum_eq_zeroSumCount`
- `Papers.arxiv_2512_15501.moment_lacunarySum_erdosFortet_odd`,
  `Papers.arxiv_2512_15501.moment_lacunarySum_erdosFortet_two`,
  `Papers.arxiv_2512_15501.moment_lacunarySum_erdosFortet_four`,
  `Papers.arxiv_2512_15501.moment_lacunarySum_erdosFortet_six`
- `Papers.arxiv_2512_15501.cumulant_lacunarySum_erdosFortet_odd`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_erdosFortet_two`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_erdosFortet_four`,
  `Papers.arxiv_2512_15501.cumulant_lacunarySum_erdosFortet_six`
- `Papers.arxiv_2512_15501.tendsto_erdosFortetSeq_succ_div`,
  `Papers.arxiv_2512_15501.not_transcendental_two`,
  `Papers.arxiv_2512_15501.tendsto_cumulant_lacunarySum_erdosFortet_six_div_sq`,
  `Papers.arxiv_2512_15501.not_isBigO_cumulant_lacunarySum_erdosFortet_six_sub`

## Source correspondence

- `Cumulants.tex` (`arXiv:2512.15501v1`):
  - Section 1.3 & Section 4:
    `zeroSumCount_erdosFortet_six`, `cumulant_lacunarySum_erdosFortet_odd`,
    `cumulant_lacunarySum_erdosFortet_two`, `cumulant_lacunarySum_erdosFortet_four`,
    `cumulant_lacunarySum_erdosFortet_six`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open Asymptotics Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

/-! ### Sixth-order zero-sum count -/

/-- For every $n \ge 7$, the number of signed zero-sum 6-tuples for $a_k = 2^k + 1$ with indices in
$\{1, \dots, n\}$ is $120 n^3 + 3200 n - 7500$. -/
theorem zeroSumCount_erdosFortet_six {n : ℕ} (hn : 7 ≤ n) :
    (zeroSumCount erdosFortetSeq 6 n : ℤ) = 120 * (n : ℤ) ^ 3 + 3200 * n - 7500 := by
  rw [zeroSumCount_eq_sum_choose_mul_split]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h06 : splitZeroSumCount erdosFortetSeq 0 6 n = 0 :=
    splitZeroSumCount_zero_left (fun k _ ↦ erdosFortetSeq_pos k) (by omega) n
  have h60 : splitZeroSumCount erdosFortetSeq 6 0 n = 0 :=
    splitZeroSumCount_zero_right (fun k _ ↦ erdosFortetSeq_pos k) (by omega) n
  have h51 : splitZeroSumCount erdosFortetSeq 5 1 n = 295 :=
    splitZeroSumCount_erdosFortet_five_one hn
  have h15 : splitZeroSumCount erdosFortetSeq 1 5 n = 295 := by
    rw [splitZeroSumCount_comm]; exact h51
  have h42 := splitZeroSumCount_erdosFortet_four_two (by omega : 5 ≤ n)
  have h24 : (splitZeroSumCount erdosFortetSeq 2 4 n : ℤ) = 130 * (n : ℤ) - 396 := by
    rw [splitZeroSumCount_comm]; exact h42
  have h33 := splitZeroSumCount_erdosFortet_three_three (by omega : 2 ≤ n)
  have hc1 : Nat.choose 6 1 = 6 := by decide
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  have hc5 : Nat.choose 6 5 = 6 := by decide
  rw [h06, h60, h15, h51, hc1, hc2, hc3, hc4, hc5]
  push_cast
  linarith

/-! ### Moments and Theorem B cumulants for the Erdős–Fortet sequence -/

/-- Bridges the analytic moment `moment (lacunarySum a n) m (uniformMeasure 0 1)` to
`zeroSumCount a m n / 2^m`. -/
theorem moment_lacunarySum_eq_zeroSumCount (a : ℕ → ℕ) (m n : ℕ) :
    moment (lacunarySum a n) m (uniformMeasure 0 1) =
      (zeroSumCount a m n : ℝ) / (2 : ℝ) ^ m := by
  rw [moment_lacunarySum a n m, zeroSumCount_def, one_div_mul_eq_div]
  congr 2

/-- All odd moments of the Erdős–Fortet lacunary sum vanish for every $n \in \mathbb{N}$. -/
theorem moment_lacunarySum_erdosFortet_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    moment (lacunarySum erdosFortetSeq n) m (uniformMeasure 0 1) = 0 := by
  rw [moment_lacunarySum_eq_zeroSumCount, zeroSumCount_erdosFortet_odd hm n]
  simp

/-- Second moment of the Erdős–Fortet lacunary sum: $\mathbb{E}[S_n^2] = n / 2$ for every
$n \in \mathbb{N}$. -/
theorem moment_lacunarySum_erdosFortet_two (n : ℕ) :
    moment (lacunarySum erdosFortetSeq n) 2 (uniformMeasure 0 1) = (n : ℝ) / 2 := by
  rw [moment_lacunarySum_eq_zeroSumCount, zeroSumCount_erdosFortet_two n]
  push_cast
  ring

/-- Fourth moment of the Erdős–Fortet lacunary sum:
$\mathbb{E}[S_n^4] = \frac{3}{4} n^2 - \frac{3}{8} n + \frac{7}{2}$ for all $n \ge 4$. -/
theorem moment_lacunarySum_erdosFortet_four {n : ℕ} (hn : 4 ≤ n) :
    moment (lacunarySum erdosFortetSeq n) 4 (uniformMeasure 0 1) =
      3 * (n : ℝ) ^ 2 / 4 - 3 * (n : ℝ) / 8 + 7 / 2 := by
  rw [moment_lacunarySum_eq_zeroSumCount]
  have h4 : (zeroSumCount erdosFortetSeq 4 n : ℝ) = 12 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 56 := by
    exact_mod_cast zeroSumCount_erdosFortet_four hn
  rw [h4]
  ring

/-- Sixth moment of the Erdős–Fortet lacunary sum:
$\mathbb{E}[S_n^6] = (30 n^3 + 800 n - 1875) / 16$ for all $n \ge 7$. -/
theorem moment_lacunarySum_erdosFortet_six {n : ℕ} (hn : 7 ≤ n) :
    moment (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) =
      (30 * (n : ℝ) ^ 3 + 800 * (n : ℝ) - 1875) / 16 := by
  rw [moment_lacunarySum_eq_zeroSumCount]
  have h6 : (zeroSumCount erdosFortetSeq 6 n : ℝ) =
      120 * (n : ℝ) ^ 3 + 3200 * (n : ℝ) - 7500 := by
    exact_mod_cast zeroSumCount_erdosFortet_six hn
  rw [h6]
  ring

/-- **Odd cumulants of the Erdős–Fortet lacunary sum**: all odd cumulants of $S_n$ for
$a_k = 2^k + 1$ vanish for every $n \in \mathbb{N}$ (in particular for $n \ge 1$). -/
theorem cumulant_lacunarySum_erdosFortet_odd {m : ℕ} (hm : Odd m) (n : ℕ) :
    cumulant (lacunarySum erdosFortetSeq n) m (uniformMeasure 0 1) = 0 :=
  cumulant_odd_eq_zero_of_moment_odd_eq_zero
    (zero_mem_interior_integrableExpSet_lacunarySum erdosFortetSeq n)
    (fun _ hk ↦ moment_lacunarySum_erdosFortet_odd hk n) m hm

/-- **Second cumulant of the Erdős–Fortet lacunary sum**: $\kappa_2(S_n) = n / 2$ for
$a_k = 2^k + 1$ and every $n \in \mathbb{N}$. -/
theorem cumulant_lacunarySum_erdosFortet_two (n : ℕ) :
    cumulant (lacunarySum erdosFortetSeq n) 2 (uniformMeasure 0 1) = (n : ℝ) / 2 := by
  rw [cumulant_two_eq_moment (zero_mem_interior_integrableExpSet_lacunarySum erdosFortetSeq n),
    moment_lacunarySum_erdosFortet_odd (by decide : Odd 1) n,
    moment_lacunarySum_erdosFortet_two n]
  ring

/-- **Fourth cumulant of the Erdős–Fortet lacunary sum**: $\kappa_4(S_n) = (-3 n + 28) / 8$ for
$a_k = 2^k + 1$ and all $n \ge 4$. -/
theorem cumulant_lacunarySum_erdosFortet_four {n : ℕ} (hn : 4 ≤ n) :
    cumulant (lacunarySum erdosFortetSeq n) 4 (uniformMeasure 0 1) =
      (-3 * (n : ℝ) + 28) / 8 := by
  rw [cumulant_four_eq_moment_of_mean_zero
      (zero_mem_interior_integrableExpSet_lacunarySum erdosFortetSeq n)
      (moment_lacunarySum_erdosFortet_odd (by decide : Odd 1) n),
    moment_lacunarySum_erdosFortet_two n,
    moment_lacunarySum_erdosFortet_four hn]
  ring

/-- **Sixth cumulant of the Erdős–Fortet lacunary sum**:
$\kappa_6(S_n) = (45 n^2 + 380 n - 1875) / 16$ for $a_k = 2^k + 1$ and all $n \ge 7$. -/
theorem cumulant_lacunarySum_erdosFortet_six {n : ℕ} (hn : 7 ≤ n) :
    cumulant (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) =
      (45 * (n : ℝ) ^ 2 + 380 * (n : ℝ) - 1875) / 16 := by
  rw [cumulant_six_eq_moment_of_odd_zero
      (zero_mem_interior_integrableExpSet_lacunarySum erdosFortetSeq n)
      (moment_lacunarySum_erdosFortet_odd (by decide : Odd 1) n)
      (moment_lacunarySum_erdosFortet_odd (by decide : Odd 3) n)
      (moment_lacunarySum_erdosFortet_odd (by decide : Odd 5) n),
    moment_lacunarySum_erdosFortet_two n,
    moment_lacunarySum_erdosFortet_four (by omega : 4 ≤ n),
    moment_lacunarySum_erdosFortet_six hn]
  ring

/-! ### Algebraic ratio limit and non-linear growth separation -/

/-- Consecutive ratios of the Erdős–Fortet sequence $a_k = 2^k + 1$ converge to $2$. -/
theorem tendsto_erdosFortetSeq_succ_div :
    Tendsto (fun k : ℕ ↦ (erdosFortetSeq (k + 1) : ℝ) / (erdosFortetSeq k : ℝ))
      atTop (𝓝 (2 : ℝ)) := by
  have hpow_top : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hinv : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow_top
  have hnum : Tendsto (fun k : ℕ ↦ (2 : ℝ) + ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add hinv
  have hden : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hq : Tendsto (fun k ↦ ((2 : ℝ) + ((2 : ℝ) ^ k)⁻¹) / ((1 : ℝ) + ((2 : ℝ) ^ k)⁻¹))
      atTop (𝓝 2) := by
    simpa only [div_one, Pi.div_def] using hnum.div hden one_ne_zero
  refine hq.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [erdosFortetSeq_def, erdosFortetSeq_def]
  push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [pow_succ']
  field_simp [h2k]

/-- The ratio limit $\eta = 2$ of the Erdős–Fortet sequence is algebraic (not transcendental) over
$\mathbb{Z}$. -/
theorem not_transcendental_two : ¬ Transcendental ℤ (2 : ℝ) := by
  intro htr
  let p : Polynomial ℤ := Polynomial.X - Polynomial.C 2
  have hp_eval : Polynomial.aeval (2 : ℝ) p = 0 := by
    dsimp only [p]
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num
  have hp_zero : p = 0 := (transcendental_iff.mp htr) p hp_eval
  have hev0 := congrArg (Polynomial.eval 0) hp_zero
  simp [p] at hev0

/-- Quadratic growth rate of the sixth Erdős–Fortet cumulant:
$\kappa_6(S_n) / n^2 \to 45 / 16$ as $n \to \infty$. -/
theorem tendsto_cumulant_lacunarySum_erdosFortet_six_div_sq :
    Tendsto
      (fun n : ℕ ↦ cumulant (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) / (n : ℝ) ^ 2)
      atTop (𝓝 (45 / 16 : ℝ)) := by
  have hinv1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv1.pow 2
  have hlim : Tendsto
      (fun n : ℕ ↦ (45 : ℝ) / 16 + (380 / 16) * (n : ℝ)⁻¹ - (1875 / 16) * ((n : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (45 / 16 : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (45 : ℝ) / 16)).add
      ((tendsto_const_nhds (x := (380 : ℝ) / 16)).mul hinv1)
    have h2 := h1.sub ((tendsto_const_nhds (x := (1875 : ℝ) / 16)).mul hinv2)
    simpa using h2
  refine hlim.congr' (eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cumulant_lacunarySum_erdosFortet_six hn]
  field_simp [hn0]

/-- Non-linear growth of the sixth Erdős–Fortet cumulant relative to the independent model:
$\kappa_6(S_n) - n \widetilde{\kappa}_6$ is not $\mathcal{O}(1)$ as $n \to \infty$. -/
theorem not_isBigO_cumulant_lacunarySum_erdosFortet_six_sub :
    ¬ ((fun n : ℕ ↦
        cumulant (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant 6) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hO
  have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hinv1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [inv_pow] using hinv1.pow 2
  have hOinv :
      (fun n : ℕ ↦
        (cumulant (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant 6) * ((n : ℝ) ^ 2)⁻¹) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [one_mul] using hO.mul (isBigO_refl (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop)
  have hzero : Tendsto
      (fun n : ℕ ↦
        (cumulant (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) -
          (n : ℝ) * indepModelCumulant 6) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv] using hOinv.trans_tendsto hinv2
  have hsub : Tendsto
      (fun n : ℕ ↦
        cumulant (lacunarySum erdosFortetSeq n) 6 (uniformMeasure 0 1) / (n : ℝ) ^ 2 -
          indepModelCumulant 6 * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    refine hzero.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hinv1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hadd := hsub.add (tendsto_const_nhds.mul hinv1 :
    Tendsto (fun n : ℕ ↦ indepModelCumulant 6 * (n : ℝ)⁻¹) atTop (𝓝 (indepModelCumulant 6 * 0)))
  simp only [sub_add_cancel, mul_zero, zero_add] at hadd
  have h45 := tendsto_nhds_unique tendsto_cumulant_lacunarySum_erdosFortet_six_div_sq hadd
  norm_num at h45

end Papers.arxiv_2512_15501
