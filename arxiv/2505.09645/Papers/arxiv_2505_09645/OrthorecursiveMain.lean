module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.RecurrenceBootstrap
public import Papers.arxiv_2505_09645.SpectralGap

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unconditional Asymptotics, Pointwise Bootstrap, and Spectral Principal-Pair Conjecture

This module completes the formalization of Benoit Cloitre's *On the Orthorecursive Expansion of
Unity* (`arXiv:2505.09645`), covering Corollary 2.7 and Sections 4--6
entirely within `namespace Papers.arxiv_2505_09645` under standard Lean axioms:
1. **Transfer for the orthorecursive kernel**: specializing
   `partialSumStep_transfer` to `α₁ = orthorecursiveAlpha1` using `g^*(0) = 2` and zero-freeness
   in `Re(z) < α₁`, yielding both the piecewise transfer `orthorecursive_transfer_piecewise` and
   the pure-`O` specialization `orthorecursive_transfer`.
2. **Unconditional two-step bootstrap**: bootstrapping from
   the elementary `L²` decay `c_n = O(n^{-1/2})` via `A_g(x) = O(x^{-1/2})`,
   `A(x) = O(x^{-49/100})`, `a_n = O(n^{-149/100})`, and `A_g(x) = O(x^{-149/100})` (using
   `α₁ < 143 / 100 < 149 / 100`) to obtain `A(x) = O_ε(x^{-α₁ + ε})` and
   `C_N = O_ε(N^{-α₁ + ε})` unconditionally for every `ε > 0`.
3. **Pointwise bootstrap and saturation**: feeding `A(x) = O(x^{-(α₁ + 1)/2})` back into the
Section 5
   summation-by-parts formula gives `c_N = O(N^{-2})`, `a_n = O(n^{-2})`, the Kalmynin--Kosenko
   bounds `c_n = O(n^{-3/2})` and `C_N = O(N^{-1/2})`, and the integer saturation bound
   `A_g(N) = O(N^{-2})`.
4. **Spectral principal-pair conjecture**: defining
   `KalmyninKosenkoPrincipalPairConjecture`, proving its trigonometric equivalence
   `kalmyninKosenkoPrincipalPairConjecture_iff_sin`, and deducing the conditional partial-sum
   asymptotic `C_N = -2 Re((κ / ρ₁) N^{-ρ₁}) + O(N^{-min σ (α₁ + 1)})`.

## Main declarations

- `Papers.arxiv_2505_09645.orthorecursive_transfer_piecewise`,
  `Papers.arxiv_2505_09645.orthorecursive_transfer`: transfer theorem specialized to the
  orthorecursive kernel.
- `Papers.arxiv_2505_09645.partialSumStep_orthorecursiveSeq_isBigO_49_div_100`,
  `Papers.arxiv_2505_09645.orthorecursiveSeq_isBigO_rpow_neg_149_div_100`,
  `Papers.arxiv_2505_09645.weightedSumStep_orthorecursiveSeq_isBigO_neg_149_div_100`,
  `Papers.arxiv_2505_09645.partialSumStep_orthorecursiveSeq_isBigO_alpha1`,
  `Papers.arxiv_2505_09645.orthorecursivePartialSum_isBigO_alpha1`: unconditional two-step
  bootstrap and partial-sum decay.
- `Papers.arxiv_2505_09645.orthorecursiveCoeff_isBigO_rpow_neg_two`,
  `Papers.arxiv_2505_09645.orthorecursiveSeq_isBigO_rpow_neg_two`,
  `Papers.arxiv_2505_09645.orthorecursiveCoeff_isBigO_rpow_neg_three_halves`,
  `Papers.arxiv_2505_09645.orthorecursivePartialSum_isBigO_rpow_neg_half`,
  `Papers.arxiv_2505_09645.weightedSumStep_orthorecursiveSeq_nat_isBigO_rpow_neg_two`: pointwise
  bootstrap, Kalmynin--Kosenko bounds, and saturation.
- `Papers.arxiv_2505_09645.KalmyninKosenkoPrincipalPairConjecture`,
  `Papers.arxiv_2505_09645.kalmyninKosenkoPrincipalPairConjecture_def`,
  `Papers.arxiv_2505_09645.kalmyninKosenkoPrincipalPairConjecture_iff_sin`,
  `Papers.arxiv_2505_09645.orthorecursivePartialSum_asymp_of_principalPair_witness`,
  `Papers.arxiv_2505_09645.orthorecursivePartialSum_asymp_of_principalPairConjecture`: Section 6
  spectral conjecture, trigonometric equivalence, and partial summation.

## Source correspondence

- Section 2.5: `orthorecursive_transfer_piecewise`,
  `orthorecursive_transfer`.
- Section 4 (`\label{lem:Ag_integer}` and `\label{lem:Ag_bound}` from `RecurrenceBootstrap`;
  `\label{cor:main}` / `\label{thm:main}`): `partialSumStep_orthorecursiveSeq_isBigO_49_div_100`,
  `orthorecursiveSeq_isBigO_rpow_neg_149_div_100`,
  `weightedSumStep_orthorecursiveSeq_isBigO_neg_149_div_100`,
  `partialSumStep_orthorecursiveSeq_isBigO_alpha1`, `orthorecursivePartialSum_isBigO_alpha1`.
- Section 5:
  `orthorecursiveCoeff_isBigO_rpow_neg_two`, `orthorecursiveSeq_isBigO_rpow_neg_two`,
  `orthorecursiveCoeff_isBigO_rpow_neg_three_halves`,
  `orthorecursivePartialSum_isBigO_rpow_neg_half`,
  `weightedSumStep_orthorecursiveSeq_nat_isBigO_rpow_neg_two`.
- Section 6: `KalmyninKosenkoPrincipalPairConjecture`,
  `kalmyninKosenkoPrincipalPairConjecture_def`, `kalmyninKosenkoPrincipalPairConjecture_iff_sin`,
  `orthorecursivePartialSum_asymp_of_principalPair_witness`,
  `orthorecursivePartialSum_asymp_of_principalPairConjecture`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. Transfer for the orthorecursive kernel -/

/-- **Transfer for the orthorecursive kernel (`\label{cor:transfer}`, piecewise form)**: since
`g^*(0) = 2` (`orthorecursiveMellin_zero`) and `g^*(z) ≠ 0` for `Re(z) < α₁`
(`notMem_orthorecursiveZeroSet_of_re_lt_alpha1`), any asymptotic `A_g(x) = κ x^{-β} + O(x^{-c})`
with `β > 0` transfers to `A(x) = (κ / g^*(β)) x^{-β} + O_ε(x^{-min(c, α₁) + ε})` for
`β < α₁`, and `A(x) = O_ε(x^{-min(c, α₁) + ε})` for `β ≥ α₁`. -/
theorem orthorecursive_transfer_piecewise (a : ℕ → ℂ) {β c : ℝ} (hβ : 0 < β) (κ : ℂ)
    (hAg : (fun x : ℝ ↦ weightedSumStep orthorecursiveKernel a x - κ * (x : ℂ) ^ (-β : ℂ))
      =O[atTop] fun x : ℝ ↦ x ^ (-c))
    {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ partialSumStep a x -
      if β < orthorecursiveAlpha1 then
        (κ / orthorecursiveMellin (β : ℂ)) * (x : ℂ) ^ (-β : ℂ)
      else 0)
      =O[atTop] fun x : ℝ ↦ x ^ (-min c orthorecursiveAlpha1 + ε) :=
  partialSumStep_transfer a (lt_of_lt_of_le zero_lt_one one_le_orthorecursiveAlpha1)
    (fun _ hz ↦ notMem_orthorecursiveZeroSet_of_re_lt_alpha1 hz) hβ κ hAg hε

/-- **Pure-`O` transfer for the orthorecursive kernel**: if `c ≥ α₁` and
`A_g(x) = O(x^{-c})`, then `A(x) = O_ε(x^{-α₁ + ε})` for every `ε > 0`. -/
theorem orthorecursive_transfer (a : ℕ → ℂ) {c : ℝ} (hc : orthorecursiveAlpha1 ≤ c)
    (hAg : weightedSumStep orthorecursiveKernel a =O[atTop] fun x : ℝ ↦ x ^ (-c))
    {ε : ℝ} (hε : 0 < ε) :
    partialSumStep a =O[atTop] fun x : ℝ ↦ x ^ (-orthorecursiveAlpha1 + ε) := by
  have htr := orthorecursive_transfer_piecewise a
    (lt_of_lt_of_le zero_lt_one one_le_orthorecursiveAlpha1) 0 (by simpa using hAg) hε
  simpa [lt_irrefl, min_eq_right hc] using htr

/-! ### 2. Unconditional two-step bootstrap -/

/-- Unconditional first bootstrap step: `A(x) = O(x^{-49/100})` from `A_g(x) = O(x^{-1/2})` via
Volterra--Mellin transfer with `ε = 1 / 100`. -/
theorem partialSumStep_orthorecursiveSeq_isBigO_49_div_100 :
    partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-49 / 100 : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ orthorecursiveAlpha1 := by linarith [one_le_orthorecursiveAlpha1]
  have htr := partialSumStep_isBigO_of_weightedSumStep_isBigO orthorecursiveSeq
    (lt_of_lt_of_le zero_lt_one one_le_orthorecursiveAlpha1)
    (fun _ hz ↦ notMem_orthorecursiveZeroSet_of_re_lt_alpha1 hz)
    (by simpa [neg_div] using weightedSumStep_orthorecursiveSeq_isBigO_neg_half)
    (by norm_num : (0 : ℝ) < 1 / 100)
  have hmin : min (1 / 2 : ℝ) orthorecursiveAlpha1 = 1 / 2 := min_eq_left hhalf
  have hexp : -min (2⁻¹ : ℝ) orthorecursiveAlpha1 + 1 / 100 = -49 / 100 := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, hmin]
    norm_num
  simpa only [hexp] using htr

/-- Unconditional coefficient decay `a_n = O(n^{-149/100})` obtained by feeding
`A(x) = O(x^{-49/100})` into the subcritical Section 5 recurrence bootstrap. -/
theorem orthorecursiveSeq_isBigO_rpow_neg_149_div_100 :
    orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-149 / 100 : ℝ) := by
  simpa [show -(1 + 49 / 100 : ℝ) = -149 / 100 by norm_num, neg_div] using
    orthorecursiveSeq_isBigO_of_partialSumStep_isBigO_lt_one (θ := 49 / 100) (by norm_num)
      (by simpa [neg_div] using partialSumStep_orthorecursiveSeq_isBigO_49_div_100)

/-- Unconditional smoothing bound `A_g(x) = O(x^{-149/100})` from `a_n = O(n^{-149/100})` via
kernel smoothing (`0 < 149 / 100 < 2`). -/
theorem weightedSumStep_orthorecursiveSeq_isBigO_neg_149_div_100 :
    weightedSumStep orthorecursiveKernel orthorecursiveSeq =O[atTop]
      fun x : ℝ ↦ x ^ (-149 / 100 : ℝ) := by
  simpa [neg_div] using weightedSumStep_orthorecursiveSeq_isBigO_of_isBigO (γ := 149 / 100)
    (by norm_num) (by norm_num)
    (by simpa [neg_div] using orthorecursiveSeq_isBigO_rpow_neg_149_div_100)

/-- Unconditional step-sum bound `A(x) = O_ε(x^{-α₁ + ε})` for every `ε > 0`, using
`α₁ < 143 / 100 < 149 / 100`. -/
theorem partialSumStep_orthorecursiveSeq_isBigO_alpha1 {ε : ℝ} (hε : 0 < ε) :
    partialSumStep orthorecursiveSeq =O[atTop] fun x : ℝ ↦ x ^ (-orthorecursiveAlpha1 + ε) :=
  orthorecursive_transfer orthorecursiveSeq (c := 149 / 100)
    (by linarith [orthorecursiveAlpha1_lt_143_div_100])
    (by simpa [neg_div] using weightedSumStep_orthorecursiveSeq_isBigO_neg_149_div_100) hε

/-- **Unconditional partial-sum bound**: for every
`ε > 0`, `C_N = ∑_{k=0}^N c_k = O_ε(N^{-α₁ + ε})`. -/
theorem orthorecursivePartialSum_isBigO_alpha1 {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ ↦ orthorecursivePartialSum N) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-orthorecursiveAlpha1 + ε) := by
  have hA : partialSumStep orthorecursiveSeq =O[atTop]
      fun x : ℝ ↦ x ^ (-(orthorecursiveAlpha1 - ε)) := by
    simpa [sub_eq_add_neg, neg_add, add_comm] using
      partialSumStep_orthorecursiveSeq_isBigO_alpha1 hε
  simpa [sub_eq_add_neg, neg_add, add_comm] using
    orthorecursivePartialSum_isBigO_of_partialSumStep_isBigO hA

/-! ### 3. Pointwise bootstrap -/

private lemma nat_rpow_isBigO_of_le {α β : ℝ} (h : α ≤ β) :
    (fun n : ℕ ↦ (n : ℝ) ^ α) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ β := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn1 h

/-- **Unconditional pointwise coefficient bound**
: `c_N = O(N^{-2})`, deduced unconditionally from `α₁ > 1` via summation by parts. -/
theorem orthorecursiveCoeff_isBigO_rpow_neg_two :
    (fun N : ℕ ↦ orthorecursiveCoeff N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
  let ε : ℝ := (orthorecursiveAlpha1 - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [one_lt_orthorecursiveAlpha1]
  have hθ : 1 < orthorecursiveAlpha1 - ε := by dsimp [ε]; linarith [one_lt_orthorecursiveAlpha1]
  have hA : partialSumStep orthorecursiveSeq =O[atTop]
      fun x : ℝ ↦ x ^ (-(orthorecursiveAlpha1 - ε)) := by
    simpa [sub_eq_add_neg, neg_add, add_comm] using
      partialSumStep_orthorecursiveSeq_isBigO_alpha1 hε
  exact orthorecursiveCoeff_isBigO_rpow_neg_two_of_gt_one hθ hA

/-- Unconditional pointwise bound `a_n = O(n^{-2})` for the 1-indexed orthorecursive sequence. -/
theorem orthorecursiveSeq_isBigO_rpow_neg_two :
    orthorecursiveSeq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) :=
  orthorecursiveSeq_isBigO_rpow_of_coeff orthorecursiveCoeff_isBigO_rpow_neg_two

/-- Unconditional recovery of the Kalmynin--Kosenko coefficient bound `c_n = O(n^{-3/2})` from
`c_n = O(n^{-2})`. -/
theorem orthorecursiveCoeff_isBigO_rpow_neg_three_halves :
    (fun n : ℕ ↦ orthorecursiveCoeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ) :=
  orthorecursiveCoeff_isBigO_rpow_neg_two.trans
    (nat_rpow_isBigO_of_le (by norm_num : (-2 : ℝ) ≤ -3 / 2))

/-- Unconditional recovery of the Kalmynin--Kosenko partial-sum bound `C_N = O(N^{-1/2})` from
`C_N = O_ε(N^{-α₁ + ε})` and `α₁ > 1`. -/
theorem orthorecursivePartialSum_isBigO_rpow_neg_half :
    (fun N : ℕ ↦ orthorecursivePartialSum N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-1 / 2 : ℝ) := by
  have hε : 0 < orthorecursiveAlpha1 - 1 := sub_pos.mpr one_lt_orthorecursiveAlpha1
  have hmain := orthorecursivePartialSum_isBigO_alpha1 hε
  rw [show -orthorecursiveAlpha1 + (orthorecursiveAlpha1 - 1) = -1 by ring] at hmain
  exact hmain.trans (nat_rpow_isBigO_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2))

/-- **Saturation bound at integer arguments**: from `c_n = O(n^{-2})`
and the integer identity `A_g(N) = -(2N / (2N + 1)) c_N`, one has `A_g(N) = O(N^{-2})`, reaching
the fixed point of the size-based bootstrap since `α₁ < 2`. -/
theorem weightedSumStep_orthorecursiveSeq_nat_isBigO_rpow_neg_two :
    (fun N : ℕ ↦ weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
  have h1 : (fun N : ℕ ↦
        weightedSumStep orthorecursiveKernel orthorecursiveSeq (N : ℝ)) =O[atTop]
      fun N : ℕ ↦ orthorecursiveSeq (N + 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [one_mul] using norm_weightedSumStep_orthorecursiveSeq_nat_le hN
  have h2 : (fun N : ℕ ↦ orthorecursiveSeq (N + 1)) =O[atTop]
      fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    orthorecursiveSeq_isBigO_rpow_neg_two.comp_tendsto (tendsto_add_atTop_nat 1)
  have h3 : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _), one_mul]
    exact Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) (by norm_num)
  exact (h1.trans h2).trans h3

/-! ### 4. Section 6: principal-pair conjecture and partial summation -/

/-- **Principal-pair form of Conjecture 2 of Kalmynin--Kosenko**: there exist
a nonzero complex amplitude `κ` and an exponent `σ > α₁` such that
`c_n = 2 Re(κ n^{-1 - ρ₁}) + O(n^{-1 - σ})` as `n → ∞`, where `ρ₁ = orthorecursiveRho1`. -/
def KalmyninKosenkoPrincipalPairConjecture : Prop :=
  ∃ (κ : ℂ) (σ : ℝ), κ ≠ 0 ∧ orthorecursiveAlpha1 < σ ∧
    (fun n : ℕ ↦ orthorecursiveCoeff n -
        2 * (κ * (n : ℂ) ^ (-1 - orthorecursiveRho1)).re)
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - σ)

/-- Definitional unfolding of `KalmyninKosenkoPrincipalPairConjecture`. -/
theorem kalmyninKosenkoPrincipalPairConjecture_def :
    KalmyninKosenkoPrincipalPairConjecture =
      ∃ (κ : ℂ) (σ : ℝ), κ ≠ 0 ∧ orthorecursiveAlpha1 < σ ∧
        (fun n : ℕ ↦ orthorecursiveCoeff n -
            2 * (κ * (n : ℂ) ^ (-1 - orthorecursiveRho1)).re)
          =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - σ) := (rfl)

private lemma two_mul_re_mul_cpow_eq {κ : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    2 * (κ * (n : ℂ) ^ (-1 - orthorecursiveRho1)).re =
      (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
        (2 * κ.re * Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) +
          2 * κ.im * Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc : ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) := rfl
  have hlog : Complex.log ((n : ℝ) : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_log hn_pos.le).symm
  have hrho : orthorecursiveRho1 =
      (orthorecursiveAlpha1 : ℂ) + (orthorecursiveRho1.im : ℂ) * I := by
    rw [← orthorecursiveRho1_re_eq_alpha1]
    exact (Complex.re_add_im orthorecursiveRho1).symm
  have hcpow : (n : ℂ) ^ (-1 - orthorecursiveRho1) =
      (((n : ℝ) ^ (-1 - orthorecursiveAlpha1) : ℝ) : ℂ) *
        (((Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) : ℝ) : ℂ) -
          ((Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
    rw [hnc, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'), hlog]
    conv_lhs => rw [hrho]
    have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) *
          (-1 - ((orthorecursiveAlpha1 : ℂ) + (orthorecursiveRho1.im : ℂ) * I)) =
        ((Real.log (n : ℝ) * (-1 - orthorecursiveAlpha1) : ℝ) : ℂ) +
          ((-(orthorecursiveRho1.im * Real.log (n : ℝ)) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hexp_arg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hre_mul :
      (κ * ((((n : ℝ) ^ (-1 - orthorecursiveAlpha1) : ℝ) : ℂ) *
        (((Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) : ℝ) : ℂ) -
          ((Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ)) : ℝ) : ℂ) * I))).re =
      (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
        (κ.re * Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) +
          κ.im * Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ))) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hcpow, hre_mul]
  ring

/-- **Trigonometric equivalence**: the complex principal-pair conjecture
is equivalent to the real oscillatory asymptotic
`c_n = A n^{-1 - α₁} sin(τ₁ log n + φ) + O(n^{-1 - σ})` with `A ≠ 0` and `σ > α₁`. -/
theorem kalmyninKosenkoPrincipalPairConjecture_iff_sin :
    KalmyninKosenkoPrincipalPairConjecture ↔
      ∃ (A φ σ : ℝ), A ≠ 0 ∧ orthorecursiveAlpha1 < σ ∧
        (fun n : ℕ ↦ orthorecursiveCoeff n -
          A * (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
            Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ) + φ))
          =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - σ) := by
  rw [kalmyninKosenkoPrincipalPairConjecture_def]
  constructor
  · rintro ⟨κ, σ, hκ, hσ, hc⟩
    let w : ℂ := (κ.im : ℂ) + (κ.re : ℂ) * I
    have hw_norm : ‖w‖ = ‖κ‖ := by
      rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg κ),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [w, Complex.normSq_apply, add_comm]
    have hw_ne : w ≠ 0 := by
      rw [← norm_ne_zero_iff, hw_norm, norm_ne_zero_iff]
      exact hκ
    refine ⟨2 * ‖κ‖, Complex.arg w, σ, by positivity, hσ, hc.congr' ?_ (Eventually.of_forall
      fun _ ↦ rfl)⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcos : ‖w‖ * Real.cos (Complex.arg w) = κ.im := by
      rw [Complex.norm_mul_cos_arg w]
      simp [w]
    have hsin : ‖w‖ * Real.sin (Complex.arg w) = κ.re := by
      rw [Complex.norm_mul_sin_arg w]
      simp [w]
    rw [hw_norm] at hcos hsin
    rw [two_mul_re_mul_cpow_eq hn, Real.sin_add]
    have htrig : 2 * ‖κ‖ * (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
        (Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ)) * Real.cos (Complex.arg w) +
          Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) * Real.sin (Complex.arg w)) =
        (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
          (2 * κ.re * Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) +
            2 * κ.im * Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ))) := by
      linear_combination
        2 * (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
          Real.cos (orthorecursiveRho1.im * Real.log (n : ℝ)) * hsin +
        2 * (n : ℝ) ^ (-1 - orthorecursiveAlpha1) *
          Real.sin (orthorecursiveRho1.im * Real.log (n : ℝ)) * hcos
    rw [htrig]
  · rintro ⟨A, φ, σ, hA, hσ, hc⟩
    let u : ℝ := A / 2 * Real.sin φ
    let v : ℝ := A / 2 * Real.cos φ
    let κ : ℂ := (u : ℂ) + (v : ℂ) * I
    have hκ_re : κ.re = u := by simp [κ]
    have hκ_im : κ.im = v := by simp [κ]
    have hκ_ne : κ ≠ 0 := by
      intro h0
      have hre : u = 0 := by rw [← hκ_re, h0, zero_re]
      have him : v = 0 := by rw [← hκ_im, h0, zero_im]
      have hs : Real.sin φ = 0 := (mul_eq_zero.mp hre).resolve_left (by positivity)
      have hc0 : Real.cos φ = 0 := (mul_eq_zero.mp him).resolve_left (by positivity)
      have h1 := Real.sin_sq_add_cos_sq φ
      rw [hs, hc0] at h1
      norm_num at h1
    refine ⟨κ, σ, hκ_ne, hσ, hc.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [two_mul_re_mul_cpow_eq hn, Real.sin_add, hκ_re, hκ_im]
    dsimp only [u, v]
    ring_nf

private lemma summable_orthorecursiveCoeff : Summable orthorecursiveCoeff := by
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  obtain ⟨C, hC⟩ := orthorecursiveCoeff_isBigO_rpow_neg_two.bound
  refine Summable.of_norm_bounded_eventually_nat (hsum_rpow.mul_left (max C 0)) ?_
  filter_upwards [hC] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))

private lemma hasSum_orthorecursiveCoeff_zero : HasSum orthorecursiveCoeff 0 := by
  have hε : 0 < (orthorecursiveAlpha1 - 1) / 2 := by linarith [one_lt_orthorecursiveAlpha1]
  have hbig := orthorecursivePartialSum_isBigO_alpha1 hε
  have ht_rpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-orthorecursiveAlpha1 +
      (orthorecursiveAlpha1 - 1) / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(-orthorecursiveAlpha1 +
      (orthorecursiveAlpha1 - 1) / 2))).comp tendsto_natCast_atTop_atTop |>.congr
        fun N ↦ by simp only [Function.comp_apply, neg_neg]
  have ht_partial : Tendsto orthorecursivePartialSum atTop (𝓝 0) :=
    hbig.trans_tendsto ht_rpow
  have ht_sum : Tendsto orthorecursivePartialSum atTop (𝓝 (∑' k : ℕ, orthorecursiveCoeff k)) := by
    have ht := summable_orthorecursiveCoeff.hasSum.tendsto_sum_nat
    exact (ht.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      simp [Function.comp_apply, orthorecursivePartialSum_def]
  rw [← tendsto_nhds_unique ht_sum ht_partial]
  exact summable_orthorecursiveCoeff.hasSum

private lemma orthorecursivePartialSum_eq_neg_tsum (N : ℕ) :
    orthorecursivePartialSum N = -∑' k : ℕ, orthorecursiveCoeff (N + 1 + k) := by
  have hsplit := summable_orthorecursiveCoeff.sum_add_tsum_nat_add (N + 1)
  rw [hasSum_orthorecursiveCoeff_zero.tsum_eq] at hsplit
  have hsum_eq : (∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k) =
      orthorecursivePartialSum N := (orthorecursivePartialSum_def N).symm
  have hshift : (∑' k : ℕ, orthorecursiveCoeff (k + (N + 1))) =
      ∑' k : ℕ, orthorecursiveCoeff (N + 1 + k) :=
    tsum_congr fun k ↦ by rw [add_comm]
  rw [hsum_eq, hshift] at hsplit
  linarith

private lemma tsum_nat_add_rpow_neg_sub_one_le {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, ((N + 1 + k : ℕ) : ℝ) ^ (-1 - p) ≤ (1 / p) * (N : ℝ) ^ (-p) := by
  have hsum_all : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-1 - p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hstep (k : ℕ) :
      ((N + 1 + k : ℕ) : ℝ) ^ (-1 - p) ≤
        ((N + k : ℕ) : ℝ) ^ (-p) / p - ((N + 1 + k : ℕ) : ℝ) ^ (-p) / p := by
    let a : ℝ := ((N + k : ℕ) : ℝ)
    let b : ℝ := ((N + 1 + k : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast (by omega : 0 < N + k)
    have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast (by omega : N + k ≤ N + 1 + k)
    have hba1 : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ (-1 - p)) (Set.uIcc a b) := by
      refine continuousOn_id.rpow_const fun t ht ↦ Or.inl ?_
      rw [Set.uIcc_of_le hab] at ht
      dsimp only [id_eq]
      linarith [ht.1]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      intervalIntegrable_const hc.intervalIntegrable fun t ht ↦
        Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
    have hrpow_int : ∫ t in a..b, t ^ (-1 - p) =
        (b ^ (-1 - p + 1) - a ^ (-1 - p + 1)) / (-1 - p + 1) :=
      integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
        rw [Set.uIcc_of_le hab] at h0; linarith [h0.1]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, hba1, one_mul, hrpow_int] at hmono
    rw [show (-1 - p + 1 : ℝ) = -p by ring] at hmono
    calc b ^ (-1 - p) ≤ (b ^ (-p) - a ^ (-p)) / (-p) := hmono
      _ = a ^ (-p) / p - b ^ (-p) / p := by field_simp [hp.ne']; ring
  refine Real.tsum_le_of_sum_range_le (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun K ↦ ?_
  calc ∑ k ∈ Finset.range K, ((N + 1 + k : ℕ) : ℝ) ^ (-1 - p)
      ≤ ∑ k ∈ Finset.range K,
          (((N + k : ℕ) : ℝ) ^ (-p) / p - ((N + 1 + k : ℕ) : ℝ) ^ (-p) / p) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (N : ℝ) ^ (-p) / p - ((N + K : ℕ) : ℝ) ^ (-p) / p := by
        have hcongr : (∑ k ∈ Finset.range K,
              (((N + k : ℕ) : ℝ) ^ (-p) / p - ((N + 1 + k : ℕ) : ℝ) ^ (-p) / p)) =
            ∑ k ∈ Finset.range K,
              (((N + k : ℕ) : ℝ) ^ (-p) / p - ((N + (k + 1) : ℕ) : ℝ) ^ (-p) / p) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show N + 1 + k = N + (k + 1) by omega]
        rw [hcongr]
        exact Finset.sum_range_sub' (fun k : ℕ ↦ ((N + k : ℕ) : ℝ) ^ (-p) / p) K
    _ ≤ (1 / p) * (N : ℝ) ^ (-p) := by
        have hnn : 0 ≤ ((N + K : ℕ) : ℝ) ^ (-p) / p :=
          div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hp.le
        rw [one_div_mul_eq_div]
        linarith

private lemma norm_cpow_sub_cpow_le {z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hz : z.re ≤ 1) :
    ‖(b : ℂ) ^ z - (a : ℂ) ^ z‖ ≤ (b - a) * (‖z‖ * a ^ (z.re - 1)) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ z) (z * (t : ℂ) ^ (z - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    exact hasDerivAt_ofReal_cpow_const ht_pos.ne' hz0
  have hc : ContinuousOn (fun t : ℝ ↦ z * (t : ℂ) ^ (z - 1)) (Set.uIcc a b) := by
    refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le ha ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  rw [← hftc]
  calc ‖∫ t in a..b, z * (t : ℂ) ^ (z - 1)‖
      ≤ ∫ t in a..b, ‖z * (t : ℂ) ^ (z - 1)‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b, ‖z‖ * a ^ (z.re - 1) := by
        refine intervalIntegral.integral_mono_on hab hc.norm.intervalIntegrable
          intervalIntegrable_const fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, one_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)) (norm_nonneg z)
    _ = (b - a) * (‖z‖ * a ^ (z.re - 1)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma integral_cpow_unit_interval {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-1 - orthorecursiveRho1) =
      ((m : ℂ) ^ (-orthorecursiveRho1) - ((m + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1)) /
        orthorecursiveRho1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hrho_ne : orthorecursiveRho1 ≠ 0 := orthorecursiveRho1_ne_zero
  have hne_neg1 : (-1 - orthorecursiveRho1 : ℂ) ≠ -1 := by
    intro h
    exact hrho_ne (by linear_combination -h)
  have hderiv : ∀ t ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-1 - orthorecursiveRho1 + 1) /
          (-1 - orthorecursiveRho1 + 1))
        ((t : ℂ) ^ (-1 - orthorecursiveRho1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hm_le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
    exact hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne_neg1
  have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-1 - orthorecursiveRho1))
      (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
    rw [Set.uIcc_of_le hm_le] at ht
    exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hm_pos ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  rw [hftc, show (-1 - orthorecursiveRho1 + 1 : ℂ) = -orthorecursiveRho1 by ring]
  push_cast
  field_simp [hrho_ne]
  ring

private lemma norm_tail_cpow_sub_div_le {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
        (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1‖ ≤
      (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
        (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
  have hα1 : 1 < orthorecursiveAlpha1 := one_lt_orthorecursiveAlpha1
  have hrho_re : (-orthorecursiveRho1).re = -orthorecursiveAlpha1 := by
    simp [orthorecursiveRho1_re_eq_alpha1]
  have hrho1_re : (-1 - orthorecursiveRho1).re = -1 - orthorecursiveAlpha1 := by
    simp [orthorecursiveRho1_re_eq_alpha1]
  have hsum_rpow : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-1 - orthorecursiveAlpha1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum_cpow : Summable (fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff (N + 1)).mpr hsum_rpow |>.congr
      fun k ↦ by rw [add_comm]) fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (N + 1 + k : ℕ) := by exact_mod_cast (by omega : 0 < N + 1 + k)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, hrho1_re]
  let I : ℕ → ℂ := fun m ↦
    ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-1 - orthorecursiveRho1)
  have hI_norm {m : ℕ} (hm : 1 ≤ m) : ‖I m‖ ≤ (m : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-1 - orthorecursiveRho1))
        (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
      rw [Set.uIcc_of_le hm_le] at ht
      exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hm_pos ht.1)
    calc ‖I m‖
        ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖(t : ℂ) ^ (-1 - orthorecursiveRho1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hm_le
      _ ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), (m : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
          refine intervalIntegral.integral_mono_on hm_le hc.norm.intervalIntegrable
            intervalIntegrable_const fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hrho1_re]
          exact Real.rpow_le_rpow_of_nonpos hm_pos ht.1 (by linarith)
      _ = (m : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, one_mul]
  have hsum_I : Summable (fun k : ℕ ↦ I (N + 1 + k)) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff (N + 1)).mpr hsum_rpow |>.congr
      fun k ↦ by rw [add_comm]) fun k ↦ hI_norm (by omega)
  have htsum_I : (∑' k : ℕ, I (N + 1 + k)) =
      ((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 := by
    have ht_sum := hsum_I.hasSum.tendsto_sum_nat
    have ht_tel : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, I (N + 1 + k)) atTop
        (𝓝 (((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)) := by
      have heq (K : ℕ) : (∑ k ∈ Finset.range K, I (N + 1 + k)) =
          ((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 -
            ((N + 1 + K : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 := by
        have hsum_eq : (∑ k ∈ Finset.range K, I (N + 1 + k)) =
            ∑ k ∈ Finset.range K,
              (((N + 1 + k : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 -
                ((N + 1 + (k + 1) : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [I]
          rw [integral_cpow_unit_interval (by omega : 1 ≤ N + 1 + k), sub_div, add_assoc (N + 1)]
        rw [hsum_eq]
        simpa [add_assoc] using Finset.sum_range_sub'
          (fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1) K
      simp_rw [heq]
      have ht_zero : Tendsto
          (fun K : ℕ ↦ ((N + 1 + K : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ht_rpow : Tendsto (fun K : ℕ ↦ ((N + 1 + K : ℕ) : ℝ) ^ (-orthorecursiveAlpha1) /
            ‖orthorecursiveRho1‖) atTop (𝓝 0) := by
          have ht0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < orthorecursiveAlpha1)).comp
            tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat (N + 1))
          simpa [Function.comp_apply, neg_neg, add_comm, zero_div] using
            ht0.div_const ‖orthorecursiveRho1‖
        refine ht_rpow.congr fun K ↦ ?_
        have hK_pos : (0 : ℝ) < (N + 1 + K : ℕ) := by exact_mod_cast (by omega : 0 < N + 1 + K)
        rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hK_pos, hrho_re]
      simpa using tendsto_const_nhds.sub ht_zero
    exact tendsto_nhds_unique ht_sum ht_tel
  have hstep_diff (k : ℕ) :
      ‖((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1) - I (N + 1 + k)‖ ≤
        ‖1 + orthorecursiveRho1‖ * ((N + 1 + k : ℕ) : ℝ) ^ (-2 - orthorecursiveAlpha1) := by
    let m : ℕ := N + 1 + k
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hc : ContinuousOn (fun t : ℝ ↦ (m : ℂ) ^ (-1 - orthorecursiveRho1) -
        (t : ℂ) ^ (-1 - orthorecursiveRho1)) (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      refine continuousOn_const.sub (ContinuousOn.cpow_const
        Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hm_le] at ht
      exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hm_pos ht.1)
    have hI_diff : (m : ℂ) ^ (-1 - orthorecursiveRho1) - I m =
        ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
          ((m : ℂ) ^ (-1 - orthorecursiveRho1) - (t : ℂ) ^ (-1 - orthorecursiveRho1)) := by
      dsimp [I]
      rw [intervalIntegral.integral_sub intervalIntegrable_const]
      · simp [intervalIntegral.integral_const]
      · refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
        rw [Set.uIcc_of_le hm_le] at ht
        exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le hm_pos ht.1)
    rw [show ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1) - I (N + 1 + k) =
      (m : ℂ) ^ (-1 - orthorecursiveRho1) - I m from rfl, hI_diff]
    calc ‖∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            ((m : ℂ) ^ (-1 - orthorecursiveRho1) - (t : ℂ) ^ (-1 - orthorecursiveRho1))‖
        ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            ‖(m : ℂ) ^ (-1 - orthorecursiveRho1) - (t : ℂ) ^ (-1 - orthorecursiveRho1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hm_le
      _ ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            ‖1 + orthorecursiveRho1‖ * (m : ℝ) ^ (-2 - orthorecursiveAlpha1) := by
          refine intervalIntegral.integral_mono_on hm_le hc.norm.intervalIntegrable
            intervalIntegrable_const fun t ht ↦ ?_
          rw [norm_sub_rev]
          have hbd := norm_cpow_sub_cpow_le (z := -1 - orthorecursiveRho1) hm_pos ht.1
            (by rw [hrho1_re]; linarith)
          rw [hrho1_re, show -1 - orthorecursiveAlpha1 - 1 = -2 - orthorecursiveAlpha1 by ring,
            show ‖-1 - orthorecursiveRho1‖ = ‖1 + orthorecursiveRho1‖ by
              rw [show -1 - orthorecursiveRho1 = -(1 + orthorecursiveRho1) by ring]
              rw [norm_neg]] at hbd
          have htm1 : t - (m : ℝ) ≤ 1 := by
            have ht2 : t ≤ (m : ℝ) + 1 := by simpa using ht.2
            linarith
          exact hbd.trans (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _)
            (Real.rpow_nonneg hm_pos.le _)) htm1)
      _ = ‖1 + orthorecursiveRho1‖ * (m : ℝ) ^ (-2 - orthorecursiveAlpha1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, one_mul]
  have hsum_err_rpow :
      Summable (fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℝ) ^ (-2 - orthorecursiveAlpha1)) := by
    have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-2 - orthorecursiveAlpha1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa [add_comm] using (summable_nat_add_iff (N + 1)).mpr h1
  have hbound1 :
      ‖(∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
          ((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1‖ ≤
        (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1)) *
          (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
    rw [← htsum_I, ← hsum_cpow.tsum_sub hsum_I]
    calc ‖∑' k : ℕ, (((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1) - I (N + 1 + k))‖
        ≤ ∑' k : ℕ, ‖((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1) - I (N + 1 + k)‖ :=
          norm_tsum_le_tsum_norm (hsum_cpow.sub hsum_I).norm
      _ ≤ ∑' k : ℕ,
            ‖1 + orthorecursiveRho1‖ * ((N + 1 + k : ℕ) : ℝ) ^ (-2 - orthorecursiveAlpha1) :=
          (hsum_cpow.sub hsum_I).norm.tsum_le_tsum hstep_diff (hsum_err_rpow.mul_left _)
      _ = ‖1 + orthorecursiveRho1‖ *
            ∑' k : ℕ, ((N + 1 + k : ℕ) : ℝ) ^ (-2 - orthorecursiveAlpha1) := tsum_mul_left
      _ ≤ ‖1 + orthorecursiveRho1‖ *
            ((1 / (1 + orthorecursiveAlpha1)) * (N : ℝ) ^ (-(1 + orthorecursiveAlpha1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa [show -1 - (1 + orthorecursiveAlpha1) = -2 - orthorecursiveAlpha1 by ring] using
            tsum_nat_add_rpow_neg_sub_one_le (p := 1 + orthorecursiveAlpha1) (by linarith) hN
      _ = (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1)) *
            (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
          rw [show -(1 + orthorecursiveAlpha1) = -1 - orthorecursiveAlpha1 by ring]; ring
  have hbound2 :
      ‖((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 -
          (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1‖ ≤
        (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hbd := norm_cpow_sub_cpow_le (z := -orthorecursiveRho1) hN_pos
      (show (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ N)
      (by rw [hrho_re]; linarith)
    rw [hrho_re, show ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 by push_cast; ring, one_mul,
      norm_neg, show -orthorecursiveAlpha1 - 1 = -1 - orthorecursiveAlpha1 by ring] at hbd
    rw [← sub_div, norm_div]
    calc ‖((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) - (N : ℂ) ^ (-orthorecursiveRho1)‖ /
          ‖orthorecursiveRho1‖
        ≤ (‖orthorecursiveRho1‖ * (N : ℝ) ^ (-1 - orthorecursiveAlpha1)) /
            ‖orthorecursiveRho1‖ :=
          div_le_div_of_nonneg_right hbd (norm_nonneg _)
      _ = (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
          have hne : ‖orthorecursiveRho1‖ ≠ 0 := norm_ne_zero_iff.mpr orthorecursiveRho1_ne_zero
          field_simp [hne]
  have hsplit_norm :
      (∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
          (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 =
        ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
            ((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1) +
          (((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 -
            (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1) := by ring
  rw [hsplit_norm]
  calc ‖((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
            ((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1) +
          (((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 -
            (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)‖
      ≤ ‖(∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
            ((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1‖ +
          ‖((N + 1 : ℕ) : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1 -
            (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1‖ := norm_add_le _ _
    _ ≤ (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1)) *
            (N : ℝ) ^ (-1 - orthorecursiveAlpha1) +
          (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := add_le_add hbound1 hbound2
    _ = (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
          (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by ring

/-- **Conditional partial-sum asymptotic (witness form)**: if
`c_n = 2 Re(κ n^{-1 - ρ₁}) + O(n^{-1 - σ})` with `σ > α₁`, then partial summation from
`∑_{n=0}^∞ c_n = 0` yields
`C_N = -2 Re((κ / ρ₁) N^{-ρ₁}) + O(N^{-min σ (α₁ + 1)})`. -/
theorem orthorecursivePartialSum_asymp_of_principalPair_witness (κ : ℂ) (σ : ℝ)
    (hσ : orthorecursiveAlpha1 < σ)
    (hc : (fun n : ℕ ↦ orthorecursiveCoeff n -
        2 * (κ * (n : ℂ) ^ (-1 - orthorecursiveRho1)).re)
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - σ)) :
    (fun N : ℕ ↦ orthorecursivePartialSum N -
        (-2 * ((κ / orthorecursiveRho1) * (N : ℂ) ^ (-orthorecursiveRho1)).re))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-min σ (orthorecursiveAlpha1 + 1)) := by
  have hα1 : 1 < orthorecursiveAlpha1 := one_lt_orthorecursiveAlpha1
  have hσ_pos : 0 < σ := by linarith
  let E : ℕ → ℝ := fun n ↦
    orthorecursiveCoeff n - 2 * (κ * (n : ℂ) ^ (-1 - orthorecursiveRho1)).re
  have hrho1_re : (-1 - orthorecursiveRho1).re = -1 - orthorecursiveAlpha1 := by
    simp [orthorecursiveRho1_re_eq_alpha1]
  have hsum_rpow : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-1 - orthorecursiveAlpha1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum_cpow : Summable (fun m : ℕ ↦ (m : ℂ) ^ (-1 - orthorecursiveRho1)) := by
    refine Summable.of_norm_bounded hsum_rpow fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · have hne : (-1 - orthorecursiveRho1 : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        rw [hrho1_re, zero_re] at this
        linarith
      simp only [Nat.cast_zero, Complex.zero_cpow hne, norm_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, hrho1_re]
  have hsum_E_rpow : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-1 - σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  obtain ⟨CE, hCE⟩ := hc.bound
  rw [eventually_atTop] at hCE
  obtain ⟨N₀, hN₀⟩ := hCE
  let C_E : ℝ := max CE 0
  have hC_E_nn : 0 ≤ C_E := le_max_right _ _
  have hCE_bd : ∀ m : ℕ, N₀ ≤ m → |E m| ≤ C_E * (m : ℝ) ^ (-1 - σ) := fun m hm ↦ by
    have h1 := hN₀ m hm
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left CE 0)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  have hsum_E : Summable E := by
    refine Summable.of_norm_bounded_eventually_nat (hsum_E_rpow.mul_left C_E) ?_
    filter_upwards [eventually_ge_atTop N₀] with m hm
    rw [Real.norm_eq_abs]
    exact hCE_bd m hm
  let B : ℝ := 2 * ‖κ‖ * (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) + C_E / σ
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  have hsum_cpow_shift :
      Summable (fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) := by
    simpa [add_comm] using (summable_nat_add_iff (N + 1)).mpr hsum_cpow
  have hsum_re_shift :
      Summable (fun k : ℕ ↦ 2 * (κ * ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)).re) :=
    ((hsum_cpow_shift.mul_left κ).map Complex.reCLM
      Complex.reCLM.continuous).const_smul (2 : ℝ)
  have hsum_E_shift : Summable (fun k : ℕ ↦ E (N + 1 + k)) := by
    simpa [add_comm] using (summable_nat_add_iff (N + 1)).mpr hsum_E
  have hcoeff_split : orthorecursivePartialSum N =
      -2 * (κ * ∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)).re -
        ∑' k : ℕ, E (N + 1 + k) := by
    rw [orthorecursivePartialSum_eq_neg_tsum N]
    have hfun : (fun k : ℕ ↦ orthorecursiveCoeff (N + 1 + k)) =
        fun k : ℕ ↦ 2 * (κ * ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)).re +
          E (N + 1 + k) := by
      ext k; dsimp [E]; ring
    rw [hfun, hsum_re_shift.tsum_add hsum_E_shift, tsum_mul_left]
    simp_rw [← Complex.reCLM_apply]
    rw [← Complex.reCLM.map_tsum (hsum_cpow_shift.mul_left κ), tsum_mul_left]
    simp only [Complex.reCLM_apply]
    ring
  have hdiff_eq : orthorecursivePartialSum N -
      (-2 * ((κ / orthorecursiveRho1) * (N : ℂ) ^ (-orthorecursiveRho1)).re) =
      -2 * (κ * ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
        (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)).re -
        ∑' k : ℕ, E (N + 1 + k) := by
    rw [hcoeff_split, mul_sub, sub_re]
    have hmul : (κ / orthorecursiveRho1) * (N : ℂ) ^ (-orthorecursiveRho1) =
        κ * ((N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1) := by ring
    rw [hmul]
    ring
  have hterm1 :
      |-2 * (κ * ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
        (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)).re| ≤
        2 * ‖κ‖ * (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
          (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by
    rw [abs_mul, abs_neg, abs_of_pos two_pos]
    calc 2 * |(κ * ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
            (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)).re|
        ≤ 2 * ‖κ * ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
            (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)‖ := by
          gcongr; exact Complex.abs_re_le_norm _
      _ = 2 * (‖κ‖ * ‖(∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
            (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1‖) := by rw [norm_mul]
      _ ≤ 2 * (‖κ‖ * ((‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
            (N : ℝ) ^ (-1 - orthorecursiveAlpha1))) := by
          gcongr; exact norm_tail_cpow_sub_div_le hN1
      _ = 2 * ‖κ‖ * (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
            (N : ℝ) ^ (-1 - orthorecursiveAlpha1) := by ring
  have hterm2 : |∑' k : ℕ, E (N + 1 + k)| ≤ (C_E / σ) * (N : ℝ) ^ (-σ) := by
    have hsum_Er : Summable (fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℝ) ^ (-1 - σ)) := by
      simpa [add_comm] using (summable_nat_add_iff (N + 1)).mpr hsum_E_rpow
    calc |∑' k : ℕ, E (N + 1 + k)|
        ≤ ∑' k : ℕ, |E (N + 1 + k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_E_shift.norm
      _ ≤ ∑' k : ℕ, C_E * ((N + 1 + k : ℕ) : ℝ) ^ (-1 - σ) :=
          hsum_E_shift.norm.tsum_le_tsum (fun k ↦ hCE_bd (N + 1 + k) (by omega))
            (hsum_Er.mul_left C_E)
      _ = C_E * ∑' k : ℕ, ((N + 1 + k : ℕ) : ℝ) ^ (-1 - σ) := tsum_mul_left
      _ ≤ C_E * ((1 / σ) * (N : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left (tsum_nat_add_rpow_neg_sub_one_le hσ_pos hN1) hC_E_nn
      _ = (C_E / σ) * (N : ℝ) ^ (-σ) := by ring
  have hrpow1 : (N : ℝ) ^ (-1 - orthorecursiveAlpha1) ≤
      (N : ℝ) ^ (-min σ (orthorecursiveAlpha1 + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by linarith [min_le_right σ (orthorecursiveAlpha1 + 1)])
  have hrpow2 : (N : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-min σ (orthorecursiveAlpha1 + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_left σ (orthorecursiveAlpha1 + 1)])
  rw [hdiff_eq]
  calc |-2 * (κ * ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
          (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)).re - ∑' k : ℕ, E (N + 1 + k)|
      ≤ |-2 * (κ * ((∑' k : ℕ, ((N + 1 + k : ℕ) : ℂ) ^ (-1 - orthorecursiveRho1)) -
          (N : ℂ) ^ (-orthorecursiveRho1) / orthorecursiveRho1)).re| +
          |∑' k : ℕ, E (N + 1 + k)| := abs_sub _ _
    _ ≤ 2 * ‖κ‖ * (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
            (N : ℝ) ^ (-1 - orthorecursiveAlpha1) +
          (C_E / σ) * (N : ℝ) ^ (-σ) := add_le_add hterm1 hterm2
    _ ≤ 2 * ‖κ‖ * (‖1 + orthorecursiveRho1‖ / (1 + orthorecursiveAlpha1) + 1) *
            (N : ℝ) ^ (-min σ (orthorecursiveAlpha1 + 1)) +
          (C_E / σ) * (N : ℝ) ^ (-min σ (orthorecursiveAlpha1 + 1)) := by gcongr
    _ = B * (N : ℝ) ^ (-min σ (orthorecursiveAlpha1 + 1)) := by dsimp [B]; ring

/-- **Conditional partial-sum asymptotic under `KalmyninKosenkoPrincipalPairConjecture`**:
assuming the principal-pair form of Conjecture 2, partial summation from
`∑_{n=0}^∞ c_n = 0` yields `κ ≠ 0` and `σ > α₁` such that
`C_N = -2 Re((κ / ρ₁) N^{-ρ₁}) + O(N^{-σ})`. -/
theorem orthorecursivePartialSum_asymp_of_principalPairConjecture
    (h : KalmyninKosenkoPrincipalPairConjecture) :
    ∃ (κ : ℂ) (σ : ℝ), κ ≠ 0 ∧ orthorecursiveAlpha1 < σ ∧
      (fun N : ℕ ↦ orthorecursivePartialSum N -
          (-2 * ((κ / orthorecursiveRho1) * (N : ℂ) ^ (-orthorecursiveRho1)).re))
        =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-σ) := by
  obtain ⟨κ, σ, hκ, hσ, hc⟩ := h
  exact ⟨κ, min σ (orthorecursiveAlpha1 + 1), hκ, lt_min hσ (by linarith),
    orthorecursivePartialSum_asymp_of_principalPair_witness κ σ hσ hc⟩

end Papers.arxiv_2505_09645
