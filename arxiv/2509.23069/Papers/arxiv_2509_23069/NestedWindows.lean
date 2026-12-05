module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2509_23069.FITMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Countably Many Nested Cutoff Windows for FIT Markov Chains

This module formalizes the fruit-inosculated-tree (FIT) Markov chain family exhibiting countably
many nested polynomial cutoff windows at scales $n^{1/q}$ ($q \ge 2$) around $3n$: zooming in at
$\lfloor 3n + c n^{1/q} \rfloor$ and rescaling $\mathrm{d}^{(n)} - 1/2$ by $2^q$ yields a nontrivial
piecewise-affine limit with a jump discontinuity at $c = 0$ for every integer $q \ge 2$.

## Main declarations

* `nestedLevel`, `nestedBranchCount`, `nestedWeights`, `nestedEps`, `nestedTargetLimit`:
  logarithmic scale $L^{(n)} = \lfloor \ln \ln n \rfloor$, dyadic branch count
  $k^{(n)} = 2^{L^{(n)} + 1}$, uniform weights $1 / k^{(n)}$, perturbation $\varepsilon_n = 2^{-n}$,
  and limiting five-piece rescaled profile `nestedTargetLimit`.
* `inLiteralNestedBlock`, `literalUnnormalizedStep`, `le_of_inLiteralNestedBlock`,
  `not_exists_inLiteralNestedBlock_two_pow`, `not_exists_inLiteralNestedBlock_of_lt_two`,
  `nestedLevel_two_pow_84`, `inLiteralNestedBlock_four_two_two`,
  `inLiteralNestedBlock_four_three_two`, `literalUnnormalizedStep_conflict_two_pow_84`:
  disproofs of the literal step-block inequalities $L 2^{1-q} \le i \le L 2^{2-q}$ (incomplete
  coverage on $1 \le i \le 2^L$ and conflicting overlap at $L = 4$, $i = 2$, $n = 2^{84}$).
* `unnormalizedDyadicStep`, `unnormalizedCumSum`, `unnormalizedLengths`,
  `unnormalizedWindowTvDist`, `not_tendsto_unnormalizedWindowTvDist_two_half`: disproof showing
  that the unnormalized step size $\lceil n^{1/q} 2^{1-q} \rceil$ on dyadic blocks fails the
  $(0, 1)$ rescaled limit at $q = 2$, $c = 1/2$.
* `nestedStep`, `nestedStep_eq_of_mem_dyadicBlock`, `nestedCumSum`, `nestedLengths`,
  `nestedWindowTvDist`, `isFITParams_nested`: closed-form dyadic step sizes
  $\lceil n^{1/q} 2^{q - L - 1} \rceil$ on $(2^{L+1-q}, 2^{L+2-q}]$, symmetric branch lengths, and
  strict parameter validity $(k^{(n)}, \ell^{(n)}, \rho^{(n)}) \in \mathcal{P}$ for all $n \ge 8$.
* `tendsto_nestedWindowTvDist`, `tendsto_nestedWindowTvDist_two_neg_one`,
  `tendsto_nestedWindowTvDist_two_neg_half`, `tendsto_nestedWindowTvDist_two_zero`,
  `tendsto_nestedWindowTvDist_two_half`, `tendsto_nestedWindowTvDist_two_one`: full proof of the
  nested-window limit for all $q \ge 2$ and $c \in \mathbb{R}$, with concrete witnesses across all
  five regimes.

## Source correspondence

`main.tex`:
* Section 4.3 (`main.tex:845-857`): `nestedLevel`, `nestedBranchCount`, `nestedWeights`,
  `nestedEps`, `inLiteralNestedBlock`, `literalUnnormalizedStep`, `le_of_inLiteralNestedBlock`,
  `not_exists_inLiteralNestedBlock_two_pow`, `not_exists_inLiteralNestedBlock_of_lt_two`,
  `nestedLevel_two_pow_84`, `inLiteralNestedBlock_four_two_two`,
  `inLiteralNestedBlock_four_three_two`, `literalUnnormalizedStep_conflict_two_pow_84`,
  `unnormalizedDyadicStep`, `unnormalizedCumSum`, `unnormalizedLengths`,
  `unnormalizedWindowTvDist`, `not_tendsto_unnormalizedWindowTvDist_two_half`, `nestedStep`,
  `nestedStep_eq_of_mem_dyadicBlock`, `nestedCumSum`, `nestedLengths`, `nestedWindowTvDist`,
  `isFITParams_nested`.
* Proposition 4.2 (`main.tex:858-869`): `nestedTargetLimit`, `tendsto_nestedWindowTvDist`,
  `tendsto_nestedWindowTvDist_two_neg_one`, `tendsto_nestedWindowTvDist_two_neg_half`,
  `tendsto_nestedWindowTvDist_two_zero`, `tendsto_nestedWindowTvDist_two_half`,
  `tendsto_nestedWindowTvDist_two_one`.

## Formalization notes

* In Section 4.3 (`main.tex:851`), the literal step specification sets
  $m_i = \lceil n^{1/q} 2^{1-q} \rceil$ for $2 \le q \le L$ and $L 2^{1-q} \le i \le L 2^{2-q}$,
  where $L = \lfloor \ln \ln n \rfloor$ and $k = 2^{L+1}$:
  1. For $L < 2$ ($8 \le n \le 1618$) the range $2 \le q \le L$ is empty
     (`not_exists_inLiteralNestedBlock_of_lt_two`), and for every $L \in \mathbb{N}$ every index in
     any literal block satisfies $i \le L < 2^L = k/2$, leaving $i = 2^L$ uncovered
     (`not_exists_inLiteralNestedBlock_two_pow`). Moreover, at $L = 4$ (attained at $n = 2^{84}$,
     `nestedLevel_two_pow_84`), $i = 2$ belongs to both $q = 2$ and $q = 3$ with distinct step
     sizes (`literalUnnormalizedStep_conflict_two_pow_84`).
  2. Even on the dyadic partition $B_q = (2^{L+1-q}, 2^{L+2-q}]$ of size $|B_q| = 2^{L+1-q}$, the
     unnormalized step $\lceil n^{1/q} 2^{1-q} \rceil$ has $|B_q| m_i \asymp 2^{L+2-2q} n^{1/q}$
     instead of $n^{1/q}$, refuting the Proposition 4.2 limit at $q = 2$, $c = 1/2$
     (`not_tendsto_unnormalizedWindowTvDist_two_half`). Replacing $2^{1-q}$ by
     $2^{q - L - 1} = |B_q|^{-1}$ (`nestedStep`) yields valid strict FIT parameters for all
     $n \ge 8$ (`isFITParams_nested`) and realizes Proposition 4.2 (`tendsto_nestedWindowTvDist`).
  3. In Proposition 4.2 (`main.tex:863, 865`), the piecewise formula writes $(1 - x)$ and
     $(-1 - x)$ with unbound variable $x$ in place of the shift parameter $c$; `nestedTargetLimit`
     uses $1 - c$ and $-1 - c$.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset Set
open scoped BigOperators Topology

/-! ### 1. Scales, target limit, and literal step-block counterexamples -/

section ScalesAndErrata

/-- Logarithmic nesting depth $L^{(n)} = \lfloor \ln \ln n \rfloor$ at index $n$. -/
noncomputable def nestedLevel (n : ℕ) : ℕ :=
  ⌊Real.log (Real.log (n : ℝ))⌋₊

lemma nestedLevel_def (n : ℕ) : nestedLevel n = ⌊Real.log (Real.log (n : ℝ))⌋₊ := rfl

/-- Dyadic branch count $k^{(n)} = 2^{L^{(n)} + 1}$ of the nested-window FIT chain. -/
noncomputable def nestedBranchCount (n : ℕ) : ℕ :=
  2 ^ (nestedLevel n + 1)

lemma nestedBranchCount_def (n : ℕ) : nestedBranchCount n = 2 ^ (nestedLevel n + 1) := rfl

/-- Uniform branch weights $\rho_r^{(n)} = 1 / k^{(n)}$ of the nested-window FIT chain. -/
noncomputable def nestedWeights (n : ℕ) : Fin (nestedBranchCount n) → ℝ :=
  fun _ ↦ 1 / (nestedBranchCount n : ℝ)

lemma nestedWeights_def (n : ℕ) :
    nestedWeights n = fun _ ↦ 1 / (nestedBranchCount n : ℝ) := rfl

@[simp, grind =]
lemma nestedWeights_apply (n : ℕ) (r : Fin (nestedBranchCount n)) :
    nestedWeights n r = 1 / (nestedBranchCount n : ℝ) := rfl

/-- Perturbation parameter $\varepsilon_n = 2^{-n}$ of the nested-window FIT chain. -/
noncomputable def nestedEps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma nestedEps_def (n : ℕ) : nestedEps n = (1 / 2 : ℝ) ^ n := rfl

/-- Rescaled asymptotic profile of the nested-window FIT chain: $2$ on $(-\infty, -1]$, $1 - c$ on
$(-1, 0)$, $0$ at $0$, $-1 - c$ on $(0, 1)$, and $-2$ on $[1, \infty)$. -/
noncomputable def nestedTargetLimit (c : ℝ) : ℝ :=
  if c ≤ -1 then 2
  else if c < 0 then 1 - c
  else if c = 0 then 0
  else if c < 1 then -1 - c
  else -2

lemma nestedTargetLimit_def (c : ℝ) :
    nestedTargetLimit c =
      if c ≤ -1 then 2
      else if c < 0 then 1 - c
      else if c = 0 then 0
      else if c < 1 then -1 - c
      else -2 := rfl

/-- Literal block membership predicate $2 \le q \le L$ and $L 2^{1-q} \le i \le L 2^{2-q}$. -/
def inLiteralNestedBlock (L q i : ℕ) : Prop :=
  2 ≤ q ∧ q ≤ L ∧ (L : ℝ) * (2 : ℝ) ^ (1 - (q : ℤ)) ≤ (i : ℝ) ∧
    (i : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ (2 - (q : ℤ))

lemma inLiteralNestedBlock_def (L q i : ℕ) :
    inLiteralNestedBlock L q i =
      (2 ≤ q ∧ q ≤ L ∧ (L : ℝ) * (2 : ℝ) ^ (1 - (q : ℤ)) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ (2 - (q : ℤ))) := rfl

@[simp, grind =]
lemma inLiteralNestedBlock_iff {L q i : ℕ} :
    inLiteralNestedBlock L q i ↔
      2 ≤ q ∧ q ≤ L ∧ (L : ℝ) * (2 : ℝ) ^ (1 - (q : ℤ)) ≤ (i : ℝ) ∧
        (i : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ (2 - (q : ℤ)) := Iff.rfl

/-- Literal unnormalized step size $\lceil n^{1/q} 2^{1-q} \rceil$ at scale $q$. -/
noncomputable def literalUnnormalizedStep (n q : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (1 / (q : ℝ)) * (2 : ℝ) ^ (1 - (q : ℤ))⌉₊

lemma literalUnnormalizedStep_def (n q : ℕ) :
    literalUnnormalizedStep n q = ⌈(n : ℝ) ^ (1 / (q : ℝ)) * (2 : ℝ) ^ (1 - (q : ℤ))⌉₊ := rfl

/-- Every index $i$ satisfying `inLiteralNestedBlock L q i` is bounded above by $L$. -/
theorem le_of_inLiteralNestedBlock {L q i : ℕ} (h : inLiteralNestedBlock L q i) : i ≤ L := by
  obtain ⟨hq2, -, -, hi⟩ := h
  have hz : (2 - (q : ℤ)) ≤ 0 := by omega
  have hpow : (2 : ℝ) ^ (2 - (q : ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz
  have hiR : (i : ℝ) ≤ (L : ℝ) :=
    hi.trans ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg L)).trans_eq (mul_one _))
  exact Nat.cast_le.mp hiR

/-- Incomplete coverage of `inLiteralNestedBlock`: for every $L \in \mathbb{N}$, the top half-index
$i = 2^L$ lies outside all literal blocks. -/
theorem not_exists_inLiteralNestedBlock_two_pow (L : ℕ) :
    ¬ ∃ q, inLiteralNestedBlock L q (2 ^ L) := by
  rintro ⟨q, hq⟩
  exact (Nat.lt_two_pow_self (n := L)).not_ge (le_of_inLiteralNestedBlock hq)

/-- For $L < 2$, no index $i$ belongs to `inLiteralNestedBlock L q i` for any $q$. -/
theorem not_exists_inLiteralNestedBlock_of_lt_two {L : ℕ} (hL : L < 2) (i : ℕ) :
    ¬ ∃ q, inLiteralNestedBlock L q i := by
  rintro ⟨q, hq2, hqL, -, -⟩
  omega

/-- At $n = 2^{84}$, the nesting depth $L^{(2^{84})} = \lfloor \ln \ln(2^{84}) \rfloor$ equals $4$.
-/
theorem nestedLevel_two_pow_84 : nestedLevel (2 ^ 84) = 4 := by
  have hcast : ((2 ^ 84 : ℕ) : ℝ) = (2 : ℝ) ^ (84 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlog : Real.log ((2 ^ 84 : ℕ) : ℝ) = 84 * Real.log 2 := by
    rw [hcast, Real.log_pow, Nat.cast_ofNat]
  have he4 : Real.exp 4 < 84 * Real.log 2 := by
    have h1 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := (Real.exp_one_pow 4).symm
    have h2 : (Real.exp 1) ^ (4 : ℕ) < (2.7182818286 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
    rw [h1]
    linarith [Real.log_two_gt_d9, show (2.7182818286 : ℝ) ^ (4 : ℕ) < 54.60 by norm_num]
  have he5 : 84 * Real.log 2 < Real.exp 5 := by
    have h1 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := (Real.exp_one_pow 5).symm
    have h2 : (2.7182818283 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
    rw [h1]
    linarith [Real.log_two_lt_d9, show (58.23 : ℝ) < (2.7182818283 : ℝ) ^ (5 : ℕ) by norm_num]
  have hlog_pos : 0 < Real.log ((2 ^ 84 : ℕ) : ℝ) := by rw [hlog]; linarith [Real.exp_pos 4]
  have hlo : (4 : ℝ) < Real.log (Real.log ((2 ^ 84 : ℕ) : ℝ)) :=
    (Real.lt_log_iff_exp_lt hlog_pos).mpr (hlog ▸ he4)
  have hhi : Real.log (Real.log ((2 ^ 84 : ℕ) : ℝ)) < 5 :=
    (Real.log_lt_iff_lt_exp hlog_pos).mpr (hlog ▸ he5)
  rw [nestedLevel_def, Nat.floor_eq_iff (by linarith), Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-- At $L = 4$, index $i = 2$ belongs to the literal block for $q = 2$. -/
theorem inLiteralNestedBlock_four_two_two : inLiteralNestedBlock 4 2 2 := by
  rw [inLiteralNestedBlock_iff]
  norm_num

/-- At $L = 4$, index $i = 2$ also belongs to the literal block for $q = 3$. -/
theorem inLiteralNestedBlock_four_three_two : inLiteralNestedBlock 4 3 2 := by
  rw [inLiteralNestedBlock_iff]
  norm_num

/-- At $n = 2^{84}$ (where $L^{(n)} = 4$), the overlapping blocks $q = 2$ and $q = 3$ at $i = 2$
assign strictly distinct literal step sizes $2^{41} \ne 2^{26}$. -/
theorem literalUnnormalizedStep_conflict_two_pow_84 :
    literalUnnormalizedStep (2 ^ 84) 2 ≠ literalUnnormalizedStep (2 ^ 84) 3 := by
  have hcast84 : ((2 ^ 84 : ℕ) : ℝ) = (2 : ℝ) ^ (84 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; norm_num
  have h2 : literalUnnormalizedStep (2 ^ 84) 2 = 2 ^ 41 := by
    rw [literalUnnormalizedStep_def]
    have hval : ((2 ^ 84 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) * (2 : ℝ) ^ (1 - ((2 : ℕ) : ℤ)) =
        ((2 ^ 41 : ℕ) : ℝ) := by
      rw [hcast84, ← Real.rpow_mul (by norm_num),
        show (84 : ℝ) * (1 / ((2 : ℕ) : ℝ)) = (42 : ℕ) by norm_num, Real.rpow_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    rw [hval, Nat.ceil_natCast]
  have h3 : literalUnnormalizedStep (2 ^ 84) 3 = 2 ^ 26 := by
    rw [literalUnnormalizedStep_def]
    have hval : ((2 ^ 84 : ℕ) : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) * (2 : ℝ) ^ (1 - ((3 : ℕ) : ℤ)) =
        ((2 ^ 26 : ℕ) : ℝ) := by
      rw [hcast84, ← Real.rpow_mul (by norm_num),
        show (84 : ℝ) * (1 / ((3 : ℕ) : ℝ)) = (28 : ℕ) by norm_num, Real.rpow_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    rw [hval, Nat.ceil_natCast]
  rw [h2, h3]
  intro heq
  have hinj := Nat.pow_right_injective (by decide : 2 ≤ 2) heq
  omega

end ScalesAndErrata

/-! ### 2. Repaired dyadic step construction and parameter validity for all $n \ge 8$ -/

section RepairedParameters

/-- Closed-form dyadic step size $m_j^{(n)}$: equal to $1$ for $j \le 2$ (or $j > 2^L$), and equal
to $\lceil n^{1/q} 2^{q - L - 1} \rceil$ on the unique dyadic block $2^{L+1-q} < j \le 2^{L+2-q}$
determined by $r = \lfloor \log_2(j - 1) \rfloor$ and $q = L + 1 - r$. -/
noncomputable def nestedStep (n j : ℕ) : ℕ :=
  if j ≤ 2 ∨ 2 ^ nestedLevel n < j then 1
  else
    ⌈(n : ℝ) ^ (1 / ((nestedLevel n + 1 - Nat.log 2 (j - 1) : ℕ) : ℝ)) *
      ((2 : ℝ) ^ Nat.log 2 (j - 1))⁻¹⌉₊

lemma nestedStep_def (n j : ℕ) :
    nestedStep n j =
      if j ≤ 2 ∨ 2 ^ nestedLevel n < j then 1
      else
        ⌈(n : ℝ) ^ (1 / ((nestedLevel n + 1 - Nat.log 2 (j - 1) : ℕ) : ℝ)) *
          ((2 : ℝ) ^ Nat.log 2 (j - 1))⁻¹⌉₊ := rfl

/-- Explicit dyadic block characterization: for $2 \le q \le L^{(n)}$ and
$2^{L^{(n)} + 1 - q} < j \le 2^{L^{(n)} + 2 - q}$, the step size equals
$\lceil n^{1/q} (2^{L^{(n)} + 1 - q})^{-1} \rceil$. -/
theorem nestedStep_eq_of_mem_dyadicBlock {n q j : ℕ} (hq2 : 2 ≤ q) (hqL : q ≤ nestedLevel n)
    (hlo : 2 ^ (nestedLevel n + 1 - q) < j) (hhi : j ≤ 2 ^ (nestedLevel n + 2 - q)) :
    nestedStep n j = ⌈(n : ℝ) ^ (1 / (q : ℝ)) * ((2 : ℝ) ^ (nestedLevel n + 1 - q))⁻¹⌉₊ := by
  set L := nestedLevel n
  have hpow_ge2 : 2 ≤ 2 ^ (L + 1 - q) :=
    (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hj_gt2 : ¬ j ≤ 2 := by omega
  have hj_le_2L : ¬ 2 ^ L < j := by
    have hle : 2 ^ (L + 2 - q) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlog : Nat.log 2 (j - 1) = L + 1 - q := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
    exact ⟨by omega, by rw [show L + 1 - q + 1 = L + 2 - q by omega]; omega⟩
  rw [nestedStep_def, ite_eq_right (by simp [L, hj_gt2, hj_le_2L]), hlog,
    show L + 1 - (L + 1 - q) = q by omega]

/-- Cumulative step sum $S_i^{(n)} = \sum_{j=1}^i m_j^{(n)}$. -/
noncomputable def nestedCumSum (n i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 i, nestedStep n j

lemma nestedCumSum_def (n i : ℕ) :
    nestedCumSum n i = ∑ j ∈ Finset.Icc 1 i, nestedStep n j := rfl

/-- Symmetric trunk and branch lengths $\ell^{(n)}$ of the nested-window FIT chain:
$\ell_0^{(n)} = 2n$, $\ell_{h + 1 - i}^{(n)} = n - S_i^{(n)}$, and
$\ell_{h + i}^{(n)} = n + S_i^{(n)}$ for $h = 2^{L^{(n)}}$ and $1 \le i \le h$. -/
noncomputable def nestedLengths (n : ℕ) : Fin (nestedBranchCount n + 1) → ℕ :=
  Fin.cases (2 * n) fun r ↦
    if (r : ℕ) < 2 ^ nestedLevel n then n - nestedCumSum n (2 ^ nestedLevel n - (r : ℕ))
    else n + nestedCumSum n ((r : ℕ) - 2 ^ nestedLevel n + 1)

lemma nestedLengths_def (n : ℕ) :
    nestedLengths n = Fin.cases (2 * n) fun r ↦
      if (r : ℕ) < 2 ^ nestedLevel n then n - nestedCumSum n (2 ^ nestedLevel n - (r : ℕ))
      else n + nestedCumSum n ((r : ℕ) - 2 ^ nestedLevel n + 1) := rfl

@[simp, grind =]
lemma nestedLengths_zero (n : ℕ) : nestedLengths n 0 = 2 * n := rfl

/-- Worst-case total-variation distance $\mathrm{d}^{(n)}(t)$ of the nested-window FIT chain. -/
noncomputable def nestedWindowTvDist (n : ℕ) : ℕ → ℝ :=
  fitMaxTvDist (nestedBranchCount n) (nestedLengths n) (nestedWeights n) (nestedEps n)

lemma nestedWindowTvDist_def (n : ℕ) :
    nestedWindowTvDist n =
      fitMaxTvDist (nestedBranchCount n) (nestedLengths n) (nestedWeights n) (nestedEps n) := rfl

private lemma one_le_nestedStep {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ nestedStep n j := by
  rw [nestedStep_def]; split_ifs
  · exact le_rfl
  · have : (0 : ℝ) < (n : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'

private lemma one_le_nestedCumSum {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    1 ≤ nestedCumSum n i := by
  rw [nestedCumSum_def]
  exact (one_le_nestedStep hn 1).trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩))

private lemma strictMono_cumSum_of_pos {f : ℕ → ℕ} (hf : ∀ j ≥ 1, 1 ≤ f j) :
    ∀ ⦃i j : ℕ⦄, i < j → ∑ u ∈ Finset.Icc 1 i, f u < ∑ u ∈ Finset.Icc 1 j, f u := by
  intro i j hij
  have hins : insert j (Finset.Icc 1 i) ⊆ Finset.Icc 1 j :=
    Finset.insert_subset (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (Finset.Icc_subset_Icc_right hij.le)
  have hj_not : j ∉ Finset.Icc 1 i := by simp only [Finset.mem_Icc]; omega
  have hsum_le := Finset.sum_le_sum_of_subset (f := f) hins
  rw [Finset.sum_insert hj_not] at hsum_le
  have := hf j (by omega)
  omega

private lemma isFITParams_symm_of_cumSum_lt {n L : ℕ} {S : ℕ → ℕ}
    (hS_pos : ∀ i ∈ Finset.Icc 1 (2 ^ L), 1 ≤ S i)
    (hS_mono : ∀ ⦃i j : ℕ⦄, i < j → S i < S j)
    (hS_lt : S (2 ^ L) < n) :
    IsFITParams (2 ^ (L + 1))
      (Fin.cases (2 * n) fun r ↦
        if (r : ℕ) < 2 ^ L then n - S (2 ^ L - (r : ℕ)) else n + S ((r : ℕ) - 2 ^ L + 1))
      (fun _ ↦ 1 / ((2 ^ (L + 1) : ℕ) : ℝ)) := by
  set h := 2 ^ L
  have hh_pos : 1 ≤ h := Nat.one_le_pow L 2 (by decide)
  have hk_eq : 2 ^ (L + 1) = 2 * h := by rw [Nat.pow_succ]; ring
  have hn_pos : 1 ≤ n := by have := hS_pos h (Finset.mem_Icc.mpr ⟨hh_pos, le_rfl⟩); omega
  have hS_le_h {i : ℕ} (hi : i ≤ h) : S i < n := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hS_lt
    · exact (hS_mono hlt).trans hS_lt
  rw [isFITParams_iff]
  refine ⟨by rw [hk_eq]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.cases (by simp only [Fin.cases_zero]; omega) fun r ↦ ?_
    simp only [Fin.cases_succ]
    split_ifs with hr
    · have := hS_le_h (show h - (r : ℕ) ≤ h by omega); omega
    · omega
  · intro r
    simp only [Fin.cases_zero, Fin.cases_succ]
    split_ifs with hr
    · omega
    · have hr_lt : (r : ℕ) < 2 * h := hk_eq ▸ r.2
      have := hS_le_h (show (r : ℕ) - h + 1 ≤ h by omega); omega
  · intro r₁ r₂ hr12
    have hlt_val : (r₁ : ℕ) < (r₂ : ℕ) := hr12
    simp only [Fin.cases_succ]
    by_cases h1 : (r₁ : ℕ) < h <;> by_cases h2 : (r₂ : ℕ) < h
    · rw [ite_eq_left h1, ite_eq_left h2]
      have hgt : S (h - (r₂ : ℕ)) < S (h - (r₁ : ℕ)) := hS_mono (by omega)
      have := hS_le_h (show h - (r₁ : ℕ) ≤ h by omega); omega
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hpos1 : 1 ≤ S (h - (r₁ : ℕ)) := hS_pos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have := hS_le_h (show h - (r₁ : ℕ) ≤ h by omega); omega
    · omega
    · rw [ite_eq_right h1, ite_eq_right h2]
      have hlt_S : S ((r₁ : ℕ) - h + 1) < S ((r₂ : ℕ) - h + 1) := hS_mono (by omega)
      omega
  · intro _; positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)

private lemma nestedStep_le_rpow_add_one {n m j : ℕ} (hn : 1 ≤ n) (hmL : m ≤ nestedLevel n)
    (hj : j ≤ 2 ^ m) :
    (nestedStep n j : ℝ) ≤ (n : ℝ) ^ (1 / ((nestedLevel n + 2 - m : ℕ) : ℝ)) + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [nestedStep_def]
  split_ifs with hcond
  · have : (0 : ℝ) ≤ (n : ℝ) ^ (1 / ((nestedLevel n + 2 - m : ℕ) : ℝ)) := by positivity
    push_cast; linarith
  · push Not at hcond
    set L := nestedLevel n
    set r := Nat.log 2 (j - 1)
    have hr_lt_m : r < m := by
      by_contra hge; push Not at hge
      have h1 : 2 ^ r ≤ j - 1 := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
      omega
    have hpm_pos : (0 : ℝ) < ((L + 2 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + 2 - m)
    have hexp_le : 1 / ((L + 1 - r : ℕ) : ℝ) ≤ 1 / ((L + 2 - m : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpm_pos (Nat.cast_le.mpr (by omega))
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    have hinv_le : ((2 : ℝ) ^ r)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hprod_le : (n : ℝ) ^ (1 / ((L + 1 - r : ℕ) : ℝ)) * ((2 : ℝ) ^ r)⁻¹ ≤
        (n : ℝ) ^ (1 / ((L + 2 - m : ℕ) : ℝ)) :=
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (mul_one _) |>.trans hrpow_le
    linarith [Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ (n : ℝ) ^ (1 / ((L + 1 - r : ℕ) : ℝ)) * ((2 : ℝ) ^ r)⁻¹)]

private lemma nestedCumSum_two_pow_le {n m : ℕ} (hn : 1 ≤ n) (hmL : m ≤ nestedLevel n) :
    (nestedCumSum n (2 ^ m) : ℝ) ≤
      (2 : ℝ) ^ m * ((n : ℝ) ^ (1 / ((nestedLevel n + 2 - m : ℕ) : ℝ)) + 1) := by
  rw [nestedCumSum_def, Nat.cast_sum]
  calc ∑ j ∈ Finset.Icc 1 (2 ^ m), (nestedStep n j : ℝ)
      ≤ ∑ _j ∈ Finset.Icc 1 (2 ^ m),
          ((n : ℝ) ^ (1 / ((nestedLevel n + 2 - m : ℕ) : ℝ)) + 1) :=
        Finset.sum_le_sum fun j hj ↦
          nestedStep_le_rpow_add_one hn hmL (Finset.mem_Icc.mp hj).2
    _ = (2 : ℝ) ^ m * ((n : ℝ) ^ (1 / ((nestedLevel n + 2 - m : ℕ) : ℝ)) + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]

private lemma two_pow_nestedLevel_le_log {n : ℕ} (hL : 1 ≤ nestedLevel n) :
    (2 : ℝ) ^ nestedLevel n ≤ Real.log (n : ℝ) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : n ≤ 1 := by exact_mod_cast hle
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [nestedLevel_def] at hL
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    by_contra hlt; push Not at hlt
    have : nestedLevel n = 0 := by rw [nestedLevel_def, Nat.floor_eq_zero]; exact hlt
    omega
  have hL_le : (nestedLevel n : ℝ) ≤ Real.log (Real.log (n : ℝ)) := Nat.floor_le (by linarith)
  have hexp : (nestedLevel n : ℝ) * Real.log 2 ≤ Real.log (Real.log (n : ℝ)) := by
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (nestedLevel n)]
  have hpow_exp : (2 : ℝ) ^ nestedLevel n = Real.exp ((nestedLevel n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow_exp, ← Real.exp_log hlog_pos]
  exact Real.exp_le_exp.mpr hexp

private lemma two_pow_nestedLevel_mul_sqrt_add_one_lt {n : ℕ} (hL : 2 ≤ nestedLevel n) :
    (2 : ℝ) ^ nestedLevel n * ((n : ℝ) ^ (1 / 2 : ℝ) + 1) + 1 < (n : ℝ) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : n ≤ 1 := by exact_mod_cast hle
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [nestedLevel_def] at hL
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hll_ge2 : (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    by_contra hlt; push Not at hlt
    by_cases hnn : 0 ≤ Real.log (Real.log (n : ℝ))
    · have : nestedLevel n < 2 := (Nat.floor_lt hnn).mpr (by exact_mod_cast hlt); omega
    · have : nestedLevel n = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) from (Real.exp_one_pow 2).symm]
    have : (2.7 : ℝ) ^ (2 : ℕ) < (Real.exp 1) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    linarith [show (7 : ℝ) < (2.7 : ℝ) ^ (2 : ℕ) by norm_num]
  have hlog_gt7 : 7 < Real.log (n : ℝ) :=
    hexp2.trans_le ((Real.le_log_iff_exp_le hlog_pos).mp hll_ge2)
  have hn_gt_pow : (5 : ℝ) ^ (4 : ℕ) < (n : ℝ) := by
    have hexp7 : (5 : ℝ) ^ (4 : ℕ) < Real.exp 7 := by
      rw [show Real.exp 7 = (Real.exp 1) ^ (7 : ℕ) from (Real.exp_one_pow 7).symm]
      have : (2.7 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      linarith [show (5 : ℝ) ^ (4 : ℕ) < (2.7 : ℝ) ^ (7 : ℕ) by norm_num]
    exact hexp7.trans ((Real.lt_log_iff_exp_lt (by positivity)).mp hlog_gt7)
  set w : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hw_pos : 0 ≤ w := by positivity
  have hw2_eq : w ^ (2 : ℕ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hw4_eq : w ^ (4 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast w 4, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hw_ge5 : 5 ≤ w := by
    by_contra hlt; push Not at hlt
    have : w ^ (4 : ℕ) < (5 : ℝ) ^ (4 : ℕ) := pow_lt_pow_left₀ hlt hw_pos (by decide)
    linarith
  have hpowL : (2 : ℝ) ^ nestedLevel n ≤ 4 * w := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 1 / 4)
    exact (two_pow_nestedLevel_le_log (by omega)).trans (by dsimp [w]; linarith)
  have hprod : (2 : ℝ) ^ nestedLevel n * ((n : ℝ) ^ (1 / 2 : ℝ) + 1) ≤ 4 * w ^ 3 + 4 * w := by
    have h1 := mul_le_mul_of_nonneg_right hpowL (by positivity : 0 ≤ w ^ 2 + 1)
    rw [hw2_eq] at h1
    linarith [show 4 * w * ((n : ℝ) ^ (1 / 2 : ℝ) + 1) = 4 * w ^ 3 + 4 * w by
      rw [← hw2_eq]; ring]
  have hid : w ^ 4 - (4 * w ^ 3 + 4 * w + 1) =
      (w - 5) * (w ^ 3 + w ^ 2 + 5 * w + 21) + 104 := by ring
  have hnn : 0 ≤ (w - 5) * (w ^ 3 + w ^ 2 + 5 * w + 21) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private lemma nestedCumSum_two_pow_lt {n : ℕ} (hn : 8 ≤ n) :
    nestedCumSum n (2 ^ nestedLevel n) < n := by
  by_cases hL0 : nestedLevel n = 0
  · rw [hL0, pow_zero, nestedCumSum_def, Finset.Icc_self, Finset.sum_singleton, nestedStep_def,
      ite_eq_left (Or.inl (by decide))]
    omega
  · by_cases hL1 : nestedLevel n = 1
    · rw [hL1, pow_one, nestedCumSum_def,
        show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
        nestedStep_def, ite_eq_left (Or.inl (by decide)),
        nestedStep_def, ite_eq_left (Or.inl (by decide))]
      omega
    · have hL2 : 2 ≤ nestedLevel n := by omega
      have hbd := nestedCumSum_two_pow_le (by omega : 1 ≤ n) (le_rfl : nestedLevel n ≤ _)
      rw [show nestedLevel n + 2 - nestedLevel n = 2 by omega, Nat.cast_ofNat] at hbd
      have hlt := two_pow_nestedLevel_mul_sqrt_add_one_lt hL2
      exact Nat.cast_lt.mp (hbd.trans_lt (by linarith))

/-- For every $n \ge 8$, the repaired dyadic parameters
$(k^{(n)}, \ell^{(n)}, \rho^{(n)})$ form a valid strict FIT tuple in $\mathcal{P}$. -/
theorem isFITParams_nested {n : ℕ} (hn : 8 ≤ n) :
    IsFITParams (nestedBranchCount n) (nestedLengths n) (nestedWeights n) :=
  isFITParams_symm_of_cumSum_lt
    (fun _ hi ↦ one_le_nestedCumSum (by omega) (Finset.mem_Icc.mp hi).1)
    (fun _ _ hij ↦ strictMono_cumSum_of_pos (fun u _ ↦ one_le_nestedStep (by omega) u) hij)
    (nestedCumSum_two_pow_lt hn)

end RepairedParameters

/-! ### 3. Disproof of the unnormalized dyadic step size -/

section UnnormalizedDisproof

/-- Unnormalized dyadic step size assigning $\lceil n^{1/q} 2^{1-q} \rceil$ on the dyadic block
$(2^{L+1-q}, 2^{L+2-q}]$. -/
noncomputable def unnormalizedDyadicStep (n j : ℕ) : ℕ :=
  if j ≤ 2 ∨ 2 ^ nestedLevel n < j then 1
  else
    ⌈(n : ℝ) ^ (1 / ((nestedLevel n + 1 - Nat.log 2 (j - 1) : ℕ) : ℝ)) *
      ((2 : ℝ) ^ (nestedLevel n - Nat.log 2 (j - 1)))⁻¹⌉₊

lemma unnormalizedDyadicStep_def (n j : ℕ) :
    unnormalizedDyadicStep n j =
      if j ≤ 2 ∨ 2 ^ nestedLevel n < j then 1
      else
        ⌈(n : ℝ) ^ (1 / ((nestedLevel n + 1 - Nat.log 2 (j - 1) : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (nestedLevel n - Nat.log 2 (j - 1)))⁻¹⌉₊ := rfl

/-- Cumulative sum of `unnormalizedDyadicStep`. -/
noncomputable def unnormalizedCumSum (n i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 i, unnormalizedDyadicStep n j

lemma unnormalizedCumSum_def (n i : ℕ) :
    unnormalizedCumSum n i = ∑ j ∈ Finset.Icc 1 i, unnormalizedDyadicStep n j := rfl

/-- Symmetric branch lengths associated with `unnormalizedCumSum`. -/
noncomputable def unnormalizedLengths (n : ℕ) : Fin (nestedBranchCount n + 1) → ℕ :=
  Fin.cases (2 * n) fun r ↦
    if (r : ℕ) < 2 ^ nestedLevel n then n - unnormalizedCumSum n (2 ^ nestedLevel n - (r : ℕ))
    else n + unnormalizedCumSum n ((r : ℕ) - 2 ^ nestedLevel n + 1)

lemma unnormalizedLengths_def (n : ℕ) :
    unnormalizedLengths n = Fin.cases (2 * n) fun r ↦
      if (r : ℕ) < 2 ^ nestedLevel n then n - unnormalizedCumSum n (2 ^ nestedLevel n - (r : ℕ))
      else n + unnormalizedCumSum n ((r : ℕ) - 2 ^ nestedLevel n + 1) := rfl

/-- Worst-case total-variation distance of the FIT chain built from `unnormalizedLengths`. -/
noncomputable def unnormalizedWindowTvDist (n : ℕ) : ℕ → ℝ :=
  fitMaxTvDist (nestedBranchCount n) (unnormalizedLengths n) (nestedWeights n) (nestedEps n)

lemma unnormalizedWindowTvDist_def (n : ℕ) :
    unnormalizedWindowTvDist n =
      fitMaxTvDist (nestedBranchCount n) (unnormalizedLengths n) (nestedWeights n)
        (nestedEps n) := rfl

private lemma card_filter_symm_lengths {n t : ℕ} {S : ℕ → ℕ}
    (hS_le : ∀ i ∈ Finset.Icc 1 (2 ^ nestedLevel n), S i ≤ n) :
    (Finset.univ.filter (fun r : Fin (nestedBranchCount n) ↦
      2 * n + (if (r : ℕ) < 2 ^ nestedLevel n then n - S (2 ^ nestedLevel n - (r : ℕ))
        else n + S ((r : ℕ) - 2 ^ nestedLevel n + 1)) ≤ t)).card =
      (Finset.Icc 1 (2 ^ nestedLevel n) |>.filter (fun i ↦ 3 * n - S i ≤ t)).card +
      (Finset.Icc 1 (2 ^ nestedLevel n) |>.filter (fun i ↦ 3 * n + S i ≤ t)).card := by
  set H := 2 ^ nestedLevel n
  have hk : nestedBranchCount n = 2 * H := by rw [nestedBranchCount_def, Nat.pow_succ]; ring
  let S_neg := Finset.univ.filter (fun r : Fin (nestedBranchCount n) ↦
    (r : ℕ) < H ∧ 2 * n + (n - S (H - (r : ℕ))) ≤ t)
  let S_pos := Finset.univ.filter (fun r : Fin (nestedBranchCount n) ↦
    ¬ (r : ℕ) < H ∧ 2 * n + (n + S ((r : ℕ) - H + 1)) ≤ t)
  have hunion : Finset.univ.filter (fun r : Fin (nestedBranchCount n) ↦
      2 * n + (if (r : ℕ) < H then n - S (H - (r : ℕ))
        else n + S ((r : ℕ) - H + 1)) ≤ t) = S_neg ∪ S_pos := by
    ext r
    simp only [S_neg, S_pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hr <;> tauto
  have hdisj : Disjoint S_neg S_pos := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun r _ ↦ H - (r : ℕ)) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrH, hrt⟩ := (Finset.mem_filter.mp hr).2
      have hSi := hS_le (H - (r : ℕ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have := (Finset.mem_filter.mp hr₁).2.1; have := (Finset.mem_filter.mp hr₂).2.1
      ext; omega
    · intro i hi
      obtain ⟨hi_mem, hit⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hiH⟩ := Finset.mem_Icc.mp hi_mem
      have hSi := hS_le i hi_mem
      have hidx : H - (H - i) = i := by omega
      refine ⟨⟨H - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hidx⟩
      dsimp only
      rw [hidx]
      exact ⟨by omega, by omega⟩
  · refine Finset.card_bij (fun r _ ↦ (r : ℕ) - H + 1) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrH, hrt⟩ := (Finset.mem_filter.mp hr).2
      have hr_lt : (r : ℕ) < 2 * H := hk ▸ r.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have := (Finset.mem_filter.mp hr₁).2.1; have := (Finset.mem_filter.mp hr₂).2.1
      ext; omega
    · intro i hi
      obtain ⟨hi_mem, hit⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hiH⟩ := Finset.mem_Icc.mp hi_mem
      have hidx : H + i - 1 - H + 1 = i := by omega
      refine ⟨⟨H + i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hidx⟩
      dsimp only
      rw [hidx]
      exact ⟨by omega, by omega⟩

private lemma nestedEps_mem_Ioo {n : ℕ} (hn : 8 ≤ n) :
    nestedEps n ∈ Set.Ioo (0 : ℝ) (1 / (8 * ((2 * n : ℕ) : ℝ) + 8)) := by
  have hnat : 16 * n + 8 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hpow : 16 ≤ 2 ^ m :=
          (show 16 ≤ 2 ^ 8 by decide).trans (Nat.pow_le_pow_right (by decide) hm)
        rw [Nat.pow_succ]; omega
  rw [nestedEps_def, one_div_pow, Nat.cast_mul, Nat.cast_ofNat,
    show 8 * (2 * (n : ℝ)) + 8 = 16 * (n : ℝ) + 8 by ring]
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hnat)⟩

private lemma tendsto_nested_error (q : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ q * ((32 * (n : ℝ) + 8) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have hlin : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ q *
      (32 * ((n : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ n) + 8 * ((n : ℝ) ^ (0 : ℕ) / (2 : ℝ) ^ n)))
      atTop (𝓝 0) := by
    simpa using ((h1.const_mul 32).add (h0.const_mul 8)).const_mul ((2 : ℝ) ^ q)
  exact hlin.congr fun n ↦ by rw [one_div_pow]; ring

private lemma unnormalizedCumSum_two_pow_lt {n : ℕ} (hL : 3 ≤ nestedLevel n) :
    unnormalizedCumSum n (2 ^ nestedLevel n) < n := by
  have hn1 : 1 ≤ n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp [nestedLevel_def] at hL
  have hstep_le {j : ℕ} (hj : j ≤ 2 ^ nestedLevel n) :
      (unnormalizedDyadicStep n j : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + 1 := by
    rw [unnormalizedDyadicStep_def]
    split_ifs with hc
    · have : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
      push_cast; linarith
    · push Not at hc
      set L := nestedLevel n
      set r := Nat.log 2 (j - 1)
      have hr_lt : r < L := by
        by_contra hge; push Not at hge
        have h1 : 2 ^ r ≤ j - 1 := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ L ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
        omega
      have hexp : 1 / ((L + 1 - r : ℕ) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ L + 1 - r by omega))
      have hrpow := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) hexp
      have hinv : ((2 : ℝ) ^ (L - r))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hprod : (n : ℝ) ^ (1 / ((L + 1 - r : ℕ) : ℝ)) * ((2 : ℝ) ^ (L - r))⁻¹ ≤
          (n : ℝ) ^ (1 / 2 : ℝ) :=
        (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (mul_one _) |>.trans hrpow
      linarith [Nat.ceil_lt_add_one (by positivity :
        (0 : ℝ) ≤ (n : ℝ) ^ (1 / ((L + 1 - r : ℕ) : ℝ)) * ((2 : ℝ) ^ (L - r))⁻¹)]
  have hsum_le : (unnormalizedCumSum n (2 ^ nestedLevel n) : ℝ) ≤
      (2 : ℝ) ^ nestedLevel n * ((n : ℝ) ^ (1 / 2 : ℝ) + 1) := by
    rw [unnormalizedCumSum_def, Nat.cast_sum]
    calc ∑ j ∈ Finset.Icc 1 (2 ^ nestedLevel n), (unnormalizedDyadicStep n j : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 (2 ^ nestedLevel n), ((n : ℝ) ^ (1 / 2 : ℝ) + 1) :=
          Finset.sum_le_sum fun j hj ↦ hstep_le (Finset.mem_Icc.mp hj).2
      _ = (2 : ℝ) ^ nestedLevel n * ((n : ℝ) ^ (1 / 2 : ℝ) + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
  have hlt := two_pow_nestedLevel_mul_sqrt_add_one_lt (by omega : 2 ≤ nestedLevel n)
  exact Nat.cast_lt.mp (hsum_le.trans_lt (by linarith))

/-- On the repaired dyadic blocks, the unnormalized step size $\lceil n^{1/q} 2^{1-q} \rceil$ fails
to realize `nestedTargetLimit (1/2) = -3/2` at $q = 2$, $c = 1/2$ (remaining bounded below by $-1$
asymptotically). -/
theorem not_tendsto_unnormalizedWindowTvDist_two_half :
    ¬ Tendsto (fun n : ℕ ↦
        (2 : ℝ) ^ 2 *
          (unnormalizedWindowTvDist n
            ⌊3 * (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ))⌋₊ - 1 / 2))
      atTop (𝓝 (nestedTargetLimit (1 / 2))) := by
  intro htend
  let tSeq : ℕ → ℕ := fun n ↦ ⌊3 * (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ))⌋₊
  let FSeq : ℕ → ℝ := fun n ↦
    fitTargetProfile (nestedBranchCount n) (unnormalizedLengths n) (nestedWeights n) (tSeq n : ℝ)
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_L3 : ∀ᶠ n : ℕ in atTop, 3 ≤ nestedLevel n := by
    filter_upwards [hll.eventually_ge_atTop 3] with n hn; exact Nat.le_floor hn
  have hpos_step {n : ℕ} (hn : 1 ≤ n) (u : ℕ) : 1 ≤ unnormalizedDyadicStep n u := by
    rw [unnormalizedDyadicStep_def]; split_ifs
    · exact le_rfl
    · have : (0 : ℝ) < (n : ℝ) := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hP_ev {n : ℕ} (hn8 : 8 ≤ n) (hL3 : 3 ≤ nestedLevel n) :
      IsFITParams (nestedBranchCount n) (unnormalizedLengths n) (nestedWeights n) :=
    isFITParams_symm_of_cumSum_lt
      (fun i hi ↦ (hpos_step (by omega) 1).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hi).1⟩)))
      (fun _ _ hij ↦ strictMono_cumSum_of_pos (fun u _ ↦ hpos_step (by omega) u) hij)
      (unnormalizedCumSum_two_pow_lt hL3)
  have hdiff : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ 2 * (unnormalizedWindowTvDist n (tSeq n) - 1 / 2) -
        (2 : ℝ) ^ 2 * (FSeq n - 1 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_nested_error 2)
    filter_upwards [eventually_ge_atTop 8, hev_L3] with n hn8 hL3
    have hbd := abs_fitMaxTvDist_sub_fitTargetProfile_le_linear
      (hP_ev hn8 hL3).isWeakFITParams (nestedEps_mem_Ioo hn8) (tSeq n)
    rw [show (2 : ℝ) ^ 2 * (unnormalizedWindowTvDist n (tSeq n) - 1 / 2) -
        (2 : ℝ) ^ 2 * (FSeq n - 1 / 2) =
        (2 : ℝ) ^ 2 * (unnormalizedWindowTvDist n (tSeq n) - FSeq n) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [unnormalizedWindowTvDist_def, FSeq, unnormalizedLengths_def, Fin.cases_zero,
      Nat.cast_mul, Nat.cast_ofNat, nestedEps_def,
      show 16 * (2 * (n : ℝ)) + 8 = 32 * (n : ℝ) + 8 by ring] using hbd
  have hF_tend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ 2 * (FSeq n - 1 / 2))
      atTop (𝓝 (nestedTargetLimit (1 / 2))) := by
    have hsub := htend.sub hdiff
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by dsimp [tSeq]; ring
  have hge_neg_one : ∀ᶠ n : ℕ in atTop, (-1 : ℝ) ≤ (2 : ℝ) ^ 2 * (FSeq n - 1 / 2) := by
    filter_upwards [eventually_ge_atTop 8, hev_L3] with n hn8 hL3
    set L := nestedLevel n
    have ht_eq : tSeq n = 3 * n + ⌊(1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ))⌋₊ := by
      dsimp only [tSeq]
      rw [show (3 * (n : ℝ)) = ((3 * n : ℕ) : ℝ) by push_cast; ring, add_comm ((3 * n : ℕ) : ℝ),
        Nat.floor_add_natCast (by positivity), add_comm]
    let j₀ := 2 ^ (L - 1) + 1
    have hfirst_gt : ⌊(1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ))⌋₊ < unnormalizedCumSum n j₀ := by
      have hj₀_gt2 : ¬ j₀ ≤ 2 := by
        have := (show 4 ≤ 2 ^ 2 by decide).trans
          (Nat.pow_le_pow_right (by decide) (show 2 ≤ L - 1 by omega)); omega
      have hj₀_le : ¬ 2 ^ L < j₀ := by
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]
          ring
        omega
      have hlog_j₀ : Nat.log 2 (j₀ - 1) = L - 1 := by
        dsimp only [j₀]; rw [Nat.add_sub_cancel, Nat.log_pow (by decide)]
      have hstep_j₀ : unnormalizedDyadicStep n j₀ =
          ⌈(n : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) ^ 1)⁻¹⌉₊ := by
        rw [unnormalizedDyadicStep_def, ite_eq_right (by simp [L, hj₀_gt2, hj₀_le]), hlog_j₀,
          show L + 1 - (L - 1) = 2 by omega, show L - (L - 1) = 1 by omega, Nat.cast_ofNat]
      have hstep1 : unnormalizedDyadicStep n 1 = 1 := by
        rw [unnormalizedDyadicStep_def, ite_eq_left (Or.inl (by decide))]
      have hpair : ({1, j₀} : Finset ℕ) ⊆ Finset.Icc 1 j₀ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hsum_ge : 1 + ⌈(n : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) ^ 1)⁻¹⌉₊ ≤
          unnormalizedCumSum n j₀ := by
        have hle := Finset.sum_le_sum_of_subset (f := unnormalizedDyadicStep n) hpair
        rwa [Finset.sum_pair (by omega : 1 ≠ j₀), hstep1, hstep_j₀, ← unnormalizedCumSum_def] at hle
      have hfl_le_ceil : ⌊(1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ))⌋₊ ≤
          ⌈(n : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) ^ 1)⁻¹⌉₊ := by
        have h1 := Nat.floor_le
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ)))
        have h2 := Nat.le_ceil ((n : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) ^ 1)⁻¹)
        have heq : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (2 : ℝ)) =
            (n : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) ^ 1)⁻¹ := by rw [pow_one]; ring
        exact Nat.cast_le.mp ((h1.trans_eq heq).trans h2)
      omega
    have hpos_card : (Finset.Icc 1 (2 ^ L) |>.filter
        (fun i ↦ 3 * n + unnormalizedCumSum n i ≤ tSeq n)).card ≤ 2 ^ (L - 1) := by
      have hsub : (Finset.Icc 1 (2 ^ L) |>.filter
          (fun i ↦ 3 * n + unnormalizedCumSum n i ≤ tSeq n)) ⊆ Finset.Icc 1 (2 ^ (L - 1)) := by
        intro i hi
        obtain ⟨hi_mem, hit⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_mem).1, ?_⟩
        by_contra hgt; push Not at hgt
        have := Finset.sum_le_sum_of_subset (f := unnormalizedDyadicStep n)
          (Finset.Icc_subset_Icc_right (a := 1) (show j₀ ≤ i by omega))
        rw [← unnormalizedCumSum_def, ← unnormalizedCumSum_def] at this
        rw [ht_eq] at hit; omega
      exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
    have hneg_card : (Finset.Icc 1 (2 ^ L) |>.filter
        (fun i ↦ 3 * n - unnormalizedCumSum n i ≤ tSeq n)).card ≤ 2 ^ L :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
    have hS_le : ∀ i ∈ Finset.Icc 1 (2 ^ L), unnormalizedCumSum n i ≤ n := fun i hi ↦
      ((Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2)).trans_lt
        (unnormalizedCumSum_two_pow_lt hL3)).le
    have hG_le : fitHitCDF (nestedBranchCount n) (unnormalizedLengths n) (nestedWeights n)
        (tSeq n : ℝ) ≤ 3 / 4 := by
      rw [fitHitCDF_nat_eq_sum_filter]
      simp only [nestedWeights_apply, Finset.sum_const, nsmul_eq_mul]
      set hitSet := Finset.univ.filter (fun r : Fin (nestedBranchCount n) ↦
        unnormalizedLengths n 0 + unnormalizedLengths n r.succ ≤ tSeq n)
      have hcard_eq : hitSet.card =
          (Finset.Icc 1 (2 ^ L) |>.filter (fun i ↦ 3 * n - unnormalizedCumSum n i ≤ tSeq n)).card +
          (Finset.Icc 1 (2 ^ L) |>.filter
            (fun i ↦ 3 * n + unnormalizedCumSum n i ≤ tSeq n)).card := by
        simp only [hitSet, unnormalizedLengths_def, Fin.cases_zero, Fin.cases_succ]
        exact card_filter_symm_lengths hS_le
      have hcard_tot : hitSet.card ≤ 2 ^ L + 2 ^ (L - 1) :=
        hcard_eq ▸ Nat.add_le_add hneg_card hpos_card
      have hpow_rel : (nestedBranchCount n : ℝ) = 4 * (2 : ℝ) ^ (L - 1) := by
        rw [nestedBranchCount_def, Nat.cast_pow, Nat.cast_ofNat,
          show nestedLevel n + 1 = (L - 1) + 2 by omega, pow_add]; ring
      have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]
        ring
      have hnum_rel : ((2 ^ L + 2 ^ (L - 1) : ℕ) : ℝ) = 3 * (2 : ℝ) ^ (L - 1) := by
        rw [h2L]; push_cast; ring
      have : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
      calc (hitSet.card : ℝ) * (1 / (nestedBranchCount n : ℝ))
          ≤ ((2 ^ L + 2 ^ (L - 1) : ℕ) : ℝ) * (1 / (nestedBranchCount n : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_tot) (by positivity)
        _ = (3 * (2 : ℝ) ^ (L - 1)) * (1 / (4 * (2 : ℝ) ^ (L - 1))) := by rw [hnum_rel, hpow_rel]
        _ = 3 / 4 := by field_simp
    dsimp only [FSeq]; rw [fitTargetProfile_def]; linarith
  have hlim_ge : (-1 : ℝ) ≤ nestedTargetLimit (1 / 2) := ge_of_tendsto hF_tend hge_neg_one
  rw [nestedTargetLimit_def] at hlim_ge; norm_num at hlim_ge

end UnnormalizedDisproof

/-! ### 4. Proof of the nested-window scaling limit across all regimes -/

section NestedWindowLimit

private lemma tendsto_rpow_neg_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact (Real.rpow_neg (Nat.cast_nonneg n) δ).symm

private lemma tendsto_nestedCumSum_block_div {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦
      (nestedCumSum n (2 ^ (nestedLevel n + 1 - q)) : ℝ) / (n : ℝ) ^ (1 / (q : ℝ)))
      atTop (𝓝 0) := by
  have hexp_diff_pos : 0 < 1 / (q : ℝ) - 1 / ((q + 1 : ℕ) : ℝ) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by exact_mod_cast (by omega : 0 < q))
      (by exact_mod_cast (Nat.lt_succ_self q)))
  set δ : ℝ := (1 / (q : ℝ) - 1 / ((q + 1 : ℕ) : ℝ)) / 2
  have hδ_pos : 0 < δ := half_pos hexp_diff_pos
  have hmaj : Tendsto (fun n : ℕ ↦ (2 / δ) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ_pos).const_mul (2 / δ)
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop 2,
      hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ)] with n hn2 hLq
  have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set m := nestedLevel n + 1 - q
  have hmL : m ≤ nestedLevel n := by omega
  have hcum := nestedCumSum_two_pow_le (by omega) hmL
  rw [show nestedLevel n + 2 - m = q + 1 by omega] at hcum
  have hpow_log : (2 : ℝ) ^ m ≤ (n : ℝ) ^ δ / δ :=
    (pow_le_pow_right₀ (by norm_num) hmL).trans
      ((two_pow_nestedLevel_le_log (by omega)).trans (Real.log_le_rpow_div hn_pos.le hδ_pos))
  have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hnum_le : (nestedCumSum n (2 ^ m) : ℝ) ≤
      (2 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) := by
    have h1 := mul_le_mul hpow_log (show (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) + 1 ≤
      2 * (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) by linarith) (by positivity) (by positivity)
    linarith [show ((n : ℝ) ^ δ / δ) * (2 * (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) =
      (2 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) by ring]
  calc (nestedCumSum n (2 ^ m) : ℝ) / (n : ℝ) ^ (1 / (q : ℝ))
      ≤ ((2 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))) /
          (n : ℝ) ^ (1 / (q : ℝ)) := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = (2 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) /
          (n : ℝ) ^ (1 / (q : ℝ))) := by ring
    _ = (2 / δ) * (n : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
        congr 2; dsimp [δ]; ring

private lemma nestedCumSum_add_eq_on_block {n q : ℕ} (hq2 : 2 ≤ q) (hqL : q ≤ nestedLevel n) :
    ∀ {u : ℕ}, u ≤ 2 ^ (nestedLevel n + 1 - q) →
      nestedCumSum n (2 ^ (nestedLevel n + 1 - q) + u) =
        nestedCumSum n (2 ^ (nestedLevel n + 1 - q)) +
          u * ⌈(n : ℝ) ^ (1 / (q : ℝ)) * ((2 : ℝ) ^ (nestedLevel n + 1 - q))⁻¹⌉₊
  | 0, _ => by simp
  | u + 1, hu => by
      set B := 2 ^ (nestedLevel n + 1 - q)
      have ih := nestedCumSum_add_eq_on_block hq2 hqL (Nat.le_of_succ_le hu)
      have hsplit : Finset.Icc 1 (B + (u + 1)) =
          insert (B + (u + 1)) (Finset.Icc 1 (B + u)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : B + (u + 1) ∉ Finset.Icc 1 (B + u) := by simp only [Finset.mem_Icc]; omega
      have hhi : B + (u + 1) ≤ 2 ^ (nestedLevel n + 2 - q) := by
        have : 2 ^ (nestedLevel n + 2 - q) = 2 * B := by
          rw [show nestedLevel n + 2 - q = (nestedLevel n + 1 - q) + 1 by omega, Nat.pow_succ]; ring
        omega
      rw [nestedCumSum_def, hsplit, Finset.sum_insert hnot, ← nestedCumSum_def, ih,
        nestedStep_eq_of_mem_dyadicBlock hq2 hqL (by omega) hhi]
      ring

private lemma card_filter_le_of_monotone_lb {S : ℕ → ℕ} (hmono : Monotone S) {h k : ℕ} {T : ℝ}
    (hkh : k ≤ h) (hk : k = 0 ∨ (S k : ℝ) ≤ T) :
    k ≤ ((Finset.Icc 1 h).filter (fun i ↦ (S i : ℝ) ≤ T)).card := by
  rcases hk with rfl | hSk
  · exact Nat.zero_le _
  · have hsub : Finset.Icc 1 k ⊆ (Finset.Icc 1 h).filter (fun i ↦ (S i : ℝ) ≤ T) := by
      intro i hi
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hik.trans hkh⟩,
        (Nat.cast_le.mpr (hmono hik)).trans hSk⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub

private lemma card_filter_le_of_monotone_ub {S : ℕ → ℕ} (hmono : Monotone S) {h k : ℕ} {T : ℝ}
    (hk : h ≤ k ∨ T < (S (k + 1) : ℝ)) :
    ((Finset.Icc 1 h).filter (fun i ↦ (S i : ℝ) ≤ T)).card ≤ k := by
  rcases hk with hhk | hgt
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((by simp [Nat.card_Icc] : (Finset.Icc 1 h).card = h).trans_le hhk)
  · have hsub : (Finset.Icc 1 h).filter (fun i ↦ (S i : ℝ) ≤ T) ⊆ Finset.Icc 1 k := by
      intro i hi
      obtain ⟨hi_mem, hiT⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_mem).1, ?_⟩
      by_contra hlt; push Not at hlt
      exact hgt.not_ge (hiT.trans' (Nat.cast_le.mpr (hmono (Nat.succ_le_of_lt hlt))))
    exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])

private lemma tendsto_card_nestedCumSum_le_div {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 (2 ^ nestedLevel n) |>.filter
        (fun i ↦ (nestedCumSum n i : ℝ) ≤ d * (n : ℝ) ^ (1 / (q : ℝ)))).card : ℝ) /
        ((2 : ℝ) ^ (nestedLevel n + 1 - q)))
      atTop (𝓝 (1 + min d 1)) := by
  let cSeq : ℕ → ℕ := fun n ↦
    ((Finset.Icc 1 (2 ^ nestedLevel n)).filter
      (fun i ↦ (nestedCumSum n i : ℝ) ≤ d * (n : ℝ) ^ (1 / (q : ℝ)))).card
  change Tendsto (fun n : ℕ ↦ (cSeq n : ℝ) / (2 : ℝ) ^ (nestedLevel n + 1 - q))
    atTop (𝓝 (1 + min d 1))
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hB_atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (nestedLevel n + 1 - q)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    let K := max ⌈M⌉₊ 1 + q
    filter_upwards [hll.eventually_ge_atTop (K : ℝ)] with n hn
    have hLK : K ≤ nestedLevel n := Nat.le_floor hn
    have hpow_ge : ⌈M⌉₊ ≤ 2 ^ (nestedLevel n + 1 - q) :=
      (Nat.lt_two_pow_self (n := ⌈M⌉₊)).le.trans
        (Nat.pow_le_pow_right (by decide) (by dsimp [K] at hLK; omega))
    exact (Nat.le_ceil M).trans (by exact_mod_cast hpow_ge)
  have hSB_div := tendsto_nestedCumSum_block_div hq
  have hB_rpow : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (nestedLevel n + 1 - q) / (n : ℝ) ^ (1 / (q : ℝ))) atTop (𝓝 0) := by
    set δ : ℝ := (1 / (q : ℝ)) / 2
    have hδ_pos : 0 < δ := half_pos (by positivity)
    have hmaj : Tendsto (fun n : ℕ ↦ (1 / δ) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hδ_pos).const_mul (1 / δ)
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop 2, hll.eventually_ge_atTop (q : ℝ)] with n hn2 hLq
    have hL : q ≤ nestedLevel n := Nat.le_floor hLq
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : (2 : ℝ) ^ (nestedLevel n + 1 - q) ≤ (n : ℝ) ^ δ / δ :=
      (pow_le_pow_right₀ (by norm_num) (show nestedLevel n + 1 - q ≤ nestedLevel n by omega)).trans
        ((two_pow_nestedLevel_le_log (by omega)).trans (Real.log_le_rpow_div hn_pos.le hδ_pos))
    calc (2 : ℝ) ^ (nestedLevel n + 1 - q) / (n : ℝ) ^ (1 / (q : ℝ))
        ≤ ((n : ℝ) ^ δ / δ) / (n : ℝ) ^ (1 / (q : ℝ)) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ = (1 / δ) * ((n : ℝ) ^ δ / (n : ℝ) ^ (1 / (q : ℝ))) := by ring
      _ = (1 / δ) * (n : ℝ) ^ (-δ) := by
          rw [← Real.rpow_sub hn_pos]; congr 2; dsimp [δ]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmono_S (n : ℕ) : Monotone (nestedCumSum n) := fun i j hij ↦
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hij)
  have hlo_ev : ∀ᶠ n : ℕ in atTop,
      (1 + min d 1) - ε < (cSeq n : ℝ) / (2 : ℝ) ^ (nestedLevel n + 1 - q) := by
    by_cases hsmall : min d 1 ≤ ε / 2
    · filter_upwards [eventually_ge_atTop 2, hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ),
        hSB_div.eventually (gt_mem_nhds hd)] with n hn2 hLq hSB_lt
      have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
      set B := 2 ^ (nestedLevel n + 1 - q)
      have hBh : B ≤ 2 ^ nestedLevel n := Nat.pow_le_pow_right (by decide) (by omega)
      have hSB_le : (nestedCumSum n B : ℝ) ≤ d * (n : ℝ) ^ (1 / (q : ℝ)) :=
        ((div_lt_iff₀ (by positivity)).mp hSB_lt).le
      have hcard : B ≤ cSeq n := card_filter_le_of_monotone_lb (hmono_S n) hBh (Or.inr hSB_le)
      have hB_cast : (B : ℝ) = (2 : ℝ) ^ (nestedLevel n + 1 - q) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      have h1_le : 1 ≤ (cSeq n : ℝ) / (2 : ℝ) ^ (nestedLevel n + 1 - q) := by
        rw [← hB_cast, le_div_iff₀ (by positivity), one_mul]; exact Nat.cast_le.mpr hcard
      linarith
    · push Not at hsmall
      set δ' := min d 1 - ε / 2
      have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
      have hδ'_lt_d : δ' < d := by dsimp [δ']; linarith [min_le_left d 1]
      have hδ'_lt_1 : δ' < 1 := by dsimp [δ']; linarith [min_le_right d 1]
      have hsum_zero : Tendsto (fun n : ℕ ↦
          (nestedCumSum n (2 ^ (nestedLevel n + 1 - q)) : ℝ) / (n : ℝ) ^ (1 / (q : ℝ)) +
            δ' * ((2 : ℝ) ^ (nestedLevel n + 1 - q) / (n : ℝ) ^ (1 / (q : ℝ))))
          atTop (𝓝 0) := by
        simpa using hSB_div.add (hB_rpow.const_mul δ')
      filter_upwards [eventually_ge_atTop 2, hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ),
        hB_atTop.eventually_gt_atTop (2 / ε),
        hsum_zero.eventually (gt_mem_nhds (sub_pos.mpr hδ'_lt_d))] with n hn2 hLq hB_big hrem
      have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
      set B := 2 ^ (nestedLevel n + 1 - q)
      set BR : ℝ := (2 : ℝ) ^ (nestedLevel n + 1 - q)
      have hBR_pos : 0 < BR := by positivity
      have hB_cast : (B : ℝ) = BR := by rw [Nat.cast_pow, Nat.cast_ofNat]
      let u := ⌊δ' * BR⌋₊
      have hu_le_B : u ≤ B := Nat.floor_le_of_le (by rw [hB_cast]; nlinarith)
      have hBu_le_h : B + u ≤ 2 ^ nestedLevel n := by
        have h2B : 2 * B ≤ 2 ^ nestedLevel n := by
          have : 2 * B = 2 ^ (nestedLevel n + 2 - q) := by
            rw [show nestedLevel n + 2 - q = (nestedLevel n + 1 - q) + 1 by omega, Nat.pow_succ]
            ring
          exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hSBu_le : (nestedCumSum n (B + u) : ℝ) ≤ d * (n : ℝ) ^ (1 / (q : ℝ)) := by
        rw [nestedCumSum_add_eq_on_block hq (by omega) hu_le_B, Nat.cast_add, Nat.cast_mul]
        have huR : (u : ℝ) ≤ δ' * BR := Nat.floor_le (by positivity)
        have hmq : (⌈(n : ℝ) ^ (1 / (q : ℝ)) * BR⁻¹⌉₊ : ℝ) ≤
            (n : ℝ) ^ (1 / (q : ℝ)) / BR + 1 := by
          rw [div_eq_mul_inv]; exact (Nat.ceil_lt_add_one (by positivity)).le
        have hmul : (u : ℝ) * (⌈(n : ℝ) ^ (1 / (q : ℝ)) * BR⁻¹⌉₊ : ℝ) ≤
            δ' * (n : ℝ) ^ (1 / (q : ℝ)) + δ' * BR := by
          calc (u : ℝ) * _ ≤ (δ' * BR) * ((n : ℝ) ^ (1 / (q : ℝ)) / BR + 1) :=
                mul_le_mul huR hmq (by positivity) (by positivity)
            _ = δ' * (n : ℝ) ^ (1 / (q : ℝ)) + δ' * BR := by field_simp
        have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
        have hrem' := mul_lt_mul_of_pos_right hrem hrpow_pos
        have hrem_lhs : ((nestedCumSum n B : ℝ) / (n : ℝ) ^ (1 / (q : ℝ)) +
            δ' * (BR / (n : ℝ) ^ (1 / (q : ℝ)))) * (n : ℝ) ^ (1 / (q : ℝ)) =
            (nestedCumSum n B : ℝ) + δ' * BR := by field_simp
        rw [hrem_lhs, sub_mul d δ'] at hrem'
        dsimp only [B, BR] at *
        linarith
      have hcard : B + u ≤ cSeq n :=
        card_filter_le_of_monotone_lb (hmono_S n) hBu_le_h (Or.inr hSBu_le)
      have hfl_gt : δ' * BR - 1 < (u : ℝ) := by linarith [Nat.lt_floor_add_one (δ' * BR)]
      have h1_div_lt : 1 / BR < ε / 2 := by
        have := one_div_lt_one_div_of_lt (by positivity : 0 < 2 / ε) hB_big
        rwa [show 1 / (2 / ε) = ε / 2 by field_simp] at this
      have hcard_R : (1 + δ') * BR - 1 < ((B + u : ℕ) : ℝ) := by
        rw [Nat.cast_add, hB_cast]; linarith
      have hdiv_gt : (1 + δ') - 1 / BR < ((B + u : ℕ) : ℝ) / BR := by
        calc (1 + δ') - 1 / BR = ((1 + δ') * BR - 1) / BR := by field_simp
          _ < ((B + u : ℕ) : ℝ) / BR := div_lt_div_of_pos_right hcard_R hBR_pos
      have hle_div : ((B + u : ℕ) : ℝ) / BR ≤ (cSeq n : ℝ) / BR :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hBR_pos.le
      dsimp [δ'] at hdiv_gt; linarith
  have hhi_ev : ∀ᶠ n : ℕ in atTop,
      (cSeq n : ℝ) / (2 : ℝ) ^ (nestedLevel n + 1 - q) < (1 + min d 1) + ε := by
    by_cases hcase : d + ε / 3 < 1
    · filter_upwards [eventually_ge_atTop 2, hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ),
        hB_atTop.eventually_gt_atTop (1 / (1 - (d + ε / 3)))] with n hn2 hLq hB_big
      have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
      set B := 2 ^ (nestedLevel n + 1 - q)
      set BR : ℝ := (2 : ℝ) ^ (nestedLevel n + 1 - q)
      have hBR_pos : 0 < BR := by positivity
      have hB_cast : (B : ℝ) = BR := by rw [Nat.cast_pow, Nat.cast_ofNat]
      let u := ⌊(d + ε / 3) * BR⌋₊
      have hu1_le_B : u + 1 ≤ B := by
        have h1 := (div_lt_iff₀ (show 0 < 1 - (d + ε / 3) by linarith)).mp hB_big
        have hfl_le : (u : ℝ) ≤ (d + ε / 3) * BR := Nat.floor_le (by positivity)
        exact_mod_cast (show (u : ℝ) + 1 ≤ (B : ℝ) by rw [hB_cast]; linarith)
      have hS_gt : d * (n : ℝ) ^ (1 / (q : ℝ)) < (nestedCumSum n (B + u + 1) : ℝ) := by
        rw [show B + u + 1 = B + (u + 1) by omega,
          nestedCumSum_add_eq_on_block hq (by omega) hu1_le_B, Nat.cast_add, Nat.cast_mul]
        have hu1_gt : (d + ε / 3) * BR < ((u + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have hmq_ge : (n : ℝ) ^ (1 / (q : ℝ)) / BR ≤
            (⌈(n : ℝ) ^ (1 / (q : ℝ)) * BR⁻¹⌉₊ : ℝ) := by
          rw [div_eq_mul_inv]; exact Nat.le_ceil _
        have hmul_gt : (d + ε / 3) * (n : ℝ) ^ (1 / (q : ℝ)) <
            ((u + 1 : ℕ) : ℝ) * (⌈(n : ℝ) ^ (1 / (q : ℝ)) * BR⁻¹⌉₊ : ℝ) := by
          calc (d + ε / 3) * (n : ℝ) ^ (1 / (q : ℝ))
              = ((d + ε / 3) * BR) * ((n : ℝ) ^ (1 / (q : ℝ)) / BR) := by field_simp
            _ < ((u + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (1 / (q : ℝ)) / BR) :=
                mul_lt_mul_of_pos_right hu1_gt (by positivity)
            _ ≤ ((u + 1 : ℕ) : ℝ) * _ := mul_le_mul_of_nonneg_left hmq_ge (by positivity)
        have hSB_nn : (0 : ℝ) ≤ (nestedCumSum n B : ℝ) := Nat.cast_nonneg _
        have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
        dsimp only [B, BR] at *; nlinarith
      have hcard : cSeq n ≤ B + u := card_filter_le_of_monotone_ub (hmono_S n) (Or.inr hS_gt)
      have hcard_R : (cSeq n : ℝ) ≤ (1 + d + ε / 3) * BR := by
        have h1 : ((B + u : ℕ) : ℝ) ≤ BR + (d + ε / 3) * BR := by
          rw [Nat.cast_add, hB_cast]
          linarith [Nat.floor_le (by positivity : 0 ≤ (d + ε / 3) * BR)]
        exact (Nat.cast_le.mpr hcard).trans (by linarith)
      have hdiv_le : (cSeq n : ℝ) / BR ≤ 1 + d + ε / 3 := (div_le_iff₀ hBR_pos).mpr hcard_R
      have hmin_eq : min d 1 = d := min_eq_left (by linarith)
      linarith
    · push Not at hcase
      have h2_lt : (2 : ℝ) ≤ 1 + min d 1 + ε / 3 := by
        rcases le_total d 1 with hd1 | h1d
        · rw [min_eq_left hd1]; linarith
        · rw [min_eq_right h1d]; linarith
      by_cases hq2 : q = 2
      · filter_upwards [hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ)] with n hLq
        have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
        set BR : ℝ := (2 : ℝ) ^ (nestedLevel n + 1 - q)
        have hBR_pos : 0 < BR := by positivity
        have hcard_le : (cSeq n : ℝ) ≤ 2 * BR := by
          have h1 : (cSeq n : ℝ) ≤ (2 : ℝ) ^ nestedLevel n := by
            have hnat : cSeq n ≤ 2 ^ nestedLevel n :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Nat.card_Icc])
            exact_mod_cast hnat
          have h2 : (2 : ℝ) ^ nestedLevel n = 2 * BR := by
            dsimp [BR]; rw [hq2, show nestedLevel n + 1 - 2 = nestedLevel n - 1 by omega]
            conv_lhs => rw [show nestedLevel n = (nestedLevel n - 1) + 1 by omega, pow_succ]
            ring
          exact h1.trans_eq h2
        have hdiv_le : (cSeq n : ℝ) / BR ≤ 2 := (div_le_iff₀ hBR_pos).mpr hcard_le
        linarith
      · have hq3 : 3 ≤ q := by omega
        set ε' := min (ε / 3) 1
        have hε'_pos : 0 < ε' := lt_min (by linarith) zero_lt_one
        have hε'_le1 : ε' ≤ 1 := min_le_right _ _
        have hε'_le : ε' ≤ ε / 3 := min_le_left _ _
        set γ : ℝ := 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)
        have hγ_pos : 0 < γ :=
          sub_pos.mpr (one_div_lt_one_div_of_lt (by exact_mod_cast (by omega : 0 < q - 1))
            (by exact_mod_cast (by omega : q - 1 < q)))
        have hev_γ := (tendsto_rpow_neg_atTop hγ_pos).eventually
          (gt_mem_nhds (div_pos hε'_pos (by linarith : 0 < 2 * d)))
        filter_upwards [eventually_ge_atTop 2, hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ),
          hB_atTop.eventually_gt_atTop 1, hev_γ] with n hn2 hLq hB_gt1 hrpow_lt
        have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
        set B := 2 ^ (nestedLevel n + 1 - q)
        set BR : ℝ := (2 : ℝ) ^ (nestedLevel n + 1 - q)
        have hBR_pos : 0 < BR := by positivity
        have hB_cast : (B : ℝ) = BR := by rw [Nat.cast_pow, Nat.cast_ofNat]
        let v := ⌊ε' * BR⌋₊
        have h2B_eq : 2 * B = 2 ^ (nestedLevel n + 1 - (q - 1)) := by
          rw [show nestedLevel n + 1 - (q - 1) = (nestedLevel n + 1 - q) + 1 by omega, Nat.pow_succ]
          ring
        have hv1_le_2B : v + 1 ≤ 2 * B := by
          have hfl : (v : ℝ) + 1 < 2 * BR := by
            have := Nat.floor_le (by positivity : 0 ≤ ε' * BR); nlinarith
          exact_mod_cast (show (v : ℝ) + 1 ≤ (2 * B : ℕ) by
            rw [Nat.cast_mul, Nat.cast_ofNat, hB_cast]; exact hfl.le)
        have hS_gt : d * (n : ℝ) ^ (1 / (q : ℝ)) < (nestedCumSum n (2 * B + v + 1) : ℝ) := by
          have hblock := nestedCumSum_add_eq_on_block (n := n) (q := q - 1) (by omega) (by omega)
            (h2B_eq ▸ hv1_le_2B)
          rw [show 2 * B + v + 1 = 2 * B + (v + 1) by omega, h2B_eq, hblock, Nat.cast_add,
            Nat.cast_mul]
          have hv1_gt : ε' * BR < ((v + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
          have h2BR : (2 : ℝ) ^ (nestedLevel n + 1 - (q - 1)) = 2 * BR := by
            dsimp [BR]
            rw [show nestedLevel n + 1 - (q - 1) = (nestedLevel n + 1 - q) + 1 by omega, pow_succ]
            ring
          have hmq1_ge : (n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) / (2 * BR) ≤
              (⌈(n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (nestedLevel n + 1 - (q - 1)))⁻¹⌉₊ : ℝ) := by
            rw [h2BR, div_eq_mul_inv]; exact Nat.le_ceil _
          have hmul_gt : (ε' / 2) * (n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) <
              ((v + 1 : ℕ) : ℝ) * (⌈(n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (nestedLevel n + 1 - (q - 1)))⁻¹⌉₊ : ℝ) := by
            calc (ε' / 2) * (n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ))
                = (ε' * BR) * ((n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) / (2 * BR)) := by field_simp
              _ < ((v + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) / (2 * BR)) :=
                  mul_lt_mul_of_pos_right hv1_gt (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_left hmq1_ge (by positivity)
          have hd_lt : d * (n : ℝ) ^ (1 / (q : ℝ)) <
              (ε' / 2) * (n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have h1 := (lt_div_iff₀ (by linarith : 0 < 2 * d)).mp hrpow_lt
            have h2 := mul_lt_mul_of_pos_right h1
              (by positivity : (0 : ℝ) < (n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)))
            have hleft : ((n : ℝ) ^ (-γ) * (2 * d)) * (n : ℝ) ^ (1 / ((q - 1 : ℕ) : ℝ)) =
                2 * d * (n : ℝ) ^ (1 / (q : ℝ)) := by
              rw [mul_right_comm, ← Real.rpow_add hn_pos,
                show -γ + 1 / ((q - 1 : ℕ) : ℝ) = 1 / (q : ℝ) by dsimp [γ]; ring, mul_comm]
            rw [hleft] at h2; linarith
          have hS_nn : (0 : ℝ) ≤ (nestedCumSum n (2 ^ (nestedLevel n + 1 - (q - 1))) : ℝ) :=
            Nat.cast_nonneg _
          linarith
        have hcard : cSeq n ≤ 2 * B + v :=
          card_filter_le_of_monotone_ub (hmono_S n) (Or.inr hS_gt)
        have hdiv_le : (cSeq n : ℝ) / BR ≤ 2 + ε' := by
          rw [div_le_iff₀ hBR_pos]
          have hvR : ((2 * B + v : ℕ) : ℝ) ≤ (2 + ε') * BR := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hB_cast]
            linarith [Nat.floor_le (by positivity : 0 ≤ ε' * BR)]
          exact (Nat.cast_le.mpr hcard).trans hvR
        linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlo_ev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hhi_ev
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₁ n ((le_max_left _ _).trans hn)],
    by linarith [hN₂ n ((le_max_right _ _).trans hn)]⟩

private lemma tendsto_card_nestedCumSum_lt_div {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦
      ((Finset.Icc 1 (2 ^ nestedLevel n) |>.filter
        (fun i ↦ (nestedCumSum n i : ℝ) < d * (n : ℝ) ^ (1 / (q : ℝ)))).card : ℝ) /
        ((2 : ℝ) ^ (nestedLevel n + 1 - q)))
      atTop (𝓝 (1 + min d 1)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set d' : ℝ := max (d / 2) (d - ε / 2)
  have hd'_pos : 0 < d' := lt_of_lt_of_le (half_pos hd) (le_max_left _ _)
  have hd'_lt : d' < d := max_lt (half_lt_self hd) (by linarith)
  have hmin_diff : (1 + min d 1) - (1 + min d' 1) ≤ ε / 2 := by
    have : d - d' ≤ ε / 2 := by linarith [le_max_right (d / 2) (d - ε / 2)]
    rcases le_total d 1 with hd1 | h1d <;> rcases le_total d' 1 with hd'1 | h1d'
    · simp only [min_eq_left hd1, min_eq_left hd'1]; linarith
    · linarith
    · simp only [min_eq_right h1d, min_eq_left hd'1]; linarith
    · simp only [min_eq_right h1d, min_eq_right h1d']; linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_card_nestedCumSum_le_div hq hd'_pos) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_card_nestedCumSum_le_div hq hd) ε hε
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (q : ℝ)) := by positivity
  set BR := (2 : ℝ) ^ (nestedLevel n + 1 - q)
  have hsub1 : (Finset.Icc 1 (2 ^ nestedLevel n)).filter
      (fun i ↦ (nestedCumSum n i : ℝ) ≤ d' * (n : ℝ) ^ (1 / (q : ℝ))) ⊆
      (Finset.Icc 1 (2 ^ nestedLevel n)).filter
        (fun i ↦ (nestedCumSum n i : ℝ) < d * (n : ℝ) ^ (1 / (q : ℝ))) := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2.trans_lt (mul_lt_mul_of_pos_right hd'_lt hrpow_pos)⟩
  have hsub2 : (Finset.Icc 1 (2 ^ nestedLevel n)).filter
      (fun i ↦ (nestedCumSum n i : ℝ) < d * (n : ℝ) ^ (1 / (q : ℝ))) ⊆
      (Finset.Icc 1 (2 ^ nestedLevel n)).filter
        (fun i ↦ (nestedCumSum n i : ℝ) ≤ d * (n : ℝ) ^ (1 / (q : ℝ))) := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.le⟩
  have hq_lo := div_le_div_of_nonneg_right (c := BR)
    (Nat.cast_le.mpr (Finset.card_le_card hsub1)) (by positivity)
  have hq_hi := div_le_div_of_nonneg_right (c := BR)
    (Nat.cast_le.mpr (Finset.card_le_card hsub2)) (by positivity)
  have hd1 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₁ n hnN₁)
  have hd2 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₂ n hnN₂)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- For every integer $q \ge 2$ and every $c \in \mathbb{R}$, the rescaled centered total-variation
distance $2^q (\mathrm{d}^{(n)}(\lfloor 3n + c n^{1/q} \rfloor) - 1/2)$ of the nested-window FIT
Markov chain converges as $n \to \infty$ to `nestedTargetLimit c`. -/
theorem tendsto_nestedWindowTvDist {q : ℕ} (hq : 2 ≤ q) (c : ℝ) :
    Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ q *
        (nestedWindowTvDist n ⌊3 * (n : ℝ) + c * (n : ℝ) ^ (1 / (q : ℝ))⌋₊ - 1 / 2))
      atTop (𝓝 (nestedTargetLimit c)) := by
  let tSeq : ℕ → ℕ := fun n ↦ ⌊3 * (n : ℝ) + c * (n : ℝ) ^ (1 / (q : ℝ))⌋₊
  let FSeq : ℕ → ℝ := fun n ↦
    fitTargetProfile (nestedBranchCount n) (nestedLengths n) (nestedWeights n) (tSeq n : ℝ)
  let negSet : ℕ → Finset ℕ := fun n ↦
    (Finset.Icc 1 (2 ^ nestedLevel n)).filter (fun i ↦ 3 * n - nestedCumSum n i ≤ tSeq n)
  let posSet : ℕ → Finset ℕ := fun n ↦
    (Finset.Icc 1 (2 ^ nestedLevel n)).filter (fun i ↦ 3 * n + nestedCumSum n i ≤ tSeq n)
  have hdiff : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ q * (nestedWindowTvDist n (tSeq n) - 1 / 2) -
        (2 : ℝ) ^ q * (FSeq n - 1 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_nested_error q)
    filter_upwards [eventually_ge_atTop 8] with n hn8
    have hW := (isFITParams_nested hn8).isWeakFITParams
    have hε : nestedEps n ∈ Set.Ioo (0 : ℝ) (1 / (8 * (nestedLengths n 0 : ℝ) + 8)) := by
      rw [nestedLengths_zero]; exact nestedEps_mem_Ioo hn8
    have hbd := abs_fitMaxTvDist_sub_fitTargetProfile_le_linear hW hε (tSeq n)
    rw [show (2 : ℝ) ^ q * (nestedWindowTvDist n (tSeq n) - 1 / 2) -
        (2 : ℝ) ^ q * (FSeq n - 1 / 2) =
        (2 : ℝ) ^ q * (nestedWindowTvDist n (tSeq n) - FSeq n) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [nestedWindowTvDist_def, FSeq, nestedLengths_zero, Nat.cast_mul, Nat.cast_ofNat,
      nestedEps_def, show 16 * (2 * (n : ℝ)) + 8 = 32 * (n : ℝ) + 8 by ring] using hbd
  have hll : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hF_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ q * (FSeq n - 1 / 2))
      atTop (𝓝 (nestedTargetLimit c)) := by
    have hformula : ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ q * (FSeq n - 1 / 2) =
          (((2 : ℝ) ^ nestedLevel n) - ((negSet n).card : ℝ) - ((posSet n).card : ℝ)) /
            ((2 : ℝ) ^ (nestedLevel n + 1 - q)) := by
      filter_upwards [eventually_ge_atTop 8,
          hll.eventually_ge_atTop ((q + 1 : ℕ) : ℝ)] with n hn8 hLq
      have hL : q + 1 ≤ nestedLevel n := Nat.le_floor hLq
      have hS_le : ∀ i ∈ Finset.Icc 1 (2 ^ nestedLevel n), nestedCumSum n i ≤ n := fun i hi ↦
        ((Finset.sum_le_sum_of_subset
          (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2)).trans_lt
          (nestedCumSum_two_pow_lt hn8)).le
      have hcard' : (Finset.univ.filter (fun r : Fin (nestedBranchCount n) ↦
          nestedLengths n 0 + nestedLengths n r.succ ≤ tSeq n)).card =
          (negSet n).card + (posSet n).card := by
        simp only [negSet, posSet, nestedLengths_zero, nestedLengths_def, Fin.cases_succ]
        exact card_filter_symm_lengths hS_le
      dsimp only [FSeq]
      rw [fitTargetProfile_def, fitHitCDF_nat_eq_sum_filter]
      simp only [nestedWeights_apply, Finset.sum_const, nsmul_eq_mul]
      rw [hcard', Nat.cast_add]
      have hk_rel : (nestedBranchCount n : ℝ) =
          (2 : ℝ) ^ q * (2 : ℝ) ^ (nestedLevel n + 1 - q) := by
        rw [nestedBranchCount_def, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show q + (nestedLevel n + 1 - q) = nestedLevel n + 1 by omega]
      have hh_rel : (2 : ℝ) ^ nestedLevel n =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ q * (2 : ℝ) ^ (nestedLevel n + 1 - q)) := by
        rw [← pow_add, show q + (nestedLevel n + 1 - q) = nestedLevel n + 1 by omega, pow_succ]
        ring
      have : (2 : ℝ) ^ (nestedLevel n + 1 - q) ≠ 0 := by positivity
      have : (2 : ℝ) ^ q ≠ 0 := by positivity
      rw [hk_rel, hh_rel]; field_simp; ring
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · set d := -c
      have hd_pos : 0 < d := neg_pos.mpr hc_neg
      have hγ : 0 < 1 - 1 / (q : ℝ) :=
        sub_pos.mpr ((div_lt_one (by exact_mod_cast (by omega : 0 < q))).mpr
          (by exact_mod_cast (by omega : 1 < q)))
      have hrpow_sub : Tendsto (fun n : ℕ ↦
          d * (n : ℝ) ^ (1 / (q : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop hγ).const_mul d; rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [show -(1 - 1 / (q : ℝ)) = 1 / (q : ℝ) - 1 by ring, Real.rpow_sub hn_pos,
          Real.rpow_one, mul_div_assoc]
      have hlt_lim := tendsto_card_nestedCumSum_lt_div hq hd_pos
      have htgt_eq : 1 + min d 1 = nestedTargetLimit c := by
        rw [nestedTargetLimit_def]
        by_cases h1 : c ≤ -1
        · rw [ite_eq_left h1, min_eq_right (show 1 ≤ d by dsimp [d]; linarith)]; norm_num
        · rw [ite_eq_right h1, ite_eq_left hc_neg,
            min_eq_left (show d ≤ 1 by dsimp [d]; linarith)]; dsimp [d]; ring
      rw [← htgt_eq]; refine hlt_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 8, hformula,
        hrpow_sub.eventually (gt_mem_nhds zero_lt_one)] with n hn8 hform hdn
      rw [hform]
      have hdn_lt : d * (n : ℝ) ^ (1 / (q : ℝ)) < (n : ℝ) := (div_lt_one (by positivity)).mp hdn
      have ht_le_3n : tSeq n ≤ 3 * n := Nat.floor_le_of_le (by
        have : c * (n : ℝ) ^ (1 / (q : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc_neg.le (by positivity)
        linarith [show ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) by push_cast; ring])
      have hpos_zero : (posSet n).card = 0 := by
        dsimp only [posSet]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hle
        have := one_le_nestedCumSum (n := n) (by omega) (Finset.mem_Icc.mp hi).1
        omega
      have harg_nn : 0 ≤ 3 * (n : ℝ) + c * (n : ℝ) ^ (1 / (q : ℝ)) := by
        have : c * (n : ℝ) ^ (1 / (q : ℝ)) = -(d * (n : ℝ) ^ (1 / (q : ℝ))) := by dsimp [d]; ring
        linarith
      have hneg_compl : ((2 : ℝ) ^ nestedLevel n) - ((negSet n).card : ℝ) =
          ((Finset.Icc 1 (2 ^ nestedLevel n) |>.filter
            (fun i ↦ (nestedCumSum n i : ℝ) < d * (n : ℝ) ^ (1 / (q : ℝ)))).card : ℝ) := by
        have hfilt_eq : (Finset.Icc 1 (2 ^ nestedLevel n)).filter
            (fun i ↦ ¬ 3 * n - nestedCumSum n i ≤ tSeq n) =
            (Finset.Icc 1 (2 ^ nestedLevel n)).filter
              (fun i ↦ (nestedCumSum n i : ℝ) < d * (n : ℝ) ^ (1 / (q : ℝ))) := by
          refine Finset.filter_congr fun i hi ↦ ?_
          have hSi_le_n : nestedCumSum n i ≤ n :=
            ((Finset.sum_le_sum_of_subset
              (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2)).trans_lt
              (nestedCumSum_two_pow_lt hn8)).le
          rw [Nat.le_floor_iff harg_nn, Nat.cast_sub (by omega : nestedCumSum n i ≤ 3 * n),
            Nat.cast_mul, Nat.cast_ofNat]
          constructor <;> intro h <;> (dsimp [d] at *; linarith)
        have hpart := Finset.sum_filter_add_sum_filter_not
          (Finset.Icc 1 (2 ^ nestedLevel n))
          (fun i ↦ 3 * n - nestedCumSum n i ≤ tSeq n) (fun _ ↦ (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hfilt_eq, Nat.card_Icc,
          Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] at hpart
        dsimp only [negSet]; linarith
      rw [hpos_zero, Nat.cast_zero, sub_zero, hneg_compl]
    · rw [nestedTargetLimit_def]; norm_num
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 8, hformula] with n hn8 hform
      rw [hform]
      have ht_eq : tSeq n = 3 * n := by
        dsimp only [tSeq]
        rw [zero_mul, add_zero, show (3 * (n : ℝ)) = ((3 * n : ℕ) : ℝ) by push_cast; ring,
          Nat.floor_natCast]
      have hneg_all : (negSet n).card = 2 ^ nestedLevel n := by
        dsimp only [negSet]; rw [ht_eq, Finset.filter_eq_self.mpr fun _ _ ↦ Nat.sub_le _ _]
        simp [Nat.card_Icc]
      have hpos_zero : (posSet n).card = 0 := by
        dsimp only [posSet]; rw [ht_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hle
        have := one_le_nestedCumSum (n := n) (by omega) (Finset.mem_Icc.mp hi).1
        omega
      rw [hneg_all, hpos_zero, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, sub_self, sub_zero,
        zero_div]
    · have hle_lim := (tendsto_card_nestedCumSum_le_div hq hc_pos).neg
      have htgt_eq : -(1 + min c 1) = nestedTargetLimit c := by
        rw [nestedTargetLimit_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right hc_pos.ne']
        split_ifs with hc1
        · rw [min_eq_left hc1.le]; ring
        · push Not at hc1; rw [min_eq_right hc1]; ring
      rw [← htgt_eq]; refine hle_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 8, hformula] with n hn8 hform
      rw [hform]
      have ht_eq : tSeq n = 3 * n + ⌊c * (n : ℝ) ^ (1 / (q : ℝ))⌋₊ := by
        dsimp only [tSeq]
        rw [show (3 * (n : ℝ)) = ((3 * n : ℕ) : ℝ) by push_cast; ring,
          add_comm ((3 * n : ℕ) : ℝ), Nat.floor_add_natCast (by positivity), add_comm]
      have hneg_all : (negSet n).card = 2 ^ nestedLevel n := by
        dsimp only [negSet]
        have hle_all : ∀ i ∈ Finset.Icc 1 (2 ^ nestedLevel n),
            3 * n - nestedCumSum n i ≤ tSeq n := fun _ _ ↦ by
          rw [ht_eq]; exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
        rw [Finset.filter_eq_self.mpr hle_all]; simp [Nat.card_Icc]
      have hpos_eq : posSet n =
          (Finset.Icc 1 (2 ^ nestedLevel n) |>.filter
            (fun i ↦ (nestedCumSum n i : ℝ) ≤ c * (n : ℝ) ^ (1 / (q : ℝ)))) := by
        dsimp only [posSet]; rw [ht_eq]; refine Finset.filter_congr fun _ _ ↦ ?_
        rw [Nat.add_le_add_iff_left, Nat.le_floor_iff (by positivity)]
      rw [hneg_all, hpos_eq, Nat.cast_pow, Nat.cast_ofNat, sub_self, zero_sub, neg_div]
  have hsum := hF_lim.add hdiff
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by dsimp [tSeq]; ring

/-- Concrete non-vacuity witness in the $c \le -1$ regime ($q = 2$, $c = -1$, limit $2$). -/
theorem tendsto_nestedWindowTvDist_two_neg_one :
    Tendsto (fun n : ℕ ↦
      (4 : ℝ) * (nestedWindowTvDist n ⌊3 * (n : ℝ) - (n : ℝ) ^ (1 / 2 : ℝ)⌋₊ - 1 / 2))
      atTop (𝓝 2) := by
  have h := tendsto_nestedWindowTvDist (q := 2) le_rfl (-1)
  rw [nestedTargetLimit_def] at h; norm_num at h
  exact h.congr fun n ↦ by congr 3

/-- Concrete non-vacuity witness in the $-1 < c < 0$ regime ($q = 2$, $c = -1/2$, limit $3/2$). -/
theorem tendsto_nestedWindowTvDist_two_neg_half :
    Tendsto (fun n : ℕ ↦
      (4 : ℝ) *
        (nestedWindowTvDist n ⌊3 * (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)⌋₊ - 1 / 2))
      atTop (𝓝 (3 / 2)) := by
  have h := tendsto_nestedWindowTvDist (q := 2) le_rfl (-1 / 2)
  rw [nestedTargetLimit_def] at h; norm_num at h
  exact h.congr fun n ↦ by congr 3

/-- Concrete non-vacuity witness at the jump point $c = 0$ ($q = 2$, $c = 0$, limit $0$). -/
theorem tendsto_nestedWindowTvDist_two_zero :
    Tendsto (fun n : ℕ ↦ (4 : ℝ) * (nestedWindowTvDist n (3 * n) - 1 / 2))
      atTop (𝓝 0) := by
  have h := tendsto_nestedWindowTvDist (q := 2) le_rfl 0
  rw [nestedTargetLimit_def] at h; norm_num at h
  exact h.congr fun n ↦ by
    rw [show (3 * (n : ℝ)) = ((3 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]

/-- Concrete non-vacuity witness in the $0 < c < 1$ regime ($q = 2$, $c = 1/2$, limit $-3/2$). -/
theorem tendsto_nestedWindowTvDist_two_half :
    Tendsto (fun n : ℕ ↦
      (4 : ℝ) *
        (nestedWindowTvDist n ⌊3 * (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)⌋₊ - 1 / 2))
      atTop (𝓝 (-3 / 2)) := by
  have h := tendsto_nestedWindowTvDist (q := 2) le_rfl (1 / 2)
  rw [nestedTargetLimit_def] at h; norm_num at h ⊢
  exact h

/-- Concrete non-vacuity witness in the $c \ge 1$ regime ($q = 2$, $c = 1$, limit $-2$). -/
theorem tendsto_nestedWindowTvDist_two_one :
    Tendsto (fun n : ℕ ↦
      (4 : ℝ) * (nestedWindowTvDist n ⌊3 * (n : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ)⌋₊ - 1 / 2))
      atTop (𝓝 (-2)) := by
  have h := tendsto_nestedWindowTvDist (q := 2) le_rfl 1
  rw [nestedTargetLimit_def] at h; norm_num at h ⊢
  exact h.congr fun n ↦ by congr 3

end NestedWindowLimit

end Papers.arxiv_2509_23069
