module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Heinrich Mora, Noah A. Rosenberg, "An
   nth-cousin mating model and the n-anacci numbers", arXiv:2506.16577 (v1),
   https://arxiv.org/abs/2506.16577v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic.Ring

/-!
# Pedigree Ancestor Sequences, Modified $n$-anacci Recurrences, and Generating Functions

This module formalizes the core sequences, characteristic polynomials, and formal and analytic
generating functions from Elisa Heinrich Mora and Noah A. Rosenberg, *An $n$th-cousin mating
model and the $n$-anacci numbers* (`arXiv:2506.16577v1`), under standard Lean axioms.

In a discrete-generation biparental population where each mating pair consists of $n$th cousins
sharing a pair of common ancestors $g = n + 1$ generations prior, the number $A_t$ of distinct
genealogical ancestors $t$ generations back from an index individual equals $2^t$ for
$0 \le t \le g$ and satisfies the two-term linear recurrence $A_t = 2 A_{t-1} - A_{t-g}$ for
$t \ge g + 1$. To explain why the asymptotic growth rate of $A_t$ matches that of the $n$-anacci
sequence, the source paper introduces an inhomogeneous $n$-anacci-style sequence $B_t$, bridges
the generalized Fibonacci ($n$-anacci) numbers $f_t^{(n)}$ in the Cull--Flahive--Robson indexing,
and defines the associated generating functions $G_g(z)$ and $F_n(z)$.

## Main declarations

* `Papers.arxiv_2506_16577.outbredAncestors`,
  `Papers.arxiv_2506_16577.outbredAncestors_eq_two_pow`: outbred ancestor count $A_t = 2^t$ in
  the absence of cousin mating.
* `Papers.arxiv_2506_16577.ancestors`, `Papers.arxiv_2506_16577.ancestors_def`,
  `Papers.arxiv_2506_16577.ancestors_of_le`, `Papers.arxiv_2506_16577.ancestors_of_gt`,
  `Papers.arxiv_2506_16577.ancestors_eq_two_of_one`: distinct ancestor sequence $A_t$ under
  $n$th-cousin mating with parameter $g = n + 1$, together with sib, first-cousin, and
  second-cousin benchmark evaluations.
* `Papers.arxiv_2506_16577.modifiedNacci`, `Papers.arxiv_2506_16577.modifiedNacci_def`,
  `Papers.arxiv_2506_16577.modifiedNacci_of_le`,
  `Papers.arxiv_2506_16577.modifiedNacci_of_gt`,
  `Papers.arxiv_2506_16577.modifiedNacci_one_of_pos`: inhomogeneous Fibonacci-like sequence
  $B_t = (\sum_{i=1}^{g-1} B_{t-i}) + 2$ for $t \ge g + 1$ with initial regime $B_t = 2^t$.
* `Papers.arxiv_2506_16577.nAnacci`, `Papers.arxiv_2506_16577.nAnacci_def`,
  `Papers.arxiv_2506_16577.nAnacci_two_eq_fib`,
  `Papers.arxiv_2506_16577.nAnacci_eq_kBonacci`,
  `Papers.arxiv_2506_16577.nAnacci_three_eq_tribonacci`: generalized Fibonacci ($n$-anacci)
  sequence $f_t^{(n)}$ in Cull--Flahive--Robson indexing and its exact bridges to `Nat.fib`,
  `Nat.kBonacci`, and `Nat.tribonacci`.
* `Papers.arxiv_2506_16577.pedigreeCharPoly`,
  `Papers.arxiv_2506_16577.eval_pedigreeCharPoly_eq_zero_iff`: characteristic polynomial
  $X^g - 2 X^{g-1} + 1$ of the pedigree recurrence and root equation $r^g = 2 r^{g-1} - 1$.
* `Papers.arxiv_2506_16577.ancestorsGenSeries`, `Papers.arxiv_2506_16577.ancestorsGenFun`,
  `Papers.arxiv_2506_16577.nAnacciDenomPoly`, `Papers.arxiv_2506_16577.nAnacciGenSeries`,
  `Papers.arxiv_2506_16577.nAnacciRational`: formal power series and complex analytic generating
  functions $G_g(z)$ and $F_n(z) = z / (1 - \sum_{k=1}^n z^k)$ together with the denominator
  polynomial $Q_n(z) = 1 - \sum_{k=1}^n z^k$.

## Source correspondence

* Section 2.1 and Figure 2:
  `ancestors_two_two`, `ancestors_two_three`, `ancestors_two_three_lt_two_pow`.
* Section 2.2, equation (1): `outbredAncestors`,
  `outbredAncestors_def`, `outbredAncestors_zero`, `outbredAncestors_succ`,
  `outbredAncestors_eq_two_pow`.
* Section 2.2, equation (2) and Table 1: `ancestors`, `ancestors_def`, `ancestors_of_le`,
  `ancestors_zero_left`,
  `ancestors_of_gt`, `ancestors_zero`, `ancestors_one`, `ancestors_eq_two_of_one`,
  `ancestors_three_four`.
* Section 2.2, equation (3):
  `pedigreeCharPoly`, `pedigreeCharPoly_def`, `eval_pedigreeCharPoly`,
  `eval_pedigreeCharPoly_eq_zero_iff`.
* Section 3: `nAnacci`, `nAnacci_def`, `nAnacci_zero_left`, `nAnacci_zero`,
  `nAnacci_one`, `nAnacci_of_lt`, `nAnacci_of_ge`, `nAnacci_one_of_pos`, `nAnacci_two_eq_fib`,
  `nAnacci_eq_kBonacci`, `nAnacci_three_eq_tribonacci`.
* Section 3, equation (4): `modifiedNacci`,
  `modifiedNacci_def`, `modifiedNacci_of_le`, `modifiedNacci_zero_left`, `modifiedNacci_of_gt`,
  `modifiedNacci_zero`, `modifiedNacci_one`, `modifiedNacci_one_of_pos`.
* Section 4 and Section 5, equation (6): `ancestorsGenSeries`,
  `ancestorsGenSeries_def`, `coeff_ancestorsGenSeries`, `ancestorsGenFun`, `ancestorsGenFun_def`,
  `ancestorsGenFun_apply`, `nAnacciDenomPoly`, `nAnacciDenomPoly_def`, `eval_nAnacciDenomPoly`,
  `coeff_zero_nAnacciDenomPoly`, `nAnacciGenSeries`, `nAnacciGenSeries_def`,
  `coeff_nAnacciGenSeries`, `nAnacciRational`, `nAnacciRational_def`, `nAnacciRational_apply`,
  `nAnacciRational_eq_div_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16577

open scoped Polynomial

/-! ### 1. Outbred Ancestor Sequence -/

/-- Number of genealogical ancestors `t` generations back from an index individual in an outbred
biparental population without cousin mating, doubling at each ancestral generation from `1` at
generation `0`. -/
def outbredAncestors : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 * outbredAncestors t

/-- Piecewise defining equation for `outbredAncestors`. -/
theorem outbredAncestors_def (t : ℕ) :
    outbredAncestors t = if t = 0 then 1 else 2 * outbredAncestors (t - 1) := by
  cases t <;> rfl

/-- At generation `0`, the index individual constitutes `1` ancestor in `outbredAncestors`. -/
@[simp, grind =]
theorem outbredAncestors_zero : outbredAncestors 0 = 1 := by
  rfl

/-- Each ancestral step doubles `outbredAncestors`. -/
@[simp, grind =]
theorem outbredAncestors_succ (t : ℕ) :
    outbredAncestors (t + 1) = 2 * outbredAncestors t := by
  rfl

/-- Closed-form solution `outbredAncestors t = 2 ^ t` for the outbred ancestor recurrence. -/
theorem outbredAncestors_eq_two_pow (t : ℕ) : outbredAncestors t = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [outbredAncestors_succ, ih, pow_succ']

/-! ### 2. Inbred $n$th-Cousin Ancestor Sequence $A_t$ -/

/-- Number of distinct genealogical ancestors $A_t$ in generation `t` back in time under
$n$th-cousin mating with shared-ancestor depth `g = n + 1`. Valued in `ℤ` so the two-term
recurrence `2 * A_{t-1} - A_{t-g}` for `t > g` uses exact ring subtraction without natural-number
truncation. For `g = 0` or `t ≤ g`, the sequence equals `2 ^ t`. -/
def ancestors (g : ℕ) : ℕ → ℤ
  | t =>
    if g = 0 ∨ t ≤ g then (2 : ℤ) ^ t
    else 2 * ancestors g (t - 1) - ancestors g (t - g)
termination_by t => t
decreasing_by all_goals omega

/-- Piecewise defining equation for `ancestors`. -/
theorem ancestors_def (g t : ℕ) :
    ancestors g t =
      if g = 0 ∨ t ≤ g then (2 : ℤ) ^ t
      else 2 * ancestors g (t - 1) - ancestors g (t - g) := by
  rw [ancestors]

/-- In generations `t ≤ g`, prior to any ancestor duplication, `ancestors g t = 2 ^ t`. -/
@[simp, grind =]
theorem ancestors_of_le {g t : ℕ} (ht : t ≤ g) : ancestors g t = (2 : ℤ) ^ t := by
  rw [ancestors_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inr ht)).elim

/-- Degenerate boundary `g = 0`: `ancestors 0 t = 2 ^ t` for all `t`. -/
@[simp, grind =]
theorem ancestors_zero_left (t : ℕ) : ancestors 0 t = (2 : ℤ) ^ t := by
  rw [ancestors_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim

/-- Two-term linear recurrence `ancestors g t = 2 * ancestors g (t - 1) - ancestors g (t - g)`
for `1 ≤ g` and `g < t`. -/
theorem ancestors_of_gt {g t : ℕ} (hg : 1 ≤ g) (ht : g < t) :
    ancestors g t = 2 * ancestors g (t - 1) - ancestors g (t - g) := by
  rw [ancestors_def]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- At generation `0`, `ancestors g 0 = 1` for every parameter `g`. -/
@[grind =]
theorem ancestors_zero (g : ℕ) : ancestors g 0 = 1 := by
  rw [ancestors_of_le (Nat.zero_le g), pow_zero]

/-- At generation `1`, `ancestors g 1 = 2` whenever `1 ≤ g`. -/
theorem ancestors_one {g : ℕ} (hg : 1 ≤ g) : ancestors g 1 = 2 := by
  rw [ancestors_of_le hg, pow_one]

/-- Under sib mating (`n = 0`, `g = 1`), every ancestral generation `t ≥ 1` has `2` distinct
ancestors. -/
theorem ancestors_eq_two_of_one {t : ℕ} (ht : 1 ≤ t) : ancestors 1 t = 2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_zero_or_pos t with rfl | ht'
    · exact ancestors_one le_rfl
    · rw [ancestors_of_gt le_rfl (by omega)]
      have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
      rw [hsub, ih ht']
      ring

/-- Under first-cousin mating (`n = 1`, `g = 2`), generation `t = 2` has `4` distinct ancestors. -/
theorem ancestors_two_two : ancestors 2 2 = 4 := by
  rw [ancestors_of_le le_rfl]
  norm_num

/-- Under first-cousin mating (`n = 1`, `g = 2`), generation `t = 3` has `6` distinct ancestors. -/
theorem ancestors_two_three : ancestors 2 3 = 6 := by
  rw [ancestors_of_gt (by omega) (by omega), show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    ancestors_two_two, ancestors_one (by omega)]
  norm_num

/-- Under first-cousin mating (`n = 1`, `g = 2`), generation `t = 3` is the first generation with
strictly fewer than `2 ^ 3` distinct ancestors. -/
theorem ancestors_two_three_lt_two_pow : ancestors 2 3 < (2 : ℤ) ^ 3 := by
  rw [ancestors_two_three]
  norm_num

/-- Under second-cousin mating (`n = 2`, `g = 3`), generation `t = 4` has `14` distinct
ancestors. -/
theorem ancestors_three_four : ancestors 3 4 = 14 := by
  rw [ancestors_of_gt (by omega) (by omega), show 4 - 1 = 3 from rfl, show 4 - 3 = 1 from rfl,
    ancestors_of_le le_rfl, ancestors_one (by omega)]
  norm_num

/-! ### 3. Modified $n$-anacci Sequence $B_t$ -/

/-- Inhomogeneous Fibonacci-like sequence $B_t$ with parameter `g = n + 1`: equal to `2 ^ t` for
`g = 0` or `t ≤ g`, and satisfying `B_t = (∑ i ∈ Finset.Icc 1 (g - 1), B_{t - i}) + 2` for
`t > g`. -/
def modifiedNacci (g : ℕ) : ℕ → ℤ
  | t =>
    if h : g = 0 ∨ t ≤ g then (2 : ℤ) ^ t
    else (∑ i ∈ (Finset.Icc 1 (g - 1)).attach, modifiedNacci g (t - i.1)) + 2
termination_by t => t
decreasing_by
  have hi := Finset.mem_Icc.mp i.2
  omega

/-- Piecewise defining equation for `modifiedNacci`. -/
theorem modifiedNacci_def (g t : ℕ) :
    modifiedNacci g t =
      if g = 0 ∨ t ≤ g then (2 : ℤ) ^ t
      else (∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (t - i)) + 2 := by
  rw [modifiedNacci]
  split_ifs with h
  · rfl
  · rw [Finset.sum_attach (f := fun i ↦ modifiedNacci g (t - i))]

/-- Initial regime `modifiedNacci g t = 2 ^ t` for `t ≤ g`. -/
@[simp, grind =]
theorem modifiedNacci_of_le {g t : ℕ} (ht : t ≤ g) : modifiedNacci g t = (2 : ℤ) ^ t := by
  rw [modifiedNacci_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inr ht)).elim

/-- Degenerate boundary `g = 0`: `modifiedNacci 0 t = 2 ^ t` for all `t`. -/
@[simp, grind =]
theorem modifiedNacci_zero_left (t : ℕ) : modifiedNacci 0 t = (2 : ℤ) ^ t := by
  rw [modifiedNacci_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim

/-- Recursive regime `modifiedNacci g t = (∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (t - i)) + 2`
for `1 ≤ g` and `g < t`. -/
theorem modifiedNacci_of_gt {g t : ℕ} (hg : 1 ≤ g) (ht : g < t) :
    modifiedNacci g t = (∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (t - i)) + 2 := by
  rw [modifiedNacci_def]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- At `t = 0`, `modifiedNacci g 0 = 1` for every parameter `g`. -/
@[grind =]
theorem modifiedNacci_zero (g : ℕ) : modifiedNacci g 0 = 1 := by
  rw [modifiedNacci_of_le (Nat.zero_le g), pow_zero]

/-- At `t = 1`, `modifiedNacci g 1 = 2` whenever `1 ≤ g`. -/
theorem modifiedNacci_one {g : ℕ} (hg : 1 ≤ g) : modifiedNacci g 1 = 2 := by
  rw [modifiedNacci_of_le hg, pow_one]

/-- In the trivial `n = 0` (`g = 1`) case, `modifiedNacci 1 t = 2` for all `t ≥ 1`. -/
theorem modifiedNacci_one_of_pos {t : ℕ} (ht : 1 ≤ t) : modifiedNacci 1 t = 2 := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact modifiedNacci_one le_rfl
  · rw [modifiedNacci_of_gt le_rfl hgt]
    simp

/-! ### 4. Generalized Fibonacci ($n$-anacci) Sequence $f_t^{(n)}$ -/

/-- Generalized Fibonacci ($n$-anacci) sequence $f_t^{(n)}$ in the Cull--Flahive--Robson indexing:
for `n = 0`, identically `0`; for `n ≥ 1`, `f_0^{(n)} = 0`, `f_1^{(n)} = 1`,
`f_t^{(n)} = 2 ^ (t - 2)` for `2 ≤ t < n`, and `f_t^{(n)} = ∑ i ∈ Finset.Icc 1 n, f_{t - i}^{(n)}`
for `t ≥ max n 2` (and `t ≥ 2` when `n = 1`). -/
def nAnacci (n : ℕ) : ℕ → ℕ
  | t =>
    if n = 0 then 0
    else if t = 0 then 0
    else if t = 1 then 1
    else if t < n then 2 ^ (t - 2)
    else ∑ i ∈ (Finset.Icc 1 n).attach, nAnacci n (t - i.1)
termination_by t => t
decreasing_by
  have hi := Finset.mem_Icc.mp i.2
  omega

/-- Piecewise defining equation for `nAnacci`. -/
theorem nAnacci_def (n t : ℕ) :
    nAnacci n t =
      if n = 0 then 0
      else if t = 0 then 0
      else if t = 1 then 1
      else if t < n then 2 ^ (t - 2)
      else ∑ i ∈ Finset.Icc 1 n, nAnacci n (t - i) := by
  rw [nAnacci]
  split_ifs
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Finset.sum_attach (f := fun i ↦ nAnacci n (t - i))]

/-- For order `n = 0`, `nAnacci 0 t = 0` for all `t`. -/
@[simp, grind =]
theorem nAnacci_zero_left (t : ℕ) : nAnacci 0 t = 0 := by
  rw [nAnacci_def]
  simp

/-- At index `t = 0`, `nAnacci n 0 = 0` for every order `n`. -/
@[simp, grind =]
theorem nAnacci_zero (n : ℕ) : nAnacci n 0 = 0 := by
  rw [nAnacci_def]
  simp

/-- At index `t = 1`, `nAnacci n 1 = 1` whenever `1 ≤ n`. -/
theorem nAnacci_one {n : ℕ} (hn : 1 ≤ n) : nAnacci n 1 = 1 := by
  have hne : n ≠ 0 := by omega
  rw [nAnacci_def]
  simp [hne]

/-- Initial power-of-two regime `nAnacci n t = 2 ^ (t - 2)` for `2 ≤ t < n`. -/
theorem nAnacci_of_lt {n t : ℕ} (ht2 : 2 ≤ t) (htn : t < n) :
    nAnacci n t = 2 ^ (t - 2) := by
  have hn0 : n ≠ 0 := by omega
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  rw [nAnacci_def]
  simp [hn0, ht0, ht1, htn]

/-- Order-`n` linear recurrence `nAnacci n t = ∑ i ∈ Finset.Icc 1 n, nAnacci n (t - i)` for
`2 ≤ n` and `n ≤ t`. -/
theorem nAnacci_of_ge {n t : ℕ} (hn : 2 ≤ n) (ht : n ≤ t) :
    nAnacci n t = ∑ i ∈ Finset.Icc 1 n, nAnacci n (t - i) := by
  have hn0 : n ≠ 0 := by omega
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have hnotlt : ¬ t < n := by omega
  rw [nAnacci_def]
  simp [hn0, ht0, ht1, hnotlt]

/-- For order `n = 1`, `nAnacci 1 t = 1` for every `t ≥ 1`. -/
theorem nAnacci_one_of_pos {t : ℕ} (ht : 1 ≤ t) : nAnacci 1 t = 1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_zero_or_pos t with rfl | ht'
    · exact nAnacci_one le_rfl
    · rw [nAnacci_def]
      have hlt : ¬ t + 1 < 1 := by omega
      simp [hlt, ih ht']

/-- Bridge to the canonical `Nat.kBonacci` carrier: for every order `n ≥ 2` and index `t`,
`nAnacci n t = Nat.kBonacci n (t + n - 2)`. -/
theorem nAnacci_eq_kBonacci {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    nAnacci n t = PaperLib.Nat.kBonacci n (t + n - 2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_zero_or_pos t with rfl | ht0
    · rw [nAnacci_zero, show 0 + n - 2 = n - 2 by omega,
        PaperLib.Nat.kBonacci_eq_zero_of_lt (by omega)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht0) with rfl | ht1
      · rw [nAnacci_one (by omega), show 1 + n - 2 = n - 1 by omega,
          PaperLib.Nat.kBonacci_sub_one (by omega)]
      · rcases lt_or_ge t n with htn | htn
        · rw [nAnacci_of_lt ht1 htn, show t + n - 2 = n + (t - 2) by omega,
            PaperLib.Nat.kBonacci_add_eq_two_pow hn (by omega)]
        · rw [nAnacci_of_ge hn htn,
            PaperLib.Nat.kBonacci_eq_sum (by omega) (show n ≤ t + n - 2 by omega),
            show t + n - 2 - n = t - 2 by omega]
          refine Finset.sum_bij (fun i _ ↦ t - i + n - 2) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_Ico]
            omega
          · intro i₁ hi₁ i₂ hi₂ heq
            rw [Finset.mem_Icc] at hi₁ hi₂
            omega
          · intro j hj
            rw [Finset.mem_Ico] at hj
            refine ⟨t + n - 2 - j, ?_, ?_⟩
            · rw [Finset.mem_Icc]
              omega
            · omega
          · intro i hi
            rw [Finset.mem_Icc] at hi
            exact ih (t - i) (by omega)

/-- The $2$-anacci sequence coincides with the standard Fibonacci sequence `Nat.fib`. -/
theorem nAnacci_two_eq_fib (t : ℕ) : nAnacci 2 t = Nat.fib t := by
  rw [nAnacci_eq_kBonacci le_rfl t, show t + 2 - 2 = t by omega,
    PaperLib.Nat.kBonacci_two_eq_fib]

/-- The $3$-anacci sequence coincides with the shifted Tribonacci sequence
`Nat.tribonacci (t + 1)`. -/
theorem nAnacci_three_eq_tribonacci (t : ℕ) :
    nAnacci 3 t = PaperLib.Nat.tribonacci (t + 1) := by
  rw [nAnacci_eq_kBonacci (by omega) t, show t + 3 - 2 = t + 1 by omega,
    ← PaperLib.Nat.tribonacci_def]

/-! ### 5. Characteristic Polynomial and Generating Functions -/

/-- Characteristic polynomial `X ^ g - 2 * X ^ (g - 1) + 1` of the two-term pedigree ancestor
recurrence `A_t = 2 A_{t - 1} - A_{t - g}`. -/
noncomputable def pedigreeCharPoly (R : Type*) [CommRing R] (g : ℕ) : R[X] :=
  Polynomial.X ^ g - 2 * Polynomial.X ^ (g - 1) + 1

/-- Explicit polynomial formula for `pedigreeCharPoly`. -/
theorem pedigreeCharPoly_def (R : Type*) [CommRing R] (g : ℕ) :
    pedigreeCharPoly R g = Polynomial.X ^ g - 2 * Polynomial.X ^ (g - 1) + 1 := by
  rfl

/-- Evaluation of `pedigreeCharPoly R g` at `r : R`. -/
@[simp, grind =]
theorem eval_pedigreeCharPoly (R : Type*) [CommRing R] (g : ℕ) (r : R) :
    (pedigreeCharPoly R g).eval r = r ^ g - 2 * r ^ (g - 1) + 1 := by
  simp [pedigreeCharPoly_def]

/-- An element `r : R` is a root of `pedigreeCharPoly R g` if and only if it satisfies the
characteristic equation `r ^ g = 2 * r ^ (g - 1) - 1`. -/
theorem eval_pedigreeCharPoly_eq_zero_iff {R : Type*} [CommRing R] {g : ℕ} (r : R) :
    (pedigreeCharPoly R g).eval r = 0 ↔ r ^ g = 2 * r ^ (g - 1) - 1 := by
  rw [eval_pedigreeCharPoly]
  constructor
  · intro h
    calc
      r ^ g = (r ^ g - 2 * r ^ (g - 1) + 1) + (2 * r ^ (g - 1) - 1) := by ring
      _ = 0 + (2 * r ^ (g - 1) - 1) := by rw [h]
      _ = 2 * r ^ (g - 1) - 1 := zero_add _
  · intro h
    rw [h]
    ring

/-- Formal power series generating function `∑_{t ≥ 0} A_t X^t` of `ancestors g` over a
commutative ring `R`. -/
noncomputable def ancestorsGenSeries (R : Type*) [CommRing R] (g : ℕ) : PowerSeries R :=
  PowerSeries.mk fun t ↦ (ancestors g t : R)

/-- Explicit `PowerSeries.mk` formula for `ancestorsGenSeries`. -/
theorem ancestorsGenSeries_def (R : Type*) [CommRing R] (g : ℕ) :
    ancestorsGenSeries R g = PowerSeries.mk fun t ↦ (ancestors g t : R) := by
  rfl

/-- The `t`-th formal power series coefficient of `ancestorsGenSeries R g` is `(ancestors g t : R)`.
-/
@[simp, grind =]
theorem coeff_ancestorsGenSeries (R : Type*) [CommRing R] (g t : ℕ) :
    PowerSeries.coeff t (ancestorsGenSeries R g) = (ancestors g t : R) := by
  rw [ancestorsGenSeries_def, PowerSeries.coeff_mk]

/-- Complex analytic generating function `G_g(z) = ∑' t : ℕ, (ancestors g t : ℂ) * z ^ t` of the
pedigree ancestor sequence `ancestors g`. -/
noncomputable def ancestorsGenFun (g : ℕ) (z : ℂ) : ℂ :=
  ∑' t : ℕ, (ancestors g t : ℂ) * z ^ t

/-- Unapplied function definition of `ancestorsGenFun`. -/
theorem ancestorsGenFun_def :
    ancestorsGenFun = fun g z ↦ ∑' t : ℕ, (ancestors g t : ℂ) * z ^ t := by
  rfl

/-- Pointwise evaluation formula for `ancestorsGenFun`. -/
theorem ancestorsGenFun_apply (g : ℕ) (z : ℂ) :
    ancestorsGenFun g z = ∑' t : ℕ, (ancestors g t : ℂ) * z ^ t := by
  rfl

/-- Denominator polynomial `Q_n(X) = 1 - ∑ k ∈ Finset.Icc 1 n, X ^ k` of the rational $n$-anacci
generating function. -/
noncomputable def nAnacciDenomPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  1 - ∑ k ∈ Finset.Icc 1 n, Polynomial.X ^ k

/-- Explicit polynomial formula for `nAnacciDenomPoly`. -/
theorem nAnacciDenomPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    nAnacciDenomPoly R n = 1 - ∑ k ∈ Finset.Icc 1 n, Polynomial.X ^ k := by
  rfl

/-- Evaluation of `nAnacciDenomPoly R n` at `z : R`. -/
@[simp, grind =]
theorem eval_nAnacciDenomPoly (R : Type*) [CommRing R] (n : ℕ) (z : R) :
    (nAnacciDenomPoly R n).eval z = 1 - ∑ k ∈ Finset.Icc 1 n, z ^ k := by
  rw [nAnacciDenomPoly_def, Polynomial.eval_sub, Polynomial.eval_one, ← Polynomial.coe_evalRingHom,
    map_sum]
  simp

/-- The constant coefficient of `nAnacciDenomPoly R n` equals `1`. -/
@[simp, grind =]
theorem coeff_zero_nAnacciDenomPoly (R : Type*) [CommRing R] (n : ℕ) :
    (nAnacciDenomPoly R n).coeff 0 = 1 := by
  rw [nAnacciDenomPoly_def, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
    Polynomial.finsetSum_coeff]
  have hsum : (∑ k ∈ Finset.Icc 1 n, (Polynomial.X ^ k : R[X]).coeff 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Polynomial.coeff_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hsum, sub_zero]

/-- Formal power series generating function `∑_{t ≥ 0} f_t^{(n)} X^t` of `nAnacci n` over a
commutative semiring `R`. -/
noncomputable def nAnacciGenSeries (R : Type*) [CommSemiring R] (n : ℕ) : PowerSeries R :=
  PowerSeries.mk fun t ↦ (nAnacci n t : R)

/-- Explicit `PowerSeries.mk` formula for `nAnacciGenSeries`. -/
theorem nAnacciGenSeries_def (R : Type*) [CommSemiring R] (n : ℕ) :
    nAnacciGenSeries R n = PowerSeries.mk fun t ↦ (nAnacci n t : R) := by
  rfl

/-- The `t`-th formal power series coefficient of `nAnacciGenSeries R n` is `(nAnacci n t : R)`. -/
@[simp, grind =]
theorem coeff_nAnacciGenSeries (R : Type*) [CommSemiring R] (n t : ℕ) :
    PowerSeries.coeff t (nAnacciGenSeries R n) = (nAnacci n t : R) := by
  rw [nAnacciGenSeries_def, PowerSeries.coeff_mk]

/-- Rational generating function `F_n(z) = z / (1 - ∑ k ∈ Finset.Icc 1 n, z ^ k)` of the $n$-anacci
sequence over `ℂ`. -/
noncomputable def nAnacciRational (n : ℕ) (z : ℂ) : ℂ :=
  z / (1 - ∑ k ∈ Finset.Icc 1 n, z ^ k)

/-- Unapplied function definition of `nAnacciRational`. -/
theorem nAnacciRational_def :
    nAnacciRational = fun n z ↦ z / (1 - ∑ k ∈ Finset.Icc 1 n, z ^ k) := by
  rfl

/-- Pointwise evaluation formula for `nAnacciRational`. -/
@[simp, grind =]
theorem nAnacciRational_apply (n : ℕ) (z : ℂ) :
    nAnacciRational n z = z / (1 - ∑ k ∈ Finset.Icc 1 n, z ^ k) := by
  rfl

/-- Expression of `nAnacciRational n z` with denominator `(nAnacciDenomPoly ℂ n).eval z`. -/
theorem nAnacciRational_eq_div_eval (n : ℕ) (z : ℂ) :
    nAnacciRational n z = z / (nAnacciDenomPoly ℂ n).eval z := by
  rw [nAnacciRational_apply, eval_nAnacciDenomPoly]

end Papers.arxiv_2506_16577
