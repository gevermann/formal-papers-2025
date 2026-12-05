module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Levent Kargın, Mümün Can,
   "Partial Deranged Bell Numbers and Their Combinatorial Properties", arXiv:2507.21643 (v1),
   https://arxiv.org/abs/2507.21643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_21643.MellinGenerating

import PaperLib.Combinatorics.Derangements.Analytic
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Complementary Bell Differences, Wilf's Conjecture, and Dobinski–Gross Series

This module formalizes the complementary Bell difference formulas, Wilf's conjecture equivalences,
ordered Bell convolution recurrence, and Dobinski–Gross infinite series representations for the
$r$-partial deranged Bell numbers in `arXiv:2507.21643v1` under standard Lean axioms:

1. **Complementary Bell difference identities and Wilf's conjecture**: The general difference
   formula for $\tilde{w}_{n, r} - (r + 1)\tilde{w}_{n, r + 1}$ in terms of complementary Bell
   numbers, the $r = 0$ identity $\tilde{w}_{n, 0} - \tilde{w}_{n, 1} = \tilde{\phi}_n$, the
   sign-repaired $r = 1$ identities with counterexamples to the printed signs, and equivalent
   reformulations of `Nat.WilfBellConjecture`.
2. **Ordered Bell convolution recurrence**: Convolution of ordered Bell numbers with
   $\tilde{w}_{j, r} - (r + 1)\tilde{w}_{j, r + 1}$ via complementary $r$-Bell numbers and Mező's
   shift identity.
3. **Dobinski–Gross infinite series**: Convergent alternating factorial and dyadic infinite series
   in terms of `Nat.shiftedOrderedBell` and `Nat.complementaryRBell`, together with their $r = 0$
   specializations for deranged Bell numbers.

## Main declarations

- `Papers.«arxiv-2507.21643».partialDerangedBell_sub_succ_mul_eq_sum_complementaryBell`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_zero_sub_one_eq_complementaryBell`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_one_sub_two_mul_two`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_zero_sub_two_mul_two`,
  `Papers.«arxiv-2507.21643».complementaryBell_eq_two_mul_partialDerangedBell_two_sub_zero`:
  complementary Bell difference relations.
- `Papers.«arxiv-2507.21643».counterexample_remark_one_first`,
  `Papers.«arxiv-2507.21643».counterexample_remark_one_second`,
  `Papers.«arxiv-2507.21643».counterexample_abstract_shifted_sign`: counterexamples for the sign
  discrepancy at $x = -1$.
- `Papers.«arxiv-2507.21643».wilfBellConjecture_iff_partialDerangedBell_zero_ne_one`,
  `Papers.«arxiv-2507.21643».wilfBellConjecture_iff_partialDerangedBell_zero_ne_two_mul_two`:
  reformulations of `Nat.WilfBellConjecture`.
- `Papers.«arxiv-2507.21643».succ_mul_partialDerangedBell_succ_eq_sum_orderedBell`,
  `Papers.«arxiv-2507.21643».sum_alternating_tsum_rOrderedBell_eq`,
  `Papers.«arxiv-2507.21643».sum_alternating_tsum_complementaryRBell_eq`,
  `Papers.«arxiv-2507.21643».hasSum_alternating_rOrderedBell_div_factorial`,
  `Papers.«arxiv-2507.21643».hasSum_complementaryRBell_div_two_pow`: ordered Bell convolution and
  Dobinski–Gross infinite series.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Abstract & Section 1.3 (`DKC-.tex` L60–64, L159–166, L226–236):
  `complementaryBell_eq_two_mul_partialDerangedBell_two_sub_zero`,
  `wilfBellConjecture_iff_partialDerangedBell_zero_ne_one`,
  `wilfBellConjecture_iff_partialDerangedBell_zero_ne_two_mul_two`.
- Section 2, Theorem 3 & Remark 1 (`\label{Prop:difw}`, `DKC-.tex` L475–529):
  `factorial_mul_partialDerangedBell_sub_succ_div_exp`,
  `partialDerangedBell_sub_succ_mul_eq_sum_complementaryBell`,
  `partialDerangedBell_zero_sub_one_eq_complementaryBell`,
  `partialDerangedBell_one_sub_two_mul_two`, `partialDerangedBell_zero_sub_two_mul_two`,
  `counterexample_remark_one_first`, `counterexample_remark_one_second`,
  `counterexample_abstract_shifted_sign`.
- Section 2, Theorem 4 (`\label{teo2}`, `DKC-.tex` L533–593):
  `factorial_mul_partialDerangedBell_eq_sum_orderedBell_mul_complementaryRBell`,
  `succ_mul_partialDerangedBell_succ_eq_sum_orderedBell`.
- Section 2, Theorem 5 (`DKC-.tex` L603–655):
  `summable_alternating_rOrderedBell_div_factorial`, `sum_alternating_tsum_rOrderedBell_eq`,
  `summable_complementaryRBell_div_two_pow`, `sum_alternating_tsum_complementaryRBell_eq`,
  `hasSum_alternating_rOrderedBell_div_factorial`, `tsum_alternating_rOrderedBell_div_factorial`,
  `hasSum_complementaryRBell_div_two_pow`, `tsum_complementaryRBell_div_two_pow`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped ContDiff Finset PowerSeries Topology

private lemma eqOn_eulerDeriv_iterate {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g U) (n : ℕ) :
    Set.EqOn (Real.eulerDeriv^[n] f) (Real.eulerDeriv^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Real.eulerDeriv_apply,
      Real.eulerDeriv_apply,
      (Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hx, ih⟩).deriv_eq]

private lemma eqOn_eulerDeriv {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g U) {x : ℝ} (hx : x ∈ U) :
    Real.eulerDeriv f x = Real.eulerDeriv g x :=
  eqOn_eulerDeriv_iterate hU hfg 1 hx

private lemma contDiffOn_eulerDeriv {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (Real.eulerDeriv f) U := by
  rw [(funext (Real.eulerDeriv_apply f) : Real.eulerDeriv f = fun x ↦ x * deriv f x)]
  exact contDiffOn_id.mul ((contDiffOn_infty_iff_deriv_of_isOpen hU).1 hf).2

private lemma contDiffOn_eulerDeriv_iterate {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) : ContDiffOn ℝ ∞ (Real.eulerDeriv^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiffOn_eulerDeriv hU ih

private lemma differentiableAt_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  ((contDiffOn_infty_iff_deriv_of_isOpen hU).1 hf).1.differentiableAt (hU.mem_nhds hx)

private lemma eulerDeriv_add_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Real.eulerDeriv (fun y ↦ f y + g y) x = Real.eulerDeriv f x + Real.eulerDeriv g x := by
  simp only [Real.eulerDeriv_apply, deriv_fun_add hf hg, mul_add]

private lemma eulerDeriv_sub_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Real.eulerDeriv (fun y ↦ f y - g y) x = Real.eulerDeriv f x - Real.eulerDeriv g x := by
  simp only [Real.eulerDeriv_apply, deriv_fun_sub hf hg, mul_sub]

private lemma eulerDeriv_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Real.eulerDeriv (fun y ↦ c * f y) x = c * Real.eulerDeriv f x := by
  simp only [Real.eulerDeriv_apply, deriv_const_mul_field', mul_left_comm]

private lemma eulerDeriv_iterate_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Real.eulerDeriv^[n] (fun y ↦ c * f y) x = c * Real.eulerDeriv^[n] f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      (funext ih : Real.eulerDeriv^[n] (fun y ↦ c * f y) = fun y ↦ c * Real.eulerDeriv^[n] f y),
      eulerDeriv_const_mul]

private lemma eulerDeriv_iterate_add {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    Real.eulerDeriv^[n] (fun y ↦ f y + g y) x =
      Real.eulerDeriv^[n] f x + Real.eulerDeriv^[n] g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', eqOn_eulerDeriv hU (fun y hy ↦ ih hy) hx,
      eulerDeriv_add_at
        (differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hf n) hx)
        (differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hg n) hx),
      ← Function.iterate_succ_apply' Real.eulerDeriv n,
      ← Function.iterate_succ_apply' Real.eulerDeriv n]

private lemma eulerDeriv_iterate_sub {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    Real.eulerDeriv^[n] (fun y ↦ f y - g y) x =
      Real.eulerDeriv^[n] f x - Real.eulerDeriv^[n] g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', eqOn_eulerDeriv hU (fun y hy ↦ ih hy) hx,
      eulerDeriv_sub_at
        (differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hf n) hx)
        (differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hg n) hx),
      ← Function.iterate_succ_apply' Real.eulerDeriv n,
      ← Function.iterate_succ_apply' Real.eulerDeriv n]

private lemma eulerDeriv_iterate_finset_sum {ι : Type*} (s : Finset ι) {U : Set ℝ}
    (hU : IsOpen U) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) (n : ℕ)
    {x : ℝ} (hx : x ∈ U) :
    Real.eulerDeriv^[n] (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, Real.eulerDeriv^[n] (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [(by ext; simp : (fun _ : ℝ ↦ (0 : ℝ)) = fun y : ℝ ↦ (0 : ℝ) * y),
      eulerDeriv_iterate_const_mul, zero_mul]
  | insert a s ha ih =>
    have hstep : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    have hsum : ContDiffOn ℝ ∞ (fun y ↦ ∑ i ∈ s, f i y) U :=
      ContDiffOn.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hstep, eulerDeriv_iterate_add hU (hf a (Finset.mem_insert_self a s)) hsum n hx,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]


private lemma contDiffOn_inv_two_sub :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ 1 / (2 - x)) (Set.Iio 2) :=
  contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ sub_ne_zero.2 hx.ne'


/-! ### 3. Complementary Bell difference formulas and Wilf's conjecture -/

/-- Mellin difference identity
$\frac{1}{e}\bigl(r!\,\tilde{w}_{n, r} - (r + 1)!\,\tilde{w}_{n, r + 1}\bigr) =
\left.(xD)^n((x - 1)^r e^{-x})\right|_{x=1}$. -/
theorem factorial_mul_partialDerangedBell_sub_succ_div_exp (n r : ℕ) :
    ((r.factorial : ℝ) * (partialDerangedBell n r : ℝ) -
        ((r + 1).factorial : ℝ) * (partialDerangedBell n (r + 1) : ℝ)) / Real.exp 1 =
      Real.eulerDeriv^[n] (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x)) 1 := by
  let f : ℕ → ℝ → ℝ := fun m x ↦ (x - 1) ^ m * Real.exp (-x) / (2 - x)
  have hf_smooth : ∀ m : ℕ, ContDiffOn ℝ ∞ (f m) (Set.Iio 2) := fun m ↦
    (((contDiffOn_id.sub contDiffOn_const).pow m).mul
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn).div
      (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ sub_ne_zero.2 hx.ne'
  have hval : ∀ m : ℕ,
      (m.factorial : ℝ) * (partialDerangedBell n m : ℝ) / Real.exp 1 =
        Real.eulerDeriv^[n] (f m) 1 := fun m ↦ by
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    rw [partialDerangedBell_eq_eulerDeriv_iterate n m]; dsimp only [f]; field_simp [hmfac, hexp]
  have h1 : (1 : ℝ) ∈ Set.Iio (2 : ℝ) := by norm_num
  have hdiff_eq : Set.EqOn (fun x : ℝ ↦ f r x - f (r + 1) x)
      (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x)) (Set.Iio 2) := fun x hx ↦ by
    have hne : 2 - x ≠ 0 := sub_ne_zero.2 hx.ne'
    dsimp only [f]; rw [pow_succ]; field_simp [hne]; ring
  rw [sub_div, hval r, hval (r + 1),
    ← eulerDeriv_iterate_sub isOpen_Iio (hf_smooth r) (hf_smooth (r + 1)) n h1,
    eqOn_eulerDeriv_iterate isOpen_Iio hdiff_eq n h1]

/-- Difference identity relating $r$-partial deranged Bell numbers to complementary Bell numbers:
$\tilde{w}_{n, r} - (r + 1)\tilde{w}_{n, r + 1} =
\sum_{k=r}^n \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{r} \tilde{\phi}_{n - k}$. -/
theorem partialDerangedBell_sub_succ_mul_eq_sum_complementaryBell (n r : ℕ) :
    (partialDerangedBell n r : ℤ) - ((r + 1 : ℕ) : ℤ) * (partialDerangedBell n (r + 1) : ℤ) =
      ∑ k ∈ Finset.Icc r n,
        (n.choose k : ℤ) * (k.stirlingSecond r : ℤ) * (n - k).complementaryBell := by
  have hreal :
      (partialDerangedBell n r : ℝ) - ((r + 1 : ℕ) : ℝ) * (partialDerangedBell n (r + 1) : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (k.stirlingSecond r : ℝ) * ((n - k).complementaryBell : ℝ) := by
    have hmellin := factorial_mul_partialDerangedBell_sub_succ_div_exp n r
    have hcomm : (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x)) =
        fun x : ℝ ↦ Real.exp (-x) * (x - 1) ^ r := by ext; ring
    have hexp_neg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.exp (-x)) Set.univ :=
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    have hpow : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x - 1) ^ r) Set.univ :=
      (contDiffOn_id.sub contDiffOn_const).pow r
    rw [hcomm, eulerDeriv_iterate_mul isOpen_univ hexp_neg hpow n (Set.mem_univ 1)] at hmellin
    have hrhs :
        ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (Real.eulerDeriv^[n - k] (fun x ↦ Real.exp (-x)) 1) *
              (Real.eulerDeriv^[k] (fun x ↦ (x - 1) ^ r) 1) =
          (r.factorial : ℝ) / Real.exp 1 *
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (k.stirlingSecond r : ℝ) * ((n - k).complementaryBell : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eulerDeriv_iterate_exp_neg_one, eulerDeriv_iterate_sub_one_pow_one, Real.exp_neg,
        div_eq_mul_inv]
      ring
    rw [hrhs, Nat.factorial_succ, Nat.cast_mul] at hmellin
    have hrfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
    have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    apply mul_left_cancel₀ (div_ne_zero hrfac hexp)
    rw [← hmellin]
    ring
  have hint :
      (partialDerangedBell n r : ℤ) - ((r + 1 : ℕ) : ℤ) * (partialDerangedBell n (r + 1) : ℤ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * (k.stirlingSecond r : ℤ) * (n - k).complementaryBell := by
    exact_mod_cast hreal
  rw [hint]
  symm
  refine Finset.sum_subset
      (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
      fun k hk hnot ↦ ?_
  have hlt : k < r := by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Finset.mem_Icc, not_and_or] at hnot; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]

/-- The $r = 0$ specialization $\tilde{w}_{n, 0} - \tilde{w}_{n, 1} = \tilde{\phi}_n$. -/
theorem partialDerangedBell_zero_sub_one_eq_complementaryBell (n : ℕ) :
    (partialDerangedBell n 0 : ℤ) - (partialDerangedBell n 1 : ℤ) = n.complementaryBell := by
  have h := partialDerangedBell_sub_succ_mul_eq_sum_complementaryBell n 0
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ'] at h
  have htail : ∑ k ∈ Finset.range n,
      (n.choose (k + 1) : ℤ) * ((k + 1).stirlingSecond 0 : ℤ) *
        (n - (k + 1)).complementaryBell = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [Nat.stirlingSecond_succ_zero]
  rw [htail] at h
  simpa using h

/-- Sign-corrected $r = 1$ difference identity
$\tilde{w}_{n, 1} - 2\tilde{w}_{n, 2} = -\tilde{\phi}_{n + 1} - \tilde{\phi}_n$. -/
theorem partialDerangedBell_one_sub_two_mul_two (n : ℕ) :
    (partialDerangedBell n 1 : ℤ) - 2 * (partialDerangedBell n 2 : ℤ) =
      -(n + 1).complementaryBell - n.complementaryBell := by
  have h := partialDerangedBell_sub_succ_mul_eq_sum_complementaryBell n 1
  have hsum_full :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (n - k).complementaryBell =
        -(n + 1).complementaryBell := by
    rw [← Finset.sum_range_reflect (fun k ↦ (n.choose k : ℤ) * (n - k).complementaryBell) (n + 1)]
    simp only [Nat.add_one_sub_one]
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
            (n.choose (n - j) : ℤ) * (n - (n - j)).complementaryBell =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * j.complementaryBell :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [Nat.choose_symm hjn, Nat.sub_sub_self hjn]
    rw [hcongr, Nat.sum_choose_mul_complementaryBell]
  rw [Finset.sum_range_succ'] at hsum_full
  have hIcc :
      ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℤ) * (k.stirlingSecond 1 : ℤ) * (n - k).complementaryBell =
        ∑ j ∈ Finset.range n,
          (n.choose (j + 1) : ℤ) * (n - (j + 1)).complementaryBell := by
    have hext :
        ∑ k ∈ Finset.Icc 1 n,
            (n.choose k : ℤ) * (k.stirlingSecond 1 : ℤ) * (n - k).complementaryBell =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℤ) * (k.stirlingSecond 1 : ℤ) * (n - k).complementaryBell := by
      refine Finset.sum_subset
          (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
          fun k hk hnot ↦ ?_
      have hk0 : k = 0 := by
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [Finset.mem_Icc, not_and_or] at hnot; omega
      subst hk0; simp
    rw [hext, Finset.sum_range_succ', Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.stirlingSecond_one_right, Nat.cast_one, mul_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hsum_full
  have h1 : ((1 + 1 : ℕ) : ℤ) = 2 := by norm_num
  rw [h1, hIcc] at h
  linarith

/-- Sign-corrected relation $\tilde{w}_{n, 0} - 2\tilde{w}_{n, 2} = -\tilde{\phi}_{n + 1}$. -/
theorem partialDerangedBell_zero_sub_two_mul_two (n : ℕ) :
    (partialDerangedBell n 0 : ℤ) - 2 * (partialDerangedBell n 2 : ℤ) =
      -(n + 1).complementaryBell := by
  linarith [partialDerangedBell_zero_sub_one_eq_complementaryBell n,
    partialDerangedBell_one_sub_two_mul_two n]

/-- Shifted complementary Bell identity
$\tilde{\phi}_n = 2\tilde{w}_{n - 1, 2} - \tilde{w}_{n - 1, 0}$ for all $n \ge 1$. -/
theorem complementaryBell_eq_two_mul_partialDerangedBell_two_sub_zero {n : ℕ} (hn : 1 ≤ n) :
    n.complementaryBell =
      2 * (partialDerangedBell (n - 1) 2 : ℤ) - (partialDerangedBell (n - 1) 0 : ℤ) := by
  have h := partialDerangedBell_zero_sub_two_mul_two (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  linarith

/-- Counterexample at $n = 2$ to the printed sign in
$\tilde{w}_{n, 1} - 2\tilde{w}_{n, 2} = \tilde{\phi}_{n + 1} - \tilde{\phi}_n$. -/
theorem counterexample_remark_one_first :
    (partialDerangedBell 2 1 : ℤ) - 2 * (partialDerangedBell 2 2 : ℤ) ≠
      (3 : ℕ).complementaryBell - (2 : ℕ).complementaryBell := by
  rw [partialDerangedBell_one_sub_two_mul_two 2, Nat.complementaryBell_three,
    Nat.complementaryBell_two]
  decide

/-- Counterexample at $n = 2$ to the printed sign in
$\tilde{w}_{n, 0} - 2\tilde{w}_{n, 2} = \tilde{\phi}_{n + 1}$. -/
theorem counterexample_remark_one_second :
    (partialDerangedBell 2 0 : ℤ) - 2 * (partialDerangedBell 2 2 : ℤ) ≠
      (3 : ℕ).complementaryBell := by
  rw [partialDerangedBell_zero_sub_two_mul_two 2, Nat.complementaryBell_three]
  decide

/-- Counterexample at $n = 3$ to the shifted sign
$\tilde{\phi}_n = \tilde{w}_{n - 1, 0} - 2\tilde{w}_{n - 1, 2}$. -/
theorem counterexample_abstract_shifted_sign :
    (3 : ℕ).complementaryBell ≠
      (partialDerangedBell (3 - 1) 0 : ℤ) - 2 * (partialDerangedBell (3 - 1) 2 : ℤ) := by
  change (3 : ℕ).complementaryBell ≠
    (partialDerangedBell 2 0 : ℤ) - 2 * (partialDerangedBell 2 2 : ℤ)
  rw [partialDerangedBell_zero_sub_two_mul_two 2, Nat.complementaryBell_three]
  decide

/-- Equivalent reformulation of Wilf's conjecture (`Nat.WilfBellConjecture`) in terms of the
non-coincidence $\tilde{w}_{n, 0} \ne \tilde{w}_{n, 1}$ for all $n \ne 2$. -/
theorem wilfBellConjecture_iff_partialDerangedBell_zero_ne_one :
    Nat.WilfBellConjecture ↔
      ∀ n : ℕ, n ≠ 2 → partialDerangedBell n 0 ≠ partialDerangedBell n 1 := by
  rw [Nat.wilfBellConjecture_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← partialDerangedBell_zero_sub_one_eq_complementaryBell n, sub_ne_zero, Int.ofNat_inj.ne]

/-- Equivalent reformulation of Wilf's conjecture (`Nat.WilfBellConjecture`) in terms of
$\tilde{w}_{n - 1, 0} \ne 2\tilde{w}_{n - 1, 2}$ for all $n \ge 1$ with $n \ne 2$. -/
theorem wilfBellConjecture_iff_partialDerangedBell_zero_ne_two_mul_two :
    Nat.WilfBellConjecture ↔
      ∀ n : ℕ, 1 ≤ n → n ≠ 2 →
        partialDerangedBell (n - 1) 0 ≠ 2 * partialDerangedBell (n - 1) 2 := by
  rw [Nat.wilfBellConjecture_iff]
  constructor
  · intro hwilf n hn1 hne2 heq
    apply hwilf n hne2
    rw [complementaryBell_eq_two_mul_partialDerangedBell_two_sub_zero hn1]
    have heq' : (partialDerangedBell (n - 1) 0 : ℤ) =
        2 * (partialDerangedBell (n - 1) 2 : ℤ) := by exact_mod_cast heq
    linarith
  · intro h n hne2
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [Nat.complementaryBell_zero]; decide
    · rw [complementaryBell_eq_two_mul_partialDerangedBell_two_sub_zero hn1]
      have hne := h n hn1 hne2
      omega

/-! ### 4. Ordered Bell convolution identity -/

/-- Expression of $r!\,\tilde{w}_{n, r}$ as a double sum over ordered Bell numbers and
complementary $r$-Bell numbers. -/
theorem factorial_mul_partialDerangedBell_eq_sum_orderedBell_mul_complementaryRBell (n r : ℕ) :
    (r.factorial : ℤ) * (partialDerangedBell n r : ℤ) =
      ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) * Nat.complementaryRBell i j := by
  have hreal :
      (r.factorial : ℝ) * (partialDerangedBell n r : ℝ) =
        ∑ i ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - i) * (r.choose i : ℝ) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell i j : ℝ) := by
    have hlem := partialDerangedBell_eq_eulerDeriv_iterate n r
    have hrfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
    have hmul : (r.factorial : ℝ) * (partialDerangedBell n r : ℝ) =
        Real.exp 1 *
          Real.eulerDeriv^[n] (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x) / (2 - x)) 1 := by
      rw [hlem]; field_simp [hrfac]
    have hdecomp : (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x) / (2 - x)) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range (r + 1),
          ((-1 : ℝ) ^ (r - i) * (r.choose i : ℝ)) * ((1 / (2 - x)) * (x ^ i * Real.exp (-x))) := by
      ext x; rw [sub_eq_add_neg, add_pow, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (1 : ℝ) ∈ Set.Iio (2 : ℝ) := by norm_num
    have hexp_pow : ∀ i : ℕ, ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ i * Real.exp (-x)) (Set.Iio 2) :=
      fun i ↦ (contDiffOn_id.pow i).mul (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    have hterm : ∀ i ∈ Finset.range (r + 1), ContDiffOn ℝ ∞
        (fun x ↦ ((-1 : ℝ) ^ (r - i) * (r.choose i : ℝ)) *
          ((1 / (2 - x)) * (x ^ i * Real.exp (-x)))) (Set.Iio 2) :=
      fun i _ ↦ contDiffOn_const.mul (contDiffOn_inv_two_sub.mul (hexp_pow i))
    rw [hmul, hdecomp,
      eulerDeriv_iterate_finset_sum (Finset.range (r + 1)) isOpen_Iio _ hterm n h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eulerDeriv_iterate_const_mul,
      eulerDeriv_iterate_mul isOpen_Iio contDiffOn_inv_two_sub (hexp_pow i) n h1]
    have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    rw [← mul_assoc, mul_comm (Real.exp 1), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eulerDeriv_iterate_inv_two_sub_one, eulerDeriv_iterate_pow_mul_exp_neg_one]
    linear_combination ((n.choose j : ℝ) * ((n - j).orderedBell : ℝ) *
      (Nat.complementaryRBell i j : ℝ)) * hexp1
  exact_mod_cast hreal

private lemma sum_alternating_complementaryRBell (j r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) *
        Nat.complementaryRBell i j =
      (r.factorial : ℤ) * ((partialDerangedBell j r : ℤ) -
        ((r + 1 : ℕ) : ℤ) * (partialDerangedBell j (r + 1) : ℤ)) := by
  have h1 : ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) *
        Nat.complementaryRBell i j =
      ∑ k ∈ Finset.range (j + 1), ((j.choose k : ℤ) * (j - k).complementaryBell) *
        ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * (i : ℤ) ^ k := by
    simp_rw [Nat.complementaryRBell_eq_sum_choose_mul_complementaryBell, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ k ∈ Finset.range (j + 1), ((j.choose k : ℤ) * (j - k).complementaryBell) *
        (∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * (i : ℤ) ^ k) =
      (r.factorial : ℤ) * ∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℤ) * (k.stirlingSecond r : ℤ) * (j - k).complementaryBell := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.factorial_mul_stirlingSecond_eq_alternating_sum k r]; push_cast; ring
  rw [h1, h2, partialDerangedBell_sub_succ_mul_eq_sum_complementaryBell j r]
  congr 1; symm
  refine Finset.sum_subset
      (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
      fun k hk hnot ↦ ?_
  have hlt : k < r := by
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Finset.mem_Icc, not_and_or] at hnot; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]

private lemma partialDerangedBell_eq_sum_orderedBell_mul_sub (n r : ℕ) :
    (partialDerangedBell n r : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) *
        ((partialDerangedBell j r : ℤ) -
          ((r + 1 : ℕ) : ℤ) * (partialDerangedBell j (r + 1) : ℤ)) := by
  have h := factorial_mul_partialDerangedBell_eq_sum_orderedBell_mul_complementaryRBell n r
  have hswap :
      (∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) * Nat.complementaryRBell i j) =
        (r.factorial : ℤ) * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) *
            ((partialDerangedBell j r : ℤ) -
              ((r + 1 : ℕ) : ℤ) * (partialDerangedBell j (r + 1) : ℤ)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := sum_alternating_complementaryRBell j r
    calc ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) *
          ((n.choose j : ℤ) * ((n - j).orderedBell : ℤ) * Nat.complementaryRBell i j)
        = (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) *
            ∑ i ∈ Finset.range (r + 1),
              (-1 : ℤ) ^ (r - i) * (r.choose i : ℤ) * Nat.complementaryRBell i j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (r.factorial : ℤ) * ((n.choose j : ℤ) * ((n - j).orderedBell : ℤ) *
            ((partialDerangedBell j r : ℤ) -
              ((r + 1 : ℕ) : ℤ) * (partialDerangedBell j (r + 1) : ℤ))) := by rw [hj]; ring
  rw [hswap] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)) h

/-- Binomial convolution expressing $(r + 1)\tilde{w}_{n, r + 1}$ in terms of ordered Bell numbers
and $\tilde{w}_{j, r} - (r + 1)\tilde{w}_{j, r + 1}$ for $n \ge r + 1$. -/
theorem succ_mul_partialDerangedBell_succ_eq_sum_orderedBell {n r : ℕ} (hn : r + 1 ≤ n) :
    ((r + 1 : ℕ) : ℤ) * (partialDerangedBell n (r + 1) : ℤ) =
      ∑ j ∈ Finset.Icc r (n - 1),
        (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) *
          ((partialDerangedBell j r : ℤ) -
            ((r + 1 : ℕ) : ℤ) * (partialDerangedBell j (r + 1) : ℤ)) := by
  have h := partialDerangedBell_eq_sum_orderedBell_mul_sub n r
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.orderedBell_zero] at h
  simp only [Nat.cast_one, one_mul] at h
  have hrange : ((r + 1 : ℕ) : ℤ) * (partialDerangedBell n (r + 1) : ℤ) =
      ∑ j ∈ Finset.range n, (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) *
        ((partialDerangedBell j r : ℤ) -
          ((r + 1 : ℕ) : ℤ) * (partialDerangedBell j (r + 1) : ℤ)) := by linarith
  rw [hrange]; symm
  refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_range.2 (lt_of_le_of_lt (Finset.mem_Icc.1 hj).2 (by omega)))
      fun j hj hnot ↦ ?_
  have hlt : j < r := by
    have := Finset.mem_range.1 hj
    rw [Finset.mem_Icc, not_and_or] at hnot; omega
  rw [partialDerangedBell_eq_zero_of_lt hlt,
    partialDerangedBell_eq_zero_of_lt (lt_trans hlt (Nat.lt_succ_self r))]
  simp

/-! ### 5. Dobinski–Gross infinite series representations -/

private lemma hasSum_alternating_descFactorial_div_factorial (s : ℕ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ) * (j.descFactorial s : ℝ))
      ((-1 : ℝ) ^ s * Real.exp (-1)) := by
  have hexp : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul, mul_comm] using NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have hshift :
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + s) / ((k + s).factorial : ℝ) *
        ((k + s).descFactorial s : ℝ)) ((-1 : ℝ) ^ s * Real.exp (-1)) := by
    convert hexp.mul_left ((-1 : ℝ) ^ s) using 1
    ext k
    have hfac_nat : (k + s).descFactorial s * k.factorial = (k + s).factorial := by
      calc (k + s).descFactorial s * k.factorial
          = (k + s).choose s * s.factorial * (k + s - s).factorial := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel]; ring
        _ = (k + s).factorial := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left s k)
    have hfac_real : ((k + s).descFactorial s : ℝ) * (k.factorial : ℝ) =
        ((k + s).factorial : ℝ) := by exact_mod_cast hfac_nat
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hks_ne : ((k + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k + s))
    rw [pow_add, ← hfac_real]; field_simp [hk_ne, hks_ne]
  rw [← hasSum_nat_add_iff' s]
  have hinit : ∑ j ∈ Finset.range s,
      (-1 : ℝ) ^ j / (j.factorial : ℝ) * (j.descFactorial s : ℝ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hj), Nat.cast_zero, mul_zero]
  simpa [hinit] using hshift

private lemma hasSum_alternating_pow_div_factorial (q : ℕ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ) * (j : ℝ) ^ q)
      (Real.exp (-1) * (q.complementaryBell : ℝ)) := by
  have hpow : ∀ j : ℕ,
      (j : ℝ) ^ q =
        ∑ s ∈ Finset.range (q + 1), (q.stirlingSecond s : ℝ) * (j.descFactorial s : ℝ) := by
    intro j
    have h := congrArg (Polynomial.eval (j : ℝ)) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ q)
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at h
    rw [h]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Polynomial.eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial]
  have hsum :
      HasSum (fun j : ℕ ↦ ∑ s ∈ Finset.range (q + 1),
          (q.stirlingSecond s : ℝ) *
            ((-1 : ℝ) ^ j / (j.factorial : ℝ) * (j.descFactorial s : ℝ)))
        (∑ s ∈ Finset.range (q + 1),
          (q.stirlingSecond s : ℝ) * ((-1 : ℝ) ^ s * Real.exp (-1))) :=
    hasSum_sum fun s _ ↦ (hasSum_alternating_descFactorial_div_factorial s).mul_left _
  convert hsum using 1
  · ext j; rw [hpow j, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  · rw [Nat.complementaryBell_def, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by push_cast; ring

private lemma hasSum_alternating_add_pow_div_factorial (m p : ℕ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ) * ((m + j : ℕ) : ℝ) ^ p)
      (Real.exp (-1) * (Nat.complementaryRBell m p : ℝ)) := by
  have hsum :
      HasSum (fun j : ℕ ↦ ∑ k ∈ Finset.range (p + 1),
          ((p.choose k : ℝ) * (m : ℝ) ^ k) *
            ((-1 : ℝ) ^ j / (j.factorial : ℝ) * (j : ℝ) ^ (p - k)))
        (∑ k ∈ Finset.range (p + 1),
          ((p.choose k : ℝ) * (m : ℝ) ^ k) *
            (Real.exp (-1) * ((p - k).complementaryBell : ℝ))) :=
    hasSum_sum fun k _ ↦ (hasSum_alternating_pow_div_factorial (p - k)).mul_left _
  convert hsum using 1
  · ext j; rw [Nat.cast_add, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Nat.complementaryRBell_eq_sum_choose_mul_complementaryBell, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma hasSum_alternating_rOrderedBell_div_factorial_aux (n m : ℕ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ) * (Nat.shiftedOrderedBell (m + j) n : ℝ))
      (Real.exp (-1) * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell m j : ℝ)) := by
  have hsum :
      HasSum (fun j : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) * (l.orderedBell : ℝ)) *
            ((-1 : ℝ) ^ j / (j.factorial : ℝ) * ((m + j : ℕ) : ℝ) ^ (n - l)))
        (∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) * (l.orderedBell : ℝ)) *
            (Real.exp (-1) * (Nat.complementaryRBell m (n - l) : ℝ))) :=
    hasSum_sum fun l _ ↦ (hasSum_alternating_add_pow_div_factorial m (n - l)).mul_left _
  convert hsum using 1
  · ext j; rw [Nat.shiftedOrderedBell_eq_sum_choose_mul_orderedBell, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
  · rw [← Finset.sum_range_reflect
        (fun j ↦ (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell m j : ℝ))
        (n + 1),
      Finset.mul_sum]
    simp only [Nat.add_one_sub_one]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [Nat.choose_symm hln, Nat.sub_sub_self hln]; ring

/-- Summability of the alternating factorial series
$\sum_{j=0}^\infty \frac{(-1)^j}{j!} w_{n, m + j}$ for all $n, m \in \mathbb{N}$. -/
theorem summable_alternating_rOrderedBell_div_factorial (n m : ℕ) :
    Summable (fun j : ℕ ↦
      (-1 : ℝ) ^ j / (j.factorial : ℝ) * (Nat.shiftedOrderedBell (m + j) n : ℝ)) :=
  (hasSum_alternating_rOrderedBell_div_factorial_aux n m).summable

/-- Dobinski–Gross alternating factorial series formula for `partialDerangedBell n r` in terms of
$r$-ordered Bell numbers `Nat.shiftedOrderedBell`:
$\sum_{i=0}^r (-1)^{r - i} \binom{r}{i} \sum_{j=0}^\infty \frac{(-1)^j}{j!} w_{n, i + j} =
\frac{r!}{e} \tilde{w}_{n, r}$. -/
theorem sum_alternating_tsum_rOrderedBell_eq (n r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - i) * (r.choose i : ℝ) *
        ∑' j : ℕ, (-1 : ℝ) ^ j / (j.factorial : ℝ) * (Nat.shiftedOrderedBell (i + j) n : ℝ)) =
      (r.factorial : ℝ) / Real.exp 1 * (partialDerangedBell n r : ℝ) := by
  have htsum : ∀ i : ℕ,
      (∑' j : ℕ, (-1 : ℝ) ^ j / (j.factorial : ℝ) * (Nat.shiftedOrderedBell (i + j) n : ℝ)) =
        Real.exp (-1) * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell i j : ℝ) :=
    fun i ↦ (hasSum_alternating_rOrderedBell_div_factorial_aux n i).tsum_eq
  simp_rw [htsum]
  have hident := congrArg (Int.cast (R := ℝ))
    (factorial_mul_partialDerangedBell_eq_sum_orderedBell_mul_complementaryRBell n r)
  push_cast at hident
  calc (∑ i ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - i) * (r.choose i : ℝ) *
        (Real.exp (-1) * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell i j : ℝ)))
      = Real.exp (-1) *
          ∑ i ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - i) * (r.choose i : ℝ) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) *
                (Nat.complementaryRBell i j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = Real.exp (-1) * ((r.factorial : ℝ) * (partialDerangedBell n r : ℝ)) := by rw [← hident]
    _ = (r.factorial : ℝ) / Real.exp 1 * (partialDerangedBell n r : ℝ) := by
          rw [Real.exp_neg, div_eq_mul_inv]; ring

private lemma sum_choose_complementaryBell_mul_rOrderedBell (n m : ℕ) :
    ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℤ) * (n - l).complementaryBell * (Nat.shiftedOrderedBell m l : ℤ) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) * Nat.complementaryRBell m j := by
  have h1 :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℤ) * (n - l).complementaryBell * (Nat.shiftedOrderedBell m l : ℤ) =
        ∑ q ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - q + 1),
          (n.choose (q + k) : ℤ) * (n - (q + k)).complementaryBell *
            (((q + k).choose q : ℤ) * (m : ℤ) ^ k * (q.orderedBell : ℤ)) := by
    have hext :
        ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℤ) * (n - l).complementaryBell * (Nat.shiftedOrderedBell m l : ℤ) =
          ∑ l ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
            (n.choose l : ℤ) * (n - l).complementaryBell *
              ((l.choose q : ℤ) * (m : ℤ) ^ (l - q) * (q.orderedBell : ℤ)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [Nat.shiftedOrderedBell_eq_sum_choose_mul_orderedBell, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hln)) fun q _ hnot ↦ ?_
      have hlt : l < q := by simp only [Finset.mem_range, not_lt] at hnot; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqn : q ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    rw [(by omega : n + 1 = q + (n - q + 1)), Finset.sum_range_add]
    have hinit : ∑ l ∈ Finset.range q,
        (n.choose l : ℤ) * (n - l).complementaryBell *
          ((l.choose q : ℤ) * (m : ℤ) ^ (l - q) * (q.orderedBell : ℤ)) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hl)]
    rw [hinit, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left]
  have h2 :
      ∑ q ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - q + 1),
          (n.choose (q + k) : ℤ) * (n - (q + k)).complementaryBell *
            (((q + k).choose q : ℤ) * (m : ℤ) ^ k * (q.orderedBell : ℤ)) =
        ∑ q ∈ Finset.range (n + 1),
          (n.choose q : ℤ) * (q.orderedBell : ℤ) * Nat.complementaryRBell m (n - q) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqn : q ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    rw [Nat.complementaryRBell_eq_sum_choose_mul_complementaryBell, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n - q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hch : (n.choose (q + k) : ℤ) * ((q + k).choose q : ℤ) =
        (n.choose q : ℤ) * ((n - q).choose k : ℤ) := by
      have h := Nat.choose_mul (n := n) (Nat.le_add_right q k)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    rw [(by omega : n - (q + k) = n - q - k)]
    calc (n.choose (q + k) : ℤ) * (n - q - k).complementaryBell *
          (((q + k).choose q : ℤ) * (m : ℤ) ^ k * (q.orderedBell : ℤ))
        = ((n.choose (q + k) : ℤ) * ((q + k).choose q : ℤ)) *
            ((q.orderedBell : ℤ) * (m : ℤ) ^ k * (n - q - k).complementaryBell) := by ring
      _ = (n.choose q : ℤ) * (q.orderedBell : ℤ) *
            ((m : ℤ) ^ k * ((n - q).choose k : ℤ) * (n - q - k).complementaryBell) := by
            rw [hch]; ring
  rw [h1, h2, ← Finset.sum_range_reflect
      (fun j ↦ (n.choose j : ℤ) * ((n - j).orderedBell : ℤ) * Nat.complementaryRBell m j)
      (n + 1)]
  simp only [Nat.add_one_sub_one]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqn : q ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
  rw [Nat.choose_symm hqn, Nat.sub_sub_self hqn]

private lemma hasSum_complementaryRBell_div_two_pow_aux (n m : ℕ) :
    HasSum (fun j : ℕ ↦ (Nat.complementaryRBell (j + m) n : ℝ) / (2 : ℝ) ^ (j + 1))
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell m j : ℝ)) := by
  have hsum :
      HasSum (fun j : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) * ((n - l).complementaryBell : ℝ)) *
            (((j + m : ℕ) : ℝ) ^ l / (2 : ℝ) ^ (j + 1)))
        (∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) * ((n - l).complementaryBell : ℝ)) *
            (Nat.shiftedOrderedBell m l : ℝ)) :=
    hasSum_sum fun l _ ↦ (Nat.hasSum_pow_div_two_pow_eq_shiftedOrderedBell m l).mul_left _
  convert hsum using 1
  · ext j
    rw [Nat.complementaryRBell_eq_sum_choose_mul_complementaryBell, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
  · simpa [mul_assoc] using
      (congrArg (Int.cast (R := ℝ)) (sum_choose_complementaryBell_mul_rOrderedBell n m)).symm

/-- Summability of the dyadic series $\sum_{j=0}^\infty \frac{\tilde{\phi}_{n, j + m}}{2^{j + 1}}$
for all $n, m \in \mathbb{N}$. -/
theorem summable_complementaryRBell_div_two_pow (n m : ℕ) :
    Summable (fun j : ℕ ↦ (Nat.complementaryRBell (j + m) n : ℝ) / (2 : ℝ) ^ (j + 1)) :=
  (hasSum_complementaryRBell_div_two_pow_aux n m).summable

/-- Dobinski–Gross dyadic series formula for `partialDerangedBell n r` in terms of complementary
$r$-Bell numbers `Nat.complementaryRBell`:
$\sum_{i=0}^r (-1)^{r - i} \binom{r}{i} \sum_{j=0}^\infty
\frac{\tilde{\phi}_{n, j + i}}{2^{j + 1}} = r!\, \tilde{w}_{n, r}$. -/
theorem sum_alternating_tsum_complementaryRBell_eq (n r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - i) * (r.choose i : ℝ) *
        ∑' j : ℕ, (Nat.complementaryRBell (j + i) n : ℝ) / (2 : ℝ) ^ (j + 1)) =
      (r.factorial : ℝ) * (partialDerangedBell n r : ℝ) := by
  have htsum : ∀ i : ℕ,
      (∑' j : ℕ, (Nat.complementaryRBell (j + i) n : ℝ) / (2 : ℝ) ^ (j + 1)) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell i j : ℝ) :=
    fun i ↦ (hasSum_complementaryRBell_div_two_pow_aux n i).tsum_eq
  simp_rw [htsum]
  simpa using (congrArg (Int.cast (R := ℝ))
    (factorial_mul_partialDerangedBell_eq_sum_orderedBell_mul_complementaryRBell n r)).symm

private lemma sum_orderedBell_mul_complementaryBell_eq_derangedBell (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((n - j).orderedBell : ℝ) * (Nat.complementaryRBell 0 j : ℝ) =
      (derangedBell n : ℝ) := by
  have h0 := congrArg (Int.cast (R := ℝ))
    (factorial_mul_partialDerangedBell_eq_sum_orderedBell_mul_complementaryRBell n 0)
  rw [Finset.sum_range_one] at h0
  simpa [partialDerangedBell_zero_right] using h0.symm

/-- Alternating factorial series representation of the deranged Bell numbers `derangedBell n`:
$\sum_{j=0}^\infty \frac{(-1)^j}{j!} w_{n, j} = \frac{1}{e} \tilde{w}_n$. -/
theorem hasSum_alternating_rOrderedBell_div_factorial (n : ℕ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ) * (Nat.shiftedOrderedBell j n : ℝ))
      ((derangedBell n : ℝ) / Real.exp 1) := by
  have h := hasSum_alternating_rOrderedBell_div_factorial_aux n 0
  rw [sum_orderedBell_mul_complementaryBell_eq_derangedBell, Real.exp_neg, ← div_eq_inv_mul] at h
  simpa [zero_add] using h

/-- `tsum` form of the alternating factorial series for `derangedBell n`. -/
theorem tsum_alternating_rOrderedBell_div_factorial (n : ℕ) :
    (∑' j : ℕ, (-1 : ℝ) ^ j / (j.factorial : ℝ) * (Nat.shiftedOrderedBell j n : ℝ)) =
      (derangedBell n : ℝ) / Real.exp 1 :=
  (hasSum_alternating_rOrderedBell_div_factorial n).tsum_eq

/-- Dyadic series representation of the deranged Bell numbers `derangedBell n`:
$\sum_{j=0}^\infty \frac{\tilde{\phi}_{n, j}}{2^{j + 1}} = \tilde{w}_n$. -/
theorem hasSum_complementaryRBell_div_two_pow (n : ℕ) :
    HasSum (fun j : ℕ ↦ (Nat.complementaryRBell j n : ℝ) / (2 : ℝ) ^ (j + 1))
      (derangedBell n : ℝ) := by
  have h := hasSum_complementaryRBell_div_two_pow_aux n 0
  rw [sum_orderedBell_mul_complementaryBell_eq_derangedBell] at h
  simpa [add_zero] using h

/-- `tsum` form of the dyadic series for `derangedBell n`. -/
theorem tsum_complementaryRBell_div_two_pow (n : ℕ) :
    (∑' j : ℕ, (Nat.complementaryRBell j n : ℝ) / (2 : ℝ) ^ (j + 1)) = (derangedBell n : ℝ) :=
  (hasSum_complementaryRBell_div_two_pow n).tsum_eq

end Papers.arxiv_2507_21643
