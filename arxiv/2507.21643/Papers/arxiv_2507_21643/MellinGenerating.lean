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


public import PaperLib.Analysis.SpecialFunctions.Wright
public import PaperLib.Combinatorics.Derangements.Generating
public import PaperLib.Combinatorics.Enumerative.FubiniConvolution
public import PaperLib.Combinatorics.Enumerative.TouchardPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Papers.arxiv_2507_21643.Defs

import PaperLib.Combinatorics.Derangements.Analytic
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mellin Derivative Calculus and Generating Series for Partial Deranged Bell Numbers

This module formalizes the Mellin derivative (`Real.eulerDeriv`) operator calculus and the formal
and real-analytic exponential generating functions of the $r$-partial deranged Bell numbers in
`arXiv:2507.21643v1` under standard Lean axioms:

1. **Mellin derivative (`Real.eulerDeriv`) calculus and classical evaluations**: Exponential
   substitution chain rule $\bigl(\frac{\mathrm{d}}{\mathrm{d}t}\bigr)^n f(e^t) = ((xD)^n f)(e^t)$,
   Leibniz product rule, Stirling expansion
   $(xD)^n f(x) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^k f^{(k)}(x)$, and evaluations
   producing Bell, complementary Bell, ordered Bell, Stirling, $r$-Touchard, and complementary
   $r$-Bell numbers.
2. **Exponential generating functions and Mellin representation**: Both the formal exponential
   generating series `partialDerangedBellSeries` over $\mathbb{Q}$-algebras and the convergent real
   series on $|t| < \log 2$, together with the Mellin derivative formula for $\tilde{w}_{n, r}$.

## Main declarations

- `Papers.«arxiv-2507.21643».iteratedDeriv_comp_exp_eq_eulerDeriv_iterate`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_mul`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_eq_sum_stirlingSecond`: Mellin operator calculus.
- `Papers.«arxiv-2507.21643».eulerDeriv_iterate_exp_one`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_exp_neg_one`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_inv_two_sub_one`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_sub_one_pow_one`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_pow_mul_exp`,
  `Papers.«arxiv-2507.21643».eulerDeriv_iterate_pow_mul_exp_neg_one`: classical Mellin evaluations.
- `Papers.«arxiv-2507.21643».partialDerangedBellSeries`,
  `Papers.«arxiv-2507.21643».hasSum_partialDerangedBell_div_factorial`,
  `Papers.«arxiv-2507.21643».hasSum_derangedBell_div_factorial`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_eq_eulerDeriv_iterate`: formal and analytic EGFs
  and the Mellin derivative formula for $\tilde{w}_{n, r}$.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 1.3 (`DKC-.tex` L209–212): `hasSum_derangedBell_div_factorial`.
- Section 2, Mellin calculus (`DKC-.tex` L398–428, L463–486, L557–574):
  `eulerDeriv_iterate_eq_sum_stirlingSecond`, `eulerDeriv_iterate_exp_one`,
  `eulerDeriv_iterate_exp_neg_one`, `eulerDeriv_iterate_inv_two_sub_one`,
  `eulerDeriv_iterate_sub_one_pow_one`, `iteratedDeriv_comp_exp_eq_eulerDeriv_iterate`,
  `eulerDeriv_iterate_mul`, `eulerDeriv_iterate_pow_mul_exp`,
  `eulerDeriv_iterate_pow_mul_exp_neg_one`.
- Section 2, Lemma 1 (`\label{lem:partial_deranged_bell}`, `DKC-.tex` L433–473):
  `partialDerangedBellSeries`, `hasSum_partialDerangedBell_div_factorial`,
  `tsum_partialDerangedBell_div_factorial`, `iteratedDeriv_egf_partialDerangedBell_zero`,
  `partialDerangedBell_eq_eulerDeriv_iterate`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped ContDiff Finset PowerSeries Topology

/-! ### 1. Mellin derivative (`Real.eulerDeriv`) identities and classical evaluations -/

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

private lemma eulerDeriv_finset_sum {ι : Type*} (s : Finset ι) {U : Set ℝ}
    (hU : IsOpen U) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) {x : ℝ} (hx : x ∈ U) :
    Real.eulerDeriv (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Real.eulerDeriv (f i) x :=
  eulerDeriv_iterate_finset_sum s hU f hf 1 hx

private lemma eulerDeriv_mul_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Real.eulerDeriv (fun y ↦ f y * g y) x =
      Real.eulerDeriv f x * g x + f x * Real.eulerDeriv g x := by
  simp only [Real.eulerDeriv_apply, deriv_fun_mul hf hg]; ring

/-- Exponential substitution chain rule relating iterated ordinary differentiation in $t$ to
iterated application of the Mellin derivative `Real.eulerDeriv` at $x = e^t$. -/
theorem iteratedDeriv_comp_exp_eq_eulerDeriv_iterate {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {t : ℝ} (ht : Real.exp t ∈ U) :
    iteratedDeriv n (fun s ↦ f (Real.exp s)) t = (Real.eulerDeriv^[n] f) (Real.exp t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply', Real.eulerDeriv_apply]
    have hV : IsOpen (Real.exp ⁻¹' U) := hU.preimage Real.continuous_exp
    have hev : iteratedDeriv n (fun s ↦ f (Real.exp s)) =ᶠ[𝓝 t]
        fun s ↦ (Real.eulerDeriv^[n] f) (Real.exp s) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Real.exp ⁻¹' U, hV.mem_nhds ht, fun s hs ↦ ih hs⟩
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (Real.eulerDeriv^[n] f) (Real.exp t) :=
      differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hf n) ht
    have hcomp := HasDerivAt.comp t hdiff.hasDerivAt (Real.hasDerivAt_exp t)
    change deriv ((Real.eulerDeriv^[n] f) ∘ Real.exp) t = _
    rw [hcomp.deriv, mul_comm]

/-- Leibniz product rule for iterated Mellin derivatives on an open set $U \subseteq \mathbb{R}$. -/
theorem eulerDeriv_iterate_mul {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    (Real.eulerDeriv^[n] (fun y ↦ f y * g y)) x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (Real.eulerDeriv^[n - j] f x) * (Real.eulerDeriv^[j] g x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : Set.EqOn (Real.eulerDeriv^[n] (fun y ↦ f y * g y))
        (fun y ↦ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (Real.eulerDeriv^[n - j] f y * Real.eulerDeriv^[j] g y)) U := by
      intro y hy; rw [ih hy]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ContDiffOn ℝ ∞
          (fun y ↦ (n.choose j : ℝ) * (Real.eulerDeriv^[n - j] f y * Real.eulerDeriv^[j] g y))
          U := fun j _ ↦
      contDiffOn_const.mul ((contDiffOn_eulerDeriv_iterate hU hf (n - j)).mul
        (contDiffOn_eulerDeriv_iterate hU hg j))
    rw [Function.iterate_succ_apply', eqOn_eulerDeriv hU heq hx,
      eulerDeriv_finset_sum (Finset.range (n + 1)) hU _ hterm hx]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        Real.eulerDeriv
          (fun y ↦ (n.choose j : ℝ) *
            (Real.eulerDeriv^[n - j] f y * Real.eulerDeriv^[j] g y)) x =
          (n.choose j : ℝ) * (Real.eulerDeriv^[n + 1 - j] f x) * (Real.eulerDeriv^[j] g x) +
            (n.choose j : ℝ) * (Real.eulerDeriv^[n - j] f x) *
              (Real.eulerDeriv^[j + 1] g x) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [eulerDeriv_const_mul,
        eulerDeriv_mul_at
          (differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hf (n - j)) hx)
          (differentiableAt_of_contDiffOn hU (contDiffOn_eulerDeriv_iterate hU hg j) hx),
        ← Function.iterate_succ_apply' Real.eulerDeriv (n - j),
        ← Function.iterate_succ_apply' Real.eulerDeriv j,
        (by omega : (n - j).succ = n + 1 - j), Nat.succ_eq_add_one]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    let A : ℕ → ℝ := fun j ↦
      (n.choose j : ℝ) * (Real.eulerDeriv^[n + 1 - j] f x) * (Real.eulerDeriv^[j] g x)
    let B : ℕ → ℝ := fun j ↦
      (n.choose j : ℝ) * (Real.eulerDeriv^[n - j] f x) * (Real.eulerDeriv^[j + 1] g x)
    change (∑ j ∈ Finset.range (n + 1), A j) + (∑ j ∈ Finset.range (n + 1), B j) = _
    have hmid : (∑ j ∈ Finset.range n, A (j + 1)) + (∑ j ∈ Finset.range n, B j) =
        ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : ℝ) *
          (Real.eulerDeriv^[n + 1 - (j + 1)] f x) * (Real.eulerDeriv^[j + 1] g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [A, B]; rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]; ring
    rw [Finset.sum_range_succ' A n, Finset.sum_range_succ B n,
      Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    simp only [A, B, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.cast_one] at hmid ⊢
    linarith [hmid]

private lemma contDiffOn_iteratedDeriv {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ((contDiffOn_infty_iff_deriv_of_isOpen hU).1 ih).2

/-- Stirling second-kind expansion of the $n$-fold Mellin derivative:
$(xD)^n f(x) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^k f^{(k)}(x)$. -/
theorem eulerDeriv_iterate_eq_sum_stirlingSecond {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    Real.eulerDeriv^[n] f x =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * x ^ k * iteratedDeriv k f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : Set.EqOn (Real.eulerDeriv^[n] f)
        (fun y ↦ ∑ k ∈ Finset.range (n + 1),
          (n.stirlingSecond k : ℝ) * (y ^ k * iteratedDeriv k f y)) U := by
      intro y hy; rw [ih hy]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ContDiffOn ℝ ∞
          (fun y ↦ (n.stirlingSecond k : ℝ) * (y ^ k * iteratedDeriv k f y)) U := fun k _ ↦
      contDiffOn_const.mul ((contDiffOn_id.pow k).mul (contDiffOn_iteratedDeriv hU hf k))
    rw [Function.iterate_succ_apply', eqOn_eulerDeriv hU heq hx,
      eulerDeriv_finset_sum (Finset.range (n + 1)) hU _ hterm hx]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        Real.eulerDeriv
          (fun y ↦ (n.stirlingSecond k : ℝ) * (y ^ k * iteratedDeriv k f y)) x =
          ((n.stirlingSecond k : ℝ) * (k : ℝ) * x ^ k * iteratedDeriv k f x) +
            ((n.stirlingSecond k : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
      intro k _
      have hd := differentiableAt_of_contDiffOn hU (contDiffOn_iteratedDeriv hU hf k) hx
      have hpow_d : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ k) x := differentiableAt_id.pow k
      rw [eulerDeriv_const_mul, eulerDeriv_mul_at hpow_d hd,
        Real.eulerDeriv_pow, Real.eulerDeriv_apply, ← iteratedDeriv_succ]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    let P : ℕ → ℝ := fun k ↦ (n.stirlingSecond k : ℝ) * (k : ℝ) * x ^ k * iteratedDeriv k f x
    let Q : ℕ → ℝ := fun k ↦ (n.stirlingSecond k : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x
    change (∑ k ∈ Finset.range (n + 1), P k) + (∑ k ∈ Finset.range (n + 1), Q k) = _
    rw [Finset.sum_range_succ' P n, Finset.sum_range_succ' _ (n + 1),
      Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    have hP0 : P 0 = 0 := by simp [P]
    have hPn : P (n + 1) = 0 := by simp [P, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hP0, add_zero, ← add_zero (∑ k ∈ Finset.range n, P (k + 1)), ← hPn,
      ← Finset.sum_range_succ (fun k ↦ P (k + 1)) n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [P, Q]; rw [Nat.stirlingSecond_succ_succ]; push_cast; ring

private lemma iteratedDeriv_exp_eq (k : ℕ) (x : ℝ) :
    iteratedDeriv k Real.exp x = Real.exp x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, (funext ih : iteratedDeriv k Real.exp = Real.exp), Real.deriv_exp]

private lemma iteratedDeriv_exp_neg_eq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ Real.exp (-y)) x = (-1 : ℝ) ^ k * Real.exp (-x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,
      (funext ih : iteratedDeriv k (fun y ↦ Real.exp (-y)) = fun y ↦ (-1 : ℝ) ^ k * Real.exp (-y))]
    have hd : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-y))
        ((-1 : ℝ) ^ k * (Real.exp (-x) * (-1))) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul _
    rw [hd.deriv, pow_succ]; ring

private lemma eulerDeriv_iterate_exp (n : ℕ) (x : ℝ) :
    Real.eulerDeriv^[n] Real.exp x = Real.exp x * (Polynomial.touchardPoly ℝ n).eval x := by
  rw [eulerDeriv_iterate_eq_sum_stirlingSecond isOpen_univ Real.contDiff_exp.contDiffOn n
      (Set.mem_univ x), Polynomial.eval_touchardPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_exp_eq]; ring

/-- Evaluating $(xD)^n (e^x)$ at $x = 1$ yields $e \phi_n$, where $\phi_n$ is the $n$-th Bell
number `n.bell`. -/
theorem eulerDeriv_iterate_exp_one (n : ℕ) :
    Real.eulerDeriv^[n] Real.exp 1 = Real.exp 1 * (n.bell : ℝ) := by
  rw [eulerDeriv_iterate_exp, Polynomial.eval_one_touchardPoly]

/-- Evaluating $(xD)^n (e^{-x})$ at $x = 1$ yields $e^{-1} \tilde{\phi}_n$, where $\tilde{\phi}_n$
is the $n$-th complementary Bell number `n.complementaryBell`. -/
theorem eulerDeriv_iterate_exp_neg_one (n : ℕ) :
    Real.eulerDeriv^[n] (fun x ↦ Real.exp (-x)) 1 = Real.exp (-1) * (n.complementaryBell : ℝ) := by
  have hsmooth : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.exp (-x)) Set.univ :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  rw [eulerDeriv_iterate_eq_sum_stirlingSecond isOpen_univ hsmooth n (Set.mem_univ 1),
    Nat.complementaryBell_def, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_exp_neg_eq, one_pow]; push_cast; ring

private lemma contDiffOn_inv_two_sub :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ 1 / (2 - x)) (Set.Iio 2) :=
  contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ sub_ne_zero.2 hx.ne'

private lemma iteratedDeriv_inv_two_sub (k : ℕ) {x : ℝ} (hx : x ∈ Set.Iio (2 : ℝ)) :
    iteratedDeriv k (fun y : ℝ ↦ 1 / (2 - y)) x = (k.factorial : ℝ) / (2 - x) ^ (k + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun y : ℝ ↦ 1 / (2 - y)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (k.factorial : ℝ) * ((2 - y) ^ (k + 1))⁻¹ :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Set.Iio 2, isOpen_Iio.mem_nhds hx, fun y hy ↦ by
        rw [ih hy, div_eq_mul_inv]⟩
    rw [hev.deriv_eq]
    have hne : 2 - x ≠ 0 := sub_ne_zero.2 hx.ne'
    have hsub : HasDerivAt (fun y : ℝ ↦ 2 - y) (-1) x := by
      simpa using (hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hpow : HasDerivAt (fun y : ℝ ↦ (2 - y) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (2 - x) ^ k * (-1)) x := by
      simpa using hsub.fun_pow (k + 1)
    have hinv : HasDerivAt (fun y : ℝ ↦ (k.factorial : ℝ) * ((2 - y) ^ (k + 1))⁻¹)
        ((k.factorial : ℝ) *
          (-(((k + 1 : ℕ) : ℝ) * (2 - x) ^ k * (-1)) / ((2 - x) ^ (k + 1)) ^ 2)) x :=
      (hpow.inv (pow_ne_zero (k + 1) hne)).const_mul _
    rw [hinv.deriv, Nat.factorial_succ]; push_cast; field_simp [hne]; ring

/-- Evaluating $(xD)^n \bigl(\frac{1}{2 - x}\bigr)$ at $x = 1$ yields the $n$-th ordered Bell
number `n.orderedBell`. -/
theorem eulerDeriv_iterate_inv_two_sub_one (n : ℕ) :
    Real.eulerDeriv^[n] (fun x ↦ 1 / (2 - x)) 1 = (n.orderedBell : ℝ) := by
  have hmem : (1 : ℝ) ∈ Set.Iio (2 : ℝ) := by norm_num
  rw [eulerDeriv_iterate_eq_sum_stirlingSecond isOpen_Iio contDiffOn_inv_two_sub n hmem,
    orderedBell_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_inv_two_sub k hmem]; norm_num

/-- Evaluating $(xD)^n ((x - 1)^k)$ at $x = 1$ yields $k! \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem eulerDeriv_iterate_sub_one_pow_one (n k : ℕ) :
    Real.eulerDeriv^[n] (fun x ↦ (x - 1) ^ k) 1 = (k.factorial * n.stirlingSecond k : ℝ) := by
  have hbinom : (fun x : ℝ ↦ (x - 1) ^ k) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) * x ^ j := by
    ext x; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsmooth : ∀ j ∈ Finset.range (k + 1),
      ContDiffOn ℝ ∞ (fun x : ℝ ↦ ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) * x ^ j)
        Set.univ := fun j _ ↦ contDiffOn_const.mul (contDiffOn_id.pow j)
  rw [hbinom, eulerDeriv_iterate_finset_sum (Finset.range (k + 1)) isOpen_univ _ hsmooth n
      (Set.mem_univ 1)]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      Real.eulerDeriv^[n] (fun x : ℝ ↦ ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) * x ^ j) 1 =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [eulerDeriv_iterate_const_mul, Real.eulerDeriv_iterate_pow, one_pow, mul_one]
  rw [hsum]
  simpa using (congrArg (Int.cast (R := ℝ))
    (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n k)).symm

/-- Action of the $n$-fold Mellin derivative on $x^r e^x$ in terms of the $r$-Touchard
($r$-exponential) polynomial `Polynomial.rTouchardPoly ℝ r n`. -/
theorem eulerDeriv_iterate_pow_mul_exp (n r : ℕ) (x : ℝ) :
    Real.eulerDeriv^[n] (fun y ↦ y ^ r * Real.exp y) x =
      x ^ r * Real.exp x * (Polynomial.rTouchardPoly ℝ r n).eval x := by
  have hcomm : (fun y : ℝ ↦ y ^ r * Real.exp y) = fun y : ℝ ↦ Real.exp y * y ^ r := by ext; ring
  have hpow : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y ^ r) Set.univ := contDiffOn_id.pow r
  rw [hcomm, eulerDeriv_iterate_mul isOpen_univ Real.contDiff_exp.contDiffOn
      hpow n (Set.mem_univ x),
    Polynomial.eval_rTouchardPoly_eq_sum_eval_touchardPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eulerDeriv_iterate_exp, Real.eulerDeriv_iterate_pow]; ring

/-- Evaluating $(xD)^j (x^i e^{-x})$ at $x = 1$ yields $e^{-1} \tilde{\phi}_{j, i}$ in terms of
`Nat.complementaryRBell i j`. -/
theorem eulerDeriv_iterate_pow_mul_exp_neg_one (j i : ℕ) :
    Real.eulerDeriv^[j] (fun y ↦ y ^ i * Real.exp (-y)) 1 =
      Real.exp (-1) * (Nat.complementaryRBell i j : ℝ) := by
  have hcomm : (fun y : ℝ ↦ y ^ i * Real.exp (-y)) = fun y : ℝ ↦ Real.exp (-y) * y ^ i := by
    ext; ring
  have hexp_neg : ContDiffOn ℝ ∞ (fun y : ℝ ↦ Real.exp (-y)) Set.univ :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  have hpow : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y ^ i) Set.univ := contDiffOn_id.pow i
  rw [hcomm, eulerDeriv_iterate_mul isOpen_univ hexp_neg hpow j (Set.mem_univ 1),
    Nat.complementaryRBell_eq_sum_choose_mul_complementaryBell, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [eulerDeriv_iterate_exp_neg_one, Real.eulerDeriv_iterate_pow, one_pow]; push_cast; ring

/-! ### 2. Exponential generating series and Mellin representation -/

/-- Formal exponential generating series
$\sum_{n \ge 0} \tilde{w}_{n, r} \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the $r$-partial
deranged Bell numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def partialDerangedBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((partialDerangedBell n r : ℚ) / (n.factorial : ℚ))

/-- Definitional unfolding of `partialDerangedBellSeries`. -/
theorem partialDerangedBellSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    partialDerangedBellSeries R r =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((partialDerangedBell n r : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `partialDerangedBellSeries R r`. -/
@[simp, grind =]
theorem coeff_partialDerangedBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    PowerSeries.coeff n (partialDerangedBellSeries R r) =
      algebraMap ℚ R ((partialDerangedBell n r : ℚ) / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `partialDerangedBellSeries R r`. -/
@[simp]
theorem constantCoeff_partialDerangedBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    PowerSeries.constantCoeff (partialDerangedBellSeries R r) = if r = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partialDerangedBellSeries,
    partialDerangedBell_zero_left]
  split_ifs <;> simp

/-- Compositional factorization of `partialDerangedBellSeries R r` as the formal substitution of
$e^X - 1$ into `PowerSeries.rencontreSeries R r`. -/
theorem partialDerangedBellSeries_eq_subst_rencontreSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) :
    partialDerangedBellSeries R r =
      PowerSeries.subst (PowerSeries.exp R - 1) (PowerSeries.rencontreSeries R r) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp R - 1) := PowerSeries.HasSubst.exp_sub_one
  ext n
  rw [coeff_partialDerangedBellSeries, PowerSeries.coeff_subst' hsub _ n]
  have hfun :
      (fun k : ℕ ↦
          PowerSeries.coeff k (PowerSeries.rencontreSeries R r) •
            PowerSeries.coeff n ((PowerSeries.exp R - 1) ^ k)) =
        fun k : ℕ ↦
          algebraMap ℚ R
            (((n.stirlingSecond k * k.rencontreNumber r : ℕ) : ℚ) / (n.factorial : ℚ)) := by
    funext k
    rw [PowerSeries.coeff_rencontreSeries,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul,
      ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, ← map_mul]
    congr 1
    have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    push_cast; field_simp [hfac]
  rw [hfun, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [partialDerangedBell_eq_sum, Nat.cast_sum, Finset.sum_div, map_sum]
  · intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hlt : n < k := by simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot; omega
    exact hk (by rw [Nat.stirlingSecond_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero, zero_div,
      map_zero])

/-- Formal generating-series equation
$r!\, (2 - e^X) \sum_{n \ge 0} \tilde{w}_{n, r} \frac{X^n}{n!} = (e^X - 1)^r e^{-(e^X - 1)}$ in
$R\llbracket X \rrbracket$. -/
theorem factorial_smul_two_sub_exp_mul_partialDerangedBellSeries (R : Type*) [CommRing R]
    [Algebra ℚ R] (r : ℕ) :
    (r.factorial : R) • ((2 - PowerSeries.exp R) * partialDerangedBellSeries R r) =
      (PowerSeries.exp R - 1) ^ r *
        PowerSeries.subst (PowerSeries.exp R - 1)
          (PowerSeries.rescale (-1) (PowerSeries.exp R)) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp R - 1) := PowerSeries.HasSubst.exp_sub_one
  have h := congrArg (PowerSeries.substAlgHom hsub)
    (PowerSeries.factorial_smul_one_sub_X_mul_rencontreSeries (R := R) r)
  have htwo : (1 : R⟦X⟧) - (PowerSeries.exp R - 1) = 2 - PowerSeries.exp R := by ring
  rw [map_smul, map_mul, map_sub, map_one, PowerSeries.substAlgHom_X, map_mul, map_pow,
    PowerSeries.substAlgHom_X] at h
  simp only [PowerSeries.coe_substAlgHom] at h
  rw [partialDerangedBellSeries_eq_subst_rencontreSeries, ← htwo]
  exact h

private lemma abs_exp_sub_one_lt_one_of_abs_lt_log_two {t : ℝ} (ht : |t| < Real.log 2) :
    |Real.exp t - 1| < 1 := by
  have hexp_abs : Real.exp |t| < 2 :=
    (Real.exp_lt_exp.2 ht).trans_eq (Real.exp_log (by norm_num))
  have hlt : Real.exp t < 2 := (Real.exp_le_exp.2 (le_abs_self t)).trans_lt hexp_abs
  have hpos : 0 < Real.exp t := Real.exp_pos t
  rw [abs_lt]; constructor <;> linarith

/-- Convergent exponential generating series of the $r$-partial deranged Bell numbers for
$|t| < \log 2$:
$\sum_{n=0}^\infty \tilde{w}_{n, r} \frac{t^n}{n!} =
\frac{(e^t - 1)^r e^{-(e^t - 1)}}{r! (2 - e^t)}$. -/
theorem hasSum_partialDerangedBell_div_factorial (r : ℕ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - 1) ^ r * Real.exp (-(Real.exp t - 1)) /
        ((r.factorial : ℝ) * (2 - Real.exp t))) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    (p.1.stirlingSecond p.2 : ℝ) * (p.2.rencontreNumber r : ℝ) * t ^ p.1 / (p.1.factorial : ℝ)
  have habs_lt : |Real.exp |t| - 1| < 1 :=
    abs_exp_sub_one_lt_one_of_abs_lt_log_two (by simpa using ht)
  have hnorm_row : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ ‖F (n, k)‖)
        ((k.rencontreNumber r : ℝ) * (Real.exp |t| - 1) ^ k / (k.factorial : ℝ)) := by
    intro k
    convert (Real.hasSum_stirlingSecond_div_factorial k |t|).mul_left
        (k.rencontreNumber r : ℝ) using 1
    · ext n
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hpos]
      ring
    · ring
  have hnorm_col := Real.hasSum_rencontreNumber_div_factorial r habs_lt
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    have hswap : Summable (fun q : ℕ × ℕ ↦ ‖F (q.2, q.1)‖) :=
      (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
        ⟨fun k ↦ (hnorm_row k).summable,
          hnorm_col.summable.congr fun k ↦ (hnorm_row k).tsum_eq.symm⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.1 hswap
  have hsumF : Summable F := hsum_norm.of_norm
  have hrow : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ F (n, k))
        ((partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ)) := by
    intro n
    have hsum_eq : (partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ) =
        ∑ k ∈ Finset.range (n + 1), F (n, k) := by
      rw [partialDerangedBell_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [F, Nat.cast_mul]
    rw [hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [F, Nat.stirlingSecond_eq_zero_of_lt hlt]
  have hrow_norm : ∀ n : ℕ,
      (∑' k : ℕ, ‖F (n, k)‖) =
        ‖(partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ)‖ := by
    intro n
    have hn_hasSum : HasSum (fun k : ℕ ↦ ‖F (n, k)‖)
        (∑ k ∈ Finset.range (n + 1), ‖F (n, k)‖) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [F, Nat.stirlingSecond_eq_zero_of_lt hlt]
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [hn_hasSum.tsum_eq]
    simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hpos]
    rw [partialDerangedBell_eq_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Nat.cast_mul]
  have hsum_rows :
      Summable (fun n : ℕ ↦ (partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ)) := by
    have h1 := ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).1 hsum_norm).2
    exact (h1.congr hrow_norm).of_norm
  have hcol : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ F (n, k))
        ((k.rencontreNumber r : ℝ) * (Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
    intro k
    convert (Real.hasSum_stirlingSecond_div_factorial k t).mul_left
        (k.rencontreNumber r : ℝ) using 1
    · ext n; simp only [F]; ring
    · ring
  have hcol_sum :
      HasSum (fun k : ℕ ↦ (k.rencontreNumber r : ℝ) * (Real.exp t - 1) ^ k / (k.factorial : ℝ))
        ((Real.exp t - 1) ^ r * Real.exp (-(Real.exp t - 1)) /
          ((r.factorial : ℝ) * (2 - Real.exp t))) := by
    convert Real.hasSum_rencontreNumber_div_factorial r
        (abs_exp_sub_one_lt_one_of_abs_lt_log_two ht) using 1
    rw [(by ring : 1 - (Real.exp t - 1) = 2 - Real.exp t), div_mul_div_comm]
  rw [hsum_rows.hasSum_iff]
  calc
    (∑' n : ℕ, (partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ))
        = ∑' n : ℕ, ∑' k : ℕ, F (n, k) := tsum_congr fun n ↦ (hrow n).tsum_eq.symm
    _ = ∑' k : ℕ, ∑' n : ℕ, F (n, k) := (Summable.tsum_comm (f := fun n k ↦ F (n, k)) hsumF).symm
    _ = ∑' k : ℕ, (k.rencontreNumber r : ℝ) * (Real.exp t - 1) ^ k / (k.factorial : ℝ) :=
          tsum_congr fun k ↦ (hcol k).tsum_eq
    _ = (Real.exp t - 1) ^ r * Real.exp (-(Real.exp t - 1)) /
          ((r.factorial : ℝ) * (2 - Real.exp t)) := hcol_sum.tsum_eq

/-- `tsum` form of the exponential generating series of `partialDerangedBell n r` for
$|t| < \log 2$. -/
theorem tsum_partialDerangedBell_div_factorial (r : ℕ) {t : ℝ} (ht : |t| < Real.log 2) :
    (∑' n : ℕ, (partialDerangedBell n r : ℝ) * t ^ n / (n.factorial : ℝ)) =
      (Real.exp t - 1) ^ r * Real.exp (-(Real.exp t - 1)) /
        ((r.factorial : ℝ) * (2 - Real.exp t)) :=
  (hasSum_partialDerangedBell_div_factorial r ht).tsum_eq

/-- Convergent exponential generating series of the deranged Bell numbers `derangedBell n` for
$|t| < \log 2$: $\sum_{n=0}^\infty \tilde{w}_n \frac{t^n}{n!} = \frac{e^{-(e^t - 1)}}{2 - e^t}$. -/
theorem hasSum_derangedBell_div_factorial {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (derangedBell n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp (-(Real.exp t - 1)) / (2 - Real.exp t)) := by
  simpa [partialDerangedBell_zero_right] using hasSum_partialDerangedBell_div_factorial 0 ht

private lemma iteratedDeriv_sub_one_mul_one {U : Set ℝ} (hU : IsOpen U) (h1 : (1 : ℝ) ∈ U)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h U) :
    iteratedDeriv 0 (fun x ↦ (x - 1) * h x) 1 = 0 ∧
      ∀ k : ℕ, iteratedDeriv (k + 1) (fun x ↦ (x - 1) * h x) 1 =
        ((k + 1 : ℕ) : ℝ) * iteratedDeriv k h 1 := by
  refine ⟨by simp, fun k ↦ ?_⟩
  induction k generalizing h with
  | zero =>
    have hd := differentiableAt_of_contDiffOn hU hh h1
    have hmul : HasDerivAt (fun x : ℝ ↦ (x - 1) * h x) (1 * h 1 + (1 - 1) * deriv h 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul hd.hasDerivAt
    rw [iteratedDeriv_one, hmul.deriv, iteratedDeriv_zero]; ring
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun x : ℝ ↦ (x - 1) * h x) =ᶠ[𝓝 1]
        fun x : ℝ ↦ h x + (x - 1) * deriv h x := by
      refine Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds h1, fun y hy ↦ ?_⟩
      have hd := differentiableAt_of_contDiffOn hU hh hy
      have hmul : HasDerivAt (fun x : ℝ ↦ (x - 1) * h x) (1 * h y + (y - 1) * deriv h y) y :=
        ((hasDerivAt_id y).sub_const 1).mul hd.hasDerivAt
      rw [hmul.deriv, one_mul]
    rw [(hev.iteratedDeriv (k + 1)).self_of_nhds]
    have hdh : ContDiffOn ℝ ∞ (deriv h) U := ((contDiffOn_infty_iff_deriv_of_isOpen hU).1 hh).2
    have hprod : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x - 1) * deriv h x) U :=
      (contDiffOn_id.sub contDiffOn_const).mul hdh
    have hle : ((k + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    change iteratedDeriv (k + 1) (h + fun x ↦ (x - 1) * deriv h x) 1 = _
    rw [iteratedDeriv_add ((hh.contDiffAt (hU.mem_nhds h1)).of_le hle)
        ((hprod.contDiffAt (hU.mem_nhds h1)).of_le hle),
      ih hdh, ← iteratedDeriv_succ']
    push_cast; ring

private lemma iteratedDeriv_sub_one_pow_mul_one {U : Set ℝ} (hU : IsOpen U) (h1 : (1 : ℝ) ∈ U)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h U) (r k : ℕ) :
    iteratedDeriv k (fun x ↦ (x - 1) ^ r * h x) 1 =
      (k.descFactorial r : ℝ) * iteratedDeriv (k - r) h 1 := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have hrew : (fun x : ℝ ↦ (x - 1) ^ (r + 1) * h x) =
        fun x : ℝ ↦ (x - 1) * ((x - 1) ^ r * h x) := by ext x; rw [pow_succ']; ring
    have hsmooth : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x - 1) ^ r * h x) U :=
      ((contDiffOn_id.sub contDiffOn_const).pow r).mul hh
    rw [hrew]
    cases k with
    | zero =>
      rw [(iteratedDeriv_sub_one_mul_one hU h1 hsmooth).1, Nat.zero_descFactorial_succ,
        Nat.cast_zero, zero_mul]
    | succ k =>
      rw [(iteratedDeriv_sub_one_mul_one hU h1 hsmooth).2 k, ih k,
        Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub]
      push_cast; ring

private lemma iteratedDeriv_exp_one_sub_div_two_sub_one (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.exp (1 - x) / (2 - x)) 1 = (numDerangements k : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (1 - x) / (2 - x)
  have h1 : (1 : ℝ) ∈ Set.Iio (2 : ℝ) := by norm_num
  have hg : ContDiffOn ℝ ∞ g (Set.Iio 2) :=
    (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)).contDiffOn.div
      (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ sub_ne_zero.2 hx.ne'
  induction k with
  | zero => norm_num [g]
  | succ k ih =>
    have hrel : Set.EqOn (fun x : ℝ ↦ g x - (x - 1) * g x)
        (fun x : ℝ ↦ Real.exp (1 - x)) (Set.Iio 2) := fun x hx ↦ by
      have hne : 2 - x ≠ 0 := sub_ne_zero.2 hx.ne'
      dsimp only [g]; field_simp [hne]; ring
    have hstep := ((Filter.eventuallyEq_iff_exists_mem.2
      ⟨Set.Iio 2, isOpen_Iio.mem_nhds h1, hrel⟩).iteratedDeriv (k + 1)).self_of_nhds
    have hmul : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x - 1) * g x) (Set.Iio 2) :=
      (contDiffOn_id.sub contDiffOn_const).mul hg
    have hle : ((k + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    have hsub_deriv : iteratedDeriv (k + 1) (fun x : ℝ ↦ g x - (x - 1) * g x) 1 =
        iteratedDeriv (k + 1) g 1 - iteratedDeriv (k + 1) (fun x : ℝ ↦ (x - 1) * g x) 1 := by
      change iteratedDeriv (k + 1) (g - fun x ↦ (x - 1) * g x) 1 = _
      exact iteratedDeriv_sub ((hg.contDiffAt (isOpen_Iio.mem_nhds h1)).of_le hle)
        ((hmul.contDiffAt (isOpen_Iio.mem_nhds h1)).of_le hle)
    have hexp_shift : iteratedDeriv (k + 1) (fun x : ℝ ↦ Real.exp (1 - x)) 1 =
        (-1 : ℝ) ^ (k + 1) := by
      have hfun : (fun x : ℝ ↦ Real.exp (1 - x)) = fun x : ℝ ↦ Real.exp 1 * Real.exp (-x) := by
        ext x; rw [sub_eq_add_neg, Real.exp_add]
      have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_eq]
      calc Real.exp 1 * ((-1 : ℝ) ^ (k + 1) * Real.exp (-1))
          = (Real.exp 1 * Real.exp (-1)) * (-1 : ℝ) ^ (k + 1) := by ring
        _ = (-1 : ℝ) ^ (k + 1) := by rw [hexp1, one_mul]
    rw [hsub_deriv, (iteratedDeriv_sub_one_mul_one isOpen_Iio h1 hg).2 k, ih, hexp_shift] at hstep
    dsimp only [g] at hstep
    have hrec := congrArg (Int.cast (R := ℝ)) (Nat.numDerangements_add_one_sub_self k)
    push_cast at hstep hrec
    rw [add_one_mul] at hstep
    linarith

/-- Mellin derivative representation of the $r$-partial deranged Bell numbers:
$\tilde{w}_{n, r} =
\frac{e}{r!} \left. (xD)^n \Bigl(\frac{(x - 1)^r e^{-x}}{2 - x}\Bigr) \right|_{x=1}$. -/
theorem partialDerangedBell_eq_eulerDeriv_iterate (n r : ℕ) :
    (partialDerangedBell n r : ℝ) =
      Real.exp 1 / (r.factorial : ℝ) *
        Real.eulerDeriv^[n] (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x) / (2 - x)) 1 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (1 - x) / (2 - x)
  have h1 : (1 : ℝ) ∈ Set.Iio (2 : ℝ) := by norm_num
  have hg : ContDiffOn ℝ ∞ g (Set.Iio 2) :=
    (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)).contDiffOn.div
      (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ sub_ne_zero.2 hx.ne'
  have hrew : (fun x : ℝ ↦ (x - 1) ^ r * Real.exp (-x) / (2 - x)) =
      fun x : ℝ ↦ Real.exp (-1) * ((x - 1) ^ r * g x) := by
    ext x; dsimp only [g]
    have hexp : Real.exp (-1) * Real.exp (1 - x) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    rw [← hexp]; ring
  have hsmooth : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x - 1) ^ r * g x) (Set.Iio 2) :=
    ((contDiffOn_id.sub contDiffOn_const).pow r).mul hg
  rw [hrew, eulerDeriv_iterate_const_mul,
    eulerDeriv_iterate_eq_sum_stirlingSecond isOpen_Iio hsmooth n h1]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (n.stirlingSecond k : ℝ) * (1 : ℝ) ^ k *
            iteratedDeriv k (fun x : ℝ ↦ (x - 1) ^ r * g x) 1 =
        (r.factorial : ℝ) * (partialDerangedBell n r : ℝ) := by
    rw [partialDerangedBell_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_sub_one_pow_mul_one isOpen_Iio h1 hg r k,
      iteratedDeriv_exp_one_sub_div_two_sub_one, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.rencontreNumber_eq_choose_mul_numDerangements]
    push_cast; ring
  rw [hsum]
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hrfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  calc (partialDerangedBell n r : ℝ)
      = (Real.exp 1 * Real.exp (-1)) * (partialDerangedBell n r : ℝ) := by rw [hexp1, one_mul]
    _ = Real.exp 1 / (r.factorial : ℝ) *
          (Real.exp (-1) * ((r.factorial : ℝ) * (partialDerangedBell n r : ℝ))) := by
          field_simp [hrfac]

/-- Recovering `partialDerangedBell n r` as the $n$-th derivative at $t = 0$ of the closed-form
exponential generating function $G(t; r)$. -/
theorem iteratedDeriv_egf_partialDerangedBell_zero (n r : ℕ) :
    iteratedDeriv n
        (fun t : ℝ ↦
          (Real.exp t - 1) ^ r * Real.exp (-(Real.exp t - 1)) /
            ((r.factorial : ℝ) * (2 - Real.exp t))) 0 =
      (partialDerangedBell n r : ℝ) := by
  let f : ℝ → ℝ := fun x ↦
    Real.exp 1 / (r.factorial : ℝ) * ((x - 1) ^ r * Real.exp (-x) / (2 - x))
  have hf : ContDiffOn ℝ ∞ f (Set.Iio 2) :=
    contDiffOn_const.mul
      ((((contDiffOn_id.sub contDiffOn_const).pow r).mul
        (Real.contDiff_exp.comp contDiff_neg).contDiffOn).div
        (contDiffOn_const.sub contDiffOn_id) fun _ hx ↦ sub_ne_zero.2 hx.ne')
  have hcomp :
      (fun t : ℝ ↦
          (Real.exp t - 1) ^ r * Real.exp (-(Real.exp t - 1)) /
            ((r.factorial : ℝ) * (2 - Real.exp t))) =
        fun t : ℝ ↦ f (Real.exp t) := by
    ext t; dsimp only [f]
    have hexp : Real.exp (-(Real.exp t - 1)) = Real.exp 1 * Real.exp (-Real.exp t) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  have h0 : Real.exp (0 : ℝ) ∈ Set.Iio (2 : ℝ) := by norm_num
  rw [hcomp, iteratedDeriv_comp_exp_eq_eulerDeriv_iterate isOpen_Iio hf n h0, Real.exp_zero,
    eulerDeriv_iterate_const_mul, ← partialDerangedBell_eq_eulerDeriv_iterate]


end Papers.arxiv_2507_21643
