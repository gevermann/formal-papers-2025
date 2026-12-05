module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Raşa, "Kernels for composition of positive linear operators",
   arXiv:2506.23579 (v1), https://arxiv.org/abs/2506.23579v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23579.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Composition Kernels for Szász–Mirakjan–Durrmeyer Operators (`arXiv:2506.23579v1`, Section 4)

Formalizes Section 4 of Abel, Acu, Heilmann, and Raşa (`arXiv:2506.23579v1`) on the composition of
Szász–Mirakjan–Durrmeyer operators $S_n$ on $[0, \infty)$, under standard Lean axioms:

1. **Theorem 9 — elementary Bessel-free proof of the two-operator kernel identity**
   (`szaszCompKernel_two_eq`): proves $K_{m,n}(x, y) = K_{m n / (m + n)}(x, y)$ for $m, n > 0$ and
   all $x, y \in \mathbb{R}$ following the paper's elementary derivation step-by-step via the basis
   Gram integral expansion (`szaszCompKernel_two_eq_double_tsum`), the iterated-derivative monomial
   evaluation $(k + \ell)^{\underline{k}} =
   \left.(\mathrm{d}/\mathrm{d}s)^k s^{k+\ell}\right|_{s=1}$, the Leibniz exponential derivative
   formula (`iteratedDeriv_pow_mul_exp_one`) and inner-series identity
   (`szasz_inner_sum_eq_iteratedDeriv`, `szasz_inner_sum_eq`), Cauchy double-series
   reindexing (`szasz_double_sum_eq`), and exponential resummation, together with the operator
   semigroup law (`szaszDurrmeyer_comp_eq`) and Heilmann's commutativity theorem
   (`szaszDurrmeyer_comm`) on $W_\alpha$ for $\alpha < m n / (m + n)$.
2. **Remark 10 — iterated $r$-fold composition and harmonic mean** (`harmonicMeanTuple`,
   `szaszCompKernelForward_eq_inv_sum`, `szaszCompKernelForward_eq_harmonicMean`,
   `szaszCompKernelTuple_eq_inv_sum`, `szaszCompKernelTuple_eq_harmonicMean`,
   `szaszCompOpTuple_eq_harmonicMean`).
3. **Remark 11 — iterate $S_n^r$ kernel and operator representation** (`szaszCompKernel_replicate`,
   `szaszDurrmeyer_iterate`).
4. **Modified Bessel $I_0$ representations** (`Real.besselI_zero_eq_tsum`,
   `MeasureTheory.szaszDurrmeyerKernel_eq_besselI`, `szaszDurrmeyerKernel_eq_exp_mul_tsum`,
   `szaszCompKernel_two_eq_besselI`).

## Main declarations

* `Papers.arxiv_2506_23579.iteratedDeriv_pow_mul_exp_one`,
  `Papers.arxiv_2506_23579.szasz_inner_sum_eq_iteratedDeriv`,
  `Papers.arxiv_2506_23579.szasz_inner_sum_eq`,
  `Papers.arxiv_2506_23579.szasz_double_sum_eq`,
  `Papers.arxiv_2506_23579.szaszCompKernel_two_eq_double_tsum`.
* `Papers.arxiv_2506_23579.szaszCompKernel_two_eq`,
  `Papers.arxiv_2506_23579.integral_szaszDurrmeyerKernel_mul_eq`,
  `Papers.arxiv_2506_23579.szaszDurrmeyer_comp_eq`,
  `Papers.arxiv_2506_23579.szaszDurrmeyer_comm`.
* `Papers.arxiv_2506_23579.harmonicMeanTuple`,
  `Papers.arxiv_2506_23579.szaszCompKernelForward_eq_inv_sum`,
  `Papers.arxiv_2506_23579.szaszCompKernelForward_eq_harmonicMean`,
  `Papers.arxiv_2506_23579.szaszCompKernelTuple_eq_inv_sum`,
  `Papers.arxiv_2506_23579.szaszCompKernelTuple_eq_harmonicMean`,
  `Papers.arxiv_2506_23579.szaszCompOpTuple_eq_harmonicMean`.
* `Papers.arxiv_2506_23579.szaszCompKernel_replicate`,
  `Papers.arxiv_2506_23579.szaszDurrmeyer_iterate`.
* `Papers.arxiv_2506_23579.szaszDurrmeyerKernel_eq_exp_mul_tsum`,
  `Papers.arxiv_2506_23579.szaszCompKernel_two_eq_besselI`.

## Source correspondence

In `AAHR-Kernel-representations-arXiv.tex`, Section 4
(`\label{sec4}`, lines 596–728):

* Theorem 9 (`\label{Thm8}`, lines 626–691): `szaszCompKernel_two_eq`,
  `integral_szaszDurrmeyerKernel_mul_eq`, and intermediate steps
  `szaszCompKernel_two_eq_double_tsum`, `iteratedDeriv_pow_mul_exp_one`,
  `szasz_inner_sum_eq_iteratedDeriv`, `szasz_inner_sum_eq`, `szasz_double_sum_eq`, plus operator
  semigroup and commutativity corollaries `szaszDurrmeyer_comp_eq` and `szaszDurrmeyer_comm`
  (lines 166–168, 611–616).
* Remark 10 (lines 693–706): `harmonicMeanTuple`, `szaszCompKernelForward_eq_inv_sum`,
  `szaszCompKernelForward_eq_harmonicMean`, `szaszCompKernelTuple_eq_inv_sum`,
  `szaszCompKernelTuple_eq_harmonicMean`, `szaszCompOpTuple_eq_inv_sum`,
  `szaszCompOpTuple_eq_harmonicMean`.
* Remark 11 (lines 708–713): `szaszCompKernel_replicate`, `szaszCompKernelTuple_const`,
  `szaszCompKernelForward_const`, `szaszDurrmeyer_iterate`.
* Bessel $I_0$ formulas (lines 714–724): `Real.besselI_zero_eq_tsum`,
  `MeasureTheory.szaszDurrmeyerKernel_eq_besselI`, `szaszDurrmeyerKernel_eq_exp_mul_tsum`,
  `szaszCompKernel_two_eq_besselI`.

## Formalization Notes

None in Section 4.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2506_23579

/-! ### 1. Elementary Bessel-Free Proof of the Two-Operator Kernel Identity -/

private lemma hasSum_pow_div_factorial_exp (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  have hsum := (Real.summable_pow_div_factorial z).hasSum
  have hexp : Real.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [← hexp] at hsum

private lemma add_choose_left_eq_sum_range (k ℓ : ℕ) :
    (k + ℓ).choose k = ∑ j ∈ Finset.range (k + 1), k.choose j * ℓ.choose j := by
  rw [Nat.add_comm k ℓ, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hjk, mul_comm]

private lemma descFactorial_div_factorial_eq_sum (k ℓ : ℕ) :
    ((k + ℓ).descFactorial k : ℝ) / (ℓ.factorial : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) *
          if j ≤ ℓ then (1 / ((ℓ - j).factorial : ℝ)) else 0 := by
  have hℓ : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.factorial_ne_zero
  rw [Nat.descFactorial_eq_factorial_mul_choose, add_choose_left_eq_sum_range]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  by_cases hjℓ : j ≤ ℓ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hjℓ).elim]
    have hsub : ((ℓ - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ℓ - j).factorial_ne_zero
    have hfac : (ℓ.choose j : ℝ) * (j.factorial : ℝ) * ((ℓ - j).factorial : ℝ) =
        (ℓ.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjℓ
    field_simp
    rw [← hfac]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjℓ h).elim]
    have hlt : ℓ < j := Nat.lt_of_not_ge hjℓ
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma descFactorial_eq_iteratedDeriv_pow_one (k ℓ : ℕ) :
    ((k + ℓ).descFactorial k : ℝ) = iteratedDeriv k (fun s : ℝ ↦ s ^ (k + ℓ)) 1 := by
  rw [iteratedDeriv_pow]
  simp

/-- Leibniz evaluation of $\left.\left(\frac{\mathrm{d}}{\mathrm{d}s}\right)^k
\bigl(s^k e^{c s}\bigr)\right|_{s=1}$ as
$\left(\sum_{j=0}^k \binom{k}{j} \frac{k!}{j!} c^j\right) e^c$. -/
theorem iteratedDeriv_pow_mul_exp_one (k : ℕ) (c : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ k * Real.exp (c * s)) 1 =
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * c ^ j) *
      Real.exp c := by
  have heq : (fun s : ℝ ↦ s ^ k * Real.exp (c * s)) =
      ((fun s : ℝ ↦ Real.exp (c * s)) * fun s : ℝ ↦ s ^ k) := by
    ext s
    simp only [Pi.mul_apply, mul_comm]
  have hf : ContDiffAt ℝ k (fun s : ℝ ↦ Real.exp (c * s)) 1 :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hg : ContDiffAt ℝ k (fun s : ℝ ↦ s ^ k) 1 := (contDiff_id.pow k).contDiffAt
  rw [heq, iteratedDeriv_mul hf hg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hdesc : (k.descFactorial (k - j) : ℝ) = (k.factorial : ℝ) / (j.factorial : ℝ) := by
    have hnat : k.descFactorial (k - j) * j.factorial = k.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hjk]
      calc (k - j).factorial * k.choose j * j.factorial
        _ = k.choose j * j.factorial * (k - j).factorial := by ring
        _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hjk
    have hcast : (k.descFactorial (k - j) : ℝ) * (j.factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast hnat
    exact (eq_div_iff hjfac).mpr hcast
  have hexp_deriv : iteratedDeriv j (fun s : ℝ ↦ Real.exp (c * s)) 1 = c ^ j * Real.exp c := by
    simpa only [mul_one] using congr_fun (iteratedDeriv_exp_const_mul j c) 1
  have hpow_deriv : iteratedDeriv (k - j) (fun s : ℝ ↦ s ^ k) 1 =
      (k.factorial : ℝ) / (j.factorial : ℝ) := by
    rw [iteratedDeriv_pow, one_pow, mul_one, hdesc]
  rw [hexp_deriv, hpow_deriv]
  ring

/-- Convergent series identity (`HasSum`) for the falling-factorial weighted Szász–Mirakjan sum:
for all $m, n, y \in \mathbb{R}$ and $k \in \mathbb{N}$,
$\sum_{\ell=0}^\infty s_{n,\ell}(y) \left(\frac{n}{m+n}\right)^\ell (k + \ell)^{\underline{k}} =
e^{-n y} \left(\sum_{j=0}^k \binom{k}{j} \frac{k!}{j!} \left(\frac{n^2 y}{m + n}\right)^j\right)
\exp\left(\frac{n^2 y}{m + n}\right)$. -/
theorem hasSum_szasz_inner_sum (m n y : ℝ) (k : ℕ) :
    HasSum (fun ℓ : ℕ ↦ szaszBasis n ℓ y * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ))
      (Real.exp (-(n * y)) *
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) *
            (n ^ 2 * y / (m + n)) ^ j) *
        Real.exp (n ^ 2 * y / (m + n))) := by
  let c : ℝ := n ^ 2 * y / (m + n)
  let term : ℕ → ℕ → ℝ := fun j ℓ ↦
    (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) *
      if j ≤ ℓ then c ^ ℓ / ((ℓ - j).factorial : ℝ) else 0
  have hterm_sum (j : ℕ) :
      HasSum (term j)
        (((k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * c ^ j) *
          Real.exp c) := by
    have hshift :
        HasSum (fun d : ℕ ↦ term j (d + j))
          (((k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * c ^ j) *
            Real.exp c) := by
      have hexp := (hasSum_pow_div_factorial_exp c).mul_left
        ((k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * c ^ j)
      refine hexp.congr_fun fun d ↦ ?_
      dsimp [term]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left j d)).elim,
        Nat.add_sub_cancel_right, pow_add]
      ring
    have hinit : ∑ ℓ ∈ Finset.range j, term j ℓ = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hnot : ¬ j ≤ ℓ := not_le.mpr (Finset.mem_range.mp hℓ)
      dsimp [term]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]
    have hfull := (hasSum_nat_add_iff j).mp hshift
    rwa [hinit, add_zero] at hfull
  have hfin := (hasSum_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦ hterm_sum j).mul_left
    (Real.exp (-(n * y)))
  have hrhs :
      Real.exp (-(n * y)) *
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * c ^ j) *
            Real.exp c) =
      Real.exp (-(n * y)) *
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * c ^ j) *
        Real.exp c := by
    rw [← Finset.sum_mul, mul_assoc]
  rw [hrhs] at hfin
  refine hfin.congr_fun fun ℓ ↦ ?_
  have hpow : (n * y) ^ ℓ * (n / (m + n)) ^ ℓ = c ^ ℓ := by
    rw [← mul_pow]
    congr 1
    dsimp [c]
    ring
  symm
  calc Real.exp (-(n * y)) * ∑ j ∈ Finset.range (k + 1), term j ℓ
    _ = Real.exp (-(n * y)) * (c ^ ℓ *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) *
              if j ≤ ℓ then (1 / ((ℓ - j).factorial : ℝ)) else 0) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [term]
        split_ifs <;> ring
    _ = Real.exp (-(n * y)) *
          (c ^ ℓ * (((k + ℓ).descFactorial k : ℝ) / (ℓ.factorial : ℝ))) := by
        rw [← descFactorial_div_factorial_eq_sum]
    _ = szaszBasis n ℓ y * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ) := by
        rw [szaszBasis_apply, ← hpow]
        ring

/-- Closed-form `tsum` evaluation of
$\sum_{\ell=0}^\infty s_{n,\ell}(y) \left(\frac{n}{m+n}\right)^\ell (k + \ell)^{\underline{k}}$ for
all $m, n, y \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem szasz_inner_sum_eq (m n y : ℝ) (k : ℕ) :
    (∑' ℓ : ℕ, szaszBasis n ℓ y * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ)) =
      Real.exp (-(n * y)) *
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) *
            (n ^ 2 * y / (m + n)) ^ j) *
        Real.exp (n ^ 2 * y / (m + n)) :=
  (hasSum_szasz_inner_sum m n y k).tsum_eq

/-- Iterated-derivative identity for the weighted Szász–Mirakjan $\ell$-series, equating it with
both $e^{-n y} \left.\left(\frac{\mathrm{d}}{\mathrm{d}s}\right)^k
\left\{s^k \sum_{\ell \ge 0} \frac{1}{\ell!}\left(\frac{n^2 y s}{m + n}\right)^\ell\right\}
\right|_{s=1}$ and
$e^{-n y} \left.\left(\frac{\mathrm{d}}{\mathrm{d}s}\right)^k
\left\{s^k \exp\left(\frac{n^2 y s}{m + n}\right)\right\}\right|_{s=1}$. -/
theorem szasz_inner_sum_eq_iteratedDeriv (m n y : ℝ) (k : ℕ) :
    (∑' ℓ : ℕ, szaszBasis n ℓ y * (n / (m + n)) ^ ℓ *
        iteratedDeriv k (fun s : ℝ ↦ s ^ (k + ℓ)) 1) =
      Real.exp (-(n * y)) *
        iteratedDeriv k
          (fun s : ℝ ↦ s ^ k * ∑' ℓ : ℕ, (n ^ 2 * y * s / (m + n)) ^ ℓ / (ℓ.factorial : ℝ)) 1 ∧
      Real.exp (-(n * y)) *
        iteratedDeriv k
          (fun s : ℝ ↦ s ^ k * ∑' ℓ : ℕ, (n ^ 2 * y * s / (m + n)) ^ ℓ / (ℓ.factorial : ℝ)) 1 =
      Real.exp (-(n * y)) *
        iteratedDeriv k (fun s : ℝ ↦ s ^ k * Real.exp (n ^ 2 * y / (m + n) * s)) 1 := by
  have hfun :
      (fun s : ℝ ↦ s ^ k * ∑' ℓ : ℕ, (n ^ 2 * y * s / (m + n)) ^ ℓ / (ℓ.factorial : ℝ)) =
        fun s : ℝ ↦ s ^ k * Real.exp (n ^ 2 * y / (m + n) * s) := by
    ext s
    have harg : n ^ 2 * y * s / (m + n) = n ^ 2 * y / (m + n) * s := by ring
    rw [harg, (hasSum_pow_div_factorial_exp _).tsum_eq]
  refine ⟨?_, by rw [hfun]⟩
  simp_rw [← descFactorial_eq_iteratedDeriv_pow_one]
  rw [szasz_inner_sum_eq, hfun, iteratedDeriv_pow_mul_exp_one, mul_assoc]

/-- Double-series Cauchy reindexing and exponential resummation identity: for all
$a, b \in \mathbb{R}$,
$\sum_{k \ge 0} \frac{a^k}{k!} \sum_{j=0}^k \binom{k}{j} \frac{1}{j!} b^j =
\sum_{j \ge 0} \frac{b^j}{(j!)^2} \sum_{d \ge 0} \frac{a^{j + d}}{d!} =
e^a \sum_{j \ge 0} \frac{b^j a^j}{(j!)^2}$. -/
theorem szasz_double_sum_eq (a b : ℝ) :
    (∑' k : ℕ, a ^ k / (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j) =
      (∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j *
        ∑' d : ℕ, a ^ (j + d) / (d.factorial : ℝ)) ∧
    (∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j *
        ∑' d : ℕ, a ^ (j + d) / (d.factorial : ℝ)) =
      Real.exp a * ∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j := by
  let f : ℕ → ℝ := fun j ↦ ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j
  let g : ℕ → ℝ := fun d ↦ a ^ d / (d.factorial : ℝ)
  have hf_norm : Summable fun j : ℕ ↦ ‖f j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Real.summable_pow_div_factorial |a * b|)
    dsimp [f]
    have hfac1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
    have hfac_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
    have hsq : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by nlinarith
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hfac_pos),
      abs_pow, abs_pow]
    calc ((j.factorial : ℝ) ^ 2)⁻¹ * |b| ^ j * |a| ^ j
      _ = |a * b| ^ j / ((j.factorial : ℝ) ^ 2) := by
          rw [abs_mul, mul_pow]
          ring
      _ ≤ |a * b| ^ j / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hfac_pos hsq
  have hg_norm : Summable fun d : ℕ ↦ ‖g d‖ := by
    have heq : (fun d : ℕ ↦ ‖g d‖) = fun d : ℕ ↦ |a| ^ d / (d.factorial : ℝ) := by
      ext d
      dsimp [g]
      have hd : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
      rw [abs_div, abs_pow, abs_of_pos hd]
    rw [heq]
    exact Real.summable_pow_div_factorial |a|
  have hcauchy := (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm).symm
  have hinner (k : ℕ) :
      a ^ k / (k.factorial : ℝ) *
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j) =
        ∑ j ∈ Finset.range (k + 1), f j * g (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hsubfac : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
    have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hpow : a ^ k = a ^ j * a ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    dsimp [f, g]
    rw [hpow]
    field_simp
    rw [← hchoose]
    ring
  have hsecond :
      (∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j *
          ∑' d : ℕ, a ^ (j + d) / (d.factorial : ℝ)) =
        Real.exp a * ∑' j : ℕ, f j := by
    have hjterm (j : ℕ) :
        ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * (∑' d : ℕ, a ^ (j + d) / (d.factorial : ℝ)) =
          f j * Real.exp a := by
      have hd : (fun d : ℕ ↦ a ^ (j + d) / (d.factorial : ℝ)) =
          fun d : ℕ ↦ a ^ j * g d := by
        ext d; dsimp [g]; rw [pow_add]; ring
      rw [hd, tsum_mul_left, (hasSum_pow_div_factorial_exp a).tsum_eq]
      dsimp [f]
      ring
    simp_rw [hjterm, tsum_mul_right, mul_comm _ (Real.exp a)]
  refine ⟨?_, hsecond⟩
  simp_rw [hinner]
  rw [hcauchy, (hasSum_pow_div_factorial_exp a).tsum_eq, mul_comm _ (Real.exp a), ← hsecond]

/-- Summability of the outer $k$-series in the Gram expansion of $K_{m,n}(x, y)$. -/
private lemma summable_szasz_outer_series (m n x y : ℝ) :
    Summable fun k : ℕ ↦
      szaszBasis m k x * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
        ∑' ℓ : ℕ, szaszBasis n ℓ y * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ) := by
  let a : ℝ := m ^ 2 * x / (m + n)
  let b : ℝ := n ^ 2 * y / (m + n)
  let f : ℕ → ℝ := fun j ↦ ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j
  let g : ℕ → ℝ := fun d ↦ a ^ d / (d.factorial : ℝ)
  have hf_norm : Summable fun j : ℕ ↦ ‖f j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Real.summable_pow_div_factorial |a * b|)
    dsimp [f]
    have hfac1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
    have hfac_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
    have hsq : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by nlinarith
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hfac_pos),
      abs_pow, abs_pow]
    calc ((j.factorial : ℝ) ^ 2)⁻¹ * |b| ^ j * |a| ^ j
      _ = |a * b| ^ j / ((j.factorial : ℝ) ^ 2) := by
          rw [abs_mul, mul_pow]
          ring
      _ ≤ |a * b| ^ j / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hfac_pos hsq
  have hg_norm : Summable fun d : ℕ ↦ ‖g d‖ := by
    have heq : (fun d : ℕ ↦ ‖g d‖) = fun d : ℕ ↦ |a| ^ d / (d.factorial : ℝ) := by
      ext d
      dsimp [g]
      have hd : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
      rw [abs_div, abs_pow, abs_of_pos hd]
    rw [heq]
    exact Real.summable_pow_div_factorial |a|
  have hcauchy_sum : Summable fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), f j * g (k - j) :=
    (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).of_norm
  refine (hcauchy_sum.mul_left
    (Real.exp (-(n * y)) * Real.exp (-(m * x)) * Real.exp b)).congr fun k ↦ ?_
  rw [szasz_inner_sum_eq m n y k, szaszBasis_apply]
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpow : (m * x) ^ k * (m / (m + n)) ^ k = a ^ k := by
    rw [← mul_pow]
    congr 1
    dsimp [a]
    ring
  have hsum_eq :
      a ^ k / (k.factorial : ℝ) *
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j) =
        ∑ j ∈ Finset.range (k + 1), f j * g (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hsubfac : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
    have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hpowa : a ^ k = a ^ j * a ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    dsimp [f, g]
    rw [hpowa]
    field_simp
    rw [← hchoose]
    ring
  have hcancel :
      ((k.factorial : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * b ^ j =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    field_simp
  calc Real.exp (-(n * y)) * Real.exp (-(m * x)) * Real.exp b *
        ∑ j ∈ Finset.range (k + 1), f j * g (k - j)
    _ = Real.exp (-(n * y)) * Real.exp (-(m * x)) * Real.exp b *
        (a ^ k / (k.factorial : ℝ) *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j) := by
        rw [← hsum_eq]
    _ = (m * x) ^ k / (k.factorial : ℝ) * Real.exp (-(m * x)) * (m / (m + n)) ^ k *
        (((k.factorial : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * b ^ j) *
        (Real.exp (-(n * y)) * Real.exp b) := by
        rw [hcancel, ← hpow]
        ring
    _ = (m * x) ^ k / (k.factorial : ℝ) * Real.exp (-(m * x)) * (m / (m + n)) ^ k *
          ((k.factorial : ℝ))⁻¹ *
          (Real.exp (-(n * y)) *
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * b ^ j) *
            Real.exp b) := by
        ring

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hcont : AEStronglyMeasurable (fun a ↦ ∑' k, F k a) μ)
    (hF_int : ∀ k : ℕ, Integrable (F k) μ) (hF_sum : Summable fun k : ℕ ↦ ∫ a, ‖F k a‖ ∂μ) :
    Integrable (fun a ↦ ∑' k : ℕ, F k a) μ := by
  refine ⟨hcont, ?_⟩
  have hle : ∫⁻ a, ‖∑' k : ℕ, F k a‖ₑ ∂μ ≤ ∑' k : ℕ, ∫⁻ a, ‖F k a‖ₑ ∂μ := by
    calc ∫⁻ a, ‖∑' k : ℕ, F k a‖ₑ ∂μ
      _ ≤ ∫⁻ a, ∑' k : ℕ, ‖F k a‖ₑ ∂μ := lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' k : ℕ, ∫⁻ a, ‖F k a‖ₑ ∂μ :=
        lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm
  refine lt_of_le_of_lt hle ?_
  have hterm (k : ℕ) : ∫⁻ a, ‖F k a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F k a‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
  simp_rw [hterm]
  have hnn (k : ℕ) : 0 ≤ ∫ a, ‖F k a‖ ∂μ := integral_nonneg fun a ↦ norm_nonneg _
  let c : ℕ → ℝ≥0 := fun k ↦ ⟨∫ a, ‖F k a‖ ∂μ, hnn k⟩
  have hcoe (k : ℕ) : ENNReal.ofReal (∫ a, ‖F k a‖ ∂μ) = (c k : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hnn k)
  simp_rw [hcoe]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hF_sum)).lt_top

/-- Gram-moment double-series expansion of $K_{m,n}(x, y)$ for $0 < m$, $0 < n$, and all
$x, y \in \mathbb{R}$:
$K_{m,n}(x, y) = \frac{m n}{m + n} \sum_{k \ge 0} s_{m,k}(x) \left(\frac{m}{m + n}\right)^k
\frac{1}{k!} \sum_{\ell \ge 0} s_{n,\ell}(y) \left(\frac{n}{m + n}\right)^\ell
(k + \ell)^{\underline{k}}$. -/
theorem szaszCompKernel_two_eq_double_tsum {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    szaszCompKernel [m, n] x y =
      m * n / (m + n) *
        ∑' k : ℕ, szaszBasis m k x * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
          ∑' ℓ : ℕ, szaszBasis n ℓ y * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ) := by
  have hmn : 0 < m + n := add_pos hm hn
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  -- Inner integral for each fixed `k`
  have hinner_int (k : ℕ) (z : ℝ) :
      IntegrableOn (fun t ↦ szaszDurrmeyerKernel n t z * szaszBasis m k t)
        (Set.Ici (0 : ℝ)) volume ∧
      (∫ t in Set.Ici (0 : ℝ), szaszDurrmeyerKernel n t z * szaszBasis m k t) =
        n / (m + n) * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
          ∑' ℓ : ℕ, szaszBasis n ℓ z * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ) := by
    let G : ℕ → ℝ → ℝ := fun ℓ t ↦ szaszBasis n ℓ z * (szaszBasis m k t * szaszBasis n ℓ t)
    have hG_int (ℓ : ℕ) : Integrable (G ℓ) μ :=
      (integrableOn_szaszBasis_mul hm hn k ℓ).const_mul (szaszBasis n ℓ z)
    have hbin (ℓ : ℕ) :
        m ^ k * n ^ ℓ / (m + n) ^ (k + ℓ + 1) * ((k + ℓ).choose ℓ : ℝ) =
          1 / (m + n) * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
            ((n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ)) := by
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hmn_ne : m + n ≠ 0 := hmn.ne'
      have hdesc : ((k + ℓ).descFactorial k : ℝ) =
          (k.factorial : ℝ) * ((k + ℓ).choose ℓ : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
        push_cast
        rfl
      rw [hdesc, pow_succ, pow_add, div_pow, div_pow]
      field_simp
    have hG_norm (ℓ : ℕ) :
        ∫ t, ‖G ℓ t‖ ∂μ =
          (Real.exp (n * (|z| - z)) * (1 / (m + n)) * (m / (m + n)) ^ k *
            ((k.factorial : ℝ))⁻¹) *
            (szaszBasis n ℓ |z| * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ)) := by
      have heq : ∀ t ∈ Set.Ici (0 : ℝ),
          ‖G ℓ t‖ = |szaszBasis n ℓ z| * (szaszBasis m k t * szaszBasis n ℓ t) := by
        intro t ht
        dsimp [G]
        rw [abs_mul, abs_mul, abs_of_nonneg (szaszBasis_nonneg hm.le ht k),
          abs_of_nonneg (szaszBasis_nonneg hn.le ht ℓ)]
      rw [setIntegral_congr_fun measurableSet_Ici heq, integral_const_mul,
        integral_szaszBasis_mul_Ici hm hn k ℓ, abs_szaszBasis_of_nonneg hn.le ℓ z, hbin ℓ]
      ring
    have hG_sum : Summable fun ℓ : ℕ ↦ ∫ t, ‖G ℓ t‖ ∂μ := by
      simp_rw [hG_norm]
      exact (hasSum_szasz_inner_sum m n |z| k).summable.mul_left _
    have hpoint (t : ℝ) :
        szaszDurrmeyerKernel n t z * szaszBasis m k t = n * ∑' ℓ : ℕ, G ℓ t := by
      rw [szaszDurrmeyerKernel_apply, mul_assoc, ← tsum_mul_right]
      congr 1
      refine tsum_congr fun ℓ ↦ ?_
      dsimp [G]
      ring
    have hcont : Continuous fun t : ℝ ↦ ∑' ℓ : ℕ, G ℓ t := by
      have heq : (fun t : ℝ ↦ ∑' ℓ : ℕ, G ℓ t) =
          fun t ↦ n⁻¹ * (szaszDurrmeyerKernel n t z * szaszBasis m k t) := by
        ext t
        rw [hpoint t, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
      rw [heq]
      exact continuous_const.mul
        ((continuous_szaszDurrmeyerKernel_left n z).mul (continuous_szaszBasis m k))
    have hintG := integrable_tsum_of_summable_integral_norm hcont.aestronglyMeasurable hG_int hG_sum
    refine ⟨by simpa only [IntegrableOn, hpoint] using hintG.const_mul n, ?_⟩
    simp_rw [hpoint]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
    have hterm (ℓ : ℕ) :
        ∫ t, G ℓ t ∂μ =
          (1 / (m + n) * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹) *
            (szaszBasis n ℓ z * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ)) := by
      dsimp [G, μ]
      rw [integral_const_mul, integral_szaszBasis_mul_Ici hm hn k ℓ, hbin ℓ]
      ring
    simp_rw [hterm, tsum_mul_left]
    ring
  -- Outer integral over `k`
  let F : ℕ → ℝ → ℝ := fun k t ↦ szaszBasis m k x * (szaszDurrmeyerKernel n t y * szaszBasis m k t)
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (hinner_int k y).1.const_mul (szaszBasis m k x)
  have hF_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_szasz_outer_series m n |x| |y|).mul_left
        (Real.exp (m * (|x| - x)) * Real.exp (n * (|y| - y)) * (n / (m + n))))
    calc ∫ t, ‖F k t‖ ∂μ
      _ ≤ ∫ t, Real.exp (m * (|x| - x)) * Real.exp (n * (|y| - y)) * szaszBasis m k |x| *
            (szaszDurrmeyerKernel n t |y| * szaszBasis m k t) ∂μ := by
          refine integral_mono_ae (hF_int k).norm
            ((hinner_int k |y|).1.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          dsimp [F]
          rw [abs_mul, abs_mul, abs_szaszBasis_of_nonneg hm.le k x,
            abs_of_nonneg (szaszBasis_nonneg hm.le ht k)]
          have hky : |szaszDurrmeyerKernel n t y| ≤
              Real.exp (n * (|y| - y)) * szaszDurrmeyerKernel n t |y| := by
            rw [szaszDurrmeyerKernel_comm n t y, szaszDurrmeyerKernel_comm n t |y|]
            exact abs_szaszDurrmeyerKernel_le hn.le ht y
          have hnn1 : 0 ≤ szaszBasis m k |x| := szaszBasis_nonneg hm.le (abs_nonneg x) k
          have hnn2 : 0 ≤ szaszBasis m k t := szaszBasis_nonneg hm.le ht k
          calc (Real.exp (m * (|x| - x)) * szaszBasis m k |x|) *
                (|szaszDurrmeyerKernel n t y| * szaszBasis m k t)
            _ ≤ (Real.exp (m * (|x| - x)) * szaszBasis m k |x|) *
                ((Real.exp (n * (|y| - y)) * szaszDurrmeyerKernel n t |y|) *
                  szaszBasis m k t) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hky hnn2) (by positivity)
            _ = Real.exp (m * (|x| - x)) * Real.exp (n * (|y| - y)) * szaszBasis m k |x| *
                (szaszDurrmeyerKernel n t |y| * szaszBasis m k t) := by ring
      _ = (Real.exp (m * (|x| - x)) * Real.exp (n * (|y| - y)) * (n / (m + n))) *
            (szaszBasis m k |x| * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
              ∑' ℓ : ℕ, szaszBasis n ℓ |y| * (n / (m + n)) ^ ℓ *
                ((k + ℓ).descFactorial k : ℝ)) := by
          dsimp [μ]
          rw [integral_const_mul, (hinner_int k |y|).2]
          ring
  have hpointF (t : ℝ) :
      szaszDurrmeyerKernel n t y * szaszDurrmeyerKernel m x t = m * ∑' k : ℕ, F k t := by
    rw [szaszDurrmeyerKernel_apply m x t, ← mul_assoc, mul_comm _ m, mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp [F]
    ring
  rw [szaszCompKernel_two]
  simp_rw [hpointF]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have htermF (k : ℕ) :
      ∫ t, F k t ∂μ =
        (n / (m + n)) *
          (szaszBasis m k x * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
            ∑' ℓ : ℕ, szaszBasis n ℓ y * (n / (m + n)) ^ ℓ *
              ((k + ℓ).descFactorial k : ℝ)) := by
    dsimp [F, μ]
    rw [integral_const_mul, (hinner_int k y).2]
    ring
  simp_rw [htermF, tsum_mul_left]
  ring

/-- Composition kernel theorem for two Szász–Mirakjan–Durrmeyer operators (elementary derivation):
for $m > 0$, $n > 0$, and all $x, y \in \mathbb{R}$,
$K_{m,n}(x, y) = K_{m n / (m + n)}(x, y)$. -/
theorem szaszCompKernel_two_eq {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    szaszCompKernel [m, n] x y = szaszDurrmeyerKernel (m * n / (m + n)) x y := by
  have hmn : m + n ≠ 0 := (add_pos hm hn).ne'
  rw [szaszCompKernel_two_eq_double_tsum hm hn x y]
  let a : ℝ := m ^ 2 * x / (m + n)
  let b : ℝ := n ^ 2 * y / (m + n)
  have hterm (k : ℕ) :
      szaszBasis m k x * (m / (m + n)) ^ k * ((k.factorial : ℝ))⁻¹ *
          (∑' ℓ : ℕ, szaszBasis n ℓ y * (n / (m + n)) ^ ℓ * ((k + ℓ).descFactorial k : ℝ)) =
        Real.exp (-n * y - m * x + b) *
          (a ^ k / (k.factorial : ℝ) *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j) := by
    rw [szasz_inner_sum_eq m n y k, szaszBasis_apply]
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hpow : (m * x) ^ k * (m / (m + n)) ^ k = a ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp [a]
      ring
    have hexp : Real.exp (-(m * x)) * Real.exp (-(n * y)) * Real.exp b =
        Real.exp (-n * y - m * x + b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have hsum_cancel :
        ((k.factorial : ℝ))⁻¹ *
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * b ^ j) =
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
    calc (m * x) ^ k / (k.factorial : ℝ) * Real.exp (-(m * x)) * (m / (m + n)) ^ k *
          ((k.factorial : ℝ))⁻¹ *
          (Real.exp (-(n * y)) *
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * b ^ j) *
            Real.exp b)
      _ = (Real.exp (-(m * x)) * Real.exp (-(n * y)) * Real.exp b) *
          (((m * x) ^ k * (m / (m + n)) ^ k) / (k.factorial : ℝ) *
            (((k.factorial : ℝ))⁻¹ *
              ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ((k.factorial : ℝ) / (j.factorial : ℝ)) * b ^ j)) := by ring
      _ = Real.exp (-n * y - m * x + b) *
          (a ^ k / (k.factorial : ℝ) *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) / (j.factorial : ℝ) * b ^ j) := by
          rw [hexp, hpow, hsum_cancel]
  simp_rw [hterm, tsum_mul_left]
  have hdbl := szasz_double_sum_eq a b
  rw [hdbl.1, hdbl.2]
  have hexp_all :
      Real.exp (-n * y - m * x + b) * Real.exp a =
        Real.exp (-(m * n / (m + n) * x)) * Real.exp (-(m * n / (m + n) * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [a, b]
    field_simp
    ring
  have hbasis_term (j : ℕ) :
      Real.exp (-(m * n / (m + n) * x)) * Real.exp (-(m * n / (m + n) * y)) *
          (((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j) =
        szaszBasis (m * n / (m + n)) j x * szaszBasis (m * n / (m + n)) j y := by
    rw [szaszBasis_apply, szaszBasis_apply]
    have hab : b ^ j * a ^ j =
        (m * n / (m + n) * x) ^ j * (m * n / (m + n) * y) ^ j := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp [a, b]
      field_simp
    rw [mul_assoc ((j.factorial : ℝ) ^ 2)⁻¹, hab]
    ring
  calc m * n / (m + n) *
        (Real.exp (-n * y - m * x + b) *
          (Real.exp a * ∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j))
    _ = m * n / (m + n) *
        ((Real.exp (-n * y - m * x + b) * Real.exp a) *
          ∑' j : ℕ, ((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j) := by ring
    _ = m * n / (m + n) *
        ∑' j : ℕ,
          Real.exp (-(m * n / (m + n) * x)) * Real.exp (-(m * n / (m + n) * y)) *
            (((j.factorial : ℝ) ^ 2)⁻¹ * b ^ j * a ^ j) := by
        rw [hexp_all, ← tsum_mul_left]
    _ = szaszDurrmeyerKernel (m * n / (m + n)) x y := by
        simp_rw [hbasis_term]
        rw [szaszDurrmeyerKernel_apply]

/-- Integral form of the two-operator kernel identity:
$\int_{[0,\infty)} K_n(t, y) K_m(x, t)\,dt = K_{m n / (m + n)}(x, y)$ for $0 < m$, $0 < n$, and
all $x, y \in \mathbb{R}$. -/
theorem integral_szaszDurrmeyerKernel_mul_eq {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (x y : ℝ) :
    ∫ t in Set.Ici (0 : ℝ), szaszDurrmeyerKernel n t y * szaszDurrmeyerKernel m x t =
      szaszDurrmeyerKernel (m * n / (m + n)) x y := by
  rw [← szaszCompKernel_two, szaszCompKernel_two_eq hm hn x y]

/-- Semigroup composition law for Szász–Mirakjan–Durrmeyer operators on $W_\alpha$: for $0 < m$,
$0 < n$, $\alpha < m n / (m + n)$, $f \in W_\alpha$, and every $x \in \mathbb{R}$,
$(S_m (S_n f))(x) = (S_{m n / (m + n)} f)(x)$. -/
theorem szaszDurrmeyer_comp_eq {m n α : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hα : α < m * n / (m + n)) {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    szaszDurrmeyer m (szaszDurrmeyer n f) x = szaszDurrmeyer (m * n / (m + n)) f x := by
  rw [szaszDurrmeyer_comp_eq_integral hm hn hα hf x, szaszDurrmeyer_apply]
  refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
  rw [integral_szaszDurrmeyerKernel_mul_eq hm hn x y]

/-- Commutativity of Szász–Mirakjan–Durrmeyer operators (Heilmann's theorem) deduced immediately
from `szaszDurrmeyer_comp_eq`: for $0 < m$, $0 < n$, $\alpha < m n / (m + n)$, $f \in W_\alpha$,
and every $x \in \mathbb{R}$, $(S_m (S_n f))(x) = (S_n (S_m f))(x)$. -/
theorem szaszDurrmeyer_comm {m n α : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hα : α < m * n / (m + n)) {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    szaszDurrmeyer m (szaszDurrmeyer n f) x = szaszDurrmeyer n (szaszDurrmeyer m f) x := by
  have hparam : m * n / (m + n) = n * m / (n + m) := by ring
  have hα' : α < n * m / (n + m) := by rwa [← hparam]
  rw [szaszDurrmeyer_comp_eq hm hn hα hf x, szaszDurrmeyer_comp_eq hn hm hα' hf x, hparam]

/-! ### 2. Iterated $r$-Fold Composition and Harmonic Mean -/

/-- Harmonic mean $H(n_1, \dots, n_r) = \frac{r}{\sum_{i=1}^r n_i^{-1}}$ of a tuple
`ns : Fin r → ℝ`. -/
def harmonicMeanTuple {r : ℕ} (ns : Fin r → ℝ) : ℝ :=
  (r : ℝ) / ∑ i : Fin r, (ns i)⁻¹

/-- Unapplied function unfolding of `harmonicMeanTuple`. -/
theorem harmonicMeanTuple_def {r : ℕ} :
    harmonicMeanTuple (r := r) = fun ns : Fin r → ℝ ↦ (r : ℝ) / ∑ i : Fin r, (ns i)⁻¹ := by rfl

@[grind =]
theorem harmonicMeanTuple_apply {r : ℕ} (ns : Fin r → ℝ) :
    harmonicMeanTuple ns = (r : ℝ) / ∑ i : Fin r, (ns i)⁻¹ := by rfl

/-- Strict positivity of `harmonicMeanTuple ns` when $1 \le r$ and every entry of `ns` is strictly
positive. -/
theorem harmonicMeanTuple_pos {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ} (hns : ∀ i, 0 < ns i) :
    0 < harmonicMeanTuple ns := by
  rw [harmonicMeanTuple_apply]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ i : Fin r, (ns i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hns i)) hne
  exact div_pos hr_pos hsum_pos

@[simp]
theorem harmonicMeanTuple_const {r : ℕ} (hr : 1 ≤ r) (n : ℝ) :
    harmonicMeanTuple (fun _ : Fin r ↦ n) = n := by
  rw [harmonicMeanTuple_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp

private lemma list_inv_sum_pos {l : List ℝ} (hl : l ≠ []) (hpos : ∀ m ∈ l, 0 < m) :
    0 < (l.map fun m ↦ 1 / m).sum := by
  induction l with
  | nil => contradiction
  | cons m rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact one_div_pos.mpr (hpos m (by simp))
    | cons n tail =>
      simp only [List.map_cons, List.sum_cons]
      exact add_pos (one_div_pos.mpr (hpos m (by simp)))
        (ih (List.cons_ne_nil n tail) fun a ha ↦ hpos a (List.mem_cons_of_mem m ha))

private lemma harmonic_combine {m S : ℝ} (hm : 0 < m) (hS : 0 < S) :
    m * (1 / S) / (m + 1 / S) = 1 / (1 / m + S) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hS_ne : S ≠ 0 := hS.ne'
  have hden1 : m + 1 / S ≠ 0 := (add_pos hm (one_div_pos.mpr hS)).ne'
  have hden2 : 1 / m + S ≠ 0 := (add_pos (one_div_pos.mpr hm) hS).ne'
  field_simp
  ring

/-- General nonempty-list composition kernel identity: for any nonempty list `l : List ℝ` of
strictly positive parameters, $K_l(x, y) = K_{1 / \sum_{m \in l} (1 / m)}(x, y)$. -/
theorem szaszCompKernel_eq_of_ne_nil {l : List ℝ} (hl : l ≠ []) (hpos : ∀ m ∈ l, 0 < m)
    (x y : ℝ) :
    szaszCompKernel l x y =
      szaszDurrmeyerKernel (1 / (l.map fun m ↦ 1 / m).sum) x y := by
  induction l generalizing x y with
  | nil => contradiction
  | cons m rest ih =>
    cases rest with
    | nil =>
      simp only [szaszCompKernel_singleton, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, one_div_one_div]
    | cons n tail =>
      have hne_tail : n :: tail ≠ [] := List.cons_ne_nil n tail
      have hm : 0 < m := hpos m (by simp)
      have hpos_tail : ∀ a ∈ n :: tail, 0 < a :=
        fun a ha ↦ hpos a (List.mem_cons_of_mem m ha)
      let S : ℝ := ((n :: tail).map fun a ↦ 1 / a).sum
      have hS : 0 < S := list_inv_sum_pos hne_tail hpos_tail
      have hp : 0 < 1 / S := one_div_pos.mpr hS
      rw [szaszCompKernel_cons_of_ne_nil m hne_tail]
      have hcongr :
          (fun t : ℝ ↦ szaszCompKernel (n :: tail) t y * szaszDurrmeyerKernel m x t) =
            fun t : ℝ ↦ szaszDurrmeyerKernel (1 / S) t y * szaszDurrmeyerKernel m x t := by
        ext t
        rw [ih hne_tail hpos_tail t y]
      rw [hcongr, integral_szaszDurrmeyerKernel_mul_eq hm hp x y]
      congr 1
      change m * (1 / S) / (m + 1 / S) = 1 / (1 / m + S)
      exact harmonic_combine hm hS

/-- General nonempty-list operator composition identity on $W_\alpha$: for any nonempty list
`l : List ℝ` of strictly positive parameters and $\alpha < 1 / \sum_{m \in l} (1 / m)$,
`szaszCompOp l f x = szaszDurrmeyer (1 / (l.map fun m ↦ 1 / m).sum) f x` for every
$f \in W_\alpha$. -/
theorem szaszCompOp_eq_of_ne_nil {l : List ℝ} (hl : l ≠ []) (hpos : ∀ m ∈ l, 0 < m) {α : ℝ}
    (hα : α < 1 / (l.map fun m ↦ 1 / m).sum) {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule α)
    (x : ℝ) :
    szaszCompOp l f x = szaszDurrmeyer (1 / (l.map fun m ↦ 1 / m).sum) f x := by
  induction l generalizing x with
  | nil => contradiction
  | cons m rest ih =>
    cases rest with
    | nil =>
      simp only [szaszCompOp_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_div_one_div]
    | cons n tail =>
      have hne_tail : n :: tail ≠ [] := List.cons_ne_nil n tail
      have hm : 0 < m := hpos m (by simp)
      have hpos_tail : ∀ a ∈ n :: tail, 0 < a :=
        fun a ha ↦ hpos a (List.mem_cons_of_mem m ha)
      let S : ℝ := ((n :: tail).map fun a ↦ 1 / a).sum
      have hS : 0 < S := list_inv_sum_pos hne_tail hpos_tail
      have hp : 0 < 1 / S := one_div_pos.mpr hS
      have hparam : 1 / ((m :: n :: tail).map fun a ↦ 1 / a).sum =
          m * (1 / S) / (m + 1 / S) :=
        (harmonic_combine hm hS).symm
      have hα_comp : α < m * (1 / S) / (m + 1 / S) := by rwa [← hparam]
      have hα_tail : α < 1 / S := by
        refine hα_comp.trans ?_
        rw [div_lt_iff₀ (add_pos hm hp)]
        nlinarith
      have htail_eq : szaszCompOp (n :: tail) f = szaszDurrmeyer (1 / S) f := by
        ext t
        exact ih hne_tail hpos_tail hα_tail t
      rw [szaszCompOp_cons, htail_eq, szaszDurrmeyer_comp_eq hm hp hα_comp hf x, hparam]

private lemma sum_ofFn_inv {r : ℕ} (ns : Fin r → ℝ) :
    ((List.ofFn ns).map fun m ↦ 1 / m).sum = ∑ i : Fin r, 1 / ns i := by
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

private lemma sum_szaszCompList_inv {r : ℕ} (ns : Fin r → ℝ) :
    ((szaszCompList ns).map fun m ↦ 1 / m).sum = ∑ i : Fin r, 1 / ns i := by
  rw [szaszCompList_def, sum_ofFn_inv]
  exact Equiv.sum_comp Fin.revPerm fun i ↦ 1 / ns i

private lemma inv_sum_inv_eq_harmonicMean_div {r : ℕ} (hr : 1 ≤ r) (ns : Fin r → ℝ) :
    1 / (∑ i : Fin r, 1 / ns i) = harmonicMeanTuple ns / (r : ℝ) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [harmonicMeanTuple_apply, div_right_comm, div_self hr_ne]
  simp_rw [one_div]

/-- Reciprocal-sum formula for the forward $r$-fold Szász–Mirakjan–Durrmeyer composition kernel
$K_{n_1, \dots, n_r}(x, y) = K_{1 / (1 / n_1 + \cdots + 1 / n_r)}(x, y)$. -/
theorem szaszCompKernelForward_eq_inv_sum {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ}
    (hns : ∀ i, 0 < ns i) (x y : ℝ) :
    szaszCompKernelForward ns x y =
      szaszDurrmeyerKernel (1 / ∑ i : Fin r, 1 / ns i) x y := by
  have hne : List.ofFn ns ≠ [] := by
    intro h
    have hlen := congr_arg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  have hpos : ∀ m ∈ List.ofFn ns, 0 < m := by
    intro m hm
    rcases List.mem_ofFn.mp hm with ⟨i, rfl⟩
    exact hns i
  rw [szaszCompKernelForward_apply, szaszCompKernel_eq_of_ne_nil hne hpos x y, sum_ofFn_inv]

/-- Harmonic-mean formula for the forward $r$-fold Szász–Mirakjan–Durrmeyer composition kernel
$K_{n_1, \dots, n_r}(x, y) = K_{H(n_1, \dots, n_r) / r}(x, y)$. -/
theorem szaszCompKernelForward_eq_harmonicMean {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ}
    (hns : ∀ i, 0 < ns i) (x y : ℝ) :
    szaszCompKernelForward ns x y =
      szaszDurrmeyerKernel (harmonicMeanTuple ns / (r : ℝ)) x y := by
  rw [szaszCompKernelForward_eq_inv_sum hr hns x y, inv_sum_inv_eq_harmonicMean_div hr ns]

/-- Reciprocal-sum formula for the tuple-indexed composition kernel
$K_{n_r, \dots, n_1}(x, y) = K_{1 / (1 / n_1 + \cdots + 1 / n_r)}(x, y)$ corresponding to
$S_{n_r} \circ \cdots \circ S_{n_1}$. -/
theorem szaszCompKernelTuple_eq_inv_sum {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ}
    (hns : ∀ i, 0 < ns i) (x y : ℝ) :
    szaszCompKernelTuple ns x y =
      szaszDurrmeyerKernel (1 / ∑ i : Fin r, 1 / ns i) x y := by
  have hne : szaszCompList ns ≠ [] := by
    rw [szaszCompList_def]
    intro h
    have hlen := congr_arg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  have hpos : ∀ m ∈ szaszCompList ns, 0 < m := by
    rw [szaszCompList_def]
    intro m hm
    rcases List.mem_ofFn.mp hm with ⟨i, rfl⟩
    exact hns i.rev
  rw [szaszCompKernelTuple_apply, szaszCompKernel_eq_of_ne_nil hne hpos x y, sum_szaszCompList_inv]

/-- Harmonic-mean formula for the tuple-indexed composition kernel $K_{n_r, \dots, n_1}(x, y) =
K_{H(n_1, \dots, n_r) / r}(x, y)$. -/
theorem szaszCompKernelTuple_eq_harmonicMean {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ}
    (hns : ∀ i, 0 < ns i) (x y : ℝ) :
    szaszCompKernelTuple ns x y =
      szaszDurrmeyerKernel (harmonicMeanTuple ns / (r : ℝ)) x y := by
  rw [szaszCompKernelTuple_eq_inv_sum hr hns x y, inv_sum_inv_eq_harmonicMean_div hr ns]

/-- Reciprocal-sum operator composition identity for $S_{n_r} \circ \cdots \circ S_{n_1}$ on
$W_\alpha$. -/
theorem szaszCompOpTuple_eq_inv_sum {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ}
    (hns : ∀ i, 0 < ns i) {α : ℝ} (hα : α < 1 / ∑ i : Fin r, 1 / ns i) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    szaszCompOpTuple ns f x = szaszDurrmeyer (1 / ∑ i : Fin r, 1 / ns i) f x := by
  have hne : szaszCompList ns ≠ [] := by
    rw [szaszCompList_def]
    intro h
    have hlen := congr_arg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  have hpos : ∀ m ∈ szaszCompList ns, 0 < m := by
    rw [szaszCompList_def]
    intro m hm
    rcases List.mem_ofFn.mp hm with ⟨i, rfl⟩
    exact hns i.rev
  have hα' : α < 1 / ((szaszCompList ns).map fun m ↦ 1 / m).sum := by
    rwa [sum_szaszCompList_inv]
  rw [szaszCompOpTuple_apply, szaszCompOp_eq_of_ne_nil hne hpos hα' hf x, sum_szaszCompList_inv]

/-- Harmonic-mean operator composition identity for $S_{n_r} \circ \cdots \circ S_{n_1}$ on
$W_\alpha$: when $1 \le r$, $n_i > 0$, and $\alpha < H(n_1, \dots, n_r) / r$,
`szaszCompOpTuple ns f x = szaszDurrmeyer (harmonicMeanTuple ns / r) f x`. -/
theorem szaszCompOpTuple_eq_harmonicMean {r : ℕ} (hr : 1 ≤ r) {ns : Fin r → ℝ}
    (hns : ∀ i, 0 < ns i) {α : ℝ} (hα : α < harmonicMeanTuple ns / (r : ℝ)) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    szaszCompOpTuple ns f x = szaszDurrmeyer (harmonicMeanTuple ns / (r : ℝ)) f x := by
  rw [← inv_sum_inv_eq_harmonicMean_div hr ns] at hα ⊢
  exact szaszCompOpTuple_eq_inv_sum hr hns hα hf x

/-! ### 3. Kernel and Operator Representation of Iterates $S_n^r$ -/

private lemma inv_sum_replicate_inv {r : ℕ} (hr : 1 ≤ r) {n : ℝ} (hn : 0 < n) :
    1 / ((List.replicate r n).map fun m ↦ 1 / m).sum = n / (r : ℝ) := by
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : n ≠ 0 := hn.ne'
  field_simp

/-- Kernel representation of the $r$-th iterate $S_n^r$: for $1 \le r$, $0 < n$, and all
$x, y \in \mathbb{R}$, $K_{n, \dots, n}(x, y) = K_{n / r}(x, y)$. -/
theorem szaszCompKernel_replicate {r : ℕ} (hr : 1 ≤ r) {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    szaszCompKernel (List.replicate r n) x y = szaszDurrmeyerKernel (n / (r : ℝ)) x y := by
  have hne : List.replicate r n ≠ [] := by
    intro h
    have hlen := congr_arg List.length h
    simp only [List.length_replicate, List.length_nil] at hlen
    omega
  have hpos : ∀ m ∈ List.replicate r n, 0 < m := by
    intro m hm
    rcases List.eq_of_mem_replicate hm with rfl
    exact hn
  rw [szaszCompKernel_eq_of_ne_nil hne hpos x y, inv_sum_replicate_inv hr hn]

/-- Tuple form of the iterate kernel identity $K_{n, \dots, n}(x, y) = K_{n / r}(x, y)$. -/
theorem szaszCompKernelTuple_const {r : ℕ} (hr : 1 ≤ r) {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    szaszCompKernelTuple (fun _ : Fin r ↦ n) x y = szaszDurrmeyerKernel (n / (r : ℝ)) x y := by
  rw [szaszCompKernelTuple_eq_harmonicMean hr (fun _ ↦ hn) x y, harmonicMeanTuple_const hr n]

/-- Forward-tuple form of the iterate kernel identity $K_{n, \dots, n}(x, y) = K_{n / r}(x, y)$. -/
theorem szaszCompKernelForward_const {r : ℕ} (hr : 1 ≤ r) {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    szaszCompKernelForward (fun _ : Fin r ↦ n) x y = szaszDurrmeyerKernel (n / (r : ℝ)) x y := by
  rw [szaszCompKernelForward_eq_harmonicMean hr (fun _ ↦ hn) x y, harmonicMeanTuple_const hr n]

/-- Operator representation of the $r$-th iterate $S_n^r$ on $W_\alpha$: for $1 \le r$, $0 < n$,
$\alpha < n / r$, $f \in W_\alpha$, and every $x \in \mathbb{R}$,
$(S_n^r f)(x) = (S_{n / r} f)(x)$. -/
theorem szaszDurrmeyer_iterate {r : ℕ} (hr : 1 ≤ r) {n α : ℝ} (hn : 0 < n)
    (hα : α < n / (r : ℝ)) {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule α) (x : ℝ) :
    (szaszDurrmeyer n)^[r] f x = szaszDurrmeyer (n / (r : ℝ)) f x := by
  have hne : List.replicate r n ≠ [] := by
    intro h
    have hlen := congr_arg List.length h
    simp only [List.length_replicate, List.length_nil] at hlen
    omega
  have hpos : ∀ m ∈ List.replicate r n, 0 < m := by
    intro m hm
    rcases List.eq_of_mem_replicate hm with rfl
    exact hn
  have hα' : α < 1 / ((List.replicate r n).map fun m ↦ 1 / m).sum := by
    rwa [inv_sum_replicate_inv hr hn]
  rw [← szaszCompOp_replicate, szaszCompOp_eq_of_ne_nil hne hpos hα' hf x,
    inv_sum_replicate_inv hr hn]

/-! ### 4. Modified Bessel $I_0$ Representations -/

/-- Factored exponential series representation
$K_n(x, y) = n e^{-n(x + y)} \sum_{k=0}^\infty \frac{(n x)^k}{k!} \frac{(n y)^k}{k!}$ for all
$n, x, y \in \mathbb{R}$. -/
theorem szaszDurrmeyerKernel_eq_exp_mul_tsum (n x y : ℝ) :
    szaszDurrmeyerKernel n x y =
      n * Real.exp (-(n * (x + y))) *
        ∑' k : ℕ, (n * x) ^ k / (k.factorial : ℝ) * ((n * y) ^ k / (k.factorial : ℝ)) := by
  rw [szaszDurrmeyerKernel_apply]
  have hterm (k : ℕ) :
      szaszBasis n k x * szaszBasis n k y =
        Real.exp (-(n * (x + y))) *
          ((n * x) ^ k / (k.factorial : ℝ) * ((n * y) ^ k / (k.factorial : ℝ))) := by
    rw [szaszBasis_apply, szaszBasis_apply]
    have hexp : Real.exp (-(n * x)) * Real.exp (-(n * y)) = Real.exp (-(n * (x + y))) := by
      rw [← Real.exp_add]
      ring_nf
    calc (n * x) ^ k / (k.factorial : ℝ) * Real.exp (-(n * x)) *
          ((n * y) ^ k / (k.factorial : ℝ) * Real.exp (-(n * y)))
      _ = (Real.exp (-(n * x)) * Real.exp (-(n * y))) *
          ((n * x) ^ k / (k.factorial : ℝ) * ((n * y) ^ k / (k.factorial : ℝ))) := by ring
      _ = Real.exp (-(n * (x + y))) *
          ((n * x) ^ k / (k.factorial : ℝ) * ((n * y) ^ k / (k.factorial : ℝ))) := by rw [hexp]
  simp_rw [hterm, tsum_mul_left]
  ring

/-- Modified Bessel $I_0$ representation of the two-operator composed Szász–Mirakjan–Durrmeyer
kernel: for $0 < m$, $0 < n$, and $0 \le x, y$,
$K_{m,n}(x, y) = \frac{m n}{m + n} \exp\left(-\frac{m n}{m + n}(x + y)\right)
I_0\left(2 \frac{m n}{m + n} \sqrt{x y}\right)$. -/
theorem szaszCompKernel_two_eq_besselI {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    szaszCompKernel [m, n] x y =
      m * n / (m + n) * Real.exp (-(m * n / (m + n) * (x + y))) *
        Real.besselI 0 (2 * (m * n / (m + n)) * Real.sqrt (x * y)) := by
  rw [szaszCompKernel_two_eq hm hn x y, szaszDurrmeyerKernel_eq_besselI _ hx hy]

end Papers.arxiv_2506_23579

end
