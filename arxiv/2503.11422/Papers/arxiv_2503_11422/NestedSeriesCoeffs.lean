module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "Just another method for
   generating series of even powers of number Pi", arXiv:2503.11422 (v1),
   https://arxiv.org/abs/2503.11422v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11422.CosineProduct

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Infinite Nested Sums and Taylor Coefficient Identity

This module formalizes the infinite nested sums and power-series coefficient matching from
Section 2 and Section 3 of Alois Schiessl,
*Just another method for generating series of even powers of number Pi* (`arXiv:2503.11422v1`):

1. Recursive definition of the infinite $n$-fold nested sum `infNestedOddRecipSq n`:
   $$\sum_{\ell_n = n}^{\infty} \sum_{\ell_{n-1} = n-1}^{\ell_n - 1} \cdots
     \sum_{\ell_1 = 1}^{\ell_2 - 1} \prod_{j=1}^{n} \frac{1}{(2\ell_j - 1)^2},$$
   and proof that `nestedSum M n oddRecipSq` converges to `infNestedOddRecipSq n` as $M \to \infty$.
2. Power-series coefficient identity obtained by differentiating the locally uniformly convergent
   partial product polynomials `cosPartialProd M z` $2n$ times at $z = 0$ and matching with
   $\cos(\pi z)$:
   $$\frac{\pi^{2n}}{(2n)!} = 2^{2n} \cdot \mathrm{infNestedOddRecipSq}(n)$$
   for every $n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2503_11422.infNestedOddRecipSq`: the infinite $n$-fold nested sum of
  $(2\ell_1 - 1)^{-2} \cdots (2\ell_n - 1)^{-2}$ over $1 \le \ell_1 < \cdots < \ell_n$.
- `Papers.arxiv_2503_11422.tendsto_nestedSum_oddRecipSq`: convergence of
  `nestedSum M n oddRecipSq` to `infNestedOddRecipSq n` as $M \to \infty$.
- `Papers.arxiv_2503_11422.pi_pow_two_mul_div_factorial_eq_two_pow_mul_infNestedOddRecipSq`:
  coefficient identity $\pi^{2n} / (2n)! = 2^{2n} \cdot \mathrm{infNestedOddRecipSq}(n)$.

## Source correspondence

- `main.tex` lines 311–349 (Section 2 limiting nested series;
  German lines 1110–1148).
- `main.tex` lines 350–400 and 604–631 (Section 3 coefficient
  comparison; German lines 1149–1200 and 1401–1430).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_11422

open Filter Topology

section InfiniteNestedSum

/-- The infinite $n$-fold nested sum
$$\sum_{\ell_n = n}^{\infty} \sum_{\ell_{n-1} = n-1}^{\ell_n - 1} \cdots
  \sum_{\ell_1 = 1}^{\ell_2 - 1} \prod_{j=1}^{n} \frac{1}{(2\ell_j - 1)^2},$$
defined recursively over `m ∈ ℕ` with $\ell_n = m + n$. -/
noncomputable def infNestedOddRecipSq : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑' m : ℕ, nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1)

@[simp]
theorem infNestedOddRecipSq_zero : infNestedOddRecipSq 0 = 1 := by
  simp [infNestedOddRecipSq]

theorem infNestedOddRecipSq_succ (n : ℕ) :
    infNestedOddRecipSq (n + 1) =
      ∑' m : ℕ, nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1) := by
  simp [infNestedOddRecipSq]

/-- Nonnegativity of `nestedSum M n oddRecipSq`. -/
theorem nestedSum_oddRecipSq_nonneg (M n : ℕ) : 0 ≤ nestedSum M n oddRecipSq := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
      rw [nestedSum_succ]
      exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (ih (l - 1)) (oddRecipSq_nonneg l)

private lemma nestedSum_oddRecipSq_le_pow (M n : ℕ) :
    nestedSum M n oddRecipSq ≤ (∑ l ∈ Finset.Icc 1 M, oddRecipSq l) ^ n := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
      rw [nestedSum_succ, pow_succ]
      have hsub : Finset.Icc (n + 1) M ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_left (by omega)
      calc
        ∑ l ∈ Finset.Icc (n + 1) M, nestedSum (l - 1) n oddRecipSq * oddRecipSq l
          ≤ ∑ l ∈ Finset.Icc (n + 1) M,
              (∑ j ∈ Finset.Icc 1 M, oddRecipSq j) ^ n * oddRecipSq l := by
                refine Finset.sum_le_sum fun l hl => ?_
                have hle : l - 1 ≤ M := by
                  have := (Finset.mem_Icc.mp hl).2
                  omega
                have h1 : nestedSum (l - 1) n oddRecipSq ≤
                    (∑ j ∈ Finset.Icc 1 (l - 1), oddRecipSq j) ^ n := ih (l - 1)
                have h2 : ∑ j ∈ Finset.Icc 1 (l - 1), oddRecipSq j ≤
                    ∑ j ∈ Finset.Icc 1 M, oddRecipSq j :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle)
                    fun _ _ _ => oddRecipSq_nonneg _
                have h3 : (∑ j ∈ Finset.Icc 1 (l - 1), oddRecipSq j) ^ n ≤
                    (∑ j ∈ Finset.Icc 1 M, oddRecipSq j) ^ n :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _) h2 n
                exact mul_le_mul_of_nonneg_right (h1.trans h3) (oddRecipSq_nonneg l)
        _ ≤ ∑ l ∈ Finset.Icc 1 M,
              (∑ j ∈ Finset.Icc 1 M, oddRecipSq j) ^ n * oddRecipSq l :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
                  mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _) n)
                    (oddRecipSq_nonneg l)
        _ = (∑ j ∈ Finset.Icc 1 M, oddRecipSq j) ^ n * ∑ l ∈ Finset.Icc 1 M, oddRecipSq l := by
              rw [← Finset.mul_sum]

private lemma sum_Icc_oddRecipSq_le_tsum (M : ℕ) :
    ∑ l ∈ Finset.Icc 1 M, oddRecipSq l ≤ ∑' k : ℕ, oddRecipSq (k + 1) := by
  have hico : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← hico, Finset.sum_Ico_eq_sum_range]
  have h1 :
      ∑ k ∈ Finset.range (M + 1 - 1), oddRecipSq (1 + k) =
        ∑ k ∈ Finset.range M, oddRecipSq (k + 1) := by
    rw [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => by ring_nf
  rw [h1]
  exact Summable.sum_le_tsum (Finset.range M)
    (fun k _ => oddRecipSq_nonneg (k + 1)) summable_oddRecipSq_shift

/-- Summability of the outer series defining `infNestedOddRecipSq (n + 1)`. -/
theorem summable_nestedSum_oddRecipSq_mul (n : ℕ) :
    Summable (fun m : ℕ => nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1)) := by
  set S : ℝ := ∑' k : ℕ, oddRecipSq (k + 1)
  have hS : 0 ≤ S := tsum_nonneg fun k => oddRecipSq_nonneg (k + 1)
  have hbound : ∀ m : ℕ,
      nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1) ≤
        S ^ n * oddRecipSq ((m + n) + 1) := by
    intro m
    have h1 : nestedSum (m + n) n oddRecipSq ≤ S ^ n :=
      (nestedSum_oddRecipSq_le_pow (m + n) n).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _)
          (sum_Icc_oddRecipSq_le_tsum (m + n)) n)
    exact mul_le_mul_of_nonneg_right h1 (oddRecipSq_nonneg (m + n + 1))
  have hcomp : Summable (fun m : ℕ => oddRecipSq ((m + n) + 1)) :=
    summable_oddRecipSq_shift.comp_injective
      (fun _ _ (h : _ + n = _ + n) => Nat.add_right_cancel h)
  have hsum_maj : Summable (fun m : ℕ => S ^ n * oddRecipSq ((m + n) + 1)) := by
    obtain ⟨a, ha⟩ := hcomp
    exact ⟨S ^ n * a, ha.mul_left (S ^ n)⟩
  exact Summable.of_nonneg_of_le
    (fun m => mul_nonneg (nestedSum_oddRecipSq_nonneg (m + n) n) (oddRecipSq_nonneg (m + n + 1)))
    hbound hsum_maj

private lemma sum_range_nestedSum_oddRecipSq_mul (K n : ℕ) :
    ∑ m ∈ Finset.range K, nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1) =
      nestedSum (K + n) (n + 1) oddRecipSq := by
  rw [nestedSum_succ]
  have hico : Finset.Ico (n + 1) (K + n + 1) = Finset.Icc (n + 1) (K + n) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← hico, Finset.sum_Ico_eq_sum_range]
  have hlen : K + n + 1 - (n + 1) = K := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hidx : (n + 1 + m) - 1 = m + n := by omega
  have hidx2 : n + 1 + m = m + n + 1 := by omega
  rw [hidx, hidx2]

/-- Convergence of the finite $n$-fold nested sum `nestedSum M n oddRecipSq` to
`infNestedOddRecipSq n` as $M \to \infty$. -/
theorem tendsto_nestedSum_oddRecipSq (n : ℕ) :
    Tendsto (fun M : ℕ => nestedSum M n oddRecipSq) atTop (𝓝 (infNestedOddRecipSq n)) := by
  cases n with
  | zero =>
      simp
  | succ n =>
      rw [infNestedOddRecipSq_succ]
      have hhas :
          Tendsto
            (fun K : ℕ =>
              ∑ m ∈ Finset.range K, nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1))
            atTop
            (𝓝 (∑' m : ℕ, nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1))) :=
        (summable_nestedSum_oddRecipSq_mul n).hasSum.tendsto_sum_nat
      have hshift :
          Tendsto (fun K : ℕ => nestedSum (K + n) (n + 1) oddRecipSq) atTop
            (𝓝 (∑' m : ℕ, nestedSum (m + n) n oddRecipSq * oddRecipSq (m + n + 1))) :=
        hhas.congr fun K => sum_range_nestedSum_oddRecipSq_mul K n
      exact (tendsto_add_atTop_iff_nat n).mp hshift

/-- Nonnegativity of `infNestedOddRecipSq n`. -/
theorem infNestedOddRecipSq_nonneg (n : ℕ) : 0 ≤ infNestedOddRecipSq n :=
  ge_of_tendsto' (tendsto_nestedSum_oddRecipSq n) (fun M => nestedSum_oddRecipSq_nonneg M n)

end InfiniteNestedSum

section CoefficientIdentity

private lemma contDiff_cosPartialProd (M : ℕ) :
    ContDiff ℂ ⊤ (cosPartialProd M) := by
  have heq :
      cosPartialProd M = fun z : ℂ =>
        ∑ k ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) *
            Complex.ofReal (nestedSum M k oddRecipSq) * z ^ (2 * k) := by
    ext z
    rw [cosPartialProd_def, complex_prod_one_sub_sq_div_sub_half_sq_eq_sum]
  rw [heq]
  fun_prop

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_cosPartialProd (m : ℕ) :
    TendstoLocallyUniformlyOn
      (fun M : ℕ => iteratedDeriv m (cosPartialProd M))
      (iteratedDeriv m (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z)))
      atTop Set.univ := by
  induction m with
  | zero =>
      simpa using tendstoLocallyUniformlyOn_cosPartialProd
  | succ m ih =>
      have hderiv := ih.deriv
        (Eventually.of_forall fun M =>
          ((contDiff_cosPartialProd M).differentiable_iteratedDeriv m (by simp)).differentiableOn)
        isOpen_univ
      simpa [iteratedDeriv_succ, Function.comp_def] using hderiv

private lemma iteratedDeriv_cosPartialProd_zero {M n : ℕ} (hM : n ≤ M) :
    iteratedDeriv (2 * n) (cosPartialProd M) 0 =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
        Complex.ofReal (nestedSum M n oddRecipSq) * ((2 * n).factorial : ℂ) := by
  have heq :
      cosPartialProd M =
        ∑ k ∈ Finset.range (M + 1), fun z : ℂ =>
          (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) *
            Complex.ofReal (nestedSum M k oddRecipSq) * z ^ (2 * k) := by
    ext z
    simp only [Finset.sum_apply]
    rw [cosPartialProd_def, complex_prod_one_sub_sq_div_sub_half_sq_eq_sum]
  rw [heq, iteratedDeriv_sum (fun _ _ => by fun_prop)]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      iteratedDeriv (2 * n)
        (fun z : ℂ =>
          (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) *
            Complex.ofReal (nestedSum M k oddRecipSq) * z ^ (2 * k)) 0 =
        if k = n then
          (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
            Complex.ofReal (nestedSum M n oddRecipSq) * ((2 * n).factorial : ℂ)
        else 0 := by
    intro k _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    split_ifs with hkn
    · subst hkn
      simp [Nat.descFactorial_self]
    · rcases lt_or_gt_of_ne hkn with hlt | hgt
      · have hdesc : (2 * k).descFactorial (2 * n) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hdesc]
      · have hpow : (0 : ℂ) ^ (2 * k - 2 * n) = 0 := zero_pow (by omega)
        simp [hpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (M + 1)) n]
  simp [Nat.lt_succ_of_le hM]

private lemma iteratedDeriv_two_mul_cos_const_mul (a : ℂ) (n : ℕ) :
    iteratedDeriv (2 * n) (fun z : ℂ => Complex.cos (a * z)) =
      fun z : ℂ => (-1 : ℂ) ^ n * a ^ (2 * n) * Complex.cos (a * z) := by
  induction n with
  | zero =>
      ext z
      simp
  | succ n ih =>
      have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hstep, iteratedDeriv_succ, iteratedDeriv_succ, ih]
      have hd1 :
          deriv (fun z : ℂ => (-1 : ℂ) ^ n * a ^ (2 * n) * Complex.cos (a * z)) =
            fun z : ℂ => (-1 : ℂ) ^ n * a ^ (2 * n) * (-a * Complex.sin (a * z)) := by
        ext z
        have h1 : HasDerivAt (fun w : ℂ => a * w) (a * 1) z :=
          (hasDerivAt_id z).const_mul a
        have h2 :
            HasDerivAt (fun w : ℂ => Complex.cos (a * w)) (-Complex.sin (a * z) * (a * 1)) z :=
          (Complex.hasDerivAt_cos (a * z)).comp z h1
        have h3 := h2.const_mul ((-1 : ℂ) ^ n * a ^ (2 * n))
        rw [h3.deriv]
        ring
      rw [hd1]
      ext z
      have h1 : HasDerivAt (fun w : ℂ => a * w) (a * 1) z :=
        (hasDerivAt_id z).const_mul a
      have h2 :
          HasDerivAt (fun w : ℂ => Complex.sin (a * w)) (Complex.cos (a * z) * (a * 1)) z :=
        (Complex.hasDerivAt_sin (a * z)).comp z h1
      have h3 :
          HasDerivAt (fun w : ℂ => (-1 : ℂ) ^ n * a ^ (2 * n) * (-a * Complex.sin (a * w)))
            ((-1 : ℂ) ^ n * a ^ (2 * n) * (-a * (Complex.cos (a * z) * (a * 1)))) z := by
        simpa [mul_assoc] using h2.const_mul ((-1 : ℂ) ^ n * a ^ (2 * n) * -a)
      rw [h3.deriv, pow_succ, pow_add]
      ring

private lemma iteratedDeriv_cos_pi_mul_zero (n : ℕ) :
    iteratedDeriv (2 * n) (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z)) 0 =
      (-1 : ℂ) ^ n * (Real.pi : ℂ) ^ (2 * n) := by
  rw [iteratedDeriv_two_mul_cos_const_mul]
  simp

/-- Power-series coefficient identity from equating the $(2n)$-th Taylor coefficients of
$\cos(\pi x)$ and its infinite product expansion (Section 3 of the paper):
$$\frac{\pi^{2n}}{(2n)!} = 2^{2n} \cdot \mathrm{infNestedOddRecipSq}(n)$$
for every $n \in \mathbb{N}$. -/
theorem pi_pow_two_mul_div_factorial_eq_two_pow_mul_infNestedOddRecipSq (n : ℕ) :
    Real.pi ^ (2 * n) / ((2 * n).factorial : ℝ) =
      (2 : ℝ) ^ (2 * n) * infNestedOddRecipSq n := by
  have hlim1 :
      Tendsto (fun M : ℕ => iteratedDeriv (2 * n) (cosPartialProd M) 0)
        atTop (𝓝 (iteratedDeriv (2 * n) (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z)) 0)) :=
    (tendstoLocallyUniformlyOn_iteratedDeriv_cosPartialProd (2 * n)).tendsto_at (Set.mem_univ 0)
  rw [iteratedDeriv_cos_pi_mul_zero] at hlim1
  have hlim2 :
      Tendsto (fun M : ℕ => iteratedDeriv (2 * n) (cosPartialProd M) 0)
        atTop
        (𝓝 ((-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
          Complex.ofReal (infNestedOddRecipSq n) * ((2 * n).factorial : ℂ))) := by
    have ht :
        Tendsto
          (fun M : ℕ =>
            (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
              Complex.ofReal (nestedSum M n oddRecipSq) * ((2 * n).factorial : ℂ))
          atTop
          (𝓝 ((-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
            Complex.ofReal (infNestedOddRecipSq n) * ((2 * n).factorial : ℂ))) :=
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_nestedSum_oddRecipSq n)).const_mul
        ((-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n))).mul_const _
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop n] with M hM
    exact (iteratedDeriv_cosPartialProd_zero hM).symm
  have heq :
      (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
          Complex.ofReal (infNestedOddRecipSq n) * ((2 * n).factorial : ℂ) =
        (-1 : ℂ) ^ n * (Real.pi : ℂ) ^ (2 * n) :=
    tendsto_nhds_unique hlim2 hlim1
  have hsign : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hcancel :
      (2 : ℂ) ^ (2 * n) * Complex.ofReal (infNestedOddRecipSq n) * ((2 * n).factorial : ℂ) =
        (Real.pi : ℂ) ^ (2 * n) := by
    apply mul_left_cancel₀ hsign
    calc
      (-1 : ℂ) ^ n * ((2 : ℂ) ^ (2 * n) *
          Complex.ofReal (infNestedOddRecipSq n) * ((2 * n).factorial : ℂ))
        = (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) *
            Complex.ofReal (infNestedOddRecipSq n) * ((2 * n).factorial : ℂ) := by ring
      _ = (-1 : ℂ) ^ n * (Real.pi : ℂ) ^ (2 * n) := heq
  have hreal :
      (2 : ℝ) ^ (2 * n) * infNestedOddRecipSq n * ((2 * n).factorial : ℝ) =
        Real.pi ^ (2 * n) := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact hcancel
  have hfac : ((2 * n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  rw [div_eq_iff hfac]
  exact hreal.symm

end CoefficientIdentity

end Papers.arxiv_2503_11422
