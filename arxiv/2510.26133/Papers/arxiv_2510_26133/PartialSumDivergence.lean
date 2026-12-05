/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Yan, Li He, "Polynomial
   Approximation in Higher-Order Weighted Dirichlet Spaces", arXiv:2510.26133,
   https://arxiv.org/abs/2510.26133. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedDirichlet.DiracApplications
public import PaperLib.Analysis.Complex.WeightedDirichlet.Hilbert

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Failure of Norm Convergence for Shifted Taylor Partial Sums

Formalizes Section 2 of Li He and Yuanhao Yan, *Polynomial approximation in higher-order weighted
Dirichlet spaces* (`arXiv:2510.26133`, `20251223.tex`), establishing
shifted Taylor partial-sum admissibility in $\widehat{\mathcal{H}}_{\zeta, m}(\mathbb{D})$,
the explicit polynomial test sequence and operator-norm blowup for Dirac weights on $\mathbb{T}$,
divergence via the Uniform Boundedness Principle, and counterexamples refuting the overly broad
measure-and-order quantifier in the source statement.

## Main declarations

* `Papers.«arxiv-2510.26133».localDouglasQuotient_dirac_one_coeff_lt`,
  `Papers.«arxiv-2510.26133».localDouglasQuotient_dirac_one_coeff_sub`,
  `Papers.«arxiv-2510.26133».partialSum_dirac_factorization`,
  `Papers.«arxiv-2510.26133».partialSum_dirac_one_factorization`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_dirac_partialSum_sum_eq`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_dirac_one_partialSum_eq`,
  `Papers.«arxiv-2510.26133».partialSum_mem_zeroWeightedDirichletSpace_dirac`:
  local Douglas coefficient recurrences, partial-sum boundary factorization, and membership of
  shifted Taylor partial sums in `ZeroWeightedDirichletSpace (Measure.dirac ζ) m`.
* `Papers.«arxiv-2510.26133».divergenceTestFun`,
  `Papers.«arxiv-2510.26133».divergenceTestQuotient`,
  `Papers.«arxiv-2510.26133».divergenceTestPartialQuotient`,
  `Papers.«arxiv-2510.26133».divergenceTestSpace`: the explicit polynomial test family
  $f_n(z) = n z^{n+m+1} - (n+1) z^{n+m} + z^m$ and its local Douglas quotients $g_n$ and $v_n$.
* `Papers.«arxiv-2510.26133».eWeightedDirichletIntegral_dirac_one_divergenceTestFun_ne_top`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_dirac_one_divergenceTestFun`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_dirac_one_partialSum_divergenceTestFun`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_dirac_one_divergenceTestSpace`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_dirac_one_partialSumSpace_test`,
  `Papers.«arxiv-2510.26133».sqrt_div_le_norm_partialSumCLM_dirac`,
  `Papers.«arxiv-2510.26133».tendsto_norm_partialSumCLM_dirac_atTop`,
  `Papers.«arxiv-2510.26133».exists_not_bddAbove_norm_partialSumCLM_dirac`,
  `Papers.«arxiv-2510.26133».exists_not_tendsto_partialSum_dirac`:
  exact norm evaluations, operator-norm blowup $\ge \sqrt{n/(6m)}$, and Banach--Steinhaus
  divergence in $\widehat{\mathcal{H}}_{c\delta_\zeta, m}(\mathbb{D})$ for $1 \le m$, $c > 0$,
  and $\zeta \in \mathbb{T}$.
* `Papers.«arxiv-2510.26133».partialSum_tendsto_unitCircleMeasure_zero`,
  `Papers.«arxiv-2510.26133».partialSum_tendsto_unitCircleMeasure_all`,
  `Papers.«arxiv-2510.26133».exists_probMeasure_sphere_forall_partialSum_tendsto`:
  norm convergence of shifted Taylor partial sums under `Complex.unitCircleMeasure` for all
  `m : ℕ` (both `m = 0` and `1 ≤ m`), refuting the unrestricted measure/order claim.

## Source correspondence

* `20251223.tex` (Section 2):
  - `\label{lm2.1}`: `Complex.eWeightedDirichletIntegral_dirac_ne_top_iff`,
    `Complex.weightedDirichletIntegral_dirac_eq_localDouglasQuotient`,
    `Complex.tendsto_oricyclicRegion_localDouglasLimit_of_dirac` (formalized in
    `PaperLib.Analysis.Complex.WeightedDirichlet.LocalDouglas`).
  - `\label{lm3.1}`: `partialSum_mem_zeroWeightedDirichletSpace_dirac`,
    `localDouglasQuotient_dirac_one_coeff_lt`, `localDouglasQuotient_dirac_one_coeff_sub`,
    `partialSum_dirac_one_factorization`,
    `weightedDirichletIntegral_dirac_one_partialSum_eq` (generalized to `n : ℕ` and
    `ζ ∈ sphere (0 : ℂ) 1`).
  - `\label{tm3.2}`: repaired Dirac theorem `exists_not_tendsto_partialSum_dirac` (with
    operator-norm blowup `tendsto_norm_partialSumCLM_dirac_atTop` and exact test-sequence
    formulas) and counterexamples `partialSum_tendsto_unitCircleMeasure_all`,
    `exists_probMeasure_sphere_forall_partialSum_tendsto`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_26133

/-! ### Private Combinatorial, Polynomial Parseval, and Rotation Helpers -/

section Helpers

private lemma choose_mul_eq_succ_mul {m n : ℕ} (hm : 1 ≤ m) :
    Nat.choose (m + n) m * m = Nat.choose (m + n) (m - 1) * (n + 1) := by
  have h := Nat.choose_succ_right_eq (m + n) (m - 1)
  rwa [Nat.sub_add_cancel hm, show m + n - (m - 1) = n + 1 by omega] at h

private lemma sum_Ico_choose_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Ico (m - 1) (m + n), Nat.choose k (m - 1) = Nat.choose (m + n) m := by
  have h := Nat.sum_Icc_choose (m + n - 1) (m - 1)
  rwa [show m + n - 1 + 1 = m + n by omega, Nat.sub_add_cancel hm,
    ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    show m + n - 1 + 1 = m + n by omega] at h

private lemma diskTaylorCoeff_finset_range_mul_pow (N : ℕ) (d : ℕ → ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) k =
      if k < N then d k else 0 := by
  rw [show (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) =
      ∑ j ∈ Finset.range N, fun z : ℂ ↦ d j * z ^ j from by ext z; simp,
    diskTaylorCoeff_finset_sum (Finset.range N) (f := fun j z ↦ d j * z ^ j)
      fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j)]
  have hterm : ∀ j : ℕ, diskTaylorCoeff (fun z : ℂ ↦ d j * z ^ j) k =
      if j = k then d k else 0 := fun j ↦ by
    change diskTaylorCoeff (d j • fun z : ℂ ↦ z ^ j) k = _
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]

private lemma differentiableOn_sum_range (N : ℕ) (d : ℕ → ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) s :=
  DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j)

private lemma eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top (m' N : ℕ)
    (d : ℕ → ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m'
      (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) ≠ ⊤ := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m'
    (differentiableOn_sum_range N d _)]
  refine summable_of_ne_finset_zero (s := Finset.range (N - m')) fun k hk ↦ ?_
  rw [diskTaylorCoeff_finset_range_mul_pow,
    ite_eq_right_iff.mpr fun h ↦ by simp [Finset.mem_range] at hk; omega, norm_zero, sq,
    mul_zero, mul_zero]

private lemma weightedDirichletIntegral_unitCircleMeasure_sum_range (m' N : ℕ) (d : ℕ → ℂ) :
    weightedDirichletIntegral unitCircleMeasure m'
        (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) =
      ∑ k ∈ Finset.Ico m' N, (Nat.choose k m' : ℝ) * ‖d k‖ ^ 2 := by
  let p : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range N, d j * z ^ j
  have hp : DifferentiableOn ℂ p (ball (0 : ℂ) 1) := differentiableOn_sum_range N d _
  have hcoeff : ∀ k : ℕ, diskTaylorCoeff p k = if k < N then d k else 0 :=
    diskTaylorCoeff_finset_range_mul_pow N d
  have hsupp : ∀ k : ℕ, N - m' ≤ k →
      (Nat.choose (k + m') m' : ℝ) * ‖diskTaylorCoeff p (k + m')‖ ^ 2 = 0 := fun k hk ↦ by
    rw [hcoeff (k + m'), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), norm_zero, sq,
      mul_zero, mul_zero]
  rw [weightedDirichletIntegral_unitCircleMeasure_eq_tsum hp
      (eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top m' N d),
    tsum_eq_sum (s := Finset.range (N - m')) fun k hk ↦
      hsupp k (by simpa [Finset.mem_range, not_lt] using hk)]
  by_cases hmN : m' ≤ N
  · have hcongr : ∑ k ∈ Finset.range (N - m'),
        (Nat.choose (k + m') m' : ℝ) * ‖diskTaylorCoeff p (k + m')‖ ^ 2 =
        ∑ k ∈ Finset.range (N - m'), (Nat.choose (m' + k) m' : ℝ) * ‖d (m' + k)‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt : k < N - m' := Finset.mem_range.mp hk
        rw [hcoeff (k + m'), ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k + m' < N) h,
          add_comm k m']
    rw [hcongr, ← Finset.sum_Ico_eq_sum_range (f := fun k ↦ (Nat.choose k m' : ℝ) * ‖d k‖ ^ 2)]
  · have h0 : N - m' = 0 := Nat.sub_eq_zero_of_le (not_le.mp hmN).le
    rw [h0, Finset.range_zero, Finset.sum_empty,
      Finset.Ico_eq_empty_of_le (not_le.mp hmN).le, Finset.sum_empty]

private lemma sum_Ico_choose_sub_one {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Ico m (m + n), (Nat.choose k (m - 1) : ℝ) =
      (Nat.choose (m + n) m : ℝ) - 1 := by
  have hsum := sum_Ico_choose_eq hm n
  rw [show Finset.Ico (m - 1) (m + n) = insert (m - 1) (Finset.Ico m (m + n)) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Ico, not_and]; omega), Nat.choose_self] at hsum
  have hreal : (1 : ℝ) + ∑ k ∈ Finset.Ico m (m + n), (Nat.choose k (m - 1) : ℝ) =
      (Nat.choose (m + n) m : ℝ) := by exact_mod_cast hsum
  linarith

private lemma sub_one_mul_sum_Ico_pow (a b : ℕ) (hab : a ≤ b) (z : ℂ) :
    (z - 1) * ∑ k ∈ Finset.Ico a b, z ^ k = z ^ b - z ^ a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a n), mul_add, ih, pow_succ]
    ring

private lemma sub_one_mul_sum_range_pow (m : ℕ) (z : ℂ) :
    (z - 1) * ∑ k ∈ Finset.range m, z ^ k = z ^ m - 1 := by
  rw [Finset.range_eq_Ico]
  simpa using sub_one_mul_sum_Ico_pow 0 m (Nat.zero_le m) z

private lemma iteratedDeriv_comp_inv_mul {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (j : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv j (fun w ↦ f (ζ⁻¹ * w)) z = ζ⁻¹ ^ j * iteratedDeriv j f (ζ⁻¹ * z) := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hev : iteratedDeriv j (fun w ↦ f (ζ⁻¹ * w)) =ᶠ[𝓝 z]
        fun w ↦ ζ⁻¹ ^ j * iteratedDeriv j f (ζ⁻¹ * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ ih hw
    have hd : DifferentiableAt ℂ (iteratedDeriv j f) (ζ⁻¹ * z) :=
      (differentiableOn_iteratedDeriv hf j).differentiableAt
        (isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz))
    have hder : HasDerivAt (fun w ↦ ζ⁻¹ ^ j * iteratedDeriv j f (ζ⁻¹ * w))
        (ζ⁻¹ ^ j * (deriv (iteratedDeriv j f) (ζ⁻¹ * z) * ζ⁻¹)) z := by
      simpa using (hd.hasDerivAt.comp z ((hasDerivAt_id z).const_mul ζ⁻¹)).const_mul (ζ⁻¹ ^ j)
    rw [iteratedDeriv_succ, hev.deriv_eq, hder.deriv, ← iteratedDeriv_succ]; ring

private lemma diskTaylorCoeff_comp_inv_mul {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (k : ℕ) :
    diskTaylorCoeff (fun w ↦ f (ζ⁻¹ * w)) k = ζ⁻¹ ^ k * diskTaylorCoeff f k := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def,
    iteratedDeriv_comp_inv_mul hζ hf k (mem_ball_self zero_lt_one), mul_zero]
  ring

private lemma partialSum_comp_inv_mul {m n : ℕ} {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (z : ℂ) :
    partialSum m n (fun w ↦ f (ζ⁻¹ * w)) (ζ * z) = partialSum m n f z := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ1]; norm_num)
  rw [partialSum_def, partialSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diskTaylorCoeff_comp_inv_mul hζ hf k, mul_pow,
    show ζ⁻¹ ^ k * diskTaylorCoeff f k * (ζ ^ k * z ^ k) =
      (ζ⁻¹ * ζ) ^ k * (diskTaylorCoeff f k * z ^ k) by rw [mul_pow]; ring,
    inv_mul_cancel₀ hζ0, one_pow, one_mul]

end Helpers

/-! ### Shifted Taylor Partial Sums in $\widehat{\mathcal{H}}_{\zeta, m}(\mathbb{D})$ -/

section PartialSumAdmissibility

/-- For `f ∈ ZeroWeightedDirichletSpace (Measure.dirac 1) m`, the first `m` Taylor coefficients
`b_0, ..., b_{m-1}` of the local Douglas quotient at `1` all equal `localDouglasLimit 1 f`. -/
theorem localDouglasQuotient_dirac_one_coeff_lt {m : ℕ}
    (f : ZeroWeightedDirichletSpace (Measure.dirac 1) m) {k : ℕ} (hk : k < m) :
    diskTaylorCoeff (localDouglasQuotient 1 f) k = localDouglasLimit 1 f := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  simpa using diskTaylorCoeff_localDouglasQuotient_lt_of_vanish h1 f.differentiableOn
    (fun j hj ↦ f.coeff_eq_zero hj) hk

/-- For `f ∈ ZeroWeightedDirichletSpace (Measure.dirac 1) m`, the local Douglas quotient
coefficients at `1` satisfy `b_{k-1} - b_k = a_k` for all `1 ≤ k`. -/
theorem localDouglasQuotient_dirac_one_coeff_sub {m : ℕ}
    (f : ZeroWeightedDirichletSpace (Measure.dirac 1) m) {k : ℕ} (hk : 1 ≤ k) :
    diskTaylorCoeff (localDouglasQuotient 1 f) (k - 1) -
        diskTaylorCoeff (localDouglasQuotient 1 f) k =
      diskTaylorCoeff f k := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using diskTaylorCoeff_succ_localDouglasQuotient h1 f.differentiableOn j

/-- Explicit boundary factorization for shifted Taylor partial sums at `ζ ∈ sphere (0 : ℂ) 1`:
`(S_{m,n} f)(z) = (α - ζ^{m+n+1} b_{m+n}) + (z - ζ) ∑_{k < m+n} (b_k - ζ^{m+n-k} b_{m+n}) z^k`.
-/
theorem partialSum_dirac_factorization {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m)
    (n : ℕ) (z : ℂ) :
    let α := localDouglasLimit ζ f
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    partialSum m n f z = (α - ζ ^ (m + n + 1) * b (m + n)) +
      (z - ζ) * ∑ k ∈ Finset.range (m + n),
        (b k - ζ ^ (m + n - k) * b (m + n)) * z ^ k := by
  intro α b
  set N : ℕ := m + n
  have hN : 1 ≤ N := by dsimp [N]; omega
  let c : ℕ → ℂ := fun k ↦ b k - ζ ^ (N - k) * b N
  have hmul : (z - ζ) * ∑ k ∈ Finset.range N, c k * z ^ k =
      (∑ k ∈ Finset.range N, c k * z ^ (k + 1)) - ∑ k ∈ Finset.range N, (ζ * c k) * z ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  have h1 : ∑ k ∈ Finset.range N, c k * z ^ (k + 1) =
      (∑ k ∈ Finset.range (N - 1), c k * z ^ (k + 1)) + c (N - 1) * z ^ N := by
    nth_rw 1 [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ, show N - 1 + 1 = N by omega]
  have h2 : ∑ k ∈ Finset.range N, (ζ * c k) * z ^ k =
      ζ * c 0 + ∑ k ∈ Finset.range (N - 1), (ζ * c (k + 1)) * z ^ (k + 1) := by
    nth_rw 1 [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hdiff : ∀ k ∈ Finset.range (N - 1),
      c k - ζ * c (k + 1) = diskTaylorCoeff f (k + 1) := fun k hk ↦ by
    have hk_lt : k < N - 1 := Finset.mem_range.mp hk
    have hpow : ζ * ζ ^ (N - (k + 1)) = ζ ^ (N - k) := by
      rw [← pow_succ', show N - (k + 1) + 1 = N - k by omega]
    calc c k - ζ * c (k + 1)
        = b k - ζ * b (k + 1) := by dsimp [c]; rw [mul_sub, ← mul_assoc, hpow]; ring
      _ = diskTaylorCoeff f (k + 1) :=
          diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn k
  have htop : c (N - 1) = diskTaylorCoeff f N := by
    have hs := diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn (N - 1)
    rw [show N - 1 + 1 = N by omega] at hs
    simpa [c, show N - (N - 1) = 1 by omega] using hs
  have hconst : α - ζ ^ (N + 1) * b N - ζ * c 0 = 0 := by
    have h0 := diskTaylorCoeff_zero_localDouglasQuotient hζ f.differentiableOn
    rw [f.coeff_eq_zero hm] at h0
    have hα : α - ζ * b 0 = 0 := by linear_combination -h0
    calc α - ζ ^ (N + 1) * b N - ζ * c 0
        = (α - ζ * b 0) + (ζ * ζ ^ N - ζ ^ (N + 1)) * b N := by dsimp [c]; ring
      _ = 0 := by rw [hα, ← pow_succ', sub_self, zero_mul, add_zero]
  have hsum_mid : (∑ k ∈ Finset.range (N - 1), c k * z ^ (k + 1)) -
      ∑ k ∈ Finset.range (N - 1), (ζ * c (k + 1)) * z ^ (k + 1) =
      ∑ k ∈ Finset.range (N - 1), diskTaylorCoeff f (k + 1) * z ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← sub_mul, hdiff k hk]
  have hrhs : (α - ζ ^ (N + 1) * b N) + (z - ζ) * ∑ k ∈ Finset.range N, c k * z ^ k =
      ∑ k ∈ Finset.range N, diskTaylorCoeff f (k + 1) * z ^ (k + 1) := by
    rw [hmul, h1, h2]
    have hsplit : (α - ζ ^ (N + 1) * b N) +
          ((∑ k ∈ Finset.range (N - 1), c k * z ^ (k + 1)) + c (N - 1) * z ^ N -
            (ζ * c 0 + ∑ k ∈ Finset.range (N - 1), (ζ * c (k + 1)) * z ^ (k + 1))) =
        (α - ζ ^ (N + 1) * b N - ζ * c 0) +
          ((∑ k ∈ Finset.range (N - 1), c k * z ^ (k + 1)) -
            ∑ k ∈ Finset.range (N - 1), (ζ * c (k + 1)) * z ^ (k + 1)) +
          c (N - 1) * z ^ N := by ring
    rw [hsplit, hconst, zero_add, hsum_mid, htop]
    conv_rhs => rw [← Nat.sub_add_cancel hN, Finset.sum_range_succ]
    rw [Nat.sub_add_cancel hN]
  rw [hrhs,
    show ∑ k ∈ Finset.range N, diskTaylorCoeff f (k + 1) * z ^ (k + 1) =
        ∑ k ∈ Finset.range (N + 1), diskTaylorCoeff f k * z ^ k by
      rw [Finset.sum_range_succ', f.coeff_eq_zero hm, zero_mul, add_zero],
    ← Finset.sum_range_add_sum_Ico (fun k ↦ diskTaylorCoeff f k * z ^ k)
      (by omega : m ≤ N + 1),
    Finset.sum_eq_zero fun k hk ↦ by rw [f.coeff_eq_zero (Finset.mem_range.mp hk), zero_mul],
    zero_add, partialSum_def, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]

/-- Specialization of `partialSum_dirac_factorization` at `ζ = 1`. -/
theorem partialSum_dirac_one_factorization {m : ℕ} (hm : 1 ≤ m)
    (f : ZeroWeightedDirichletSpace (Measure.dirac 1) m) (n : ℕ) (z : ℂ) :
    let α := localDouglasLimit 1 f
    let b := diskTaylorCoeff (localDouglasQuotient 1 f)
    partialSum m n f z = (α - b (m + n)) +
      (z - 1) * ∑ k ∈ Finset.range (m + n), (b k - b (m + n)) * z ^ k := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  simpa using partialSum_dirac_factorization hm h1 f n z

/-- Exact sum formula for `weightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f)`
in terms of the local Douglas quotient coefficients `b_k` (`1 ≤ m`). -/
theorem weightedDirichletIntegral_dirac_partialSum_sum_eq {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) (n : ℕ) :
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    weightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f) =
      ∑ k ∈ Finset.Ico (m - 1) (m + n),
        (Nat.choose k (m - 1) : ℝ) * ‖b k - ζ ^ (m + n - k) * b (m + n)‖ ^ 2 := by
  intro b
  rw [weightedDirichletIntegral_dirac_partialSum_eq hm hζ f n]
  exact weightedDirichletIntegral_unitCircleMeasure_sum_range (m - 1) (m + n)
    (fun k ↦ b k - ζ ^ (m + n - k) * b (m + n))

/-- Exact sum formula for `weightedDirichletIntegral (Measure.dirac 1) m (partialSum m n f)`
in terms of `b_k - b_{m+n}` (`1 ≤ m`). -/
theorem weightedDirichletIntegral_dirac_one_partialSum_eq {m : ℕ} (hm : 1 ≤ m)
    (f : ZeroWeightedDirichletSpace (Measure.dirac 1) m) (n : ℕ) :
    let b := diskTaylorCoeff (localDouglasQuotient 1 f)
    weightedDirichletIntegral (Measure.dirac 1) m (partialSum m n f) =
      ∑ k ∈ Finset.Ico (m - 1) (m + n),
        (Nat.choose k (m - 1) : ℝ) * ‖b k - b (m + n)‖ ^ 2 := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  simpa using weightedDirichletIntegral_dirac_partialSum_sum_eq hm h1 f n

/-- Shifted Taylor partial sums `partialSum m n f` belong to
`ZeroWeightedDirichletSpace (Measure.dirac ζ) m` for every `1 ≤ m` (`[NeZero m]`), `n : ℕ`, and
`ζ : ℂ`, agreeing on `ball (0 : ℂ) 1` with
`ZeroWeightedDirichletSpace.partialSumSpace (Measure.dirac ζ) m n f`. -/
theorem partialSum_mem_zeroWeightedDirichletSpace_dirac {m : ℕ} [NeZero m] (ζ : ℂ)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m) (n : ℕ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f) ≠ ⊤ ∧
      (∀ k < m, diskTaylorCoeff (partialSum m n f) k = 0) ∧
      Set.EqOn (ZeroWeightedDirichletSpace.partialSumSpace (Measure.dirac ζ) m n f)
        (partialSum m n f) (ball (0 : ℂ) 1) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  refine ⟨eWeightedDirichletIntegral_dirac_partialSum_ne_top hm ζ f n, ?_, ?_⟩
  · intro k hk
    rw [diskTaylorCoeff_partialSum, ite_eq_right_iff.mpr fun h ↦ by omega]
  · intro z hz
    exact ZeroWeightedDirichletSpace.partialSumSpace_apply_of_mem f hz

end PartialSumAdmissibility

/-! ### Explicit Test Sequence and Operator Norm Blowup -/

section DivergenceTestSequence

/-- The test polynomial $f_n(z) = n z^{n+m+1} - (n+1) z^{n+m} + z^m$. -/
def divergenceTestFun (m n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) * z ^ (n + m + 1) - ((n : ℂ) + 1) * z ^ (n + m) + z ^ m

/-- Definitional expansion of `WeightedDirichletApprox.divergenceTestFun`. -/
theorem divergenceTestFun_def (m n : ℕ) (z : ℂ) :
    divergenceTestFun m n z = (n : ℂ) * z ^ (n + m + 1) - ((n : ℂ) + 1) * z ^ (n + m) + z ^ m :=
  rfl

/-- `WeightedDirichletApprox.divergenceTestFun m n` is holomorphic on any set `s : Set ℂ`. -/
theorem differentiableOn_divergenceTestFun (m n : ℕ) (s : Set ℂ) :
    DifferentiableOn ℂ (divergenceTestFun m n) s := by
  rw [show divergenceTestFun m n = fun z ↦
      (n : ℂ) * z ^ (n + m + 1) - ((n : ℂ) + 1) * z ^ (n + m) + z ^ m from
    funext (divergenceTestFun_def m n)]
  exact (((differentiableOn_const _).mul (differentiableOn_pow _)).sub
    ((differentiableOn_const _).mul (differentiableOn_pow _))).add (differentiableOn_pow m)

/-- The local Douglas quotient $g_n(z) = n z^{n+m} - \sum_{k=m}^{m+n-1} z^k$ of `divergenceTestFun`
at `1`. -/
def divergenceTestQuotient (m n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) * z ^ (n + m) - ∑ k ∈ Finset.Ico m (m + n), z ^ k

/-- Definitional expansion of `WeightedDirichletApprox.divergenceTestQuotient`. -/
theorem divergenceTestQuotient_def (m n : ℕ) (z : ℂ) :
    divergenceTestQuotient m n z = (n : ℂ) * z ^ (n + m) - ∑ k ∈ Finset.Ico m (m + n), z ^ k :=
  rfl

/-- The quotient polynomial
$v_n(z) = n \sum_{k=0}^{m-1} z^k + (n+1) \sum_{k=m}^{m+n-1} z^k$ for $S_{m,n} f_n$ at `1`. -/
def divergenceTestPartialQuotient (m n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) * (∑ k ∈ Finset.range m, z ^ k) + ((n : ℂ) + 1) * (∑ k ∈ Finset.Ico m (m + n), z ^ k)

/-- Definitional expansion of `WeightedDirichletApprox.divergenceTestPartialQuotient`. -/
theorem divergenceTestPartialQuotient_def (m n : ℕ) (z : ℂ) :
    divergenceTestPartialQuotient m n z =
      (n : ℂ) * (∑ k ∈ Finset.range m, z ^ k) +
        ((n : ℂ) + 1) * (∑ k ∈ Finset.Ico m (m + n), z ^ k) := rfl

/-- Exact factorization `divergenceTestFun m n z = (z - 1) * divergenceTestQuotient m n z`. -/
theorem divergenceTestFun_eq_sub_one_mul (m n : ℕ) (z : ℂ) :
    divergenceTestFun m n z = (z - 1) * divergenceTestQuotient m n z := by
  rw [divergenceTestFun_def, divergenceTestQuotient_def, mul_sub,
    sub_one_mul_sum_Ico_pow m (m + n) (Nat.le_add_right m n) z, Nat.add_comm m n]
  rw [pow_succ]; ring

/-- Taylor coefficients of `WeightedDirichletApprox.divergenceTestFun m n`. -/
theorem diskTaylorCoeff_divergenceTestFun (m n j : ℕ) :
    diskTaylorCoeff (divergenceTestFun m n) j =
      (if j = n + m + 1 then (n : ℂ) else 0) -
        (if j = n + m then ((n : ℂ) + 1) else 0) +
        (if j = m then 1 else 0) := by
  have hfun : divergenceTestFun m n =
      ((n : ℂ) • fun z : ℂ ↦ z ^ (n + m + 1)) -
        (((n : ℂ) + 1) • fun z : ℂ ↦ z ^ (n + m)) + (fun z : ℂ ↦ z ^ m) := by
    ext z; simp [divergenceTestFun_def, smul_eq_mul]
  rw [hfun, diskTaylorCoeff_add (((differentiableOn_pow _).const_smul _).sub
      ((differentiableOn_pow _).const_smul _)) (differentiableOn_pow m),
    diskTaylorCoeff_sub ((differentiableOn_pow _).const_smul _)
      ((differentiableOn_pow _).const_smul _),
    diskTaylorCoeff_smul, diskTaylorCoeff_smul, diskTaylorCoeff_pow, diskTaylorCoeff_pow,
    diskTaylorCoeff_pow]
  simp only [mul_ite, mul_one, mul_zero]

/-- Explicit formula `(S_{m,n} f_n)(z) = -(n+1) z^{n+m} + z^m`. -/
theorem partialSum_divergenceTestFun_eq (m n : ℕ) (z : ℂ) :
    partialSum m n (divergenceTestFun m n) z = -((n : ℂ) + 1) * z ^ (n + m) + z ^ m := by
  rw [partialSum_def]
  simp_rw [diskTaylorCoeff_divergenceTestFun, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.Icc m (m + n), (if k = n + m + 1 then (n : ℂ) else 0) * z ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
  have h2 : ∑ k ∈ Finset.Icc m (m + n),
      (if k = n + m then ((n : ℂ) + 1) else 0) * z ^ k = ((n : ℂ) + 1) * z ^ (n + m) := by
    rw [Finset.sum_eq_single (n + m) (fun k _ hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        zero_mul]) (fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr (by omega))))]; simp
  have h3 : ∑ k ∈ Finset.Icc m (m + n), (if k = m then (1 : ℂ) else 0) * z ^ k = z ^ m := by
    rw [Finset.sum_eq_single m (fun k _ hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        zero_mul]) (fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr (by omega))))]; simp
  rw [h1, h2, h3, zero_sub]; ring

/-- Exact factorization `S_{m,n} f_n(z) = -n + (z - 1) * (-v_n(z))`. -/
theorem partialSum_divergenceTestFun_eq_sub_one_mul (m n : ℕ) (z : ℂ) :
    partialSum m n (divergenceTestFun m n) z =
      -(n : ℂ) + (z - 1) * (-divergenceTestPartialQuotient m n z) := by
  rw [partialSum_divergenceTestFun_eq, divergenceTestPartialQuotient_def, mul_neg, mul_add,
    ← mul_assoc, mul_comm (z - 1) (n : ℂ), mul_assoc, sub_one_mul_sum_range_pow m z,
    ← mul_assoc, mul_comm (z - 1) ((n : ℂ) + 1), mul_assoc,
    sub_one_mul_sum_Ico_pow m (m + n) (Nat.le_add_right m n) z, Nat.add_comm m n]
  ring

private lemma divergenceTestQuotient_eq_sum_range (m n : ℕ) (z : ℂ) :
    divergenceTestQuotient m n z =
      ∑ k ∈ Finset.range (m + n + 1),
        (if k = m + n then (n : ℂ) else if m ≤ k then (-1 : ℂ) else 0) * z ^ k := by
  let d : ℕ → ℂ := fun k ↦ if k = m + n then (n : ℂ) else if m ≤ k then (-1 : ℂ) else 0
  rw [divergenceTestQuotient_def, Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico (fun k ↦ d k * z ^ k) (Nat.le_add_right m n)]
  have hhead : ∑ k ∈ Finset.range m, d k * z ^ k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hk_lt : k < m := Finset.mem_range.mp hk
    simp [d, show k ≠ m + n by omega, show ¬(m ≤ k) by omega]
  have hmid : ∑ k ∈ Finset.Ico m (m + n), d k * z ^ k = -∑ k ∈ Finset.Ico m (m + n), z ^ k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_ico := Finset.mem_Ico.mp hk; simp [d, show k ≠ m + n by omega, hk_ico.1]
  rw [hhead, zero_add, hmid]; simp only [↓reduceIte, Nat.add_comm m n]; ring

private lemma divergenceTestPartialQuotient_eq_sum_range (m n : ℕ) (z : ℂ) :
    divergenceTestPartialQuotient m n z =
      ∑ k ∈ Finset.range (m + n), (if k < m then (n : ℂ) else (n : ℂ) + 1) * z ^ k := by
  let e : ℕ → ℂ := fun k ↦ if k < m then (n : ℂ) else (n : ℂ) + 1
  rw [divergenceTestPartialQuotient_def,
    ← Finset.sum_range_add_sum_Ico (fun k ↦ e k * z ^ k) (Nat.le_add_right m n)]
  have h1 : ∑ k ∈ Finset.range m, e k * z ^ k = (n : ℂ) * ∑ k ∈ Finset.range m, z ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by simp [e, Finset.mem_range.mp hk]
  have h2 : ∑ k ∈ Finset.Ico m (m + n), e k * z ^ k =
      ((n : ℂ) + 1) * ∑ k ∈ Finset.Ico m (m + n), z ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1; simp [e, show ¬(k < m) by omega]
  change _ = (∑ k ∈ Finset.range m, e k * z ^ k) + ∑ k ∈ Finset.Ico m (m + n), e k * z ^ k
  rw [h1, h2]

/-- Finiteness of the extended Dirac Dirichlet integral at `1` for `divergenceTestFun m n`
(`1 ≤ m`). -/
theorem eWeightedDirichletIntegral_dirac_one_divergenceTestFun_ne_top {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) : eWeightedDirichletIntegral (Measure.dirac 1) m (divergenceTestFun m n) ≠ ⊤ := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let d : ℕ → ℂ := fun k ↦ if k = m + n then (n : ℂ) else if m ≤ k then (-1 : ℂ) else 0
  have hg_eq : divergenceTestQuotient m n = fun z ↦ ∑ k ∈ Finset.range (m + n + 1), d k * z ^ k :=
    funext (divergenceTestQuotient_eq_sum_range m n)
  exact eWeightedDirichletIntegral_dirac_ne_top_of_factorization hm h1
    (hg_eq ▸ differentiableOn_sum_range (m + n + 1) d _)
    (hg_eq ▸ eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top (m - 1) (m + n + 1) d)
    (fun z _ ↦ by rw [zero_add, divergenceTestFun_eq_sub_one_mul])

/-- Exact Dirac integral of `divergenceTestFun m n` at `ζ = 1` for `1 ≤ m`:
$D_{1, m}(f_n) = n^2 \binom{m+n}{m-1} + \binom{m+n}{m} - 1$. -/
theorem weightedDirichletIntegral_dirac_one_divergenceTestFun {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    weightedDirichletIntegral (Measure.dirac 1) m (divergenceTestFun m n) =
      (n : ℝ) ^ 2 * (Nat.choose (m + n) (m - 1) : ℝ) + (Nat.choose (m + n) m : ℝ) - 1 := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let d : ℕ → ℂ := fun k ↦ if k = m + n then (n : ℂ) else if m ≤ k then (-1 : ℂ) else 0
  have hg_eq : divergenceTestQuotient m n = fun z ↦ ∑ k ∈ Finset.range (m + n + 1), d k * z ^ k :=
    funext (divergenceTestQuotient_eq_sum_range m n)
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm h1
      (hg_eq ▸ differentiableOn_sum_range (m + n + 1) d _)
      (hg_eq ▸ eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top (m - 1) (m + n + 1) d)
      (fun z _ ↦ by rw [zero_add, divergenceTestFun_eq_sub_one_mul]), hg_eq,
    weightedDirichletIntegral_unitCircleMeasure_sum_range (m - 1) (m + n + 1) d,
    Finset.sum_Ico_succ_top (by omega : m - 1 ≤ m + n),
    show Finset.Ico (m - 1) (m + n) = insert (m - 1) (Finset.Ico m (m + n)) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Ico, not_and]; omega),
    Nat.choose_self, Nat.cast_one, one_mul,
    show d (m - 1) = 0 by simp [d, show m - 1 ≠ m + n by omega, show ¬(m ≤ m - 1) by omega],
    norm_zero, sq, mul_zero, zero_add]
  have hd_top : ‖d (m + n)‖ ^ 2 = (n : ℝ) ^ 2 := by simp [d]
  have hmid : ∑ k ∈ Finset.Ico m (m + n), (Nat.choose k (m - 1) : ℝ) * ‖d k‖ ^ 2 =
      ∑ k ∈ Finset.Ico m (m + n), (Nat.choose k (m - 1) : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_ico := Finset.mem_Ico.mp hk
      simp [d, show k ≠ m + n by omega, hk_ico.1]
  rw [hd_top, hmid, sum_Ico_choose_sub_one hm n]; ring

/-- Exact Dirac integral of `partialSum m n (divergenceTestFun m n)` at `ζ = 1` for `1 ≤ m`:
$D_{1, m}(S_{m, n} f_n) = (n+1)^2 \binom{m+n}{m} - 2n - 1$. -/
theorem weightedDirichletIntegral_dirac_one_partialSum_divergenceTestFun {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    weightedDirichletIntegral (Measure.dirac 1) m (partialSum m n (divergenceTestFun m n)) =
      ((n : ℝ) + 1) ^ 2 * (Nat.choose (m + n) m : ℝ) - 2 * (n : ℝ) - 1 := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let e : ℕ → ℂ := fun k ↦ if k < m then (n : ℂ) else (n : ℂ) + 1
  have hneg_eq : (fun z ↦ -divergenceTestPartialQuotient m n z) =
      fun z ↦ ∑ k ∈ Finset.range (m + n), (-e k) * z ^ k := by
    ext z; rw [divergenceTestPartialQuotient_eq_sum_range, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm h1
      (hneg_eq ▸ differentiableOn_sum_range (m + n) (fun k ↦ -e k) _)
      (hneg_eq ▸ eWeightedDirichletIntegral_unitCircleMeasure_sum_range_ne_top (m - 1) (m + n)
        (fun k ↦ -e k))
      (fun z _ ↦ partialSum_divergenceTestFun_eq_sub_one_mul m n z), hneg_eq,
    weightedDirichletIntegral_unitCircleMeasure_sum_range (m - 1) (m + n) (fun k ↦ -e k),
    show Finset.Ico (m - 1) (m + n) = insert (m - 1) (Finset.Ico m (m + n)) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Ico, not_and]; omega),
    Nat.choose_self, Nat.cast_one, one_mul,
    show ‖-e (m - 1)‖ ^ 2 = (n : ℝ) ^ 2 by simp [e, show m - 1 < m by omega]]
  have hmid : ∑ k ∈ Finset.Ico m (m + n), (Nat.choose k (m - 1) : ℝ) * ‖-e k‖ ^ 2 =
      ((n : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.Ico m (m + n), (Nat.choose k (m - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1
    have hnorm : ‖-e k‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
      rw [norm_neg]; simp only [e, show ¬(k < m) by omega, ↓reduceIte]
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm, mul_comm]
  rw [hmid, sum_Ico_choose_sub_one hm n]; ring

/-- The test polynomial `divergenceTestFun m n` viewed as an element of
`ZeroWeightedDirichletSpace (Measure.dirac 1) m` (`[NeZero m]`). -/
def divergenceTestSpace (m : ℕ) [NeZero m] (n : ℕ) :
    ZeroWeightedDirichletSpace (Measure.dirac 1) m :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac 1) m (divergenceTestFun m n)
    (differentiableOn_divergenceTestFun m n (ball (0 : ℂ) 1))
    (eWeightedDirichletIntegral_dirac_one_divergenceTestFun_ne_top
      (Nat.succ_le_of_lt (NeZero.pos m)) n)
    (fun k hk ↦ by
      rw [diskTaylorCoeff_divergenceTestFun,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        sub_zero, add_zero])

/-- Definitional expansion of `WeightedDirichletApprox.divergenceTestSpace`. -/
theorem divergenceTestSpace_def (m : ℕ) [NeZero m] (n : ℕ) (z : ℂ) :
    divergenceTestSpace m n z = (ball (0 : ℂ) 1).indicator (divergenceTestFun m n) z := rfl

@[simp, grind =]
theorem divergenceTestSpace_apply_of_mem (m : ℕ) [NeZero m] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : divergenceTestSpace m n z = divergenceTestFun m n z :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz

@[grind =]
theorem divergenceTestSpace_apply_of_notMem (m : ℕ) [NeZero m] (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : divergenceTestSpace m n z = 0 :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ _ hz

/-- Exact weighted Dirichlet integral of `divergenceTestSpace m n` at `Measure.dirac 1`. -/
theorem weightedDirichletIntegral_dirac_one_divergenceTestSpace (m : ℕ) [NeZero m] (n : ℕ) :
    weightedDirichletIntegral (Measure.dirac 1) m (divergenceTestSpace m n) =
      (n : ℝ) ^ 2 * (Nat.choose (m + n) (m - 1) : ℝ) + (Nat.choose (m + n) m : ℝ) - 1 := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  rw [weightedDirichletIntegral_congr (Measure.dirac 1) m
      (fun _ hz ↦ divergenceTestSpace_apply_of_mem m n hz),
    weightedDirichletIntegral_dirac_one_divergenceTestFun hm n]

/-- Exact weighted Dirichlet integral of
`ZeroWeightedDirichletSpace.partialSumSpace (Measure.dirac 1) m n (divergenceTestSpace m n)`. -/
theorem weightedDirichletIntegral_dirac_one_partialSumSpace_test (m : ℕ) [NeZero m] (n : ℕ) :
    weightedDirichletIntegral (Measure.dirac 1) m
        (ZeroWeightedDirichletSpace.partialSumSpace (Measure.dirac 1) m n
          (divergenceTestSpace m n)) =
      ((n : ℝ) + 1) ^ 2 * (Nat.choose (m + n) m : ℝ) - 2 * (n : ℝ) - 1 := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  have hcongr : Set.EqOn
      ((ZeroWeightedDirichletSpace.partialSumSpace (Measure.dirac 1) m n
        (divergenceTestSpace m n) : ZeroWeightedDirichletSpace (Measure.dirac 1) m) : ℂ → ℂ)
      (partialSum m n (divergenceTestFun m n)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [ZeroWeightedDirichletSpace.partialSumSpace_apply_of_mem _ hz, partialSum_def,
      partialSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diskTaylorCoeff_congr (fun _ hw ↦ divergenceTestSpace_apply_of_mem m n hw) k]
  rw [weightedDirichletIntegral_congr (Measure.dirac 1) m hcongr,
    weightedDirichletIntegral_dirac_one_partialSum_divergenceTestFun hm n]

private lemma divergence_ratio_lower_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n : ℝ) / (6 * (m : ℝ)) ≤
      (((n : ℝ) + 1) ^ 2 * (Nat.choose (m + n) m : ℝ) - 2 * (n : ℝ) - 1) /
        ((n : ℝ) ^ 2 * (Nat.choose (m + n) (m - 1) : ℝ) + (Nat.choose (m + n) m : ℝ) - 1) := by
  let A : ℝ := (Nat.choose (m + n) (m - 1) : ℝ)
  let B : ℝ := (Nat.choose (m + n) m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA_ge : 1 ≤ A := by
    dsimp [A]; exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ m + n)
  have hB_ge : (n : ℝ) + 1 ≤ B := by
    dsimp [B]
    have h1 : Nat.choose (n + 1) n ≤ Nat.choose (n + m) n := Nat.choose_le_choose n (by omega)
    rw [Nat.choose_symm_add, Nat.choose_one_right, Nat.choose_symm_add, add_comm n m] at h1
    exact_mod_cast h1
  have hBA : B * (m : ℝ) = A * ((n : ℝ) + 1) := by
    dsimp [A, B]; exact_mod_cast choose_mul_eq_succ_mul (n := n) hm
  have hB_eq : B = ((n : ℝ) + 1) / (m : ℝ) * A := by field_simp [hm_pos.ne']; linarith [hBA]
  have hB_le : B ≤ ((n : ℝ) + 1) * A := by
    rw [hB_eq]
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hm1) (by positivity)
  have hden_pos : 0 < (n : ℝ) ^ 2 * A + B - 1 := by nlinarith
  have hden_le : (n : ℝ) ^ 2 * A + B - 1 ≤ 3 * (n : ℝ) ^ 2 * A := by
    have hmul : ((n : ℝ) + 1) * A ≤ 2 * (n : ℝ) ^ 2 * A :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hsub_le : 2 * (2 * (n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 * B :=
    (show 2 * (2 * (n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 3 by nlinarith).trans
      ((show ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) by ring) ▸
        mul_le_mul_of_nonneg_left hB_ge (by positivity))
  have hnum_ge : (n : ℝ) ^ 3 * A / (2 * (m : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 * B - 2 * (n : ℝ) - 1 := by
    have h1 : (n : ℝ) ^ 3 * A / (2 * (m : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 * B / 2 := by
      rw [hB_eq, show ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) / (m : ℝ) * A) / 2 =
          ((n : ℝ) + 1) ^ 3 * A / (2 * (m : ℝ)) by ring]
      gcongr; linarith
    linarith
  have hA_nn : 0 ≤ A := by linarith
  have hquot : (n : ℝ) ^ 3 * A / (2 * (m : ℝ)) / (3 * (n : ℝ) ^ 2 * A) ≤
      (((n : ℝ) + 1) ^ 2 * B - 2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 * A + B - 1) :=
    div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge hden_pos hden_le
  refine le_trans ?_ hquot
  field_simp [show A ≠ 0 by linarith, hn_pos.ne', hm_pos.ne']; linarith

/-- Explicit operator-norm lower bound $\sqrt{n / (6m)} \le \|S_{m,n}\|$ on
`ZeroWeightedDirichletSpace (Measure.dirac ζ) m` for `1 ≤ m`, `1 ≤ n`, and `ζ ∈ sphere 0 1`. -/
theorem sqrt_div_le_norm_partialSumCLM_dirac {m : ℕ} [NeZero m] {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) [Fact (0 < Measure.dirac ζ (sphere (0 : ℂ) 1))]
    {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / (6 * (m : ℝ))) ≤
      ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n‖ := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let fζ : ℂ → ℂ := fun z ↦ divergenceTestFun m n (ζ⁻¹ * z)
  have hfζ_diff : DifferentiableOn ℂ fζ (ball (0 : ℂ) 1) :=
    (differentiableOn_divergenceTestFun m n (ball (0 : ℂ) 1)).comp
      ((differentiableOn_const ζ⁻¹).mul differentiableOn_id) fun z hz ↦ by
        simpa [mem_ball_zero_iff, norm_mul, hζ1] using hz
  have hfζ_rot : Set.EqOn (fun z ↦ fζ (ζ * z)) (divergenceTestFun m n) (ball (0 : ℂ) 1) :=
    fun z _ ↦ by
      dsimp [fζ]
      rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hζ1]; norm_num)), one_mul]
  have hfζ_ed : eWeightedDirichletIntegral (Measure.dirac ζ) m fζ =
      eWeightedDirichletIntegral (Measure.dirac 1) m (divergenceTestFun m n) := by
    rw [eWeightedDirichletIntegral_dirac_comp_mul hζ hm hfζ_diff,
      eWeightedDirichletIntegral_congr (Measure.dirac 1) m hfζ_rot]
  have hfζ_coeff : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff fζ k = 0 := fun k hk ↦ by
    rw [show fζ = fun w ↦ divergenceTestFun m n (ζ⁻¹ * w) from rfl,
      diskTaylorCoeff_comp_inv_mul hζ (differentiableOn_divergenceTestFun m n (ball (0 : ℂ) 1)) k,
      diskTaylorCoeff_divergenceTestFun, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    simp
  let Fζ : ZeroWeightedDirichletSpace (Measure.dirac ζ) m :=
    ZeroWeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac ζ) m fζ hfζ_diff
      (hfζ_ed ▸ eWeightedDirichletIntegral_dirac_one_divergenceTestFun_ne_top hm n) hfζ_coeff
  have hFζ_sq : ‖Fζ‖ ^ 2 =
      (n : ℝ) ^ 2 * (Nat.choose (m + n) (m - 1) : ℝ) + (Nat.choose (m + n) m : ℝ) - 1 := by
    rw [ZeroWeightedDirichletSpace.norm_sq_eq_weightedDirichletIntegral,
      weightedDirichletIntegral_congr (Measure.dirac ζ) m
        (fun _ hz ↦ ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz),
      weightedDirichletIntegral_def, hfζ_ed, ← weightedDirichletIntegral_def,
      weightedDirichletIntegral_dirac_one_divergenceTestFun hm n]
  have hSFζ_sq : ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n Fζ‖ ^ 2 =
      ((n : ℝ) + 1) ^ 2 * (Nat.choose (m + n) m : ℝ) - 2 * (n : ℝ) - 1 := by
    rw [ZeroWeightedDirichletSpace.norm_sq_eq_weightedDirichletIntegral]
    have hcongr_ps : Set.EqOn
        ((ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n Fζ :
          ZeroWeightedDirichletSpace (Measure.dirac ζ) m) : ℂ → ℂ)
        (partialSum m n fζ) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [ZeroWeightedDirichletSpace.partialSumCLM_apply,
        ZeroWeightedDirichletSpace.partialSumSpace_apply_of_mem _ hz, partialSum_def,
        partialSum_def]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [diskTaylorCoeff_congr (fun _ hw ↦
          ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hw) k]
    rw [weightedDirichletIntegral_congr (Measure.dirac ζ) m hcongr_ps,
      weightedDirichletIntegral_def,
      eWeightedDirichletIntegral_dirac_comp_mul hζ hm (differentiableOn_partialSum m n fζ _),
      eWeightedDirichletIntegral_congr (Measure.dirac 1) m (fun z _ ↦
        partialSum_comp_inv_mul hζ (differentiableOn_divergenceTestFun m n (ball (0 : ℂ) 1)) z),
      ← weightedDirichletIntegral_def,
      weightedDirichletIntegral_dirac_one_partialSum_divergenceTestFun hm n]
  have hFζ_sq_pos : 0 < ‖Fζ‖ ^ 2 := by
    rw [hFζ_sq]
    have hA : (1 : ℝ) ≤ Nat.choose (m + n) (m - 1) := by
      exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ m + n)
    have hB : (1 : ℝ) ≤ Nat.choose (m + n) m := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ m + n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hFζ_pos : 0 < ‖Fζ‖ := lt_of_le_of_ne (norm_nonneg Fζ) fun h0 ↦ by
    rw [← h0, sq, mul_zero] at hFζ_sq_pos; exact lt_irrefl 0 hFζ_sq_pos
  have hsq_le : (‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n Fζ‖ ^ 2) /
      (‖Fζ‖ ^ 2) ≤ ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hFζ_pos), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n).le_opNorm Fζ) 2
  have hratio : (n : ℝ) / (6 * (m : ℝ)) ≤
      ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n‖ ^ 2 :=
    (divergence_ratio_lower_bound hm hn).trans ((hSFζ_sq ▸ hFζ_sq ▸ hsq_le))
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hratio

/-- Operator-norm blowup `‖partialSumCLM (Measure.dirac ζ) m n‖ → ∞` as `n → ∞`
for every `1 ≤ m` (`[NeZero m]`) and `ζ ∈ sphere (0 : ℂ) 1`. -/
theorem tendsto_norm_partialSumCLM_dirac_atTop {m : ℕ} [NeZero m] {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) [Fact (0 < Measure.dirac ζ (sphere (0 : ℂ) 1))] :
    Tendsto (fun n : ℕ ↦ ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n‖)
      atTop atTop := by
  have hm_pos : (0 : ℝ) < 6 * (m : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    positivity
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (6 * (m : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hm_pos
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / (6 * (m : ℝ)))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hdiv (max 0 B ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      calc B ≤ max 0 B := le_max_right 0 B
        _ = Real.sqrt (max 0 B ^ 2) := (Real.sqrt_sq (le_max_left 0 B)).symm
        _ ≤ Real.sqrt ((n : ℝ) / (6 * (m : ℝ))) := Real.sqrt_le_sqrt (hN n hn)
  refine tendsto_atTop_mono' _ ?_ hsqrt
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact sqrt_div_le_norm_partialSumCLM_dirac hζ hn

/-- Existence of a function in `ZeroWeightedDirichletSpace (Measure.dirac ζ) m` (`[NeZero m]`,
`ζ ∈ sphere 0 1`) whose shifted Taylor partial sums are unbounded and fail to converge in norm. -/
theorem exists_not_bddAbove_norm_partialSumCLM_dirac {m : ℕ} [NeZero m] {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) [Fact (0 < Measure.dirac ζ (sphere (0 : ℂ) 1))] :
    ∃ f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m,
      ¬ BddAbove (Set.range fun n : ℕ ↦
        ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f‖) ∧
      ¬ Tendsto (fun n : ℕ ↦
        weightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f - f)) atTop (𝓝 0) := by
  by_contra hnot
  push Not at hnot
  have hpt : ∀ f : ZeroWeightedDirichletSpace (Measure.dirac ζ) m, ∃ C : ℝ, ∀ n : ℕ,
      ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f‖ ≤ C := fun f ↦ by
    by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦
        ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f‖)
    · obtain ⟨C, hC⟩ := hbdd
      exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
    · have hlim := hnot f hbdd
      have hnorm_lim : Tendsto (fun n : ℕ ↦
          ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f - f‖)
          atTop (𝓝 0) := by
        have hsq : ∀ n : ℕ,
            ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f - f‖ =
              Real.sqrt (weightedDirichletIntegral (Measure.dirac ζ) m
                (partialSum m n f - f)) := fun n ↦ by
          rw [ZeroWeightedDirichletSpace.norm_eq_sqrt_weightedDirichletIntegral]
          exact congrArg Real.sqrt (weightedDirichletIntegral_congr (Measure.dirac ζ) m fun z hz ↦
            by simp [ZeroWeightedDirichletSpace.partialSumSpace_apply_of_mem f hz])
        simp_rw [hsq]
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hlim
        rw [Real.sqrt_zero] at hcomp
        exact hcomp
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim 1 zero_lt_one
      let M : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun k ↦ ‖ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m k f‖
      refine ⟨max M (1 + ‖f‖), fun n ↦ ?_⟩
      by_cases hn : n ≤ N
      · exact (Finset.le_sup' (fun k ↦ ‖ZeroWeightedDirichletSpace.partialSumCLM
          (Measure.dirac ζ) m k f‖) (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
      · have hdist := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        have htri := norm_add_le
          (ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f - f) f
        rw [sub_add_cancel] at htri
        exact (htri.trans (by linarith)).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_norm_partialSumCLM_dirac_atTop (m := m) hζ).eventually_gt_atTop C)
  exact absurd (hN N le_rfl) (not_lt_of_ge (hC N))

/-- **Repaired divergence theorem for scaled Dirac measures**: for every `1 ≤ m` (`[NeZero m]`),
`ζ ∈ sphere (0 : ℂ) 1`, and `0 < c`, there exists `f ∈ ZeroWeightedDirichletSpace (c • δ_ζ) m`
whose shifted Taylor partial sums are unbounded in norm and fail to converge to `f`. -/
theorem exists_not_tendsto_partialSum_dirac {m : ℕ} [NeZero m] {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {c : ℝ} (hc : 0 < c) :
    ∃ f : ZeroWeightedDirichletSpace (ENNReal.ofReal c • Measure.dirac ζ) m,
      ¬ BddAbove (Set.range fun n : ℕ ↦
        weightedDirichletIntegral (ENNReal.ofReal c • Measure.dirac ζ) m (partialSum m n f)) ∧
      ¬ Tendsto (fun n : ℕ ↦
        weightedDirichletIntegral (ENNReal.ofReal c • Measure.dirac ζ) m
          (partialSum m n f - f)) atTop (𝓝 0) := by
  have hfact_dirac : Fact (0 < Measure.dirac ζ (sphere (0 : ℂ) 1)) := fact_pos_dirac_sphere hζ
  obtain ⟨f₀, hbdd₀, hnot₀⟩ := exists_not_bddAbove_norm_partialSumCLM_dirac (m := m) hζ
  let μ : Measure ℂ := ENNReal.ofReal c • Measure.dirac ζ
  let f : ZeroWeightedDirichletSpace μ m :=
    ZeroWeightedDirichletSpace.mkOfDifferentiableOn μ m f₀ f₀.differentiableOn
      (by rw [eWeightedDirichletIntegral_smul_measure]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f₀.eWeightedDirichletIntegral_ne_top)
      (fun k hk ↦ f₀.coeff_eq_zero hk)
  have hps_eq : ∀ n : ℕ, partialSum m n f = partialSum m n f₀ := fun n ↦ by
    have hcoeff_eq : ∀ k : ℕ, diskTaylorCoeff f k = diskTaylorCoeff f₀ k := fun k ↦
      diskTaylorCoeff_congr (fun _ hz ↦
        ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz) k
    ext z; simp_rw [partialSum_def, hcoeff_eq]
  refine ⟨f, ?_, ?_⟩
  · intro ⟨B, hB⟩; apply hbdd₀; refine ⟨Real.sqrt (B / c), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hmem : weightedDirichletIntegral μ m (partialSum m n f) ≤ B := hB ⟨n, rfl⟩
    have hcongr_ps : Set.EqOn
        ((ZeroWeightedDirichletSpace.partialSumCLM (Measure.dirac ζ) m n f₀ :
          ZeroWeightedDirichletSpace (Measure.dirac ζ) m) : ℂ → ℂ)
        (partialSum m n f₀) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [ZeroWeightedDirichletSpace.partialSumCLM_apply,
        ZeroWeightedDirichletSpace.partialSumSpace_apply_of_mem f₀ hz]
    rw [hps_eq n, weightedDirichletIntegral_smul_measure hc.le,
      ← weightedDirichletIntegral_congr (Measure.dirac ζ) m hcongr_ps,
      ← ZeroWeightedDirichletSpace.norm_sq_eq_weightedDirichletIntegral, mul_comm] at hmem
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr hmem)
  · intro hlim; apply hnot₀
    have hcongr : ∀ n : ℕ, Set.EqOn (partialSum m n f - (f : ℂ → ℂ))
        (partialSum m n f₀ - (f₀ : ℂ → ℂ)) (ball (0 : ℂ) 1) := fun n z hz ↦ by
      simp only [Pi.sub_apply, hps_eq n]
      rw [ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz]
    have hlim' : Tendsto (fun n : ℕ ↦
        c * weightedDirichletIntegral (Measure.dirac ζ) m (partialSum m n f₀ - f₀))
        atTop (𝓝 0) := hlim.congr fun n ↦ by
      rw [weightedDirichletIntegral_congr μ m (hcongr n),
        weightedDirichletIntegral_smul_measure hc.le]
    simpa [hc.ne'] using (tendsto_const_nhds (x := c⁻¹)).mul hlim'

end DivergenceTestSequence

/-! ### Counterexamples to the Unrestricted Measure and Order Claim -/

section Counterexamples

/-- At order `m = 0` and `μ = Complex.unitCircleMeasure`, every `f` in the Hardy space
`ZeroWeightedDirichletSpace unitCircleMeasure 0` satisfies
`weightedDirichletIntegral unitCircleMeasure 0 (partialSum 0 n f - f) → 0` as `n → ∞`. -/
theorem partialSum_tendsto_unitCircleMeasure_zero
    (f : ZeroWeightedDirichletSpace unitCircleMeasure 0) :
    Tendsto (fun n : ℕ ↦
      weightedDirichletIntegral unitCircleMeasure 0 (partialSum 0 n f - f)) atTop (𝓝 0) := by
  have hsumb : Summable (fun k : ℕ ↦ ‖diskTaylorCoeff f k‖ ^ 2) := by
    simpa using (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff 0 f.differentiableOn).mp
      f.eWeightedDirichletIntegral_ne_top
  have hval : ∀ n : ℕ,
      weightedDirichletIntegral unitCircleMeasure 0 (partialSum 0 n f - f) =
        (∑' k : ℕ, ‖diskTaylorCoeff f k‖ ^ 2) -
          ∑ k ∈ Finset.range (n + 1), ‖diskTaylorCoeff f k‖ ^ 2 := fun n ↦ by
    let g : ℂ → ℂ := partialSum 0 n f - f
    have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (differentiableOn_partialSum 0 n f _).sub f.differentiableOn
    have hcoeff : ∀ k : ℕ, diskTaylorCoeff g k =
        if n < k then -diskTaylorCoeff f k else 0 := fun k ↦ by
      dsimp [g]
      rw [diskTaylorCoeff_sub (differentiableOn_partialSum 0 n f _) f.differentiableOn,
        diskTaylorCoeff_partialSum, zero_add]
      by_cases hkn : k ≤ n
      · simp [hkn, show ¬(n < k) by omega]
      · simp [hkn, show n < k by omega]
    have hterm : (fun k : ℕ ↦ (Nat.choose (k + 0) 0 : ℝ) * ‖diskTaylorCoeff g (k + 0)‖ ^ 2) =
        fun k : ℕ ↦ if n < k then ‖diskTaylorCoeff f k‖ ^ 2 else 0 := by
      ext k
      rw [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, hcoeff k]
      by_cases hnk : n < k <;> simp [hnk]
    have hsum_g : Summable (fun k : ℕ ↦
        (Nat.choose (k + 0) 0 : ℝ) * ‖diskTaylorCoeff g (k + 0)‖ ^ 2) := by
      rw [hterm]
      exact hsumb.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> simp)
    have hfin_g : eWeightedDirichletIntegral unitCircleMeasure 0 g ≠ ⊤ :=
      (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff 0 hg).mpr hsum_g
    rw [show partialSum 0 n f - f = g from rfl,
      weightedDirichletIntegral_unitCircleMeasure_eq_tsum hg hfin_g, hterm]
    have hsplit2 := (hsum_g.congr (fun k ↦ congrFun hterm k)).sum_add_tsum_nat_add (n + 1)
    have h0 : ∑ k ∈ Finset.range (n + 1), (if n < k then ‖diskTaylorCoeff f k‖ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [h0, zero_add] at hsplit2
    have htail : (∑' k : ℕ, if n < k then ‖diskTaylorCoeff f k‖ ^ 2 else 0) =
        ∑' k : ℕ, ‖diskTaylorCoeff f (k + (n + 1))‖ ^ 2 := by
      rw [← hsplit2]
      exact tsum_congr fun k ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n < k + (n + 1)) h]
    linarith [hsumb.sum_add_tsum_nat_add (n + 1), htail]
  simp_rw [hval]
  have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ‖diskTaylorCoeff f k‖ ^ 2)).sub
    (hsumb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rwa [sub_self] at hsub

/-- For **every** `m : ℕ` (both `m = 0` and `1 ≤ m`) and **every**
`f : ZeroWeightedDirichletSpace unitCircleMeasure m`,
`weightedDirichletIntegral unitCircleMeasure m (partialSum m n f - f) → 0` as `n → ∞`. -/
theorem partialSum_tendsto_unitCircleMeasure_all (m : ℕ)
    (f : ZeroWeightedDirichletSpace unitCircleMeasure m) :
    Tendsto (fun n : ℕ ↦
      weightedDirichletIntegral unitCircleMeasure m (partialSum m n f - f)) atTop (𝓝 0) := by
  cases m with
  | zero => exact partialSum_tendsto_unitCircleMeasure_zero f
  | succ m =>
    have hnz : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    have hlim := ZeroWeightedDirichletSpace.partialSum_tendsto_unitCircleMeasure f
    have hsq : Tendsto (fun n : ℕ ↦
        ‖ZeroWeightedDirichletSpace.partialSumSpace unitCircleMeasure (m + 1) n f - f‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using hlim.pow 2
    refine hsq.congr fun n ↦ ?_
    rw [ZeroWeightedDirichletSpace.norm_sq_eq_weightedDirichletIntegral]
    exact weightedDirichletIntegral_congr unitCircleMeasure (m + 1) fun z hz ↦ by
      rw [ZeroWeightedDirichletSpace.sub_apply,
        ZeroWeightedDirichletSpace.partialSumSpace_apply_of_mem f hz, Pi.sub_apply]

/-- Refutation of the unrestricted measure-and-order divergence claim:
`Complex.unitCircleMeasure` is a probability Borel measure supported on
`sphere (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1`, yet for every `m : ℕ` and every
`f : ZeroWeightedDirichletSpace unitCircleMeasure m`, `D_{σ, m}(S_{m,n} f - f) → 0`. -/
theorem exists_probMeasure_sphere_forall_partialSum_tendsto :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ (closedBall (0 : ℂ) 1)ᶜ = 0 ∧
      μ (sphere (0 : ℂ) 1) = 1 ∧
      ∀ (m : ℕ) (f : ZeroWeightedDirichletSpace μ m),
        Tendsto (fun n : ℕ ↦ weightedDirichletIntegral μ m (partialSum m n f - f))
          atTop (𝓝 0) := by
  refine ⟨unitCircleMeasure, inferInstance, ?_, unitCircleMeasure_sphere_eq_one,
    partialSum_tendsto_unitCircleMeasure_all⟩
  have hcompl : unitCircleMeasure (sphere (0 : ℂ) 1)ᶜ = 0 :=
    ae_iff.mp (by simpa [unitCircleSet_def] using ae_mem_unitCircleSet)
  exact measure_mono_null (Set.compl_subset_compl.mpr sphere_subset_closedBall) hcompl

end Counterexamples

/-! ### Higher-Order Local Douglas Formula (Section 2.1) -/

section LocalDouglas

/-- **Higher-Order Local Douglas Formula**: for `1 ≤ m` (`[NeZero m]`), `ζ ∈ sphere (0 : ℂ) 1`,
and `f` holomorphic on `ball (0 : ℂ) 1`, we have `D_{δ_ζ, m}(f) < ∞` iff
`f z = α + (z - ζ) * g z` on `ball (0 : ℂ) 1` for some `α : ℂ` and holomorphic `g` with
`D_{σ, m - 1}(g) < ∞`. Moreover, when `D_{δ_ζ, m}(f) < ∞`, taking `α := localDouglasLimit ζ f`
and `g := localDouglasQuotient ζ f` gives `D_{δ_ζ, m}(f) = D_{σ, m - 1}(g)` and oricyclic
non-tangential convergence `f z → α` as `z → ζ` in `oricyclicRegion ζ κ` for every `κ > 0`. -/
theorem localDouglas_char {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    (eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ ↔
      ∃ (α : ℂ) (g : ℂ → ℂ),
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        eWeightedDirichletIntegral unitCircleMeasure (m - 1) g ≠ ⊤ ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = α + (z - ζ) * g z) ∧
    (eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ →
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) ≠ ⊤ ∧
      weightedDirichletIntegral (Measure.dirac ζ) m f =
        weightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        f z = localDouglasLimit ζ f + (z - ζ) * localDouglasQuotient ζ f z) ∧
      ∀ κ > 0, Tendsto f (𝓝[oricyclicRegion ζ κ] ζ) (𝓝 (localDouglasLimit ζ f))) :=
  ⟨eWeightedDirichletIntegral_dirac_ne_top_iff NeZero.one_le hζ hf,
   fun hfin ↦ ⟨eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top
       NeZero.one_le hζ hf hfin,
     weightedDirichletIntegral_dirac_eq_localDouglasQuotient NeZero.one_le hζ hf hfin,
     fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz,
     tendsto_oricyclicRegion_localDouglasLimit_of_dirac NeZero.one_le hζ hf hfin⟩⟩

end LocalDouglas

end Papers.arxiv_2510_26133
