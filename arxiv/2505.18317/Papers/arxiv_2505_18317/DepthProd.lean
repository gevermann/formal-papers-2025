/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2505_18317.Recursion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Product Inequality for Disc Roots and Outer Radius Lower Bound

Formalization of the first half of Section 4.1 (`Sigma_Sets.tex`,
`arXiv:2505.18317v1`, lines 487–535):

1. **Product inequality (`\label{prod ineq}`, Theorem 4.1)**: For pairwise distinct roots
   `lam : Fin k → ℂ` in `Metric.ball (0 : ℂ) 1` of a bounded-coefficient power series
   `∑' j, p j * z ^ j = 0` with `p 0 ≠ 0` and `∀ j, ‖p j‖ ≤ M`,
   `∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ M / ‖p 0‖` (`prod_inv_norm_sub_one_le_div_norm_lead`),
   specializing to `∏ i, (‖lam i‖⁻¹ - 1) ≤ M` when `p 0 = 1` (`prod_inv_norm_sub_one_le_sup`)
   and ruling out `k ≥ 1` distinct roots strictly inside `(M ^ ((k : ℝ)⁻¹) + 1)⁻¹`
   (`not_forall_norm_lt_of_tsum_eq_zero`).
2. **Repeated-root counterexample (`counterexample_thm41_repeated_root`)**: For `S = {-3, 0, 1}`,
   `P(z) = 1 - 3z` has repeated simple root `1/3` violating the product inequality if distinctness
   is omitted (`4 > 3`).
3. **2-step double-root bridge (`twoStep_conj_root_of_im_or_deriv`,
   `abs_twoStepSeq_le_div_of_tsum_eq_zero_of_im_or_deriv`)**: Handles both non-real roots and
   real double roots (`deriv P lam = 0`) uniformly for Lemma 4.3(1).
4. **Outer radius lower bound (Corollary 4.2)**:
   `(Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ ≤ outerRadius S`
   (`inv_sqrt_coeffRatioMax_add_one_le_outerRadius`), specializing to
   `(Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ outerRadius S` for normalized symmetric `S`
   (`inv_sqrt_maxAbsCoeff_add_one_le_outerRadius`), together with
   `counterexample_cor42_unnormalized` for `S = {-1 / 100, 1 / 100}`.

## Main declarations

* `Papers.«arxiv-2505.18317».prod_inv_norm_sub_one_le_div_norm_lead`,
  `Papers.«arxiv-2505.18317».prod_inv_norm_sub_one_le_sup`,
  `Papers.«arxiv-2505.18317».prod_inv_norm_sub_one_le_maxAbsCoeff`,
  `Papers.«arxiv-2505.18317».not_forall_norm_lt_of_tsum_eq_zero`,
  `Papers.«arxiv-2505.18317».not_forall_norm_lt_maxAbsCoeff_of_tsum_eq_zero`,
  `Papers.«arxiv-2505.18317».counterexample_thm41_repeated_root`.
* `Papers.«arxiv-2505.18317».twoStep_conj_root_of_im_or_deriv`,
  `Papers.«arxiv-2505.18317».abs_twoStepSeq_le_div_of_tsum_eq_zero_of_im_or_deriv`.
* `Papers.«arxiv-2505.18317».inv_sqrt_coeffRatioMax_add_one_le_norm_of_mem_sigmaSet_sdiff_real`,
  `Papers.«arxiv-2505.18317».inv_sqrt_coeffRatioMax_add_one_le_outerRadius`,
  `Papers.«arxiv-2505.18317».inv_sqrt_maxAbsCoeff_add_one_le_norm_of_mem_sigmaSet_sdiff_real`,
  `Papers.«arxiv-2505.18317».inv_sqrt_maxAbsCoeff_add_one_le_outerRadius_of_nonempty`,
  `Papers.«arxiv-2505.18317».inv_sqrt_maxAbsCoeff_add_one_le_outerRadius`,
  `Papers.«arxiv-2505.18317».counterexample_cor42_unnormalized`.

For statement notes and counterexamples, see `README.md` (`## Formalization Notes`).

All theorems in this module depend only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries

section ProductInequality

private theorem isBounded_range_of_norm_le_dp {α : Type*} [SeminormedAddGroup α]
    {f : ℕ → α} {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C) :
    Bornology.IsBounded (Set.range f) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : α)]
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact mem_closedBall_zero_iff.mpr (hC j)

private lemma inv_add_conj_inv_eq_dp (lam : ℂ) :
    lam⁻¹ + (starRingEnd ℂ lam)⁻¹ = ((2 * (lam⁻¹).re : ℝ) : ℂ) := by
  rw [← map_inv₀ (starRingEnd ℂ), Complex.add_conj]

private lemma inv_mul_conj_inv_eq_dp (lam : ℂ) :
    lam⁻¹ * (starRingEnd ℂ lam)⁻¹ = ((‖lam‖⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [← map_inv₀ (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv]

private lemma twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq_dp (p : ℕ → ℝ) (lam : ℂ) (j : ℕ) :
    ((twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j : ℝ) : ℂ) =
      oneStepSeq (oneStepSeq (fun k ↦ (p k : ℂ)) lam⁻¹) (starRingEnd ℂ lam)⁻¹ j := by
  have hmap : ((twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j : ℝ) : ℂ) =
      twoStepSeq (fun k ↦ (p k : ℂ)) ((2 * (lam⁻¹).re : ℝ) : ℂ)
        ((‖lam‖⁻¹ ^ 2 : ℝ) : ℂ) j :=
    (twoStepSeq_map Complex.ofRealHom p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j).symm
  rw [hmap, ← inv_add_conj_inv_eq_dp lam, ← inv_mul_conj_inv_eq_dp lam]
  exact (oneStepSeq_oneStepSeq_eq_twoStepSeq (fun k ↦ (p k : ℂ)) lam⁻¹
    (starRingEnd ℂ lam)⁻¹ j).symm

private lemma ne_zero_of_tsum_pow_eq_zero {p : ℕ → ℂ} (hp0 : p 0 ≠ 0) {z : ℂ}
    (hroot : ∑' j, p j * z ^ j = 0) : z ≠ 0 := by
  intro hz
  apply hp0
  simpa [hz, tsum_pow_at_zero] using hroot

private theorem prod_inv_norm_sub_one_le_div_norm_lead_aux :
    ∀ (k : ℕ) (p : ℕ → ℂ) (M : ℝ), p 0 ≠ 0 → (∀ j, ‖p j‖ ≤ M) →
      ∀ lam : Fin k → ℂ, (∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) →
        Function.Injective lam → (∀ i, ∑' j, p j * (lam i) ^ j = 0) →
        ∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ M / ‖p 0‖
  | 0, p, M, hp0, hM, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hp0_pos : 0 < ‖p 0‖ := norm_pos_iff.mpr hp0
      exact (one_le_div hp0_pos).mpr (hM 0)
  | k + 1, p, M, hp0, hM, lam, hball, hinj, hroot => by
      have hlam0_ne : lam 0 ≠ 0 := ne_zero_of_tsum_pow_eq_zero hp0 (hroot 0)
      have hlam0_lt : ‖lam 0‖ < 1 := mem_ball_zero_iff.mp (hball 0)
      have hlam0_pos : 0 < ‖lam 0‖ := norm_pos_iff.mpr hlam0_ne
      have hr0 : 1 < ‖(lam 0)⁻¹‖ := by
        rw [norm_inv]
        exact (one_lt_inv₀ hlam0_pos).mpr hlam0_lt
      have hsub_pos : 0 < ‖lam 0‖⁻¹ - 1 := sub_pos.mpr (by rwa [norm_inv] at hr0)
      let q : ℕ → ℂ := oneStepSeq p (lam 0)⁻¹
      have hq0 : q 0 ≠ 0 := by
        dsimp only [q]
        rw [oneStepSeq_zero]
        exact hp0
      have hroot0' : ∑' j, p j * (1 / (lam 0)⁻¹) ^ j = 0 := by
        simpa only [one_div, inv_inv] using hroot 0
      have hq_bound : ∀ j, ‖q j‖ ≤ M / (‖lam 0‖⁻¹ - 1) := fun j ↦ by
        have h := norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hM hr0 hroot0' j
        simpa only [norm_inv] using h
      have hq_bdd : Bornology.IsBounded (Set.range q) :=
        isBounded_range_of_norm_le_dp hq_bound
      let lam' : Fin k → ℂ := fun i ↦ lam i.succ
      have hball' : ∀ i, lam' i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ hball i.succ
      have hinj' : Function.Injective lam' := hinj.comp (Fin.succ_injective k)
      have hroot' : ∀ i, ∑' j, q j * (lam' i) ^ j = 0 := fun i ↦ by
        have hident := one_sub_mul_tsum_oneStepSeq_eq hq_bdd (mem_ball_zero_iff.mp (hball' i))
        change (1 - (lam 0)⁻¹ * lam' i) * ∑' j, q j * (lam' i) ^ j =
          ∑' j, p j * (lam' i) ^ j at hident
        rw [hroot i.succ] at hident
        have hfac : 1 - (lam 0)⁻¹ * lam' i ≠ 0 := by
          intro h0
          have hmul : (lam 0)⁻¹ * lam' i = 1 := (sub_eq_zero.mp h0).symm
          have heq : lam' i = lam 0 := by
            calc
              lam' i = lam 0 * ((lam 0)⁻¹ * lam' i) := by
                rw [← mul_assoc, mul_inv_cancel₀ hlam0_ne, one_mul]
              _ = lam 0 := by rw [hmul, mul_one]
          exact Fin.succ_ne_zero i (hinj heq)
        exact (mul_eq_zero.mp hident).resolve_left hfac
      have ih := prod_inv_norm_sub_one_le_div_norm_lead_aux k q (M / (‖lam 0‖⁻¹ - 1)) hq0
        hq_bound lam' hball' hinj' hroot'
      rw [Fin.prod_univ_succ]
      have hq0_eq : ‖q 0‖ = ‖p 0‖ := by simp only [q, oneStepSeq_zero]
      rw [hq0_eq] at ih
      calc
        (‖lam 0‖⁻¹ - 1) * ∏ i : Fin k, (‖lam i.succ‖⁻¹ - 1)
            ≤ (‖lam 0‖⁻¹ - 1) * ((M / (‖lam 0‖⁻¹ - 1)) / ‖p 0‖) :=
              mul_le_mul_of_nonneg_left ih hsub_pos.le
        _ = M / ‖p 0‖ := by
              have hp0_norm_ne : ‖p 0‖ ≠ 0 := (norm_pos_iff.mpr hp0).ne'
              field_simp [hsub_pos.ne', hp0_norm_ne]

/-- **Root product inequality (general leading term)**:
for any `k` pairwise distinct roots `lam i ∈ Metric.ball (0 : ℂ) 1` of a bounded-coefficient
power series `∑' j, p j * z ^ j = 0` with `p 0 ≠ 0` and `∀ j, ‖p j‖ ≤ M`,
`∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ M / ‖p 0‖`. -/
theorem prod_inv_norm_sub_one_le_div_norm_lead {k : ℕ} {p : ℕ → ℂ} {M : ℝ}
    (hp0 : p 0 ≠ 0) (hM : ∀ j, ‖p j‖ ≤ M) {lam : Fin k → ℂ}
    (hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective lam)
    (hroot : ∀ i, ∑' j, p j * (lam i) ^ j = 0) :
    ∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ M / ‖p 0‖ :=
  prod_inv_norm_sub_one_le_div_norm_lead_aux k p M hp0 hM lam hball hinj hroot

/-- **Root product inequality (`p 0 = 1`)**:
for any `k` pairwise distinct roots `lam i ∈ Metric.ball (0 : ℂ) 1` of a power series
`∑' j, p j * z ^ j = 0` with `p 0 = 1` and `∀ j, ‖p j‖ ≤ M`,
`∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ M`. -/
theorem prod_inv_norm_sub_one_le_sup {k : ℕ} {p : ℕ → ℂ} {M : ℝ}
    (hp0 : p 0 = 1) (hM : ∀ j, ‖p j‖ ≤ M) {lam : Fin k → ℂ}
    (hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective lam)
    (hroot : ∀ i, ∑' j, p j * (lam i) ^ j = 0) :
    ∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ M := by
  have h := prod_inv_norm_sub_one_le_div_norm_lead (hp0 ▸ one_ne_zero) hM hball hinj hroot
  simpa only [hp0, norm_one, div_one] using h

/-- **Product inequality on bounded alphabets**: for a bounded set `S : Set ℂ`, `p j ∈ S`,
`p 0 = 1`, and pairwise distinct roots `lam i ∈ Metric.ball (0 : ℂ) 1`,
`∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ maxAbsCoeff S`. -/
theorem prod_inv_norm_sub_one_le_maxAbsCoeff {S : Set ℂ} (hS : Bornology.IsBounded S)
    {k : ℕ} {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 = 1) {lam : Fin k → ℂ}
    (hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective lam)
    (hroot : ∀ i, ∑' j, p j * (lam i) ^ j = 0) :
    ∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ maxAbsCoeff S :=
  prod_inv_norm_sub_one_le_sup hp0 (fun j ↦ norm_le_maxAbsCoeff hS (hp j)) hball hinj hroot

/-- **Product inequality on bounded alphabets with nonzero leading term**: for a bounded set
`S : Set ℂ`, `p j ∈ S`, `p 0 ≠ 0`, and pairwise distinct roots `lam i ∈ Metric.ball (0 : ℂ) 1`,
`∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ maxAbsCoeff S / ‖p 0‖`. -/
theorem prod_inv_norm_sub_one_le_maxAbsCoeff_div_norm_lead {S : Set ℂ}
    (hS : Bornology.IsBounded S) {k : ℕ} {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 ≠ 0)
    {lam : Fin k → ℂ} (hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective lam) (hroot : ∀ i, ∑' j, p j * (lam i) ^ j = 0) :
    ∏ i : Fin k, (‖lam i‖⁻¹ - 1) ≤ maxAbsCoeff S / ‖p 0‖ :=
  prod_inv_norm_sub_one_le_div_norm_lead hp0 (fun j ↦ norm_le_maxAbsCoeff hS (hp j))
    hball hinj hroot

private lemma pow_lt_prod_of_lt :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {a : ℝ}, 0 ≤ a → ∀ {f : Fin n → ℝ}, (∀ i, a < f i) →
      a ^ n < ∏ i : Fin n, f i
  | 0, hn, _, _, _, _ => absurd hn (by omega)
  | 1, _, a, _, f, hlt => by
      simpa only [pow_one, Fin.prod_univ_one] using hlt 0
  | n + 2, _, a, ha, f, hlt => by
      have ih : a ^ (n + 1) < ∏ i : Fin (n + 1), f i.succ :=
        pow_lt_prod_of_lt (Nat.succ_pos n) ha (fun i ↦ hlt i.succ)
      rw [pow_succ', Fin.prod_univ_succ]
      exact mul_lt_mul'' (hlt 0) ih ha (pow_nonneg ha (n + 1))

/-- **Simultaneous root-depth obstruction**: for `1 ≤ k`, a power series with `p 0 = 1`
and `∀ j, ‖p j‖ ≤ M` cannot have `k` pairwise distinct roots in `Metric.ball (0 : ℂ) 1` all
satisfying `‖lam i‖ < (M ^ ((k : ℝ)⁻¹) + 1)⁻¹`. The guard `1 ≤ k` excludes the vacuous
`Fin 0` case. -/
theorem not_forall_norm_lt_of_tsum_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {p : ℕ → ℂ} {M : ℝ} (hp0 : p 0 = 1) (hM : ∀ j, ‖p j‖ ≤ M)
    {lam : Fin k → ℂ} (hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective lam) (hroot : ∀ i, ∑' j, p j * (lam i) ^ j = 0) :
    ¬ ∀ i : Fin k, ‖lam i‖ < (M ^ ((k : ℝ)⁻¹) + 1)⁻¹ := by
  intro hlt
  have h1M : 1 ≤ M := by simpa [hp0] using hM 0
  have hM0 : 0 ≤ M := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_pos : 0 < M ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  have hterm_lt : ∀ i : Fin k, M ^ ((k : ℝ)⁻¹) < ‖lam i‖⁻¹ - 1 := by
    intro i
    have hlam_ne : lam i ≠ 0 := ne_zero_of_tsum_pow_eq_zero (hp0 ▸ one_ne_zero) (hroot i)
    have hlam_pos : 0 < ‖lam i‖ := norm_pos_iff.mpr hlam_ne
    have hinv_gt : M ^ ((k : ℝ)⁻¹) + 1 < ‖lam i‖⁻¹ :=
      (lt_inv_comm₀ (add_pos hpow_pos zero_lt_one) hlam_pos).mpr (hlt i)
    linarith
  have hprod_lt : (M ^ ((k : ℝ)⁻¹)) ^ k < ∏ i : Fin k, (‖lam i‖⁻¹ - 1) :=
    pow_lt_prod_of_lt hk hpow_pos.le hterm_lt
  have hprod_eq : (M ^ ((k : ℝ)⁻¹)) ^ k = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, inv_mul_cancel₀ hk_ne, Real.rpow_one]
  rw [hprod_eq] at hprod_lt
  have hprod_le := prod_inv_norm_sub_one_le_sup hp0 hM hball hinj hroot
  linarith

/-- **Root-depth obstruction on bounded alphabets**: for `1 ≤ k`, a power series with coefficients
in a bounded set `S : Set ℂ` and `p 0 = 1` cannot have `k` pairwise distinct roots in
`Metric.ball (0 : ℂ) 1` all satisfying `‖lam i‖ < (maxAbsCoeff S ^ ((k : ℝ)⁻¹) + 1)⁻¹`. -/
theorem not_forall_norm_lt_maxAbsCoeff_of_tsum_eq_zero {S : Set ℂ} (hS : Bornology.IsBounded S)
    {k : ℕ} (hk : 1 ≤ k) {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 = 1)
    {lam : Fin k → ℂ} (hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective lam) (hroot : ∀ i, ∑' j, p j * (lam i) ^ j = 0) :
    ¬ ∀ i : Fin k, ‖lam i‖ < (maxAbsCoeff S ^ ((k : ℝ)⁻¹) + 1)⁻¹ :=
  not_forall_norm_lt_of_tsum_eq_zero hk hp0 (fun j ↦ norm_le_maxAbsCoeff hS (hp j))
    hball hinj hroot

/-- **Counterexample showing distinctness cannot be omitted in the root product inequality**: for
`S = {-3, 0, 1}`, the polynomial `P(z) = 1 - 3z` has simple root `1/3`, which repeated twice as
`lam = ![1/3, 1/3]` gives `(3 - 1)(3 - 1) = 4 > 3 = maxAbsCoeff S`. -/
theorem counterexample_thm41_repeated_root :
    let S : Set ℂ := {-3, 0, 1}
    let p : ℕ → ℂ := fun j ↦ if j = 0 then 1 else if j = 1 then -3 else 0
    let lam : Fin 2 → ℂ := ![1 / 3, 1 / 3]
    S.Finite ∧ S.Nonempty ∧ (∀ j, p j ∈ S) ∧ p 0 = 1 ∧ maxAbsCoeff S = 3 ∧
      (∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) ∧ (∀ i, ∑' j, p j * (lam i) ^ j = 0) ∧
      maxAbsCoeff S < ∏ i : Fin 2, (‖lam i‖⁻¹ - 1) := by
  let S : Set ℂ := {-3, 0, 1}
  let p : ℕ → ℂ := fun j ↦ if j = 0 then 1 else if j = 1 then -3 else 0
  let lam : Fin 2 → ℂ := ![1 / 3, 1 / 3]
  have hfin : S.Finite := ((Set.finite_singleton (1 : ℂ)).insert 0).insert (-3)
  have hne : S.Nonempty := ⟨1, by simp [S]⟩
  have hp : ∀ j, p j ∈ S := fun j ↦ by
    rcases j with _ | _ | j <;> simp [p, S]
  have hp0 : p 0 = 1 := rfl
  have hmax : maxAbsCoeff S = 3 := by
    apply le_antisymm
    · refine (maxAbsCoeff_le_iff hfin.isBounded (by norm_num)).mpr fun s hs ↦ ?_
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num
    · simpa using norm_le_maxAbsCoeff_of_finite hfin (show (-3 : ℂ) ∈ S by simp [S])
  have hnorm_third : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have hball : ∀ i : Fin 2, lam i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    fin_cases i <;> simp [lam] <;> norm_num
  have hroot : ∀ i : Fin 2, ∑' j, p j * (lam i) ^ j = 0 := by
    have hsum_single : ∑' j : ℕ, p j * ((1 / 3 : ℂ) ^ j) = 0 := by
      have hvanish : ∀ j : ℕ, j ∉ Finset.range 2 → p j * (1 / 3 : ℂ) ^ j = 0 := by
        intro j hj
        have hj2 : 2 ≤ j := by
          simp only [Finset.mem_range, not_lt] at hj
          exact hj
        rcases Nat.exists_eq_add_of_le' hj2 with ⟨m, rfl⟩
        simp [p]
      rw [tsum_eq_sum hvanish]
      simp [Finset.sum_range_succ, p]
    intro i
    fin_cases i <;> simpa [lam] using hsum_single
  have hprod : maxAbsCoeff S < ∏ i : Fin 2, (‖lam i‖⁻¹ - 1) := by
    rw [hmax, Fin.prod_univ_two]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm_third]
    norm_num
  exact ⟨hfin, hne, hp, hp0, hmax, hball, hroot, hprod⟩

end ProductInequality

section TwoStepDoubleRootBridge

/-- **2-step conjugate/double-root bridge**: if `p : ℕ → ℝ` has `∀ j, |p j| ≤ M`, `p 0 ≠ 0`,
`lam ∈ Metric.ball (0 : ℂ) 1` is a root of `P(z) = ∑' j, (p j : ℂ) * z ^ j`, and either
`lam.im ≠ 0` or `deriv P lam = 0`, then `starRingEnd ℂ lam` is a root of the 1-step quotient
series `Q₁(z) = ∑' j, oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ j * z ^ j`. -/
theorem twoStep_conj_root_of_im_or_deriv {p : ℕ → ℝ} {M : ℝ} (hM : ∀ j, |p j| ≤ M)
    (hp0 : p 0 ≠ 0) {lam : ℂ} (hball : lam ∈ Metric.ball (0 : ℂ) 1)
    (hroot : ∑' j, (p j : ℂ) * lam ^ j = 0)
    (hcond : lam.im ≠ 0 ∨ deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam = 0) :
    ∑' j, oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ j * (starRingEnd ℂ lam) ^ j = 0 := by
  have hp0_c : ((p 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
  have hlam_ne : lam ≠ 0 := ne_zero_of_tsum_pow_eq_zero hp0_c hroot
  have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hball
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hr : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ hlam_pos).mpr hlam_lt
  have hM_c : ∀ j, ‖(p j : ℂ)‖ ≤ M := fun j ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM j
  have hroot' : ∑' j, (p j : ℂ) * (1 / lam⁻¹) ^ j = 0 := by
    simpa only [one_div, inv_inv] using hroot
  let q₁ : ℕ → ℂ := oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹
  have hq₁_le : ∀ j, ‖q₁ j‖ ≤ M / (‖lam‖⁻¹ - 1) := fun j ↦ by
    simpa only [norm_inv] using norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hM_c hr hroot' j
  have hq₁_bdd : Bornology.IsBounded (Set.range q₁) :=
    isBounded_range_of_norm_le_dp hq₁_le
  by_cases him : lam.im ≠ 0
  · have hconj_root : ∑' j, (p j : ℂ) * (starRingEnd ℂ lam) ^ j = 0 := by
      rw [tsum_ofReal_mul_conj p lam, hroot, map_zero]
    have hident := one_sub_mul_tsum_oneStepSeq_eq hq₁_bdd (z := starRingEnd ℂ lam)
      (by simpa only [Complex.norm_conj] using hlam_lt)
    change (1 - lam⁻¹ * starRingEnd ℂ lam) * ∑' j, q₁ j * (starRingEnd ℂ lam) ^ j =
      ∑' j, (p j : ℂ) * (starRingEnd ℂ lam) ^ j at hident
    rw [hconj_root] at hident
    have hfac : 1 - lam⁻¹ * starRingEnd ℂ lam ≠ 0 := by
      intro h0
      have hmul : lam⁻¹ * starRingEnd ℂ lam = 1 := (sub_eq_zero.mp h0).symm
      have hconj_eq : starRingEnd ℂ lam = lam := by
        calc
          starRingEnd ℂ lam = lam * (lam⁻¹ * starRingEnd ℂ lam) := by
            rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
          _ = lam := by rw [hmul, mul_one]
      exact him (Complex.conj_eq_iff_im.mp hconj_eq)
    exact (mul_eq_zero.mp hident).resolve_left hfac
  · have him0 : lam.im = 0 := not_not.mp him
    have hderiv : deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam = 0 :=
      hcond.resolve_left (not_not.mpr him0)
    have hconj_eq : starRingEnd ℂ lam = lam := Complex.conj_eq_iff_im.mpr him0
    rw [hconj_eq]
    let Q₁ : ℂ → ℂ := fun z ↦ ∑' j, q₁ j * z ^ j
    have hQ₁_diffOn : DifferentiableOn ℂ Q₁ (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_tsum_pow_of_norm_le hq₁_le
    have hQ₁_diffAt : DifferentiableAt ℂ Q₁ lam :=
      hQ₁_diffOn.differentiableAt (isOpen_ball.mem_nhds hball)
    have hlin_deriv : HasDerivAt (fun z : ℂ ↦ 1 - lam⁻¹ * z) (-lam⁻¹) lam := by
      have h1 := hasDerivAt_const lam (1 : ℂ)
      have h2 := (hasDerivAt_const lam lam⁻¹).mul (hasDerivAt_id' lam)
      simpa only [Pi.mul_apply, zero_sub, zero_mul, mul_one, add_zero, zero_add] using
        h1.fun_sub h2
    have hprod_deriv : HasDerivAt (fun z : ℂ ↦ (1 - lam⁻¹ * z) * Q₁ z)
        ((-lam⁻¹) * Q₁ lam + (1 - lam⁻¹ * lam) * deriv Q₁ lam) lam :=
      hlin_deriv.mul hQ₁_diffAt.hasDerivAt
    have heq_nhds : (fun z : ℂ ↦ (1 - lam⁻¹ * z) * Q₁ z) =ᶠ[𝓝 lam]
        (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) := by
      filter_upwards [isOpen_ball.mem_nhds hball] with z hz
      exact one_sub_mul_tsum_oneStepSeq_eq hq₁_bdd (mem_ball_zero_iff.mp hz)
    have hP_deriv : HasDerivAt (fun z ↦ ∑' j, (p j : ℂ) * z ^ j)
        ((-lam⁻¹) * Q₁ lam + (1 - lam⁻¹ * lam) * deriv Q₁ lam) lam :=
      hprod_deriv.congr_of_eventuallyEq heq_nhds.symm
    have hderiv_eq : deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam = -lam⁻¹ * Q₁ lam := by
      rw [hP_deriv.deriv, inv_mul_cancel₀ hlam_ne, sub_self, zero_mul, add_zero]
    rw [hderiv] at hderiv_eq
    have hneg_inv : -lam⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hlam_ne)
    exact (mul_eq_zero.mp hderiv_eq.symm).resolve_left hneg_inv

/-- **Uniform 2-step bound for conjugate or double roots**: under the hypotheses of
`twoStep_conj_root_of_im_or_deriv`,
`|twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ M / (‖lam‖⁻¹ - 1) ^ 2` for all `j`. -/
theorem abs_twoStepSeq_le_div_of_tsum_eq_zero_of_im_or_deriv {p : ℕ → ℝ} {M : ℝ}
    (hM : ∀ j, |p j| ≤ M) (hp0 : p 0 ≠ 0) {lam : ℂ} (hball : lam ∈ Metric.ball (0 : ℂ) 1)
    (hroot : ∑' j, (p j : ℂ) * lam ^ j = 0)
    (hcond : lam.im ≠ 0 ∨ deriv (fun z ↦ ∑' j, (p j : ℂ) * z ^ j) lam = 0) (j : ℕ) :
    |twoStepSeq p (2 * (lam⁻¹).re) (‖lam‖⁻¹ ^ 2) j| ≤ M / (‖lam‖⁻¹ - 1) ^ 2 := by
  have hp0_c : ((p 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
  have hlam_ne : lam ≠ 0 := ne_zero_of_tsum_pow_eq_zero hp0_c hroot
  have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hball
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hr1 : 1 < ‖lam⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ hlam_pos).mpr hlam_lt
  have hr2 : 1 < ‖(starRingEnd ℂ lam)⁻¹‖ := by
    simpa only [norm_inv, Complex.norm_conj] using hr1
  have hM_c : ∀ k, ‖(p k : ℂ)‖ ≤ M := fun k ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM k
  have hroot' : ∑' k, (p k : ℂ) * (1 / lam⁻¹) ^ k = 0 := by
    simpa only [one_div, inv_inv] using hroot
  have hq₁_le : ∀ k, ‖oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k‖ ≤ M / (‖lam‖⁻¹ - 1) :=
    fun k ↦ by simpa only [norm_inv] using
      norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hM_c hr1 hroot' k
  have hq₁_root : ∑' k, oneStepSeq (fun m ↦ (p m : ℂ)) lam⁻¹ k *
      (1 / (starRingEnd ℂ lam)⁻¹) ^ k = 0 := by
    simpa only [one_div, inv_inv] using twoStep_conj_root_of_im_or_deriv hM hp0 hball hroot hcond
  have hq₂_le := norm_oneStepSeq_le_div_of_tsum_inv_eq_zero hq₁_le hr2 hq₁_root j
  have hnorm2 : ‖(starRingEnd ℂ lam)⁻¹‖ = ‖lam‖⁻¹ := by
    rw [norm_inv, Complex.norm_conj]
  rw [hnorm2, div_div, ← sq, ← twoStepSeq_ofReal_eq_oneStepSeq_oneStepSeq_dp,
    Complex.norm_real, Real.norm_eq_abs] at hq₂_le
  exact hq₂_le

end TwoStepDoubleRootBridge

section Corollary42

/-- **Non-real root lower bound (general finite real alphabets)**: every non-real root
`z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` satisfies
`(Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ ≤ ‖z‖`. -/
theorem inv_sqrt_coeffRatioMax_add_one_le_norm_of_mem_sigmaSet_sdiff_real {S : Set ℝ}
    (hfin : S.Finite) {z : ℂ}
    (hz : z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal) :
    (Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ ≤ ‖z‖ := by
  have hz_sigma : z ∈ sigmaSet (Complex.ofReal '' S) := hz.1
  have hz_nreal : z ∉ Set.range Complex.ofReal := hz.2
  have him : z.im ≠ 0 := by
    intro him0
    apply hz_nreal
    exact ⟨z.re, Complex.ext rfl him0.symm⟩
  have hzne : z ≠ 0 := by
    intro h0
    apply him
    simp [h0]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  rcases (mem_sigmaSet_image_ofReal_iff hfin.isBounded).mp hz_sigma with
    ⟨hz_lt, p, hp, hp0, hroot⟩
  have hconj_root : ∑' j, (p j : ℂ) * (starRingEnd ℂ z) ^ j = 0 := by
    rw [tsum_ofReal_mul_conj p z, hroot, map_zero]
  let q : ℕ → ℂ := fun j ↦ ((p j / p 0 : ℝ) : ℂ)
  have hq0 : q 0 = 1 := by simp [q, hp0]
  have hfin_c : (Complex.ofReal '' S).Finite := hfin.image _
  have hqM : ∀ j, ‖q j‖ ≤ coeffRatioMax (Complex.ofReal '' S) := fun j ↦ by
    have hnorm : ‖q j‖ = ‖(p j : ℂ)‖ / ‖(p 0 : ℂ)‖ := by
      simp [q, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact div_norm_le_coeffRatioMax hfin_c ⟨p j, hp j, rfl⟩ ⟨p 0, hp 0, rfl⟩
      (Complex.ofReal_ne_zero.mpr hp0)
  have hsum_p : Summable (fun j ↦ (p j : ℂ) * z ^ j) :=
    summable_ofReal_powerSeries_of_isBounded hfin.isBounded hp hz_lt
  have hsum_pc : Summable (fun j ↦ (p j : ℂ) * (starRingEnd ℂ z) ^ j) :=
    summable_ofReal_powerSeries_of_isBounded hfin.isBounded hp
      (by simpa only [Complex.norm_conj] using hz_lt)
  have hq_root : ∑' j, q j * z ^ j = 0 := by
    have hcongr : (fun j ↦ q j * z ^ j) = fun j ↦ (p 0 : ℂ)⁻¹ * ((p j : ℂ) * z ^ j) := by
      ext j
      simp [q, div_eq_mul_inv]
      ring
    rw [hcongr, tsum_mul_left, hroot, mul_zero]
  have hq_conj_root : ∑' j, q j * (starRingEnd ℂ z) ^ j = 0 := by
    have hcongr : (fun j ↦ q j * (starRingEnd ℂ z) ^ j) =
        fun j ↦ (p 0 : ℂ)⁻¹ * ((p j : ℂ) * (starRingEnd ℂ z) ^ j) := by
      ext j
      simp [q, div_eq_mul_inv]
      ring
    rw [hcongr, tsum_mul_left, hconj_root, mul_zero]
  let lam : Fin 2 → ℂ := ![z, starRingEnd ℂ z]
  have hball : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    fin_cases i
    · exact mem_ball_zero_iff.mpr hz_lt
    · simpa [lam, mem_ball_zero_iff, Complex.norm_conj] using hz_lt
  have hconj_ne : z ≠ starRingEnd ℂ z := by
    intro h
    exact him (Complex.conj_eq_iff_im.mp h.symm)
  have hinj : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hroots : ∀ i, ∑' j, q j * (lam i) ^ j = 0 := fun i ↦ by
    fin_cases i
    · exact hq_root
    · exact hq_conj_root
  have hprod := prod_inv_norm_sub_one_le_sup hq0 hqM hball hinj hroots
  rw [Fin.prod_univ_two] at hprod
  simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_conj, ← sq] at hprod
  have hinv_gt : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz_pos).mpr hz_lt
  have hsub_nonneg : 0 ≤ ‖z‖⁻¹ - 1 := sub_nonneg.mpr hinv_gt.le
  have hsqrt_le : ‖z‖⁻¹ - 1 ≤ Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) :=
    (Real.le_sqrt_of_sq_le hprod).trans_eq' (rfl)
  have hadd_le : ‖z‖⁻¹ ≤ Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1 := by linarith
  have hpos_rhs : 0 < Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1 := by
    linarith [Real.sqrt_nonneg (coeffRatioMax (Complex.ofReal '' S))]
  calc
    (Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ ≤ (‖z‖⁻¹)⁻¹ :=
      inv_anti₀ (by linarith) hadd_le
    _ = ‖z‖ := inv_inv ‖z‖

/-- **Outer radius lower bound (general finite real alphabets)**: if `S` is finite and
`sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` is nonempty, then
`(Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ ≤ outerRadius S`. -/
theorem inv_sqrt_coeffRatioMax_add_one_le_outerRadius {S : Set ℝ} (hfin : S.Finite)
    (hne_nr : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    (Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ ≤ outerRadius S := by
  have hpos : 0 < (Real.sqrt (coeffRatioMax (Complex.ofReal '' S)) + 1)⁻¹ := by
    have hs := Real.sqrt_nonneg (coeffRatioMax (Complex.ofReal '' S))
    positivity
  refine le_outerRadius_of_subset_annulus_of_nonempty hne_nr hpos fun z hz ↦ ?_
  exact ⟨inv_sqrt_coeffRatioMax_add_one_le_norm_of_mem_sigmaSet_sdiff_real hfin hz,
    mem_ball_zero_iff.mp (sigmaSet_subset_ball _ hz.1)⟩

/-- **Non-real root lower bound (normalized real alphabets)**: for `IsNormalizedCoeffSet S`,
every `z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` satisfies
`(Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ ‖z‖`. -/
theorem inv_sqrt_maxAbsCoeff_add_one_le_norm_of_mem_sigmaSet_sdiff_real {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) {z : ℂ}
    (hz : z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal) :
    (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ ‖z‖ := by
  have h := inv_sqrt_coeffRatioMax_add_one_le_norm_of_mem_sigmaSet_sdiff_real hS.finite hz
  rwa [coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet hS] at h

/-- **Outer radius lower bound (normalized real alphabets with non-real roots)**:
`(Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ outerRadius S`. -/
theorem inv_sqrt_maxAbsCoeff_add_one_le_outerRadius_of_nonempty {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S)
    (hne_nr : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ outerRadius S := by
  have h := inv_sqrt_coeffRatioMax_add_one_le_outerRadius hS.finite hne_nr
  rwa [coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet hS] at h

/-- **Outer radius lower bound (normalized symmetric real alphabets)**:
`(Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ outerRadius S`. -/
theorem inv_sqrt_maxAbsCoeff_add_one_le_outerRadius {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ ≤ outerRadius S :=
  inv_sqrt_maxAbsCoeff_add_one_le_outerRadius_of_nonempty hS
    (nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric hS hsym)

/-- **Counterexample showing normalization cannot be omitted in the `(√M + 1)⁻¹` outer-radius
bound**:
`S = {-1 / 100, 1 / 100}` is finite, nonempty, symmetric, and has `maxAbsCoeff S = 1 / 100`, yet
`(1 + Complex.I) / 2 ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` and
`outerRadius S < (Real.sqrt (maxAbsCoeff S) + 1)⁻¹`. -/
theorem counterexample_cor42_unnormalized :
    let S : Set ℝ := {-1 / 100, 1 / 100}
    S.Finite ∧ S.Nonempty ∧ IsSymmetricCoeffSet S ∧ maxAbsCoeff S = 1 / 100 ∧
      (1 + Complex.I) / 2 ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ∧
      outerRadius S < (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ := by
  let S : Set ℝ := {-1 / 100, 1 / 100}
  have hfin : S.Finite := (Set.finite_singleton (1 / 100 : ℝ)).insert (-1 / 100)
  have hne : S.Nonempty := ⟨1 / 100, by simp [S]⟩
  have hsym : IsSymmetricCoeffSet S := by
    rw [isSymmetricCoeffSet_iff]
    intro x
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hmax : maxAbsCoeff S = 1 / 100 := by
    apply le_antisymm
    · refine (maxAbsCoeff_le_iff hfin.isBounded (by norm_num)).mpr fun s hs ↦ ?_
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> norm_num
    · simpa [Real.norm_eq_abs] using
        norm_le_maxAbsCoeff_of_finite hfin (show (1 / 100 : ℝ) ∈ S by simp [S])
  let T : Set ℝ := {-1, 1}
  have hT_norm : IsNormalizedCoeffSet T := by
    refine ⟨(Set.finite_singleton (1 : ℝ)).insert (-1), ⟨1, by simp [T]⟩, by simp [T], ?_⟩
    rintro s hs hs0
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> norm_num
  have hT_sym : IsSymmetricCoeffSet T := by
    rw [isSymmetricCoeffSet_iff]
    intro x
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hw_T := half_one_add_I_mem_unitSigmaSet_sdiff_real hT_norm hT_sym
  have hS_eq : S = ((1 / 100 : ℝ) * ·) '' T := by
    ext x
    simp only [S, T, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨-1, Or.inl rfl, by norm_num⟩
      · exact ⟨1, Or.inr rfl, by norm_num⟩
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; norm_num
      · right; norm_num
  have hw_S :
      (1 + Complex.I) / 2 ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal := by
    refine ⟨?_, hw_T.2⟩
    rw [hS_eq, sigmaSet_image_ofReal_image_mul_eq T (by norm_num)]
    exact unitSigmaSet_subset_sigmaSet _ hw_T.1
  have houter_lt : outerRadius S < (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ := by
    have hle : outerRadius S ≤ ‖(1 + Complex.I) / 2‖ := outerRadius_le_norm_of_mem_sdiff hw_S
    have hnorm_sq : ‖(1 + Complex.I) / 2‖ ^ 2 = 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.div_ofNat]
      norm_num
    have hrhs : (Real.sqrt (maxAbsCoeff S) + 1)⁻¹ = 10 / 11 := by
      rw [hmax]
      have hsq : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num
      rw [hsq]
      norm_num
    rw [hrhs]
    have hsq_lt : ‖(1 + Complex.I) / 2‖ ^ 2 < (10 / 11 : ℝ) ^ 2 := by
      rw [hnorm_sq]
      norm_num
    have hlt_norm : ‖(1 + Complex.I) / 2‖ < 10 / 11 := by
      nlinarith [norm_nonneg ((1 + Complex.I) / 2)]
    exact hle.trans_lt hlt_norm
  exact ⟨hfin, hne, hsym, hmax, hw_S, houter_lt⟩

end Corollary42

end Papers.arxiv_2505_18317
