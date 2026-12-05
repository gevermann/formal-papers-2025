module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2501_01152.MotzkinEvenKernel

import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination

/-!
# Small Kernel Roots, Generalized Binomial Formula, and Table Values for Even $k$-Motzkin Paths

Formalizes the small kernel roots $y_1, y_2$, the product identity $F_0(Z^2) = -y_1(Z) y_2(Z)$,
the generalized-binomial convolution formula for $|\mathcal{M}_n^{(k)}|$, and all 40 table values
($k \in \{2, 4, 6, 8, 10\}$, $0 \le n \le 7$) in Subsection `\label{even}` of Jun Yan's *Lattice
paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2501_01152.evenMotzkinKernelPhiRat`,
  `Papers.arxiv_2501_01152.evenMotzkinRoot1Rat`,
  `Papers.arxiv_2501_01152.evenMotzkinRoot1`,
  `Papers.arxiv_2501_01152.evenMotzkinRoot2`,
  `Papers.arxiv_2501_01152.evenMotzkinF0Series_subst_sq_eq`: kernel square-root series
  $\varphi_k$, small roots $y_1, y_2$, and $F_0(Z^2) = -y_1(Z) y_2(Z)$.
- `Papers.arxiv_2501_01152.muEvenMotzkinRat`,
  `Papers.arxiv_2501_01152.muEvenMotzkin`,
  `Papers.arxiv_2501_01152.coeff_evenMotzkinRoot1_eq_zero_of_not_dvd`,
  `Papers.arxiv_2501_01152.coeff_evenMotzkinRoot1_succ_mul`: generalized-binomial coefficient
  $\mu_n$ and Lagrange coefficient extraction for $y_1$.
- `Papers.arxiv_2501_01152.evenMotzkin_card_eq`,
  `Papers.arxiv_2501_01152.evenMotzkin_table_values`: explicit alternating convolution formula
  for $|\mathcal{M}_n^{(k)}|$ when $k$ is even and verification of all 40 table entries.

## Source correspondence

- `main.tex`, Subsection `\label{even}`, table (lines 510–520) and
  main theorem and proof from `\label{eq:dagger}` onward (lines 524–567).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped Polynomial PowerSeries

section KernelRootsAndFormula

/-- Rational kernel series
$\varphi_k(y) = \sqrt{1 + y^{k+1} + y^{2k+2}} \in \mathbb{Q}\llbracket y \rrbracket$. -/
noncomputable def evenMotzkinKernelPhiRat (k : ℕ+) : ℚ⟦X⟧ :=
  PowerSeries.posSqrt (1 + PowerSeries.X ^ ((k : ℕ) + 1) + PowerSeries.X ^ (2 * (k : ℕ) + 2))

/-- Explicit unfolding of `evenMotzkinKernelPhiRat`. -/
theorem evenMotzkinKernelPhiRat_def (k : ℕ+) :
    evenMotzkinKernelPhiRat k =
      PowerSeries.posSqrt
        (1 + PowerSeries.X ^ ((k : ℕ) + 1) + PowerSeries.X ^ (2 * (k : ℕ) + 2)) := by rfl

/-- Unit constant-coefficient witness for `evenMotzkinKernelPhiRat k`. -/
theorem isUnit_constantCoeff_evenMotzkinKernelPhiRat (k : ℕ+) :
    IsUnit (PowerSeries.constantCoeff (evenMotzkinKernelPhiRat k)) := by
  rw [evenMotzkinKernelPhiRat_def, PowerSeries.constantCoeff_posSqrt]; exact isUnit_one

/-- Rational Lagrange implicit series $y_1^{\mathbb{Q}}(Z)$ solving
$y_1^{\mathbb{Q}} = Z \varphi_k(y_1^{\mathbb{Q}})$. -/
noncomputable def evenMotzkinRoot1Rat (k : ℕ+) : ℚ⟦X⟧ :=
  PowerSeries.lagrangeSeries (evenMotzkinKernelPhiRat k)
    (isUnit_constantCoeff_evenMotzkinKernelPhiRat k)

/-- Explicit unfolding of `evenMotzkinRoot1Rat`. -/
theorem evenMotzkinRoot1Rat_def (k : ℕ+) :
    evenMotzkinRoot1Rat k =
      PowerSeries.lagrangeSeries (evenMotzkinKernelPhiRat k)
        (isUnit_constantCoeff_evenMotzkinKernelPhiRat k) := by rfl

/-- First small kernel root $y_1(Z) \in \mathbb{C}\llbracket Z \rrbracket$. -/
noncomputable def evenMotzkinRoot1 (k : ℕ+) : ℂ⟦X⟧ :=
  (evenMotzkinRoot1Rat k).map (algebraMap ℚ ℂ)

/-- Explicit unfolding of `evenMotzkinRoot1`. -/
theorem evenMotzkinRoot1_def (k : ℕ+) :
    evenMotzkinRoot1 k = (evenMotzkinRoot1Rat k).map (algebraMap ℚ ℂ) := by rfl

/-- Second small kernel root $y_2(Z) = y_1(-Z) \in \mathbb{C}\llbracket Z \rrbracket$. -/
noncomputable def evenMotzkinRoot2 (k : ℕ+) : ℂ⟦X⟧ :=
  PowerSeries.rescale (-1 : ℂ) (evenMotzkinRoot1 k)

/-- Explicit unfolding of `evenMotzkinRoot2`. -/
theorem evenMotzkinRoot2_def (k : ℕ+) :
    evenMotzkinRoot2 k = PowerSeries.rescale (-1 : ℂ) (evenMotzkinRoot1 k) := by rfl

private lemma evenMotzkinRoot1Rat_sq (k : ℕ+) :
    evenMotzkinRoot1Rat k ^ 2 =
      PowerSeries.X ^ 2 * (1 + evenMotzkinRoot1Rat k ^ ((k : ℕ) + 1) +
        evenMotzkinRoot1Rat k ^ (2 * (k : ℕ) + 2)) := by
  have hphi := isUnit_constantCoeff_evenMotzkinKernelPhiRat k
  have hsub : PowerSeries.HasSubst (evenMotzkinRoot1Rat k) := by
    rw [evenMotzkinRoot1Rat_def]; exact PowerSeries.hasSubst_lagrangeSeries _ hphi
  have hL : evenMotzkinRoot1Rat k =
      PowerSeries.X * (evenMotzkinKernelPhiRat k).subst (evenMotzkinRoot1Rat k) := by
    rw [evenMotzkinRoot1Rat_def]; exact PowerSeries.lagrangeSeries_eq_X_mul_subst _ hphi
  have hsub_sq : ((evenMotzkinKernelPhiRat k).subst (evenMotzkinRoot1Rat k)) ^ 2 =
      1 + evenMotzkinRoot1Rat k ^ ((k : ℕ) + 1) +
        evenMotzkinRoot1Rat k ^ (2 * (k : ℕ) + 2) := by
    rw [← PowerSeries.subst_pow hsub, evenMotzkinKernelPhiRat_def,
      PowerSeries.posSqrt_sq (by simp), ← PowerSeries.coe_substAlgHom hsub, map_add, map_add,
      map_one, map_pow, map_pow, PowerSeries.substAlgHom_X]
  calc evenMotzkinRoot1Rat k ^ 2
      = (PowerSeries.X * (evenMotzkinKernelPhiRat k).subst (evenMotzkinRoot1Rat k)) ^ 2 := by
        nth_rw 1 [hL]
    _ = PowerSeries.X ^ 2 * ((evenMotzkinKernelPhiRat k).subst (evenMotzkinRoot1Rat k)) ^ 2 := by
        ring
    _ = _ := by rw [hsub_sq]

private lemma evenMotzkinRoot1_sq (k : ℕ+) :
    evenMotzkinRoot1 k ^ 2 =
      PowerSeries.X ^ 2 * (1 + evenMotzkinRoot1 k ^ ((k : ℕ) + 1) +
        evenMotzkinRoot1 k ^ (2 * (k : ℕ) + 2)) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (evenMotzkinRoot1Rat_sq k)
  simpa [evenMotzkinRoot1_def, map_pow, map_mul, map_add, map_one, PowerSeries.map_X] using h

private lemma evenMotzkinRoot2_sq (k : ℕ+) :
    evenMotzkinRoot2 k ^ 2 =
      PowerSeries.X ^ 2 * (1 + evenMotzkinRoot2 k ^ ((k : ℕ) + 1) +
        evenMotzkinRoot2 k ^ (2 * (k : ℕ) + 2)) := by
  have h := congrArg (PowerSeries.rescale (-1 : ℂ)) (evenMotzkinRoot1_sq k)
  have hX2 : PowerSeries.rescale (-1 : ℂ) (PowerSeries.X ^ 2 : ℂ⟦X⟧) = PowerSeries.X ^ 2 := by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst hn; norm_num
    · rw [mul_zero]
  simpa [evenMotzkinRoot2_def, map_pow, map_mul, map_add, map_one, hX2] using h

/-- Kernel identity for $F_0(Z^2)$: $F_0(Z^2) = -y_1(Z) y_2(Z)$. -/
theorem evenMotzkinF0Series_subst_sq_eq (k : ℕ+) :
    (evenMotzkinF0Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) =
      -(evenMotzkinRoot1 k * evenMotzkinRoot2 k) := by
  have eval_eq (y₀ : ℂ⟦X⟧)
      (hy₀ : y₀ ^ 2 = PowerSeries.X ^ 2 * (1 + y₀ ^ ((k : ℕ) + 1) + y₀ ^ (2 * (k : ℕ) + 2))) :
      (evenMotzkinF0Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) +
          y₀ * (evenMotzkinF1Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) =
        y₀ ^ 2 := by
    have h := congrArg (evalPolySeries y₀) (evenMotzkin_functional_eq_subst_sq k)
    simp only [map_mul, map_sub, map_add, map_one, map_pow, evalPolySeries_C, evalPolySeries_X,
      evalPolySeries_map_C, Polynomial.eval₂_X] at h
    rw [hy₀, sub_self, zero_mul, ← hy₀, eq_comm, sub_sub, sub_eq_zero] at h; exact h.symm
  have h1 := eval_eq (evenMotzkinRoot1 k) (evenMotzkinRoot1_sq k)
  have h2 := eval_eq (evenMotzkinRoot2 k) (evenMotzkinRoot2_sq k)
  have hdiff : (evenMotzkinRoot1 k - evenMotzkinRoot2 k) *
      (evenMotzkinF1Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) =
      (evenMotzkinRoot1 k - evenMotzkinRoot2 k) * (evenMotzkinRoot1 k + evenMotzkinRoot2 k) := by
    linear_combination h1 - h2
  have hne : evenMotzkinRoot1 k - evenMotzkinRoot2 k ≠ 0 := by
    intro h0; have hc := congrArg (PowerSeries.coeff 1) h0
    have hc1 : PowerSeries.coeff 1 (evenMotzkinRoot1 k) = 1 := by
      rw [evenMotzkinRoot1_def, PowerSeries.coeff_map, evenMotzkinRoot1Rat_def,
        PowerSeries.coeff_one_lagrangeSeries, evenMotzkinKernelPhiRat_def,
        PowerSeries.constantCoeff_posSqrt, map_one]
    have hc2 : PowerSeries.coeff 1 (evenMotzkinRoot2 k) = -1 := by
      rw [evenMotzkinRoot2_def, PowerSeries.coeff_rescale, hc1]; norm_num
    rw [map_sub, hc1, hc2, map_zero] at hc; norm_num at hc
  have hF1 : (evenMotzkinF1Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) =
      evenMotzkinRoot1 k + evenMotzkinRoot2 k := mul_left_cancel₀ hne hdiff
  rw [hF1] at h1; linear_combination h1

/-- Rational generalized-binomial coefficient $\mu_n$ in the even $k$-Motzkin theorem. -/
noncomputable def muEvenMotzkinRat (k : ℕ+) (n : ℕ) : ℚ :=
  (((k : ℕ) + 1) * n + 1 : ℚ)⁻¹ *
    ∑ i ∈ Finset.range (n / 2 + 1),
      Ring.choose ((((k : ℕ) + 1) * n + 1 : ℚ) / 2) (n - i) * ((Nat.choose (n - i) i : ℕ) : ℚ)

/-- Explicit unfolding of `muEvenMotzkinRat`. -/
theorem muEvenMotzkinRat_def (k : ℕ+) (n : ℕ) :
    muEvenMotzkinRat k n =
      (((k : ℕ) + 1) * n + 1 : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (n / 2 + 1),
          Ring.choose ((((k : ℕ) + 1) * n + 1 : ℚ) / 2) (n - i) *
            ((Nat.choose (n - i) i : ℕ) : ℚ) := by rfl

/-- Complex generalized-binomial coefficient $\mu_n$ in the even $k$-Motzkin theorem. -/
noncomputable def muEvenMotzkin (k : ℕ+) (n : ℕ) : ℂ :=
  (((k : ℕ) + 1) * n + 1 : ℂ)⁻¹ *
    ∑ i ∈ Finset.range (n / 2 + 1),
      Ring.choose ((((k : ℕ) + 1) * n + 1 : ℂ) / 2) (n - i) * ((Nat.choose (n - i) i : ℕ) : ℂ)

/-- Explicit unfolding of `muEvenMotzkin`. -/
theorem muEvenMotzkin_def (k : ℕ+) (n : ℕ) :
    muEvenMotzkin k n =
      (((k : ℕ) + 1) * n + 1 : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n / 2 + 1),
          Ring.choose ((((k : ℕ) + 1) * n + 1 : ℂ) / 2) (n - i) *
            ((Nat.choose (n - i) i : ℕ) : ℂ) := by rfl

/-- Compatibility of `muEvenMotzkinRat` and `muEvenMotzkin` along `ℚ →+* ℂ`. -/
theorem algebraMap_muEvenMotzkinRat (k : ℕ+) (n : ℕ) :
    algebraMap ℚ ℂ (muEvenMotzkinRat k n) = muEvenMotzkin k n := by
  rw [muEvenMotzkinRat_def, muEvenMotzkin_def, map_mul, map_inv₀, map_sum]
  congr 1; · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_mul, Ring.map_choose]; simp

private lemma posSqrt_one_add_X_pow_eq_binomialSeries (m : ℕ) :
    (PowerSeries.posSqrt (1 + PowerSeries.X : ℚ⟦X⟧)) ^ m =
      PowerSeries.binomialSeries ℚ ((m : ℚ) / 2) := by
  refine PowerSeries.eq_of_sq_eq_of_constantCoeff (f := (1 + PowerSeries.X : ℚ⟦X⟧) ^ m)
    (by simp) (by simp) ?_ ?_
  · rw [← pow_mul, mul_comm m 2, pow_mul, PowerSeries.posSqrt_sq (by simp)]
  · rw [sq, ← PowerSeries.binomialSeries_add, add_halves, PowerSeries.binomialSeries_nat]

private lemma posSqrt_one_add_X_add_X_sq_pow (m : ℕ) :
    (PowerSeries.posSqrt (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧)) ^ m =
      (PowerSeries.binomialSeries ℚ ((m : ℚ) / 2)).subst (PowerSeries.X + PowerSeries.X ^ 2) := by
  let u : ℚ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 2
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have h1 : PowerSeries.posSqrt (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
      (PowerSeries.posSqrt (1 + PowerSeries.X : ℚ⟦X⟧)).subst u := by
    refine (PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_).symm
    · have h0 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by simp [u] : PowerSeries.constantCoeff u = 0)
        (PowerSeries.posSqrt (1 + PowerSeries.X : ℚ⟦X⟧))
      rw [PowerSeries.constantCoeff_posSqrt, Algebra.algebraMap_self_apply] at h0; exact h0
    · rw [← PowerSeries.subst_pow hu, PowerSeries.posSqrt_sq (by simp),
        ← PowerSeries.coe_substAlgHom hu, map_add, map_one, PowerSeries.substAlgHom_X]
      dsimp [u]; ring
  rw [h1, ← PowerSeries.subst_pow hu, posSqrt_one_add_X_pow_eq_binomialSeries]

private lemma coeff_posSqrt_one_add_X_add_X_sq_pow (m n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.posSqrt (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧)) ^ m) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Ring.choose ((m : ℚ) / 2) (n - i) * ((Nat.choose (n - i) i : ℕ) : ℚ) := by
  let u : ℚ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 2
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  rw [posSqrt_one_add_X_add_X_sq_pow, PowerSeries.coeff_subst' hu]
  have hu_pow (d : ℕ) : PowerSeries.coeff n (u ^ d) =
      if d ≤ n then ((Nat.choose d (n - d) : ℕ) : ℚ) else 0 := by
    have hfac : u = PowerSeries.X * (1 + PowerSeries.X) := by dsimp [u]; ring
    rw [hfac, mul_pow, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · have h1X : (1 + PowerSeries.X : ℚ⟦X⟧) ^ d =
          (((1 + Polynomial.X : ℚ[X]) ^ d : ℚ[X]) : ℚ⟦X⟧) := by simp
      rw [h1X, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    · rfl
  have hfin :
      finsum (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.binomialSeries ℚ ((m : ℚ) / 2)) •
          PowerSeries.coeff n (u ^ d)) =
        ∑ d ∈ Finset.range (n + 1),
          Ring.choose ((m : ℚ) / 2) d * ((Nat.choose d (n - d) : ℕ) : ℚ) := by
    rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ ?_)]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, hu_pow]
      split_ifs <;> [rfl; omega]
    · rw [Function.mem_support] at hd; simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      rw [hu_pow, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega)), smul_zero] at hd
      exact hd rfl
  rw [hfin, ← Finset.sum_range_reflect
    (fun d ↦ Ring.choose ((m : ℚ) / 2) d * ((Nat.choose d (n - d) : ℕ) : ℚ)) (n + 1)]
  have hsimp :
      (∑ i ∈ Finset.range (n + 1),
          Ring.choose ((m : ℚ) / 2) (n + 1 - 1 - i) *
            ((Nat.choose (n + 1 - 1 - i) (n - (n + 1 - 1 - i)) : ℕ) : ℚ)) =
        ∑ i ∈ Finset.range (n + 1),
          Ring.choose ((m : ℚ) / 2) (n - i) * ((Nat.choose (n - i) i : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [Nat.add_sub_cancel, show n - (n - i) = i by omega]
  rw [hsimp, ← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n + 1)]
  have hzero :
      ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1),
        Ring.choose ((m : ℚ) / 2) (n - i) * ((Nat.choose (n - i) i : ℕ) : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : n - i < i), Nat.cast_zero, mul_zero]
  rw [hzero, add_zero]

private lemma evenMotzkinKernelPhiRat_eq_expand (k : ℕ+) :
    evenMotzkinKernelPhiRat k =
      (PowerSeries.posSqrt (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧)).expand
        ((k : ℕ) + 1) (Nat.succ_ne_zero k) := by
  rw [evenMotzkinKernelPhiRat_def]
  refine (PowerSeries.eq_posSqrt_of_sq_eq (by simp) ?_).symm
  rw [← map_pow, PowerSeries.posSqrt_sq (by simp), map_add, map_add, map_one, map_pow,
    PowerSeries.expand_X, ← pow_mul, mul_comm ((k : ℕ) + 1) 2, mul_add, mul_one]

/-- Coefficients of `evenMotzkinRoot1Rat k` vanish outside degrees `≡ 1 (mod k + 1)`. -/
theorem coeff_evenMotzkinRoot1Rat_eq_zero_of_not_dvd (k : ℕ+) {m : ℕ}
    (hm : m = 0 ∨ ¬ ((k : ℕ) + 1) ∣ (m - 1)) :
    PowerSeries.coeff m (evenMotzkinRoot1Rat k) = 0 := by
  rcases hm with rfl | hndvd
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, evenMotzkinRoot1Rat_def,
      PowerSeries.constantCoeff_lagrangeSeries]
  · have hm0 : m ≠ 0 := fun h0 ↦ hndvd (by rw [h0]; exact dvd_zero _)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm0
    rw [Nat.add_sub_cancel] at hndvd
    rw [evenMotzkinRoot1Rat_def, PowerSeries.coeff_succ_lagrangeSeries,
      evenMotzkinKernelPhiRat_eq_expand, ← map_pow,
      PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd, mul_zero]

/-- At degree `(k + 1) * n + 1`, the coefficient of `evenMotzkinRoot1Rat k` equals
`muEvenMotzkinRat k n`. -/
theorem coeff_evenMotzkinRoot1Rat_succ_mul (k : ℕ+) (n : ℕ) :
    PowerSeries.coeff (((k : ℕ) + 1) * n + 1) (evenMotzkinRoot1Rat k) = muEvenMotzkinRat k n := by
  rw [evenMotzkinRoot1Rat_def, PowerSeries.coeff_succ_lagrangeSeries, Algebra.algebraMap_self,
    RingHom.id_apply, evenMotzkinKernelPhiRat_eq_expand, ← map_pow,
    PowerSeries.coeff_expand_mul, coeff_posSqrt_one_add_X_add_X_sq_pow, muEvenMotzkinRat_def,
    one_div]
  push_cast; rfl

/-- Complex coefficients of `evenMotzkinRoot1 k` vanish outside degrees `≡ 1 (mod k + 1)`. -/
theorem coeff_evenMotzkinRoot1_eq_zero_of_not_dvd (k : ℕ+) {m : ℕ}
    (hm : m = 0 ∨ ¬ ((k : ℕ) + 1) ∣ (m - 1)) :
    PowerSeries.coeff m (evenMotzkinRoot1 k) = 0 := by
  rw [evenMotzkinRoot1_def, PowerSeries.coeff_map,
    coeff_evenMotzkinRoot1Rat_eq_zero_of_not_dvd k hm, map_zero]

/-- At degree `(k + 1) * n + 1`, the coefficient of `evenMotzkinRoot1 k` equals
`muEvenMotzkin k n`. -/
theorem coeff_evenMotzkinRoot1_succ_mul (k : ℕ+) (n : ℕ) :
    PowerSeries.coeff (((k : ℕ) + 1) * n + 1) (evenMotzkinRoot1 k) = muEvenMotzkin k n := by
  rw [evenMotzkinRoot1_def, PowerSeries.coeff_map, coeff_evenMotzkinRoot1Rat_succ_mul,
    algebraMap_muEvenMotzkinRat]

/-- Explicit generalized-binomial convolution formula for $|\mathcal{M}_n^{(k)}|$ when $k$ is
even: $|\mathcal{M}_n^{(k)}| = \sum_{i=0}^{2n} (-1)^i \mu_i \mu_{2n - i}$. -/
theorem evenMotzkin_card_eq (k : ℕ+) (hk : Even (k : ℕ)) (n : ℕ) :
    ((evenMotzkinPathFinset k n).card : ℂ) =
      ∑ i ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ i * muEvenMotzkin k i * muEvenMotzkin k (2 * n - i) := by
  let N : ℕ := ((k : ℕ) + 1) * n + 1
  have hLHS :
      ((evenMotzkinPathFinset k n).card : ℂ) =
        PowerSeries.coeff (2 * N) ((evenMotzkinF0Series k).subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)) := by
    rw [PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
      ite_eq_left_iff.mpr (fun hnd ↦ absurd (dvd_mul_right 2 N) hnd),
      Nat.mul_div_cancel_left N (by decide : 0 < 2),
      Algebra.algebraMap_self, RingHom.id_apply, show N = ((k : ℕ) + 1) * n + 1 from rfl,
      coeff_succ_evenMotzkinF0Series, coeff_zero_evenMotzkinHeightPoly]
  rw [hLHS, evenMotzkinF0Series_subst_sq_eq, map_neg, PowerSeries.coeff_mul]
  let idx : ℕ → ℕ × ℕ := fun i ↦ (((k : ℕ) + 1) * i + 1, ((k : ℕ) + 1) * (2 * n - i) + 1)
  have hsub :
      (∑ ab ∈ Finset.antidiagonal (2 * N),
          PowerSeries.coeff ab.1 (evenMotzkinRoot1 k) *
            PowerSeries.coeff ab.2 (evenMotzkinRoot2 k)) =
        ∑ ab ∈ (Finset.range (2 * n + 1)).image idx,
          PowerSeries.coeff ab.1 (evenMotzkinRoot1 k) *
            PowerSeries.coeff ab.2 (evenMotzkinRoot2 k) := by
    symm
    refine Finset.sum_subset (fun ab hab ↦ ?_) (fun ab hab hnot ↦ ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hab
      rw [Finset.mem_range] at hi; rw [Finset.mem_antidiagonal]; dsimp [idx, N]
      calc ((k : ℕ) + 1) * i + 1 + (((k : ℕ) + 1) * (2 * n - i) + 1)
          = ((k : ℕ) + 1) * (i + (2 * n - i)) + 2 := by ring
        _ = 2 * (((k : ℕ) + 1) * n + 1) := by rw [Nat.add_sub_of_le (by omega)]; ring
    · by_cases h1 : ab.1 = 0 ∨ ¬ ((k : ℕ) + 1) ∣ (ab.1 - 1)
      · rw [coeff_evenMotzkinRoot1_eq_zero_of_not_dvd k h1, zero_mul]
      · by_cases h2 : ab.2 = 0 ∨ ¬ ((k : ℕ) + 1) ∣ (ab.2 - 1)
        · rw [evenMotzkinRoot2_def, PowerSeries.coeff_rescale,
            coeff_evenMotzkinRoot1_eq_zero_of_not_dvd k h2, mul_zero, mul_zero]
        · exfalso; push Not at h1 h2
          obtain ⟨i, hi⟩ := h1.2; obtain ⟨j, hj⟩ := h2.2
          have ha1 : ab.1 = ((k : ℕ) + 1) * i + 1 := by omega
          have hb1 : ab.2 = ((k : ℕ) + 1) * j + 1 := by omega
          have hab' := Finset.mem_antidiagonal.mp hab
          have hsum_eq : ((k : ℕ) + 1) * (i + j) = ((k : ℕ) + 1) * (2 * n) := by
            have hL : ab.1 + ab.2 = ((k : ℕ) + 1) * (i + j) + 2 := by rw [ha1, hb1]; ring
            have hR : 2 * N = ((k : ℕ) + 1) * (2 * n) + 2 := by dsimp [N]; ring
            omega
          have hij : i + j = 2 * n :=
            Nat.mul_left_cancel (by positivity : 0 < (k : ℕ) + 1) hsum_eq
          refine hnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩)
          exact Prod.ext ha1.symm (by rw [hb1, show j = 2 * n - i by omega])
  rw [hsub, Finset.sum_image (fun i₁ _ i₂ _ h ↦ ?_), ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp [idx]
    rw [coeff_evenMotzkinRoot1_succ_mul, evenMotzkinRoot2_def, PowerSeries.coeff_rescale,
      coeff_evenMotzkinRoot1_succ_mul]
    have hsign : -((-1 : ℂ) ^ (((k : ℕ) + 1) * (2 * n - i) + 1)) = (-1 : ℂ) ^ i := by
      rcases hk with ⟨m, hm⟩
      have hpow1 : (-1 : ℂ) ^ (2 * m * (2 * n - i)) = 1 := by
        rw [mul_assoc, pow_mul, neg_one_sq, one_pow]
      have hpow2 : (-1 : ℂ) ^ (2 * n - i) = (-1 : ℂ) ^ i := by
        have h2n : (-1 : ℂ) ^ i * (-1 : ℂ) ^ (2 * n - i) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ 2 * n), pow_mul, neg_one_sq, one_pow]
        have hsq : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        exact mul_left_cancel₀ (pow_ne_zero i (by norm_num)) (h2n.trans hsq.symm)
      rw [show (k : ℕ) = 2 * m by omega, add_mul, one_mul, pow_add, pow_add, pow_one,
        hpow1, hpow2]; ring
    calc -(muEvenMotzkin k i * ((-1 : ℂ) ^ (((k : ℕ) + 1) * (2 * n - i) + 1) *
        muEvenMotzkin k (2 * n - i)))
        = (-((-1 : ℂ) ^ (((k : ℕ) + 1) * (2 * n - i) + 1))) *
            muEvenMotzkin k i * muEvenMotzkin k (2 * n - i) := by ring
      _ = (-1 : ℂ) ^ i * muEvenMotzkin k i * muEvenMotzkin k (2 * n - i) := by rw [hsign]
  · have h1 := congrArg Prod.fst h; dsimp [idx] at h1
    exact Nat.mul_left_cancel (by positivity : 0 < (k : ℕ) + 1) (by omega)

private def zPoch : ℤ → ℕ → ℤ
  | _, 0 => 1
  | q, m + 1 => zPoch q m * (q - 2 * m)

private lemma zPoch_eq_choose (A m : ℕ) :
    ((zPoch (A : ℤ) m : ℚ) / ((2 ^ m * m.factorial : ℕ) : ℚ)) =
      Ring.choose ((A : ℚ) / 2) m := by
  induction m with
  | zero => simp [zPoch]
  | succ m ih =>
    rw [zPoch, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsmeval : (descPochhammer ℤ m).smeval ((A : ℚ) / 2) =
        (m.factorial : ℚ) * ((zPoch (A : ℤ) m : ℚ) / ((2 ^ m * m.factorial : ℕ) : ℚ)) := by
      rw [ih, Ring.choose_eq_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    rw [hsmeval, pow_succ, Nat.factorial_succ]; push_cast; field_simp

private def zDesc : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => zDesc n k * (n - k)

private lemma zDesc_mul_factorial {n i : ℕ} (hi : i ≤ n) :
    zDesc n i * (n - i).factorial = n.factorial := by
  induction i with
  | zero => simp [zDesc]
  | succ i ih =>
    rw [zDesc, mul_assoc, show n - (i + 1) = n - i - 1 by omega,
      Nat.mul_factorial_pred (by omega : n - i ≠ 0)]
    exact ih (by omega)

private def zMuDen (k n : ℕ) : ℕ := ((k + 1) * n + 1) * 2 ^ n * n.factorial

private lemma zMuDen_pos (k n : ℕ) : 0 < zMuDen k n := by dsimp [zMuDen]; positivity

private def zMuNum (k n : ℕ) : ℤ :=
  (List.range (n / 2 + 1)).foldl
    (fun acc i ↦ acc + zPoch (((k + 1) * n + 1 : ℕ) : ℤ) (n - i) *
      ((2 ^ i * zDesc n i * Nat.choose (n - i) i : ℕ) : ℤ))
    0

private def qadd (a b : ℤ × ℕ) : ℤ × ℕ := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private def toRat (a : ℤ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

private lemma toRat_qadd {a b : ℤ × ℕ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    toRat (qadd a b) = toRat a + toRat b := by
  simp only [toRat, qadd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have ha' : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  field_simp

private lemma foldl_qadd_toRat (l : List (ℤ × ℕ)) (hl : ∀ p ∈ l, p.2 ≠ 0)
    (init : ℤ × ℕ) (hinit : init.2 ≠ 0) :
    let res := l.foldl qadd init
    res.2 ≠ 0 ∧ toRat res = toRat init + (l.map toRat).sum := by
  induction l generalizing init with
  | nil => simp [hinit]
  | cons p ps ih =>
    have hp : p.2 ≠ 0 := hl p (by simp)
    have hq : (qadd init p).2 ≠ 0 := Nat.mul_ne_zero hinit hp
    obtain ⟨h1, h2⟩ := ih (fun q hq' ↦ hl q (by simp [hq'])) (qadd init p) hq
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, List.map_cons, List.sum_cons, h2, toRat_qadd hinit hp, add_assoc]

private lemma sum_map_range_rat (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma toRat_zMu (k : ℕ+) (n : ℕ) :
    toRat (zMuNum k n, zMuDen k n) = muEvenMotzkinRat k n := by
  let term : ℕ → ℤ := fun i ↦ zPoch (((k + 1) * n + 1 : ℕ) : ℤ) (n - i) *
    ((2 ^ i * zDesc n i * Nat.choose (n - i) i : ℕ) : ℤ)
  have hfold : ∀ (l : List ℕ) (init : ℤ),
      ((l.foldl (fun acc i ↦ acc + term i) init : ℤ) : ℚ) =
        (init : ℚ) + (l.map fun i ↦ (term i : ℚ)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i is ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; push_cast; ring
  rw [toRat, zMuNum]
  change (((List.range (n / 2 + 1)).foldl (fun acc i ↦ acc + term i) 0 : ℤ) : ℚ) /
      (zMuDen k n : ℚ) = muEvenMotzkinRat k n
  rw [hfold, Int.cast_zero, zero_add, sum_map_range_rat, muEvenMotzkinRat_def, Finset.mul_sum,
    div_eq_mul_inv, Finset.sum_mul, zMuDen]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; have hin : i ≤ n := by omega
  have hA : ((((k : ℕ) + 1) * n + 1 : ℕ) : ℚ) = ((k : ℕ) + 1 : ℚ) * (n : ℚ) + 1 := by
    push_cast; rfl
  rw [← hA, ← zPoch_eq_choose (((k : ℕ) + 1) * n + 1) (n - i)]
  have hcomb : (2 : ℚ) ^ (n - i) * ((n - i).factorial : ℚ) * ((2 : ℚ) ^ i * (zDesc n i : ℚ)) =
      (2 : ℚ) ^ n * (n.factorial : ℚ) := by
    exact_mod_cast (show (2 ^ (n - i) * (n - i).factorial) * (2 ^ i * zDesc n i) =
      2 ^ n * n.factorial by
        rw [show (2 ^ (n - i) * (n - i).factorial) * (2 ^ i * zDesc n i) =
            (2 ^ (n - i) * 2 ^ i) * (zDesc n i * (n - i).factorial) by ring,
          ← pow_add, Nat.sub_add_cancel hin, zDesc_mul_factorial hin])
  have hA_int : ((((k : ℕ) + 1) * n + 1 : ℕ) : ℤ) = (((k : ℕ) : ℤ) + 1) * (n : ℤ) + 1 := by
    push_cast; rfl
  dsimp only [term]; rw [hA_int]; simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  push_cast
  have hden1 : ((((k : ℕ) + 1) * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hden2 : (2 : ℚ) ^ (n - i) * ((n - i).factorial : ℚ) ≠ 0 := by positivity
  have hden3 : ((((k : ℕ) + 1) * n + 1 : ℕ) : ℚ) * (2 : ℚ) ^ n * (n.factorial : ℚ) ≠ 0 := by
    positivity
  field_simp
  linear_combination (zPoch ((((k : ℕ) : ℤ) + 1) * (n : ℤ) + 1) (n - i) : ℚ) *
    (((n - i).choose i : ℕ) : ℚ) * hcomb

private def zCardRow (k : ℕ) (row : List ℕ) : Bool :=
  let mus := (List.range 15).map fun n ↦ (zMuNum k n, zMuDen k n)
  let pair : ℕ → ℤ × ℕ := fun i ↦ mus.getD i (0, 1)
  (List.range 8).all fun n ↦
    let s := (List.range (2 * n + 1)).foldl
      (fun acc i ↦
        let p := pair i
        let q := pair (2 * n - i)
        qadd acc ((if i % 2 = 0 then (1 : ℤ) else -1) * p.1 * q.1, p.2 * q.2))
      (0, 1)
    decide (s.1 = (row.getD n 0 : ℤ) * (s.2 : ℤ))

private lemma card_evenMotzkin_row_eq (k : ℕ+) (hk : Even (k : ℕ)) (row : List ℕ)
    (hlen : row.length = 8) (hrow : zCardRow k row = true) :
    ((List.range 8).map fun n ↦ (evenMotzkinPathFinset k n).card) = row := by
  have hall : ∀ n < 8, (evenMotzkinPathFinset k n).card = row.getD n 0 := by
    intro n hn; apply Nat.cast_injective (R := ℚ)
    have hrat : ((evenMotzkinPathFinset k n).card : ℚ) =
        ∑ i ∈ Finset.range (2 * n + 1),
          (-1 : ℚ) ^ i * muEvenMotzkinRat k i * muEvenMotzkinRat k (2 * n - i) := by
      apply (algebraMap ℚ ℂ).injective
      have hC := evenMotzkin_card_eq k hk n
      simp only [map_natCast] at hC ⊢; rw [hC, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, map_pow, map_neg, map_one, algebraMap_muEvenMotzkinRat]
    let mus := (List.range 15).map fun m ↦ (zMuNum k m, zMuDen k m)
    let pair : ℕ → ℤ × ℕ := fun i ↦ mus.getD i (0, 1)
    have hpair (i : ℕ) (hi : i < 15) : pair i = (zMuNum k i, zMuDen k i) := by
      simp [pair, mus, List.getD_eq_getElem?_getD, hi]
    let terms := (List.range (2 * n + 1)).map fun i ↦
      let p := pair i; let q := pair (2 * n - i)
      ((if i % 2 = 0 then (1 : ℤ) else -1) * p.1 * q.1, p.2 * q.2)
    have hterms_ne : ∀ r ∈ terms, r.2 ≠ 0 := by
      intro r hr; rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      rw [hpair i (by omega), hpair (2 * n - i) (by omega)]
      exact Nat.mul_ne_zero (zMuDen_pos k i).ne' (zMuDen_pos k (2 * n - i)).ne'
    have hs := foldl_qadd_toRat terms hterms_ne (0, 1) one_ne_zero
    have hfold_eq : terms.foldl qadd (0, 1) = (List.range (2 * n + 1)).foldl
        (fun acc i ↦ let p := pair i; let q := pair (2 * n - i)
          qadd acc ((if i % 2 = 0 then (1 : ℤ) else -1) * p.1 * q.1, p.2 * q.2))
        (0, 1) := by simp [terms, List.foldl_map]
    have hdec := (List.all_eq_true.mp hrow) n (List.mem_range.mpr hn)
    rw [decide_eq_true_eq] at hdec
    have hrat_sum : (terms.map toRat).sum = ((evenMotzkinPathFinset k n).card : ℚ) := by
      rw [hrat, List.map_map, sum_map_range_rat]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; dsimp only [Function.comp_def, terms]
      rw [hpair i (by omega), hpair (2 * n - i) (by omega), toRat]
      have h1 : (((if i % 2 = 0 then (1 : ℤ) else -1) : ℤ) : ℚ) = (-1 : ℚ) ^ i := by
        rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩ <;> simp [pow_add, pow_mul]
      have hden1 : (zMuDen k i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (zMuDen_pos k i).ne'
      have hden2 : (zMuDen k (2 * n - i) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (zMuDen_pos k (2 * n - i)).ne'
      rw [← toRat_zMu k i, ← toRat_zMu k (2 * n - i), toRat, toRat, Int.cast_mul,
        Int.cast_mul, h1]
      push_cast; field_simp
    have hs2 : ((terms.foldl qadd (0, 1)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.1
    rw [hfold_eq] at hs2
    have htoRat : toRat (terms.foldl qadd (0, 1)) = ((row.getD n 0 : ℕ) : ℚ) := by
      rw [toRat, hfold_eq, hdec, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
        mul_div_cancel_right₀ _ hs2]
    rw [← hrat_sum, ← htoRat, hs.2]; simp [toRat]
  refine List.ext_getElem (by simp [hlen]) fun n hn1 hn2 ↦ ?_
  rw [List.getElem_map, List.getElem_range]
  simpa [List.getD_eq_getElem?_getD, hn2] using hall n (by simpa using hn1)

/-- Explicit verification of all 40 table entries for $|\mathcal{M}_n^{(k)}|$ with
$k \in \{2, 4, 6, 8, 10\}$ and $0 \le n \le 7$. -/
theorem evenMotzkin_table_values :
    ((List.range 8).map fun n ↦ (evenMotzkinPathFinset 2 n).card) =
        [1, 2, 17, 204, 2848, 43335, 697194, 11663971] ∧
    ((List.range 8).map fun n ↦ (evenMotzkinPathFinset 4 n).card) =
        [1, 3, 66, 2100, 78399, 3202513, 138606469, 6245691198] ∧
    ((List.range 8).map fun n ↦ (evenMotzkinPathFinset 6 n).card) =
        [1, 4, 164, 9837, 694906, 53797628, 4416325803, 377628587186] ∧
    ((List.range 8).map fun n ↦ (evenMotzkinPathFinset 8 n).card) =
        [1, 5, 327, 31515, 3584682, 447231641, 59192155893, 8162250566928] ∧
    ((List.range 8).map fun n ↦ (evenMotzkinPathFinset 10 n).card) =
        [1, 6, 571, 80482, 13406549, 2450879425, 475440187468, 96106360517372] :=
  ⟨card_evenMotzkin_row_eq 2 (by decide) _ rfl (by decide),
   card_evenMotzkin_row_eq 4 (by decide) _ rfl (by decide),
   card_evenMotzkin_row_eq 6 (by decide) _ rfl (by decide),
   card_evenMotzkin_row_eq 8 (by decide) _ rfl (by decide),
   card_evenMotzkin_row_eq 10 (by decide) _ rfl (by decide)⟩

end KernelRootsAndFormula

end Papers.arxiv_2501_01152
