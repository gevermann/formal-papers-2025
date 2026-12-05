module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hebert Pérez-Rosés, "Asymptotic Analysis of
   Central Binomiacci Numbers", arXiv:2503.17462 (v1), https://arxiv.org/abs/2503.17462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2503_17462.Basic
public import Papers.arxiv_2503_17462.RowGeneratingFunctions

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bivariate Generating Function of Binomiacci Numbers

This module formalizes part 2 of Lemma 2.1 (equation (3)) of `arXiv:2503.17462v1`, giving both
the formal multivariate power series identity for `G(X₀, X₁) = ∑_{k, n ≥ 0} B_{k,n} X₀^n X₁^k`
and the convergent analytic formula for `G(z, w) = ∑_{k, n ≥ 0} B_{k,n} z^n w^k` on its maximal
open Reinhardt domain of convergence.

## Main declarations

- `Papers.arxiv_2503_17462.bivarGenSeries`: formal multivariate power series in
  `MvPowerSeries (Fin 2) R`.
- `Papers.arxiv_2503_17462.bivarGenSeries_mul_denom`: exact polynomial-cleared generating
  identity `(1 - X₀ - X₀²)(1 - X₁ - X₁²)(1 - X₀ - X₁) G(X₀, X₁) = 1 - X₀ - X₁ + X₀ X₁ - X₀² X₁²`.
- `Papers.arxiv_2503_17462.bivarGenFun`: rational expression `G(z, w)` over `ℂ`.
- `Papers.arxiv_2503_17462.hasSum_rowGenFun_mul_pow`,
  `Papers.arxiv_2503_17462.summable_norm_bivar_binomiacci`,
  `Papers.arxiv_2503_17462.hasSum_bivar_binomiacci`: analytic iterated and double-sum
  evaluations of `G(z, w)`.
- `Papers.arxiv_2503_17462.bivar_second_summand_at_quarter_ne_extra_factor`: counterexample to
  the spurious `(1 - z - z^2)` denominator factor in the intermediate display for `C(z, w)`.

## Source correspondence

Formalizes Section 2, Lemma 2.1, equation (3) of `arXiv:2503.17462v1` (`Binomiacci1A.tex`). In the
proof of equation (3) (`Binomiacci1A.tex:267-274`), the intermediate display for the second
summand `C(z, w)` prints an extra factor `1 - z - z^2` in the denominator, though equation (3)
itself is algebraically exact.
-/

public section

namespace Papers.arxiv_2503_17462

open scoped BigOperators

/-! ### Formal bivariate generating series -/

/-- Formal bivariate generating series `G(X_0, X_1) = ∑_{k, n ≥ 0} B_{k,n} X_0^n X_1^k` in
`MvPowerSeries (Fin 2) R`, where variable `0` corresponds to `z` (`n`) and variable `1`
corresponds to `w` (`k`). -/
noncomputable def bivarGenSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun d ↦ (binomiacci (d 1) (d 0) : R)

/-- Coefficient formula for `bivarGenSeries`. -/
@[simp]
theorem coeff_bivarGenSeries {R : Type*} [Semiring R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivarGenSeries R) = (binomiacci (d 1) (d 0) : R) := by
  rw [MvPowerSeries.coeff_apply, bivarGenSeries]

private lemma mv_fin2_coeff_mul_X (R : Type*) [Semiring R] (φ : MvPowerSeries (Fin 2) R)
    (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * φ) =
      if 1 ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i 1) φ else 0 := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff, one_mul]

private lemma mv_fin2_coeff_mul_X_sq (R : Type*) [Semiring R] (φ : MvPowerSeries (Fin 2) R)
    (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i ^ 2 * φ) =
      if 2 ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i 2) φ else 0 := by
  rw [MvPowerSeries.X, sq, MvPowerSeries.monomial_mul_monomial, one_mul,
    ← Finsupp.single_add, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff, one_mul]

private noncomputable def bivarFibTail0 (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun d ↦ if d 1 = 0 ∧ 2 ≤ d 0 then (fibSeq (d 0 - 2) : R) else 0

private noncomputable def bivarFibTail1 (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun d ↦ if d 0 = 0 ∧ 2 ≤ d 1 then (fibSeq (d 1 - 2) : R) else 0

private lemma coeff_bivarFibTail0 {R : Type*} [Semiring R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivarFibTail0 R) =
      if d 1 = 0 ∧ 2 ≤ d 0 then (fibSeq (d 0 - 2) : R) else 0 := rfl

private lemma coeff_bivarFibTail1 {R : Type*} [Semiring R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivarFibTail1 R) =
      if d 0 = 0 ∧ 2 ≤ d 1 then (fibSeq (d 1 - 2) : R) else 0 := rfl

private lemma fin2_finsupp_eq_zero_iff (d : Fin 2 →₀ ℕ) : d = 0 ↔ d 0 = 0 ∧ d 1 = 0 := by
  rw [Finsupp.ext_iff]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun h i ↦ by fin_cases i <;> simp [h.1, h.2]⟩

private lemma one_sub_X0_sub_X1_mul_bivarGenSeries {R : Type*} [CommRing R] :
    (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1) * bivarGenSeries R =
      1 + bivarFibTail0 R + bivarFibTail1 R := by
  ext d
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, map_add, map_add,
    mv_fin2_coeff_mul_X, mv_fin2_coeff_mul_X, coeff_bivarGenSeries,
    MvPowerSeries.coeff_one, coeff_bivarFibTail0, coeff_bivarFibTail1]
  simp only [coeff_bivarGenSeries, Finsupp.tsub_apply, Finsupp.single_eq_same, ne_eq,
    zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, one_ne_zero, tsub_zero]
  rcases hk : d 1 with _ | _ | k <;> rcases hn : d 0 with _ | _ | n
  · have hd0 : d = 0 := (fin2_finsupp_eq_zero_iff d).mpr ⟨hn, hk⟩
    simp [hd0]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.1]
    simp [hd0]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.1]
    simp [hd0, binomiacci_zero_left]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.2]
    simp [hd0]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.1]
    simp [hd0, binomiacci_succ_succ]
    ring
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.1]
    simp [hd0, binomiacci_succ_succ]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.2]
    simp [hd0, binomiacci_zero_right]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.1]
    simp [hd0, binomiacci_succ_succ]
  · have hd0 : d ≠ 0 := fun h ↦ by linarith [(fin2_finsupp_eq_zero_iff d).mp h |>.1]
    simp [hd0, binomiacci_succ_succ]

/-- Polynomial-cleared formal bivariate generating identity
`(1 - X_0 - X_0^2)(1 - X_1 - X_1^2)(1 - X_0 - X_1) G(X_0, X_1) =`
`1 - X_0 - X_1 + X_0 X_1 - X_0^2 X_1^2` over any commutative ring `R`. -/
theorem bivarGenSeries_mul_denom {R : Type*} [CommRing R] :
    (1 - MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2) *
        (1 - MvPowerSeries.X 1 - MvPowerSeries.X 1 ^ 2) *
        (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1) * bivarGenSeries R =
      1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
  have hS0 : (1 - MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2) * bivarFibTail0 R =
      MvPowerSeries.X 0 ^ 2 := by
    ext d
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, mv_fin2_coeff_mul_X,
      mv_fin2_coeff_mul_X_sq, coeff_bivarFibTail0, coeff_bivarFibTail0, coeff_bivarFibTail0]
    have hcond : d = Finsupp.single 0 2 ↔ d 1 = 0 ∧ d 0 = 2 := by
      rw [Finsupp.ext_iff]
      exact ⟨fun h ↦ ⟨by simpa using h 1, by simpa using h 0⟩,
        fun h i ↦ by fin_cases i <;> simp [h.1, h.2]⟩
    have hrhs : MvPowerSeries.coeff d ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ 2) =
        if d 1 = 0 ∧ d 0 = 2 then 1 else 0 := by
      rw [sq, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add, MvPowerSeries.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h2) h1
      · rfl
    rw [hrhs]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
      Finsupp.single_eq_of_ne, tsub_zero]
    rcases eq_or_ne (d 1) 0 with hk0 | hk0
    · simp only [hk0, true_and]
      rcases hd0 : d 0 with _ | _ | _ | _ | n
      · simp
      · simp
      · simp
      · simp
      · have h1 : 1 ≤ n + 1 + 1 + 1 + 1 := by omega
        have h2 : 2 ≤ n + 1 + 1 + 1 + 1 := by omega
        have h3 : 2 ≤ n + 1 + 1 + 1 + 1 - 1 := by omega
        have h4 : 2 ≤ n + 1 + 1 + 1 + 1 - 2 := by omega
        have hne : n + 1 + 1 + 1 + 1 ≠ 2 := by omega
        simp only [h1, h2, h3, h4, hne, ↓reduceIte]
        rw [show n + 1 + 1 + 1 + 1 - 2 = n + 2 by omega,
          show n + 1 + 1 + 1 + 1 - 1 - 2 = n + 1 by omega,
          show n + 2 - 2 = n by omega, fibSeq_add_two, Nat.cast_add]
        abel
    · simp [hk0]
  have hS1 : (1 - MvPowerSeries.X 1 - MvPowerSeries.X 1 ^ 2) * bivarFibTail1 R =
      MvPowerSeries.X 1 ^ 2 := by
    ext d
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, mv_fin2_coeff_mul_X,
      mv_fin2_coeff_mul_X_sq, coeff_bivarFibTail1, coeff_bivarFibTail1, coeff_bivarFibTail1]
    have hcond : d = Finsupp.single 1 2 ↔ d 0 = 0 ∧ d 1 = 2 := by
      rw [Finsupp.ext_iff]
      exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
        fun h i ↦ by fin_cases i <;> simp [h.1, h.2]⟩
    have hrhs : MvPowerSeries.coeff d ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ 2) =
        if d 0 = 0 ∧ d 1 = 2 then 1 else 0 := by
      rw [sq, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add, MvPowerSeries.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hcond.mp h1) h2
      · exact absurd (hcond.mpr h2) h1
      · rfl
    rw [hrhs]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Finsupp.single_eq_of_ne, tsub_zero]
    rcases eq_or_ne (d 0) 0 with hn0 | hn0
    · simp only [hn0, true_and]
      rcases hd1 : d 1 with _ | _ | _ | _ | k
      · simp
      · simp
      · simp
      · simp
      · have h1 : 1 ≤ k + 1 + 1 + 1 + 1 := by omega
        have h2 : 2 ≤ k + 1 + 1 + 1 + 1 := by omega
        have h3 : 2 ≤ k + 1 + 1 + 1 + 1 - 1 := by omega
        have h4 : 2 ≤ k + 1 + 1 + 1 + 1 - 2 := by omega
        have hne : k + 1 + 1 + 1 + 1 ≠ 2 := by omega
        simp only [h1, h2, h3, h4, hne, ↓reduceIte]
        rw [show k + 1 + 1 + 1 + 1 - 2 = k + 2 by omega,
          show k + 1 + 1 + 1 + 1 - 1 - 2 = k + 1 by omega,
          show k + 2 - 2 = k by omega, fibSeq_add_two, Nat.cast_add]
        abel
    · simp [hn0]
  have hmain := one_sub_X0_sub_X1_mul_bivarGenSeries (R := R)
  linear_combination
    ((1 - MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2) *
      (1 - MvPowerSeries.X 1 - MvPowerSeries.X 1 ^ 2)) * hmain +
    (1 - MvPowerSeries.X 1 - MvPowerSeries.X 1 ^ 2) * hS0 +
    (1 - MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2) * hS1

/-! ### Complex bivariate generating function `G(z, w)` -/

/-- Rational expression `G(z, w)` for the bivariate generating function of Binomiacci numbers. -/
noncomputable def bivarGenFun (z w : ℂ) : ℂ :=
  (1 - z - w + z * w - z ^ 2 * w ^ 2) /
    ((1 - z - z ^ 2) * (1 - w - w ^ 2) * (1 - z - w))

/-- Unfolding formula for `bivarGenFun`. -/
theorem bivarGenFun_def :
    bivarGenFun = fun z w ↦
      (1 - z - w + z * w - z ^ 2 * w ^ 2) /
        ((1 - z - z ^ 2) * (1 - w - w ^ 2) * (1 - z - w)) := by
  funext z w
  rw [bivarGenFun]

/-- Evaluation formula for `bivarGenFun`. -/
@[simp, grind =]
theorem bivarGenFun_apply (z w : ℂ) :
    bivarGenFun z w =
      (1 - z - w + z * w - z ^ 2 * w ^ 2) /
        ((1 - z - z ^ 2) * (1 - w - w ^ 2) * (1 - z - w)) := by
  rw [bivarGenFun]

private lemma goldenInv_lt_one_bivar : (Real.sqrt 5 - 1) / 2 < 1 := by
  have : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

private lemma one_sub_z_sub_z_sq_ne_zero_bivar {z : ℂ} (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) :
    1 - z - z ^ 2 ≠ 0 := by
  have hgold_sq : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hnorm : ‖z + z ^ 2‖ < 1 := by
    calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le z (z ^ 2)
      _ = ‖z‖ + ‖z‖ ^ 2 := by rw [norm_pow]
      _ < (Real.sqrt 5 - 1) / 2 + ((Real.sqrt 5 - 1) / 2) ^ 2 := by gcongr
      _ = 1 := by linarith
  intro h0
  have heq : z + z ^ 2 = 1 := by
    have : 1 - (z + z ^ 2) = 0 := by linear_combination h0
    exact (sub_eq_zero.mp this).symm
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_sub_ne_zero_bivar {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  have heq : z = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hz
  exact lt_irrefl 1 hz

private lemma hasSum_bivarSecondSummand {z w : ℂ}
    (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) (hw : ‖w‖ < (Real.sqrt 5 - 1) / 2)
    (hzw : ‖w‖ < ‖1 - z‖) :
    HasSum (fun m : ℕ ↦
        (∑ i ∈ Finset.range (m + 1), (fibSeq i : ℂ) / (1 - z) ^ (m + 1 - i)) * w ^ (m + 2))
      (w ^ 2 / ((1 - w - w ^ 2) * (1 - z - w))) := by
  have hz1 : ‖z‖ < 1 := hz.trans goldenInv_lt_one_bivar
  have h1mz : 1 - z ≠ 0 := one_sub_ne_zero_bivar hz1
  have hqz : ‖w / (1 - z)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1mz)]
    exact hzw
  have hw_den : 1 - w - w ^ 2 ≠ 0 := one_sub_z_sub_z_sq_ne_zero_bivar hw
  have hzw_den : 1 - z - w ≠ 0 := by
    intro h0
    have heq : w = 1 - z := (sub_eq_zero.mp h0).symm
    rw [heq] at hzw
    exact lt_irrefl _ hzw
  let q : ℂ := w / (1 - z)
  let u : ℕ → ℂ := fun i ↦ (fibSeq i : ℂ) * w ^ i
  let v : ℕ → ℂ := fun j ↦ q ^ j
  have hu : Summable fun i ↦ ‖u i‖ := summable_norm_fibSeq_mul_pow hw
  have hv : Summable fun j ↦ ‖v j‖ := by
    simpa [v, norm_pow] using summable_geometric_of_lt_one (norm_nonneg q) hqz
  have hconv := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu hv
  have hconv_sum := summable_norm_sum_mul_range_of_summable_norm hu hv
  have hu_tsum : ∑' i : ℕ, u i = 1 / (1 - w - w ^ 2) := (hasSum_fibSeq_mul_pow hw).tsum_eq
  have hv_tsum : ∑' j : ℕ, v j = 1 / (1 - q) := by
    simpa [v, one_div] using tsum_geometric_of_norm_lt_one hqz
  have hbase := (Summable.of_norm hconv_sum).hasSum.mul_left (w ^ 2 / (1 - z))
  convert hbase using 1
  · ext m
    have hterm : ∑ i ∈ Finset.range (m + 1), u i * v (m - i) =
        (∑ i ∈ Finset.range (m + 1), (fibSeq i : ℂ) / (1 - z) ^ (m - i)) * w ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [u, v, q]
      rw [div_pow]
      field_simp [h1mz]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le him]
    rw [hterm]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
    field_simp [h1mz]
    ring
  · rw [← hconv, hu_tsum, hv_tsum]
    dsimp only [q]
    field_simp [h1mz, hw_den, hzw_den]

/-- Iterated row-sum evaluation `∑_{k ≥ 0} A_k(z) w^k = G(z, w)` via the decomposition
`G(z, w) = B(z, w) + C(z, w)`, valid whenever `‖z‖ < (√5 - 1) / 2`, `‖w‖ < (√5 - 1) / 2`, and
`‖w‖ < ‖1 - z‖`. -/
theorem hasSum_rowGenFun_mul_pow {z w : ℂ}
    (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) (hw : ‖w‖ < (Real.sqrt 5 - 1) / 2)
    (hzw : ‖w‖ < ‖1 - z‖) :
    HasSum (fun k : ℕ ↦ (∑' n : ℕ, (binomiacci k n : ℂ) * z ^ n) * w ^ k)
      (bivarGenFun z w) := by
  have hz1 : ‖z‖ < 1 := hz.trans goldenInv_lt_one_bivar
  have h1mz : 1 - z ≠ 0 := one_sub_ne_zero_bivar hz1
  have hqz : ‖w / (1 - z)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1mz)]
    exact hzw
  have hz_den : 1 - z - z ^ 2 ≠ 0 := one_sub_z_sub_z_sq_ne_zero_bivar hz
  have hzw_den : 1 - z - w ≠ 0 := by
    intro h0
    have heq : w = 1 - z := (sub_eq_zero.mp h0).symm
    rw [heq] at hzw
    exact lt_irrefl _ hzw
  let q : ℂ := w / (1 - z)
  have hB : HasSum (fun k : ℕ ↦ (1 / ((1 - z) ^ k * (1 - z - z ^ 2))) * w ^ k)
      ((1 - z) / ((1 - z - z ^ 2) * (1 - z - w))) := by
    have hgeo := (hasSum_geometric_of_norm_lt_one hqz).mul_left (1 / (1 - z - z ^ 2))
    convert hgeo using 1
    · ext k; rw [div_pow]; field_simp [h1mz, hz_den]
    · have h1mq : 1 - q ≠ 0 := one_sub_ne_zero_bivar hqz
      field_simp [h1mz, hz_den, hzw_den, h1mq]
  have hC_shift := hasSum_bivarSecondSummand hz hw hzw
  let gC : ℕ → ℂ := fun k ↦
    (if k < 2 then 0 else
      ∑ i ∈ Finset.range (k - 1), (fibSeq i : ℂ) / (1 - z) ^ (k - 1 - i)) * w ^ k
  have hC : HasSum gC (w ^ 2 / ((1 - w - w ^ 2) * (1 - z - w))) := by
    have hinit : ∑ i ∈ Finset.range 2, gC i = 0 := by
      simp [gC, Finset.sum_range_succ]
    rw [← add_zero (w ^ 2 / ((1 - w - w ^ 2) * (1 - z - w))), ← hinit, ← hasSum_nat_add_iff 2]
    refine hC_shift.congr_fun fun m ↦ ?_
    dsimp only [gC]
    have hnot : ¬ (m + 2 < 2) := by omega
    simp [hnot]
  have htot := hB.add hC
  have hw_den : 1 - w - w ^ 2 ≠ 0 := one_sub_z_sub_z_sq_ne_zero_bivar hw
  have hval : (1 - z) / ((1 - z - z ^ 2) * (1 - z - w)) +
      w ^ 2 / ((1 - w - w ^ 2) * (1 - z - w)) = bivarGenFun z w := by
    rw [bivarGenFun_apply]
    field_simp [hz_den, hw_den, hzw_den]
    ring
  rw [hval] at htot
  refine htot.congr_fun fun k ↦ ?_
  have hk_eval := (hasSum_binomiacci_mul_pow k hz).tsum_eq
  rw [hk_eval]
  dsimp only [gC]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk : k = 0 := by omega
    subst hk; simp
  · simp [pow_one]
  · have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hnot : ¬ k < 2 := by omega
    simp [hk0, hk1, hnot, add_mul]

/-- Counterexample showing that at `z = w = 1 / 4`, the second summand `C(z, w)` evaluates to
`w^2 / ((1 - w - w^2) * (1 - z - w)) = 2 / 11` and does not carry an extra `(1 - z - z^2)`
denominator factor (which would give `32 / 121`). -/
theorem bivar_second_summand_at_quarter_ne_extra_factor :
    (∑' m : ℕ,
      (∑ i ∈ Finset.range (m + 1),
        (fibSeq i : ℂ) / (1 - (1 / 4 : ℂ)) ^ (m + 1 - i)) * (1 / 4 : ℂ) ^ (m + 2)) ≠
      (1 / 4 : ℂ) ^ 2 /
        ((1 - (1 / 4 : ℂ) - (1 / 4 : ℂ) ^ 2) *
          (1 - (1 / 4 : ℂ) - (1 / 4 : ℂ) ^ 2) * (1 - (1 / 4 : ℂ) - (1 / 4 : ℂ))) := by
  have hq : ‖(1 / 4 : ℂ)‖ < (Real.sqrt 5 - 1) / 2 := by
    have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  have hzw : ‖(1 / 4 : ℂ)‖ < ‖1 - (1 / 4 : ℂ)‖ := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      show 1 - ((1 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [(hasSum_bivarSecondSummand hq hq hzw).tsum_eq]
  norm_num

/-- Absolute summability of the bivariate generating series `∑_{(k, n)} B_{k,n} z^n w^k` on its
maximal open Reinhardt domain `‖z‖ < (√5 - 1) / 2`, `‖w‖ < (√5 - 1) / 2`, `‖z‖ + ‖w‖ < 1`. -/
theorem summable_norm_bivar_binomiacci {z w : ℂ}
    (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) (hw : ‖w‖ < (Real.sqrt 5 - 1) / 2)
    (hzw : ‖z‖ + ‖w‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖(binomiacci p.1 p.2 : ℂ) * z ^ p.2 * w ^ p.1‖ := by
  have hz_r : ‖(‖z‖ : ℂ)‖ < (Real.sqrt 5 - 1) / 2 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  have hw_r : ‖(‖w‖ : ℂ)‖ < (Real.sqrt 5 - 1) / 2 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
  have hz1 : ‖z‖ < 1 := hz.trans goldenInv_lt_one_bivar
  have hzw_r : ‖(‖w‖ : ℂ)‖ < ‖1 - (‖z‖ : ℂ)‖ := by
    rw [show 1 - (‖z‖ : ℂ) = ((1 - ‖z‖ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w), Real.norm_of_nonneg (by linarith)]
    linarith
  have hiter_sum : Summable fun k : ℕ ↦
      (∑' n : ℕ, (binomiacci k n : ℂ) * (‖z‖ : ℂ) ^ n) * (‖w‖ : ℂ) ^ k :=
    (hasSum_rowGenFun_mul_pow hz_r hw_r hzw_r).summable
  have hrow_sum : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖(binomiacci k n : ℂ) * z ^ n * w ^ k‖ := fun k ↦ by
    have hmul := (summable_norm_binomiacci_mul_pow k hz).mul_right (‖w‖ ^ k)
    refine hmul.congr fun n ↦ ?_
    simp only [norm_mul, Complex.norm_natCast, norm_pow]
  have hterm_cast : ∀ k : ℕ,
      ((∑' n : ℕ, ‖(binomiacci k n : ℂ) * z ^ n * w ^ k‖ : ℝ) : ℂ) =
        (∑' n : ℕ, (binomiacci k n : ℂ) * (‖z‖ : ℂ) ^ n) * (‖w‖ : ℂ) ^ k := fun k ↦ by
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [norm_mul, Complex.norm_natCast, norm_pow]
    push_cast
    rfl
  have houter : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖(binomiacci k n : ℂ) * z ^ n * w ^ k‖ :=
    Complex.summable_ofReal.mp (hiter_sum.congr fun k ↦ (hterm_cast k).symm)
  exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hrow_sum, houter⟩

/-- Double-sum evaluation `∑_{(k, n) ∈ ℕ × ℕ} B_{k,n} z^n w^k = G(z, w)` on the maximal open
Reinhardt domain `‖z‖ < (√5 - 1) / 2`, `‖w‖ < (√5 - 1) / 2`, `‖z‖ + ‖w‖ < 1`. -/
theorem hasSum_bivar_binomiacci {z w : ℂ}
    (hz : ‖z‖ < (Real.sqrt 5 - 1) / 2) (hw : ‖w‖ < (Real.sqrt 5 - 1) / 2)
    (hzw : ‖z‖ + ‖w‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (binomiacci p.1 p.2 : ℂ) * z ^ p.2 * w ^ p.1)
      (bivarGenFun z w) := by
  have hzw' : ‖w‖ < ‖1 - z‖ := by
    have htri : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      simpa using this
    linarith
  have hsum_prod : Summable fun p : ℕ × ℕ ↦ (binomiacci p.1 p.2 : ℂ) * z ^ p.2 * w ^ p.1 :=
    Summable.of_norm (summable_norm_bivar_binomiacci hz hw hzw)
  have hiter := hasSum_rowGenFun_mul_pow hz hw hzw'
  exact hsum_prod.hasSum_iff.mpr (by
    rw [hsum_prod.tsum_prod]
    simpa [tsum_mul_right] using hiter.tsum_eq)

end Papers.arxiv_2503_17462
