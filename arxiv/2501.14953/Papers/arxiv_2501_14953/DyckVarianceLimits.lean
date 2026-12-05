module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Papers.arxiv_2501_14953.DyckPaths
public import Papers.arxiv_2501_14953.DyckLimits
public import Papers.arxiv_2501_14953.DyckPhaseLimits

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyck Walk Scaled-Variance Thermodynamic Limits

Exact second-moment identity at the critical fugacity `v = 1 / 2` and convergence of the scaled
excursion-count variance `(⟨N^2⟩_{S,v} - ⟨N⟩_{S,v}^2) / S` across all three phases `v < 1/2`,
`v = 1/2` (to `4 - π`), and `v > 1/2` (to `0`).

## Main declarations

- `dyckVariance`, `dyckVariance_def`, `dyckVariance_apply`, `dyckVariance_nonneg`: finite-size
  excursion-count variance and Cauchy--Schwarz nonnegativity.
- `dyckVariance_tendsto_lt_half`: subcritical limit `Var_S(v)/S → v / (-1 + v)^2` (`0 < v < 1/2`).
- `dyck_sum_N_sq_mul_two_pow`: exact second-moment identity at `v = 1/2`.
- `dyckVariance_tendsto_half`: critical limit `Var_S(1/2)/S → 4 - π` via sharp Wallis bounds.
- `dyckVariance_tendsto_gt_half`: supercritical limit `Var_S(v)/S → 0` (`v > 1/2`).

## Source correspondence

`arxiv-final.tex` (`arXiv:2501.14953v1`), Sec. 5 Eq. (50)
(ll. 492--504).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators

/-- Finite-size excursion-count variance `Var_S(v) = ⟨N^2⟩_{S,v} - ⟨N⟩_{S,v}^2`. -/
noncomputable def dyckVariance (S : ℕ) (v : ℝ) : ℝ :=
  dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2

/-- Unapplied definitional equation for `dyckVariance`. -/
theorem dyckVariance_def (S : ℕ) (v : ℝ) :
    dyckVariance S v = dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2 := by rfl

/-- Applied definitional equation for `dyckVariance`. -/
@[simp]
theorem dyckVariance_apply (S : ℕ) (v : ℝ) :
    dyckVariance S v = dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2 := by rfl

/-- Nonnegativity of the finite-size Dyck excursion variance for `S ≥ 1` and `v > 0`. -/
theorem dyckVariance_nonneg {S : ℕ} (hS : 1 ≤ S) {v : ℝ} (hv : 0 < v) :
    0 ≤ dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2 := by
  let w : ℕ → ℝ := fun N ↦
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N
  have hw_nn : ∀ N : ℕ, 0 ≤ w N := fun N ↦
    mul_nonneg (canonicalPartition_dyck_re_nonneg S N) (by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 S)
    (fun N ↦ Real.sqrt (w N)) (fun N ↦ (N : ℝ) * Real.sqrt (w N))
  have h1 : (∑ N ∈ Finset.Icc 1 S, Real.sqrt (w N) * ((N : ℝ) * Real.sqrt (w N))) =
      ∑ N ∈ Finset.Icc 1 S, (N : ℝ) * w N := Finset.sum_congr rfl fun N _ ↦ by
    rw [mul_left_comm, Real.mul_self_sqrt (hw_nn N), mul_comm]
  have h2 : (∑ N ∈ Finset.Icc 1 S, Real.sqrt (w N) ^ 2) =
      (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re := by
    rw [fixedParticlePartition_dyck_re]
    exact Finset.sum_congr rfl fun N _ ↦ Real.sq_sqrt (hw_nn N)
  have h3 : (∑ N ∈ Finset.Icc 1 S, ((N : ℝ) * Real.sqrt (w N)) ^ 2) =
      ∑ N ∈ Finset.Icc 1 S, (N : ℝ) ^ 2 * w N := Finset.sum_congr rfl fun N _ ↦ by
    rw [mul_pow, Real.sq_sqrt (hw_nn N)]
  rw [h1, h2, h3] at hcs
  have hcs' : (∑ N ∈ Finset.Icc 1 S, (N : ℝ) *
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N) ^ 2 ≤
      (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re *
        ∑ N ∈ Finset.Icc 1 S, (N : ℝ) ^ 2 *
          (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N := by
    simpa only [w, mul_assoc] using hcs
  have hZpos := fixedParticlePartition_dyck_pos hS hv
  rw [dyckMeanSqExcursions_def, dyckMeanExcursions_def, div_pow, sub_nonneg,
    div_le_div_iff₀ (sq_pos_of_pos hZpos) hZpos]
  exact (mul_le_mul_of_nonneg_right hcs' hZpos.le).trans_eq (by ring)

/-! ### Subcritical Regime `0 < v < 1 / 2` -/

private noncomputable def dyckTruncP0 (S : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range S, (dyckExcursionWeight (k + 1) : ℝ) * (x * (1 - x)) ^ k

private noncomputable def dyckTruncP1 (S : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range S, (dyckExcursionWeight (k + 1) : ℝ) * ((k : ℝ) * (x * (1 - x)) ^ (k - 1))

private noncomputable def dyckTruncP2 (S : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range S, (dyckExcursionWeight (k + 1) : ℝ) *
    ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (x * (1 - x)) ^ (k - 2))

private theorem hasDerivAt_dyckTruncP0 (S : ℕ) (x : ℝ) :
    HasDerivAt (dyckTruncP0 S) ((1 - 2 * x) * dyckTruncP1 S x) x := by
  have ht : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
      (by dsimp; ring)
  refine ((HasDerivAt.fun_sum (u := Finset.range S) fun k _ ↦
    (ht.pow k).const_mul (dyckExcursionWeight (k + 1) : ℝ))).congr_deriv ?_
  simp only [dyckTruncP1, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem hasDerivAt_dyckTruncP1 (S : ℕ) (x : ℝ) :
    HasDerivAt (dyckTruncP1 S) ((1 - 2 * x) * dyckTruncP2 S x) x := by
  have ht : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
      (by dsimp; ring)
  have hterm : ∀ k ∈ Finset.range S, HasDerivAt
      (fun y : ℝ ↦ (dyckExcursionWeight (k + 1) : ℝ) * ((k : ℝ) * (y * (1 - y)) ^ (k - 1)))
      ((dyckExcursionWeight (k + 1) : ℝ) *
        ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (x * (1 - x)) ^ (k - 2) * (1 - 2 * x)))) x := fun k _ ↦ by
    cases k with
    | zero => simpa using hasDerivAt_const x (0 : ℝ)
    | succ m =>
      rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
      exact (((ht.pow m).const_mul ((m + 1 : ℕ) : ℝ)).const_mul
        (dyckExcursionWeight (m + 2) : ℝ)).congr_deriv (by push_cast; ring)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  simp only [dyckTruncP2, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem dyckTruncP_bounds {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    ∃ M0 M1 M2 : ℝ, ∀ S : ℕ,
      |dyckTruncP0 S v| ≤ M0 ∧ |dyckTruncP1 S v| ≤ M1 ∧ |dyckTruncP2 S v| ≤ M2 := by
  let t : ℝ := v * (1 - v)
  have ht0 : 0 < t := mul_pos hv0 (by linarith)
  have ht4 : 4 * t < 1 := by dsimp [t]; nlinarith
  have h4tn : ‖4 * t‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hs0 : Summable fun m : ℕ ↦ (4 * t) ^ m := summable_geometric_of_lt_one (by positivity) ht4
  have hs1 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 h4tn).add hs0).congr fun m ↦ by
      simp only [pow_one]; push_cast; ring
  have hs2 : Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m :=
    ((((summable_pow_mul_geometric_of_norm_lt_one 2 h4tn).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 h4tn).mul_left 3)).add
      (hs0.mul_left 2))).congr fun m ↦ by simp only [pow_one]; push_cast; ring
  refine ⟨∑' m : ℕ, (4 * t) ^ m, 4 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m,
    16 * ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m, fun S ↦ ?_⟩
  have hP0_nn : 0 ≤ dyckTruncP0 S v :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0.le k)
  have hP1_nn : 0 ≤ dyckTruncP1 S v :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0.le _))
  have hP2_nn : 0 ≤ dyckTruncP2 S v :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg ht0.le _))
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg hP0_nn]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
      (hs0.sum_le_tsum (Finset.range S) fun _ _ ↦ by positivity)
    rw [dyckExcursionWeight_succ, mul_pow (4 : ℝ) t k]
    have hcat : (catalan k : ℝ) ≤ 4 ^ k := by exact_mod_cast catalan_le_four_pow k
    exact mul_le_mul_of_nonneg_right hcat (pow_nonneg ht0.le k)
  · rw [abs_of_nonneg hP1_nn]
    cases S with
    | zero => simp only [dyckTruncP1, Finset.range_zero, Finset.sum_empty]; positivity
    | succ S' =>
      have hle : dyckTruncP1 (S' + 1) v ≤
          4 * ∑ m ∈ Finset.range S', ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m := by
        rw [dyckTruncP1, Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Nat.add_sub_cancel, dyckExcursionWeight_succ]
        have hcat : (catalan (m + 1) : ℝ) ≤ 4 ^ (m + 1) := by
          exact_mod_cast catalan_le_four_pow (m + 1)
        calc (catalan (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * t ^ m)
            ≤ 4 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * t ^ m) := by gcongr
          _ = 4 * (((m + 1 : ℕ) : ℝ) * (4 * t) ^ m) := by
                rw [pow_succ', mul_pow (4 : ℝ) t m]; ring
      exact hle.trans (mul_le_mul_of_nonneg_left
        (hs1.sum_le_tsum (Finset.range S') fun _ _ ↦ by positivity) (by norm_num))
  · rw [abs_of_nonneg hP2_nn]
    rcases S with _ | _ | S'
    · simp only [dyckTruncP2, Finset.range_zero, Finset.sum_empty]; positivity
    · rw [show dyckTruncP2 1 v = 0 by simp [dyckTruncP2]]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
    · have hle : dyckTruncP2 (S' + 2) v ≤
          16 * ∑ m ∈ Finset.range S', ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m := by
        rw [dyckTruncP2, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [show m + 1 + 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega, dyckExcursionWeight_succ]
        have hcat : (catalan (m + 2) : ℝ) ≤ 4 ^ (m + 2) := by
          exact_mod_cast catalan_le_four_pow (m + 2)
        calc (catalan (m + 2) : ℝ) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * t ^ m)
            ≤ 4 ^ (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * t ^ m) := by gcongr
          _ = 16 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (4 * t) ^ m) := by
                rw [pow_add, mul_pow (4 : ℝ) t m]; ring
      exact hle.trans (mul_le_mul_of_nonneg_left
        (hs2.sum_le_tsum (Finset.range S') fun _ _ ↦ by positivity) (by norm_num))

/-- Subcritical scaled-variance limit
`lim_{S → ∞} (⟨N^2⟩_{S,v} - ⟨N⟩_{S,v}^2) / S = v / (-1 + v)^2` for `0 < v < 1 / 2` (Eq. (50)). -/
theorem dyckVariance_tendsto_lt_half {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    Filter.Tendsto
      (fun S : ℕ ↦ (dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2) / (S : ℝ))
      Filter.atTop (nhds (v / (-1 + v) ^ 2)) := by
  let Q0 : ℕ → ℝ → ℝ := fun S x ↦ 1 - x * dyckTruncP0 S x
  let Q1 : ℕ → ℝ → ℝ := fun S x ↦ -(dyckTruncP0 S x + x * ((1 - 2 * x) * dyckTruncP1 S x))
  let Q2 : ℕ → ℝ → ℝ := fun S x ↦
    -((2 - 6 * x) * dyckTruncP1 S x + x * (1 - 2 * x) ^ 2 * dyckTruncP2 S x)
  let R : ℕ → ℝ → ℝ := fun S x ↦ (-x * Q1 S x) / Q0 S x
  have hQ0_pos : ∀ (S : ℕ) {x : ℝ}, 1 ≤ S → 0 < x → x < 1 / 2 →
      (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (x⁻¹ : ℂ)).re *
        (x * (1 - x)) ^ S = Q0 S x ∧ 0 < Q0 S x := fun S x hS hx0 hx1 ↦ by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
    rw [Nat.add_comm 1 K] at hS ⊢
    have hid := dyck_lt_half_poly_id hx0 hx1 (K + 1)
    rw [dyckZ0_succ] at hid
    have hQp : 0 < Q0 (K + 1) x := by
      dsimp only [Q0, dyckTruncP0]; rw [← hid]
      exact mul_pos (fixedParticlePartition_dyck_pos hS hx0) (pow_pos (mul_pos hx0 (by linarith)) _)
    exact ⟨hid, hQp⟩
  have hQ0d : ∀ S x, HasDerivAt (Q0 S) (Q1 S x) x := fun S x ↦
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).mul (hasDerivAt_dyckTruncP0 S x))).congr_deriv
      (by dsimp only [Q1]; dsimp; ring)
  have hQ1d : ∀ S x, HasDerivAt (Q1 S) (Q2 S x) x := fun S x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ y * (1 - 2 * y)) (1 - 4 * x) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub
        ((hasDerivAt_id x).const_mul 2))).congr_deriv (by dsimp; ring)
    have hmul : HasDerivAt (fun y : ℝ ↦ y * ((1 - 2 * y) * dyckTruncP1 S y))
        ((1 - 4 * x) * dyckTruncP1 S x +
          x * (1 - 2 * x) * ((1 - 2 * x) * dyckTruncP2 S x)) x :=
      ((hlin.mul (hasDerivAt_dyckTruncP1 S x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (mul_assoc y _ _).symm)).congr_deriv (by ring)
    exact ((hasDerivAt_dyckTruncP0 S x).add hmul).neg.congr_deriv (by simp only [Q2]; ring)
  have hMeq : ∀ S ≥ 1, Set.EqOn (dyckMeanExcursions S)
      (fun x ↦ (S : ℝ) * ((1 - 2 * x) / (1 - x)) + R S x) (Set.Ioo 0 (1 / 2)) := fun S hS x hx ↦ by
    let Z : ℝ → ℝ := fun y ↦
      ∑ N ∈ Finset.Icc 1 S,
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * y⁻¹ ^ N
    have hZeq : ∀ y : ℝ,
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (y⁻¹ : ℂ)).re = Z y :=
      fun y ↦ fixedParticlePartition_dyck_re S y
    have hZd : HasDerivAt Z (deriv Z x) x := by
      simpa [Z] using (hasDerivAt_dyck_weighted S hx.1.ne' (fun _ ↦ 1)).differentiableAt.hasDerivAt
    have htd : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
        (by dsimp; ring)
    have hev_prod : (fun y : ℝ ↦ Z y * (y * (1 - y)) ^ S) =ᶠ[nhds x] Q0 S := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [← hZeq y]; exact (hQ0_pos S hS hy.1 hy.2).1
    have hder := ((hev_prod.hasDerivAt_iff.mpr (hQ0d S x)).unique (hZd.mul (htd.pow S))).symm
    have hZpos : 0 < Z x := by rw [← hZeq x]; exact fixedParticlePartition_dyck_pos hS hx.1
    have hmean : dyckMeanExcursions S x = -x * (deriv Z x / Z x) := by
      rw [← dyckMeanExcursions_eq_neg_mul_deriv_log hS hx.1]
      simp_rw [hZeq]
      rw [(hZd.log hZpos.ne').deriv]
    have ht_pos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have hQpos : 0 < Q0 S x := (hQ0_pos S hS hx.1 hx.2).2
    have hQS : Q0 S x = Z x * (x * (1 - x)) ^ S := by
      rw [← hZeq x]; exact (hQ0_pos S hS hx.1 hx.2).1.symm
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hden : Z x * (x * (1 - x)) ^ S ≠ 0 :=
      mul_ne_zero hZpos.ne' (pow_ne_zero S ht_pos.ne')
    have hlog_eq : deriv Z x / Z x =
        Q1 S x / Q0 S x - (S : ℝ) * (1 - 2 * x) / (x * (1 - x)) := by
      rw [eq_sub_iff_add_eq, hQS, div_add_div _ _ hZpos.ne' ht_pos.ne',
        div_eq_div_iff (mul_ne_zero hZpos.ne' ht_pos.ne') hden]
      obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
      have hpowS : (x * (1 - x)) ^ (1 + K) = (x * (1 - x)) * (x * (1 - x)) ^ K := by
        rw [Nat.add_comm 1 K, pow_succ']
      rw [show (1 + K - 1 : ℕ) = K by omega,
        show ((1 + K : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) by rw [Nat.add_comm], hpowS] at hder
      rw [hpowS, show ((1 + K : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) by rw [Nat.add_comm]]
      linear_combination (Z x * (x * (1 - x))) * hder
    rw [hmean, hlog_eq]; dsimp [R]
    field_simp [hx.1.ne', h1x, hQpos.ne']; ring
  obtain ⟨M0, M1, M2, hM⟩ := dyckTruncP_bounds hv0 hv1
  let C : ℝ := v * ((M0 + v * |1 - 2 * v| * M1 +
      v * (|2 - 6 * v| * M1 + v * (1 - 2 * v) ^ 2 * M2)) * (1 + v * M0) +
    v * (M0 + v * |1 - 2 * v| * M1) ^ 2)
  have hQ0_lim : Filter.Tendsto (fun S : ℕ ↦ Q0 S v) Filter.atTop
      (nhds ((1 - 2 * v) / (1 - v))) := by
    refine (dyck_lt_half_tendsto_prod hv0 hv1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    exact (hQ0_pos S hS hv0 hv1).1
  have hL_ne : ((1 - 2 * v) / (1 - v)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_pos (by linarith) (by linarith)).ne'
  have hzero : Filter.Tendsto (fun S : ℕ ↦ C / ((S : ℝ) * Q0 S v ^ 2))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun S : ℕ ↦ (S : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hquot := ((tendsto_const_nhds (x := C)).div (hQ0_lim.pow 2) hL_ne).mul hinv
    rw [mul_zero] at hquot
    refine hquot.congr fun S ↦ ?_
    simp only [Pi.div_apply]; ring
  have hsub : Filter.Tendsto
      (fun S : ℕ ↦ (dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2) / (S : ℝ) -
        v / (-1 + v) ^ 2) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    rw [sub_zero, Real.norm_eq_abs, ← dyckVariance_eq_neg_mul_deriv hS hv0]
    have hev_M : dyckMeanExcursions S =ᶠ[nhds v]
        (fun x ↦ (S : ℝ) * ((1 - 2 * x) / (1 - x)) + R S x) := by
      filter_upwards [Ioo_mem_nhds hv0 hv1] with x hx; exact hMeq S hS hx
    have h1v : 1 - v ≠ 0 := by linarith
    have hd_main : HasDerivAt (fun x : ℝ ↦ (S : ℝ) * ((1 - 2 * x) / (1 - x)))
        ((S : ℝ) * (-1 / (1 - v) ^ 2)) v := by
      have hdq : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) / (1 - x)) (-1 / (1 - v) ^ 2) v :=
        (((hasDerivAt_const v 1).sub ((hasDerivAt_id v).const_mul 2)).div
          ((hasDerivAt_const v 1).sub (hasDerivAt_id v)) h1v).congr_deriv
          (by dsimp; field_simp [h1v]; ring)
      exact hdq.const_mul (S : ℝ)
    have hd_num : HasDerivAt (fun x : ℝ ↦ -x * Q1 S x) (-(Q1 S v + v * Q2 S v)) v :=
      ((hasDerivAt_id v).neg.mul (hQ1d S v)).congr_deriv (by simp; ring)
    have hQpos := (hQ0_pos S hS hv0 hv1).2
    have hd_R : HasDerivAt (R S)
        ((-(Q1 S v + v * Q2 S v) * Q0 S v - (-v * Q1 S v) * Q1 S v) / Q0 S v ^ 2) v :=
      hd_num.div (hQ0d S v) hQpos.ne'
    have hderiv_M : deriv (dyckMeanExcursions S) v =
        (S : ℝ) * (-1 / (1 - v) ^ 2) +
          (-(Q1 S v + v * Q2 S v) * Q0 S v - (-v * Q1 S v) * Q1 S v) / Q0 S v ^ 2 := by
      rw [hev_M.deriv_eq]; exact (hd_main.add hd_R).deriv
    have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff_eq : -v * deriv (dyckMeanExcursions S) v / (S : ℝ) - v / (-1 + v) ^ 2 =
        (-v * ((-(Q1 S v + v * Q2 S v) * Q0 S v - (-v * Q1 S v) * Q1 S v) / Q0 S v ^ 2)) /
          (S : ℝ) := by
      rw [hderiv_M, show (-1 + v) ^ 2 = (1 - v) ^ 2 by ring]; field_simp [hS0, h1v]; ring
    rw [hdiff_eq]
    obtain ⟨hB0, hB1, hB2⟩ := hM S
    have hM0 : 0 ≤ M0 := (abs_nonneg _).trans hB0
    have hM1 : 0 ≤ M1 := (abs_nonneg _).trans hB1
    have hM2 : 0 ≤ M2 := (abs_nonneg _).trans hB2
    have hQ0_le : |Q0 S v| ≤ 1 + v * M0 := by
      calc |Q0 S v| ≤ |(1 : ℝ)| + |v * dyckTruncP0 S v| := abs_sub 1 _
        _ = 1 + v * |dyckTruncP0 S v| := by rw [abs_one, abs_mul, abs_of_pos hv0]
        _ ≤ 1 + v * M0 := by gcongr
    have hQ1_le : |Q1 S v| ≤ M0 + v * |1 - 2 * v| * M1 := by
      calc |Q1 S v| = |dyckTruncP0 S v + v * ((1 - 2 * v) * dyckTruncP1 S v)| := abs_neg _
        _ ≤ |dyckTruncP0 S v| + |v * ((1 - 2 * v) * dyckTruncP1 S v)| := abs_add_le _ _
        _ = |dyckTruncP0 S v| + v * (|1 - 2 * v| * |dyckTruncP1 S v|) := by
              rw [abs_mul, abs_of_pos hv0, abs_mul]
        _ ≤ M0 + v * (|1 - 2 * v| * M1) := by gcongr
        _ = M0 + v * |1 - 2 * v| * M1 := by ring
    have hQ2_le : |Q2 S v| ≤ |2 - 6 * v| * M1 + v * (1 - 2 * v) ^ 2 * M2 := by
      calc |Q2 S v| = |(2 - 6 * v) * dyckTruncP1 S v +
            v * (1 - 2 * v) ^ 2 * dyckTruncP2 S v| := abs_neg _
        _ ≤ |(2 - 6 * v) * dyckTruncP1 S v| + |v * (1 - 2 * v) ^ 2 * dyckTruncP2 S v| :=
              abs_add_le _ _
        _ = |2 - 6 * v| * |dyckTruncP1 S v| + v * (1 - 2 * v) ^ 2 * |dyckTruncP2 S v| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv0, abs_of_nonneg (sq_nonneg (1 - 2 * v))]
        _ ≤ |2 - 6 * v| * M1 + v * (1 - 2 * v) ^ 2 * M2 := by gcongr
    have hnum_le : |(-(Q1 S v + v * Q2 S v) * Q0 S v - (-v * Q1 S v) * Q1 S v)| ≤ C / v := by
      calc |(-(Q1 S v + v * Q2 S v) * Q0 S v - (-v * Q1 S v) * Q1 S v)|
          ≤ |(-(Q1 S v + v * Q2 S v) * Q0 S v)| + |((-v * Q1 S v) * Q1 S v)| := abs_sub _ _
        _ = (|Q1 S v + v * Q2 S v|) * |Q0 S v| + v * |Q1 S v| ^ 2 := by
              rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_neg, abs_of_pos hv0, sq]; ring
        _ ≤ (|Q1 S v| + v * |Q2 S v|) * |Q0 S v| + v * |Q1 S v| ^ 2 := by
              gcongr; simpa [abs_mul, abs_of_pos hv0] using abs_add_le (Q1 S v) (v * Q2 S v)
        _ ≤ ((M0 + v * |1 - 2 * v| * M1) + v * (|2 - 6 * v| * M1 + v * (1 - 2 * v) ^ 2 * M2)) *
              (1 + v * M0) + v * (M0 + v * |1 - 2 * v| * M1) ^ 2 := by gcongr
        _ = C / v := by dsimp [C]; field_simp [hv0.ne']
    have hS_abs : |(S : ℝ)| = (S : ℝ) := abs_of_nonneg (Nat.cast_nonneg S)
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hv0, abs_div,
      abs_of_nonneg (sq_nonneg (Q0 S v)), hS_abs]
    calc v * (|(-(Q1 S v + v * Q2 S v) * Q0 S v - (-v * Q1 S v) * Q1 S v)| / Q0 S v ^ 2) /
          (S : ℝ)
        ≤ v * ((C / v) / Q0 S v ^ 2) / (S : ℝ) := by gcongr
      _ = C / ((S : ℝ) * Q0 S v ^ 2) := by field_simp [hv0.ne']
  have hadd := hsub.add (tendsto_const_nhds (x := v / (-1 + v) ^ 2))
  rw [zero_add] at hadd
  exact hadd.congr fun S ↦ by simp only [sub_add_cancel]

/-! ### Critical Regime `v = 1 / 2` -/

private theorem ring_choose_neg_three_halves (S : ℕ) :
    Ring.choose (-3 / 2 : ℝ) S * (-4 : ℝ) ^ S =
      ((2 * S + 1 : ℕ) : ℝ) * (Nat.choose (2 * S) S : ℝ) := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hS1 : ((S + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero S)
    have hstep : Ring.choose (-3 / 2 : ℝ) (S + 1) =
        Ring.choose (-3 / 2 : ℝ) S * (((-3 / 2 : ℝ) - (S : ℝ)) / ((S + 1 : ℕ) : ℝ)) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_zero, pow_one, smul_eq_mul, smul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]; ring
    have hcb := Nat.succ_mul_centralBinom_succ S
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
    have hcb_r : ((S + 1 : ℕ) : ℝ) * (Nat.choose (2 * (S + 1)) (S + 1) : ℝ) =
        2 * (2 * (S : ℝ) + 1) * (Nat.choose (2 * S) S : ℝ) := by exact_mod_cast hcb
    rw [hstep, pow_succ (-4 : ℝ) S, show Ring.choose (-3 / 2 : ℝ) S *
        ((-3 / 2 - (S : ℝ)) / ((S + 1 : ℕ) : ℝ)) * ((-4 : ℝ) ^ S * -4) =
      (Ring.choose (-3 / 2 : ℝ) S * (-4 : ℝ) ^ S) *
        (2 * (2 * (S : ℝ) + 3) / ((S + 1 : ℕ) : ℝ)) by field_simp [hS1]; ring, ih]
    push_cast at hcb_r ⊢; field_simp [hS1]
    rw [show 2 * ((S : ℝ) + 1) + 1 = 2 * (S : ℝ) + 3 by ring]
    linear_combination -(2 * (S : ℝ) + 3) * hcb_r

private theorem hasSum_centralBinom_three_halves {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun S : ℕ ↦ ((2 * S + 1 : ℕ) : ℂ) * (Nat.choose (2 * S) S : ℂ) * z ^ S)
      ((1 - 4 * z) ^ ((-3 / 2 : ℝ) : ℂ)) := by
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := ((-3 / 2 : ℝ) : ℂ))
  let w : ℂ := -4 * z
  have hw_mem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simp only [w, norm_mul, norm_neg, Complex.norm_ofNat]; linarith
  have hsum := hfps.hasSum_sub hw_mem
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ← Complex.ofReal_choose] at hsum
  convert hsum using 1
  · ext S
    have hrc : ((Ring.choose (-3 / 2 : ℝ) S : ℝ) : ℂ) * (-4 : ℂ) ^ S =
        ((2 * S + 1 : ℕ) : ℂ) * (Nat.choose (2 * S) S : ℂ) := by
      exact_mod_cast ring_choose_neg_three_halves S
    rw [← hrc]; simp only [w, mul_pow]; ring
  · rw [show (1 : ℂ) + w = 1 - 4 * z by simp only [w]; ring]

private theorem hasSum_nat_sq_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun p : ℕ ↦ (p : ℂ) ^ 2 * w ^ p) (w * (1 + w) * (1 - w)⁻¹ ^ 3) := by
  have hgeom := hasSum_geometric_of_norm_lt_one hw
  have hodd_sum : HasSum (fun j : ℕ ↦ (2 * (j : ℂ) + 1) * w ^ j)
      ((1 + w) * (1 - w)⁻¹ ^ 2) := by
    have h2 := ((hasSum_nat_mul_pow hw).mul_left 2).add hgeom
    refine h2.congr_fun (fun j ↦ by ring) |>.trans_eq ?_
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖w‖ = 1 := by rw [← h, norm_one]
      linarith
    field_simp [h1w]; ring
  have hnorm_odd : Summable fun j : ℕ ↦ ‖(2 * (j : ℂ) + 1) * w ^ j‖ := by
    have hwn : ‖‖w‖‖ < 1 := by simpa using hw
    have hs1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hwn).mul_left 2
    have hs0 := summable_geometric_of_lt_one (norm_nonneg w) hw
    have hle : ∀ j : ℕ, ‖(2 * (j : ℂ) + 1) * w ^ j‖ ≤ 2 * ((j : ℝ) ^ 1 * ‖w‖ ^ j) + ‖w‖ ^ j :=
      fun j ↦ by
        calc ‖(2 * (j : ℂ) + 1) * w ^ j‖
            ≤ (‖(2 * (j : ℂ))‖ + ‖(1 : ℂ)‖) * ‖w ^ j‖ := by
                rw [norm_mul]; gcongr; exact norm_add_le _ _
          _ = 2 * ((j : ℝ) ^ 1 * ‖w‖ ^ j) + ‖w‖ ^ j := by
                simp [norm_pow]; ring
    exact (hs1.add hs0).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hsum_odd : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (2 * (j : ℂ) + 1) =
      ((k + 1 : ℕ) : ℂ) ^ 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hmul : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 2 * w ^ k)
      ((1 + w) * (1 - w)⁻¹ ^ 3) := by
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_odd hgeom.summable.norm
    rw [hodd_sum.tsum_eq, hgeom.tsum_eq,
      show (1 + w) * (1 - w)⁻¹ ^ 2 * (1 - w)⁻¹ = (1 + w) * (1 - w)⁻¹ ^ 3 by ring] at hprod
    have hterm : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (2 * (j : ℂ) + 1) * w ^ j * w ^ (k - j) =
        ((k + 1 : ℕ) : ℂ) ^ 2 * w ^ k := fun k ↦
      calc ∑ j ∈ Finset.range (k + 1), (2 * (j : ℂ) + 1) * w ^ j * w ^ (k - j)
          = ∑ j ∈ Finset.range (k + 1), (2 * (j : ℂ) + 1) * w ^ k :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [mul_assoc, ← pow_add,
                  Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
        _ = (∑ j ∈ Finset.range (k + 1), (2 * (j : ℂ) + 1)) * w ^ k :=
              (Finset.sum_mul _ _ _).symm
        _ = ((k + 1 : ℕ) : ℂ) ^ 2 * w ^ k := by rw [hsum_odd k]
    exact hprod.congr_fun fun k ↦ (hterm k).symm
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero,
    zero_mul, sub_zero]
  exact ((hmul.mul_left w).congr_fun fun k ↦ by rw [pow_succ]; ring).trans_eq (by ring)

private theorem summable_dyck_N_sq_mul_two_pow_double {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun x : ℕ × ℕ ↦
      ‖(x.2 : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 *
        2 ^ x.2 * z ^ x.1‖ := by
  let r : ℝ := 1 - Real.sqrt (1 - 4 * ‖z‖)
  have hr0 : 0 ≤ r := sub_nonneg.mpr <|
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [norm_nonneg z]⟩
  have hr1 : r < 1 := sub_lt_self _ <| Real.sqrt_pos.mpr <| by linarith
  have hrow : ∀ p : ℕ, HasSum
      (fun n : ℕ ↦ ‖(p : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p *
        2 ^ p * z ^ n‖) ((p : ℝ) ^ 2 * r ^ p) := fun p ↦ by
    have hpow := Complex.reCLM.hasSum (hasSum_dyck_pow (z := (‖z‖ : ℂ)) (by simpa using hz) p)
    rw [dyckExcursionGenFun_apply, show (1 : ℂ) - 4 * (‖z‖ : ℂ) = (((1 - 4 * ‖z‖ : ℝ) : ℂ)) by
      push_cast; rfl, ← Complex.ofReal_cpow (by linarith [norm_nonneg z]),
      ← Real.sqrt_eq_rpow] at hpow
    have hre_f : (((1 - ((Real.sqrt (1 - 4 * ‖z‖) : ℝ) : ℂ)) / 2) ^ p).re =
        ((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2) ^ p := by
      rw [show (1 - ((Real.sqrt (1 - 4 * ‖z‖) : ℝ) : ℂ)) / 2 =
        (((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.reCLM_apply, hre_f] at hpow
    rw [show (p : ℝ) ^ 2 * r ^ p =
        ((p : ℝ) ^ 2 * 2 ^ p) * ((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2) ^ p by
      dsimp [r]; rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]]
    refine (hpow.mul_left ((p : ℝ) ^ 2 * 2 ^ p)).congr_fun fun n ↦ ?_
    have hnorm_c : ‖canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p‖ =
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p).re := by
      rw [Complex.norm_def, Complex.normSq_apply, canonicalPartition_dyck_im_zero, mul_zero,
        add_zero, Real.sqrt_mul_self (canonicalPartition_dyck_re_nonneg n p)]
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hnorm_c]; ring
  have hcol : Summable fun p : ℕ ↦
      ∑' n : ℕ, ‖(p : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p *
        2 ^ p * z ^ n‖ := by
    simp_rw [fun p ↦ (hrow p).tsum_eq]
    exact summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg hr0]; exact hr1 : ‖r‖ < 1)
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
    ⟨fun p ↦ (hrow p).summable, hcol⟩)

private theorem dyck_N_sq_mul_two_pow_hasSum {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦
      (∑ p ∈ Finset.range (n + 1),
        (p : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p * 2 ^ p) *
        z ^ n)
      (2 * (1 - 4 * z) ^ ((-3 / 2 : ℝ) : ℂ) - 3 * (1 - 4 * z)⁻¹ +
        (1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ)) := by
  have hg : Summable fun x : ℕ × ℕ ↦
      (x.2 : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 *
        2 ^ x.2 * z ^ x.1 := (summable_dyck_N_sq_mul_two_pow_double hz).of_norm
  have hgS : HasSum (fun n : ℕ ↦
        (∑ p ∈ Finset.range (n + 1), (p : ℂ) ^ 2 *
          canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p * 2 ^ p) * z ^ n)
      (∑' x : ℕ × ℕ, (x.2 : ℂ) ^ 2 *
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * 2 ^ x.2 * z ^ x.1) := by
    refine hg.hasSum.prod_fiberwise fun n ↦ ?_
    rw [Finset.sum_mul]
    refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
    simp only [Finset.mem_range, not_lt] at hp; simp [canonicalPartition_eq_zero_of_lt _ hp]
  let w : ℂ := 2 * dyckExcursionGenFun z
  have hw : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith [norm_dyckExcursionGenFun_lt_half hz]
  have hgp : HasSum (fun p : ℕ ↦ (p : ℂ) ^ 2 * w ^ p)
      (∑' x : ℕ × ℕ, (x.2 : ℂ) ^ 2 *
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * 2 ^ x.2 * z ^ x.1) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hg.hasSum).prod_fiberwise fun p ↦ ?_
    rw [mul_pow, ← mul_assoc]
    refine ((hasSum_dyck_pow hz p).mul_left ((p : ℂ) ^ 2 * 2 ^ p)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
  have h14_ne : 1 - 4 * z ≠ 0 := fun h0 ↦ by
    have hnorm4 : ‖4 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
    rw [show (4 * z : ℂ) = 1 by linear_combination -h0, norm_one] at hnorm4
    exact lt_irrefl 1 hnorm4
  let u : ℂ := (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)
  have hu_ne : u ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr h14_ne
  have hu_eq : 1 - w = u := by simp only [w, u, dyckExcursionGenFun_apply]; ring
  have hu_inv : u⁻¹ = (1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ) := by
    dsimp [u]; rw [← Complex.cpow_neg]; norm_num
  have hu2 : u ^ 2 = 1 - 4 * z := by
    dsimp [u]; rw [← Complex.cpow_nat_mul]; norm_num
  have hu_inv2 : u⁻¹ ^ 2 = (1 - 4 * z)⁻¹ := by rw [← hu2]; field_simp [hu_ne]
  have hu_inv3 : u⁻¹ ^ 3 = (1 - 4 * z) ^ ((-3 / 2 : ℝ) : ℂ) := by
    dsimp [u]; rw [inv_pow, ← Complex.cpow_nat_mul, ← Complex.cpow_neg]
    congr 1; push_cast; ring
  have hval : w * (1 + w) * (1 - w)⁻¹ ^ 3 =
      2 * (1 - 4 * z) ^ ((-3 / 2 : ℝ) : ℂ) - 3 * (1 - 4 * z)⁻¹ +
        (1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ) := by
    rw [← hu_inv, ← hu_inv2, ← hu_inv3, hu_eq, show w = 1 - u by linear_combination -hu_eq]
    field_simp [hu_ne]; ring
  rw [← hval, ← hgp.unique (hasSum_nat_sq_mul_pow hw)]; exact hgS

/-- Exact second-moment excursion sum
`∑_{N=1}^S N^2 Z_{S,N} 2^N = (4S + 3) choose(2S, S) - 3 · 4^S` at `v = 1 / 2`. -/
theorem dyck_sum_N_sq_mul_two_pow (S : ℕ) :
    ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) ^ 2 * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * 2 ^ N =
      (4 * (S : ℝ) + 3) * (Nat.choose (2 * S) S : ℝ) - 3 * (4 : ℝ) ^ S := by
  let Z2 : ℕ → ℂ := fun n ↦ ∑ p ∈ Finset.range (n + 1),
    (p : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p * 2 ^ p
  have hcoeff : Z2 S = (4 * (S : ℂ) + 3) * (Nat.choose (2 * S) S : ℂ) - 3 * (4 : ℂ) ^ S := by
    refine hasSum_pow_coeff_eq
      (a := Z2) (b := fun n ↦ (4 * (n : ℂ) + 3) * (Nat.choose (2 * n) n : ℂ) - 3 * (4 : ℂ) ^ n)
      (r := 1 / 4) (by norm_num) (fun _ hz ↦ dyck_N_sq_mul_two_pow_hasSum hz)
      (fun z hz ↦ ?_) S
    have h4z : ‖4 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
    have hgeom := (hasSum_geometric_of_norm_lt_one h4z).congr_fun fun n ↦ by rw [mul_pow]
    exact (((((hasSum_centralBinom_three_halves hz).mul_left 2).sub
      (hgeom.mul_left 3)).add (hasSum_centralBinom hz))).congr_fun fun n ↦ by push_cast; ring
  have hre := congrArg Complex.re hcoeff
  have h4 : ((4 : ℂ) ^ S).re = (4 : ℝ) ^ S := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by rfl, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hL : (4 * (S : ℂ) + 3) * (Nat.choose (2 * S) S : ℂ) - 3 * (4 : ℂ) ^ S =
      (((4 * (S : ℝ) + 3) * (Nat.choose (2 * S) S : ℝ) - 3 * (4 : ℝ) ^ S : ℝ) : ℂ) := by
    push_cast; rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by rfl, ← Complex.ofReal_pow]
  rw [hL, Complex.ofReal_re] at hre
  rw [← hre]
  simp only [Z2, Complex.re_sum, Finset.sum_range_succ', Nat.cast_zero, zero_pow two_ne_zero,
    zero_mul, add_zero]
  refine Finset.sum_nbij' (fun N ↦ N - 1) (fun k ↦ k + 1)
    (fun _ hN ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hN ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
    (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega) (fun _ _ ↦ by omega) fun N hN ↦ ?_
  rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hN).1,
    show ((N : ℕ) : ℂ) ^ 2 * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N *
        (2 : ℂ) ^ N = canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N *
        (((N : ℝ) ^ 2 * 2 ^ N : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring

/-- Critical scaled-variance limit
`lim_{S → ∞} (⟨N^2⟩_{S,1/2} - ⟨N⟩_{S,1/2}^2) / S = 4 - π` (repaired Eq. (50)). -/
theorem dyckVariance_tendsto_half :
    Filter.Tendsto
      (fun S : ℕ ↦
        (dyckMeanSqExcursions S (1 / 2) - dyckMeanExcursions S (1 / 2) ^ 2) / (S : ℝ))
      Filter.atTop (nhds (4 - Real.pi)) := by
  let R : ℕ → ℝ := fun S ↦ (4 : ℝ) ^ S / (Nat.choose (2 * S) S : ℝ)
  have hR_lim : Filter.Tendsto (fun S : ℕ ↦ R S ^ 2 / (S : ℝ)) Filter.atTop (nhds Real.pi) := by
    have hhi : Filter.Tendsto (fun S : ℕ ↦ Real.pi * (1 + (2 * (S : ℝ))⁻¹))
        Filter.atTop (nhds Real.pi) := by
      have hinv : Filter.Tendsto (fun S : ℕ ↦ (2 * (S : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa using (tendsto_const_nhds (x := Real.pi)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
      have hcb_pos : (0 : ℝ) < Nat.choose (2 * S) S := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hup := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hS
      have hrt : Real.sqrt (Real.pi * (S : ℝ)) < R S := by
        dsimp [R]; rwa [lt_div_iff₀ hcb_pos, ← lt_div_iff₀' (Real.sqrt_pos.mpr (by positivity))]
      have hsq : Real.pi * (S : ℝ) < R S ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ Real.pi * (S : ℝ))]
        exact pow_lt_pow_left₀ hrt (Real.sqrt_nonneg _) two_ne_zero
      exact (le_div_iff₀ hSpos).mpr hsq.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
      have hcb_pos : (0 : ℝ) < Nat.choose (2 * S) S := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hlo := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose S
      have hrt : R S < Real.sqrt (Real.pi * ((S : ℝ) + 1 / 2)) := by
        dsimp [R]
        rw [div_lt_iff₀ hcb_pos, ← div_lt_iff₀' (Real.sqrt_pos.mpr (by positivity))]
        exact hlo
      have hsq : R S ^ 2 < Real.pi * ((S : ℝ) + 1 / 2) := by
        have hR0 : 0 ≤ R S := by dsimp [R]; positivity
        calc R S ^ 2 < (Real.sqrt (Real.pi * ((S : ℝ) + 1 / 2))) ^ 2 :=
              pow_lt_pow_left₀ hrt hR0 two_ne_zero
          _ = Real.pi * ((S : ℝ) + 1 / 2) := Real.sq_sqrt (by positivity)
      rw [div_le_iff₀ hSpos]
      calc R S ^ 2 ≤ Real.pi * ((S : ℝ) + 1 / 2) := hsq.le
        _ = Real.pi * (1 + (2 * (S : ℝ))⁻¹) * (S : ℝ) := by field_simp [hSpos.ne']
  have hR_div_S : Filter.Tendsto (fun S : ℕ ↦ R S / (S : ℝ)) Filter.atTop (nhds 0) := by
    have hsq_lim : Filter.Tendsto (fun S : ℕ ↦ (R S ^ 2 / (S : ℝ)) / (S : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using hR_lim.div_atTop tendsto_natCast_atTop_atTop
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hR0 : 0 ≤ R S := by dsimp [R]; positivity
    simp only [Function.comp_apply]
    rw [div_div, ← sq, ← div_pow, Real.sqrt_sq (div_nonneg hR0 hSpos.le)]
  have h2_lim : Filter.Tendsto (fun S : ℕ ↦ (2 : ℝ) / (S : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb := ((tendsto_const_nhds (x := (4 : ℝ))).sub hR_lim).add (h2_lim.sub hR_div_S)
  rw [sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hcb_pos : (0 : ℝ) < Nat.choose (2 * S) S := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℂ) = 2 := by norm_num
  have hmean : dyckMeanExcursions S (1 / 2) = R S - 1 := by
    rw [dyckMeanExcursions_def, hinv2, fixedParticlePartition_dyck_two hS, Complex.natCast_re,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, dyck_sum_N_mul_two_pow S]
    dsimp [R]; field_simp [hcb_pos.ne']
  have hmsq : dyckMeanSqExcursions S (1 / 2) = 4 * (S : ℝ) + 3 - 3 * R S := by
    rw [dyckMeanSqExcursions_def, hinv2, fixedParticlePartition_dyck_two hS, Complex.natCast_re,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, dyck_sum_N_sq_mul_two_pow S]
    dsimp [R]; field_simp [hcb_pos.ne']
  rw [hmsq, hmean]; field_simp [hSpos.ne']; ring

/-! ### Supercritical Regime `1 / 2 < v` -/

private theorem summable_succ_cube_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 3 * r ^ m := by
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h0 := summable_geometric_of_lt_one hr0 hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hrn
  exact (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).congr fun m ↦ by
    simp only [pow_one]; push_cast; ring

/-- Supercritical scaled-variance limit
`lim_{S → ∞} (⟨N^2⟩_{S,v} - ⟨N⟩_{S,v}^2) / S = 0` for `v > 1 / 2` (Eq. (50)). -/
theorem dyckVariance_tendsto_gt_half {v : ℝ} (hv : 1 / 2 < v) :
    Filter.Tendsto
      (fun S : ℕ ↦ (dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2) / (S : ℝ))
      Filter.atTop (nhds 0) := by
  have hv0 : 0 < v := by linarith
  let r : ℝ := (2 * v)⁻¹
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsum := summable_succ_cube_mul_pow hr0 hr1
  let B3 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 3 * r ^ m
  have hup : Filter.Tendsto (fun S : ℕ ↦ B3 / (S : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    exact div_nonneg (dyckVariance_nonneg hS hv0) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (catalan (S - 1) : ℝ) * v⁻¹ :=
      mul_pos (Nat.cast_pos.mpr (catalan_pos (S - 1))) (inv_pos.mpr hv0)
    have hnum_le : ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) ^ 2 * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          v⁻¹ ^ N ≤ (catalan (S - 1) : ℝ) * v⁻¹ * B3 := by
      calc ∑ N ∈ Finset.Icc 1 S,
            (N : ℝ) ^ 2 * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
              v⁻¹ ^ N
          ≤ ∑ N ∈ Finset.Icc 1 S,
              ((catalan (S - 1) : ℝ) * v⁻¹) * ((N : ℝ) ^ 3 * r ^ (N - 1)) := by
            refine Finset.sum_le_sum fun N hN ↦ ?_
            obtain ⟨hN1, hNS⟩ := Finset.mem_Icc.mp hN
            have hle := canonicalPartition_dyck_le_dyadic hS hN1 hNS
            have hNpow : v⁻¹ ^ N = v⁻¹ * v⁻¹ ^ (N - 1) := by
              nth_rw 1 [← Nat.sub_add_cancel hN1]; rw [pow_succ']
            have hterm : (N : ℝ) ^ 2 *
                (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N ≤
                (N : ℝ) ^ 2 * ((N : ℝ) * (2 : ℝ)⁻¹ ^ (N - 1) * (catalan (S - 1) : ℝ)) *
                  v⁻¹ ^ N := by gcongr
            refine hterm.trans_eq ?_; rw [hNpow]; dsimp [r]; rw [mul_inv, mul_pow]; ring
        _ = ((catalan (S - 1) : ℝ) * v⁻¹) *
              ∑ N ∈ Finset.Icc 1 S, (N : ℝ) ^ 3 * r ^ (N - 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((catalan (S - 1) : ℝ) * v⁻¹) * B3 := by
            gcongr
            have hsum_eq : ∑ N ∈ Finset.Icc 1 S, (N : ℝ) ^ 3 * r ^ (N - 1) =
                ∑ m ∈ Finset.range S, ((m + 1 : ℕ) : ℝ) ^ 3 * r ^ m := by
              refine Finset.sum_nbij' (fun N ↦ N - 1) (fun m ↦ m + 1)
                (fun _ hN ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hN ⊢; omega)
                (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
                (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega)
                (fun _ _ ↦ by omega) fun N hN ↦ by
                  rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hN).1]
            rw [hsum_eq]
            exact hsum.sum_le_tsum (Finset.range S) fun _ _ ↦ by positivity
    have hmsq_le : dyckMeanSqExcursions S v ≤ B3 := by
      rw [dyckMeanSqExcursions_def]
      calc _ ≤ ((catalan (S - 1) : ℝ) * v⁻¹ * B3) / ((catalan (S - 1) : ℝ) * v⁻¹) :=
            div_le_div₀ (by positivity) hnum_le hden_pos (dyck_ge_catalan_mul_inv hS hv0)
        _ = B3 := mul_div_cancel_left₀ B3 hden_pos.ne'
    have hvar_le : dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2 ≤ B3 := by
      linarith [sq_nonneg (dyckMeanExcursions S v)]
    exact div_le_div_of_nonneg_right hvar_le hSpos.le

end Papers.arxiv_2501_14953
