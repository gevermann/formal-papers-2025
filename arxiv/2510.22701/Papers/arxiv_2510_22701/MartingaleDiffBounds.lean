module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2510_22701.EfronSteinResampling
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.ExpTailBounds
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.MartingaleDecomp

/-!
# Resampling and Martingale Difference Moment Bounds

Polynomial decay moment estimates for the resampled bulk cost differences $W_{n,2} - W_{n,2}^k$
(Lemma 3.1) and the martingale differences $\widehat{\Delta}_{n,k}$ (Lemma 3.6) under standard
Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.integral_abs_bulkCost_sub_pow_le`,
  `Papers.arxiv_2510_22701.integral_bulkCost_sub_pow_le`: resampling moment bound (Lemma 3.1).
* `Papers.arxiv_2510_22701.integral_abs_martingaleDiff_pow_le`,
  `Papers.arxiv_2510_22701.integral_martingaleDiff_pow_le`: martingale difference moment bound
  (Lemma 3.6).

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3: Lemma 3.1 and Lemma 3.6.
* Section 7: proof of Lemma 3.1 (lines 1312–1368).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Resampling Moment Bounds (Lemma 3.1) -/

private lemma abs_rpow_sub_rpow_le {d b u v : ℝ} (hd : 1 < d) (hb : 0 < b)
    (hu : b ≤ u) (hv : b ≤ v) :
    |u ^ (1 / d) - v ^ (1 / d)| ≤ (1 / d) * b ^ (1 / d - 1) * |u - v| := by
  have hord : ∀ x y : ℝ, b ≤ x → x ≤ y →
      |x ^ (1 / d) - y ^ (1 / d)| ≤ (1 / d) * b ^ (1 / d - 1) * |x - y| := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hd_pos : 0 < d := by linarith
      have h1d_pos : 0 < 1 / d := div_pos one_pos hd_pos
      have h1d_lt : 1 / d < 1 := (div_lt_one hd_pos).mpr hd
      let f : ℝ → ℝ := fun t ↦ t ^ (1 / d)
      have hcont : ContinuousOn f (Icc x y) := fun t ht ↦
        (Real.continuousAt_rpow_const t (1 / d) (Or.inl (by linarith [ht.1]))).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo x y, HasDerivAt f ((1 / d) * t ^ (1 / d - 1)) t := fun t ht ↦ by
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        have h := (hasDerivAt_id t).rpow_const (p := (1 / d : ℝ)) (Or.inl ht_ne)
        simpa [f] using h
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
      have hyx_pos : 0 < y - x := sub_pos.mpr hlt
      have hdiff : y ^ (1 / d) - x ^ (1 / d) = (1 / d) * c ^ (1 / d - 1) * (y - x) :=
        (div_eq_iff hyx_pos.ne').mp hslope.symm
      have hf_le : x ^ (1 / d) ≤ y ^ (1 / d) := Real.rpow_le_rpow (by linarith) hlt.le h1d_pos.le
      have hc_le : c ^ (1 / d - 1) ≤ b ^ (1 / d - 1) :=
        Real.rpow_le_rpow_of_nonpos hb (by linarith [hc.1]) (by linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf_le), abs_sub_comm x y,
        abs_of_pos hyx_pos, hdiff]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le h1d_pos.le) hyx_pos.le
  rcases le_total u v with huv | hvu
  · exact hord u v hu huv
  · rw [abs_sub_comm, abs_sub_comm u v]; exact hord v u hv hvu

private noncomputable def internalRadius (n i : ℕ) : ℝ :=
  (2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 7) *
    ((n - i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)

private lemma internalRadius_bounds {α : ℝ} (hα0 : 0 < α) {n κ i : ℕ}
    (hn4 : 4 ≤ n) (hL24 : 24 ≤ Real.log (n : ℝ)) (hLα : 64 / α ^ 2 ≤ Real.log (n : ℝ))
    (hκ_log : (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ))
    (hi_lam : lambdaCutoff α n ≤ i) (hi_bulk : i ≤ n - κ) :
    2 ≤ κ ∧ (Real.log (n : ℝ)) ^ ((4 : ℝ) / 7) ≤ ((n - i + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ∧
      internalRadius n i ≤ (1 / 2 : ℝ) * expMean n i := by
  let L : ℝ := Real.log (n : ℝ)
  have hL1 : 1 ≤ L := by change 1 ≤ Real.log (n : ℝ); linarith
  have hL_pos : 0 < L := by linarith
  have hκ2 : 2 ≤ κ := by
    by_contra! hlt
    have hκ_le1 : (κ : ℝ) ≤ 1 := by exact_mod_cast (show κ ≤ 1 by omega)
    have : (24 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL24 4
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
    calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn4) (by norm_num)
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  have hi_ge_pow : (n : ℝ) ^ ((1 : ℝ) / 2 + α) ≤ (i : ℝ) := by
    calc (n : ℝ) ^ ((1 : ℝ) / 2 + α) ≤ (lambdaCutoff α n : ℝ) := by
          rw [lambdaCutoff_def]; exact Nat.le_ceil _
      _ ≤ (i : ℝ) := Nat.cast_le.mpr hi_lam
  have hi2 : 2 ≤ i := by
    have : (2 : ℝ) ≤ (i : ℝ) := hn_pow_ge2.trans hi_ge_pow
    exact_mod_cast this
  have hin : i < n := by omega
  have ha_le : L ^ ((4 : ℝ) / 7) ≤ ((n - i + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := by
    calc L ^ ((4 : ℝ) / 7)
        ≤ L ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = (L ^ 4) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL_pos.le]; norm_num
      _ ≤ (κ : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hκ_log (by norm_num)
      _ ≤ ((n - i + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (Nat.cast_nonneg κ)
            (Nat.cast_le.mpr (by omega)) (by norm_num)
  let M : ℝ := ((n - i + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hmean_low : ((i - 1 : ℕ) : ℝ) / ((n : ℝ) * M) ≤ expMean n i := by
    refine le_trans ?_ (expMean_lower_bound (by omega) hin)
    have hM_eq : M = (n : ℝ) - (i : ℝ) + 1 := by
      dsimp [M]; rw [Nat.cast_add, Nat.cast_sub hin.le, Nat.cast_one]
    have hi1_eq : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    rw [div_sub_div _ _ hM_pos.ne' hn_pos.ne', show (1 * (n : ℝ) - M * 1) / (M * (n : ℝ)) =
      ((i - 1 : ℕ) : ℝ) / ((n : ℝ) * M) by rw [hM_eq, hi1_eq]; ring]
  have hkey : 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * L ^ ((4 : ℝ) / 7) ≤
      ((i - 1 : ℕ) : ℝ) * M ^ ((1 : ℝ) / 2) := by
    by_cases hhalf : 2 * i ≤ n
    · have hi1_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + α) ≤ ((i - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]; linarith
      have hM_ge : (n : ℝ) / 2 ≤ M := by
        have : n ≤ 2 * (n - i + 1) := by omega
        have hcast : (n : ℝ) ≤ 2 * M := by dsimp [M]; exact_mod_cast this
        linarith
      have hM_rpow : (n : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ M ^ ((1 : ℝ) / 2) := by
        rw [← Real.div_rpow hn_pos.le (by norm_num)]
        exact Real.rpow_le_rpow (by positivity) hM_ge (by norm_num)
      have hnα_ge : 16 * L ^ ((4 : ℝ) / 7) ≤ (n : ℝ) ^ α := by
        have hL_pow : L ^ ((4 : ℝ) / 7) ≤ L := by
          simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 : ℝ) / 7 ≤ 1)
        have hexp_n : (n : ℝ) ^ α = (Real.exp (L * α / 2)) ^ 2 := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]; congr 1; dsimp [L]; ring
        have hexp_ge : L * α / 2 ≤ Real.exp (L * α / 2) := by
          linarith [Real.add_one_le_exp (L * α / 2)]
        have hsq_ge : (L * α / 2) ^ 2 ≤ (n : ℝ) ^ α := by
          rw [hexp_n]; exact pow_le_pow_left₀ (by positivity) hexp_ge 2
        have h16L : 16 * L ≤ (L * α / 2) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hLα (by positivity : 0 ≤ L * (α ^ 2 / 4))
          have hlhs : 64 / α ^ 2 * (L * (α ^ 2 / 4)) = 16 * L := by field_simp [hα0.ne']; ring
          have hrhs : L * (L * (α ^ 2 / 4)) = (L * α / 2) ^ 2 := by ring
          dsimp [L] at hlhs hrhs hmul ⊢; linarith
        linarith
      have h2_prod : (2 * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (2 * (2 : ℝ) ^ ((1 : ℝ) / 2)) = 16 := by
        calc (2 * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (2 * (2 : ℝ) ^ ((1 : ℝ) / 2))
            = 4 * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 4 * (2 : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_add (by norm_num)]; norm_num
          _ = 16 := by norm_num
      have hn_comb : (n : ℝ) ^ ((1 : ℝ) / 2 + α) * (n : ℝ) ^ ((1 : ℝ) / 2) =
          (n : ℝ) * (n : ℝ) ^ α := by
        rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 2 + α + 1 / 2 = 1 + α by ring,
          Real.rpow_add hn_pos, Real.rpow_one]
      have hprod_ge := mul_le_mul hi1_ge hM_rpow (by positivity) (by positivity)
      have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + α) *
          ((n : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2)) =
          ((n : ℝ) * (n : ℝ) ^ α) / (2 * (2 : ℝ) ^ ((1 : ℝ) / 2)) := by
        have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
        rw [← hn_comb]; field_simp [h2ne]
      rw [hrew] at hprod_ge
      refine le_trans ?_ hprod_ge
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * L ^ ((4 : ℝ) / 7) *
              (2 * (2 : ℝ) ^ ((1 : ℝ) / 2))
          = (n : ℝ) * (((2 * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (2 * (2 : ℝ) ^ ((1 : ℝ) / 2))) *
              L ^ ((4 : ℝ) / 7)) := by ring
        _ = (n : ℝ) * (16 * L ^ ((4 : ℝ) / 7)) := by rw [h2_prod]
        _ ≤ (n : ℝ) * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hnα_ge hn_pos.le
    · have hi1_ge : (n : ℝ) / 3 ≤ ((i - 1 : ℕ) : ℝ) := by
        have : n ≤ 3 * (i - 1) := by omega
        have hcast : (n : ℝ) ≤ 3 * ((i - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hM_rpow : L ^ 2 ≤ M ^ ((1 : ℝ) / 2) := by
        have hL4_M : L ^ 4 ≤ M := le_trans hκ_log (Nat.cast_le.mpr (by omega))
        calc L ^ 2 = (L ^ (4 : ℕ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL_pos.le]; norm_num
          _ ≤ M ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hL4_M (by norm_num)
      have h2_le4 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hL10_ge : 24 ≤ L ^ ((10 : ℝ) / 7) := by
        calc (24 : ℝ) ≤ L := hL24
          _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ ((10 : ℝ) / 7) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have hL_split : L ^ 2 = L ^ ((4 : ℝ) / 7) * L ^ ((10 : ℝ) / 7) := by
        rw [← Real.rpow_add hL_pos, show (4 : ℝ) / 7 + 10 / 7 = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      calc 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * L ^ ((4 : ℝ) / 7)
          ≤ 2 * 4 * (n : ℝ) * L ^ ((4 : ℝ) / 7) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [h2_le4]) hn_pos.le) (by positivity)
        _ = ((n : ℝ) / 3) * (L ^ ((4 : ℝ) / 7) * 24) := by ring
        _ ≤ ((n : ℝ) / 3) * (L ^ ((4 : ℝ) / 7) * L ^ ((10 : ℝ) / 7)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL10_ge (by positivity)) (by positivity)
        _ = ((n : ℝ) / 3) * L ^ 2 := by rw [← hL_split]
        _ ≤ ((i - 1 : ℕ) : ℝ) * M ^ ((1 : ℝ) / 2) :=
            mul_le_mul hi1_ge hM_rpow (by positivity) (by positivity)
  refine ⟨hκ2, ha_le, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean_low (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [internalRadius]
  have hM_32 : M ^ (-(3 : ℝ) / 2) = (M * M ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_one_add' hM_pos.le (by norm_num), ← Real.rpow_neg hM_pos.le]
    congr 1; norm_num
  change (2 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((4 : ℝ) / 7) * M ^ (-(3 : ℝ) / 2) ≤
    (1 / 2 : ℝ) * (((i - 1 : ℕ) : ℝ) / ((n : ℝ) * M))
  rw [hM_32, inv_eq_one_div, mul_div_assoc',
    show (1 / 2 : ℝ) * (((i - 1 : ℕ) : ℝ) / ((n : ℝ) * M)) =
      ((i - 1 : ℕ) : ℝ) / (2 * ((n : ℝ) * M)) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((4 : ℝ) / 7) * 1 * (2 * ((n : ℝ) * M))
      = (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * L ^ ((4 : ℝ) / 7)) * M := by ring
    _ ≤ (((i - 1 : ℕ) : ℝ) * M ^ ((1 : ℝ) / 2)) * M :=
        mul_le_mul_of_nonneg_right hkey hM_pos.le
    _ = ((i - 1 : ℕ) : ℝ) * (M * M ^ ((1 : ℝ) / 2)) := by ring

private lemma measureReal_biUnion_finset_le {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) (s : Finset ι) (A : ι → Set Ω₀) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hset : (⋃ i ∈ Finset.cons a s ha, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp [Finset.mem_cons]
    rw [hset, Finset.sum_cons]
    exact (measureReal_union_le (A a) (⋃ i ∈ s, A i)).trans (add_le_add_right ih _)

/-- Lemma 3.1 (`\label{Lww}`, absolute-moment form): for $d > 1$, $0 < \alpha < 1/2$, and
$r \in \mathbb{N}$, there exists $C > 0$ such that for all $n, \kappa, k$ with
$\kappa \ge \log^4 n$ and $1 \le k \le m_n$,
$\mathbb{E}[|W_{n,2} - W_{n,2}^k|^r] \le C (n - k + 1)^{-r/d}$. -/
theorem integral_abs_bulkCost_sub_pow_le {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / 2) (r : ℕ) :
    ∃ C > 0, ∀ (n κ k : ℕ), (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      1 ≤ k → k ≤ bulkCutoff n κ →
      Integrable (fun ω ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r)
        (expResampleMeasure n) ∧
        ∫ ω, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r ∂expResampleMeasure n ≤
          C * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
  let _ := hα
  have hd_pos : 0 < d := by linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨1, one_pos, fun n κ k _ _ _ ↦ ⟨by simp, ?_⟩⟩
    simp [probReal_univ]
  · obtain ⟨C_r, hCr_pos, hpoly_r⟩ := bulkCost_sub_pow_integrable_and_le hd_pos α r hr_pos
    obtain ⟨C_2r, hC2r_pos, hpoly_2r⟩ :=
      bulkCost_sub_pow_integrable_and_le hd_pos α (2 * r) (by omega)
    obtain ⟨C_tail, hCtail_pos, htail⟩ := measureReal_abs_expMatchedCost_sub_ge_le
    obtain ⟨C_xi, hCxi_pos, hxi⟩ := xiSum_le hd
    let K : ℝ := (r : ℝ) * (1 + 2 / d) + 1 / 2
    have hK_pos : 0 < K := by positivity
    let A_tail : ℝ := Real.sqrt (2 * C_2r * C_tail) + 1
    let L_req : ℝ := max (max 24 (64 / α ^ 2)) (max ((2 * (K + 1)) ^ 7) A_tail)
    let N₀ : ℕ := Nat.ceil (Real.exp L_req) + 4
    let C_good : ℝ :=
      (((2 : ℝ) ^ (1 - 1 / d) / d * C_xi) ^ r) * ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ))
    have hCgood_pos : 0 < C_good := by positivity
    let C_small : ℝ := C_r * (N₀ : ℝ) ^ ((r : ℝ) * (1 + 2 / d))
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have hCsmall_pos : 0 < C_small := by positivity
    refine ⟨max (C_good + 1) C_small, by positivity, fun n κ k hκ_log hk1 hkm ↦ ?_⟩
    have hint_r := (hpoly_r n κ k hk1 hkm).1
    refine ⟨hint_r, ?_⟩
    have hkm' : k ≤ n - κ := by rwa [bulkCutoff_def] at hkm
    have hn1 : 1 ≤ n := by omega
    have hkn : k ≤ n := by omega
    have hMk_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hnN : n < N₀
    · have hn_le_N : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hnN.le
      have hnk_le_N : ((n - k + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (by omega)
      have h1 : (n : ℝ) ^ ((r : ℝ) * (1 + 1 / d)) ≤ (N₀ : ℝ) ^ ((r : ℝ) * (1 + 1 / d)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_N (by positivity)
      have h2 : (N₀ : ℝ) ^ (-(r : ℝ) / d) ≤ ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) :=
        Real.rpow_le_rpow_of_nonpos hMk_pos hnk_le_N
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) hd_pos.le)
      have hN_split : (N₀ : ℝ) ^ ((r : ℝ) * (1 + 1 / d)) =
          (N₀ : ℝ) ^ ((r : ℝ) * (1 + 2 / d)) * (N₀ : ℝ) ^ (-(r : ℝ) / d) := by
        rw [← Real.rpow_add hN₀_pos]; congr 1; ring
      calc ∫ ω, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r ∂expResampleMeasure n
          ≤ C_r * (n : ℝ) ^ ((r : ℝ) * (1 + 1 / d)) := (hpoly_r n κ k hk1 hkm).2
        _ ≤ C_r * (N₀ : ℝ) ^ ((r : ℝ) * (1 + 1 / d)) :=
            mul_le_mul_of_nonneg_left h1 hCr_pos.le
        _ = C_small * (N₀ : ℝ) ^ (-(r : ℝ) / d) := by dsimp [C_small]; rw [hN_split]; ring
        _ ≤ C_small * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) :=
            mul_le_mul_of_nonneg_left h2 hCsmall_pos.le
        _ ≤ max (C_good + 1) C_small * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hn_ge_N : N₀ ≤ n := le_of_not_gt hnN
      have hn4 : 4 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let L : ℝ := Real.log (n : ℝ)
      have hL_ge : L_req ≤ L := by
        have hexp_le : Real.exp L_req ≤ (n : ℝ) :=
          (Nat.le_ceil (Real.exp L_req)).trans
            (by exact_mod_cast (show Nat.ceil (Real.exp L_req) ≤ n by omega))
        simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L_req) hexp_le
      have hL24 : 24 ≤ L := ((le_max_left 24 _).trans (le_max_left _ _)).trans hL_ge
      have hLα : 64 / α ^ 2 ≤ L := ((le_max_right 24 _).trans (le_max_left _ _)).trans hL_ge
      have hLK : (2 * (K + 1)) ^ 7 ≤ L :=
        ((le_max_left _ A_tail).trans (le_max_right _ _)).trans hL_ge
      have hLA : A_tail ≤ L := ((le_max_right _ A_tail).trans (le_max_right _ _)).trans hL_ge
      have hL1 : 1 ≤ L := by linarith
      have hL_pos : 0 < L := by linarith
      by_cases hlam_cut : lambdaCutoff α n ≤ bulkCutoff n κ
      · let J := Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ)
        let E : Set (ExpResampleSample n) :=
          ⋂ i ∈ J, {ω | |expMatchedCost i ω - expMean n i| ≤ internalRadius n i ∧
            |expMatchedCostResampled k i ω - expMean n i| ≤ internalRadius n i}
        have hE_meas : MeasurableSet E := by
          refine Finset.measurableSet_biInter J fun i _ ↦ ?_
          have hm1 : MeasurableSet
              {ω : ExpResampleSample n |
                |expMatchedCost i ω - expMean n i| ≤ internalRadius n i} :=
            measurableSet_Iic.preimage (((measurable_expMatchedCost i).sub measurable_const).norm)
          have hm2 : MeasurableSet
              {ω : ExpResampleSample n |
                |expMatchedCostResampled k i ω - expMean n i| ≤ internalRadius n i} :=
            measurableSet_Iic.preimage
              (((measurable_expMatchedCostResampled k i).sub measurable_const).norm)
          exact hm1.inter hm2
        have hsplit_int :
            ∫ ω, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r ∂expResampleMeasure n =
              (∫ ω in E, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
                ∂expResampleMeasure n) +
              (∫ ω in Eᶜ, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
                ∂expResampleMeasure n) :=
          (integral_add_compl hE_meas hint_r).symm
        have hgood_le :
            ∫ ω in E, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
              ∂expResampleMeasure n ≤
              C_good * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
          let k' := max k (lambdaCutoff α n)
          have hk'1 : 1 ≤ k' := le_trans hk1 (le_max_left _ _)
          have hk'm : k' ≤ bulkCutoff n κ := max_le hkm hlam_cut
          obtain ⟨hκ2, _, _⟩ := internalRadius_bounds hα0 hn4 hL24 hLα hκ_log le_rfl
            (by rwa [bulkCutoff_def] at hlam_cut)
          have hpt_good : ∀ ω ∈ E,
              |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ≤
                ((2 : ℝ) ^ (1 - 1 / d) / d * xiSum n κ d k') *
                  |expStep k ω - expStepCopy k ω| := by
            intro ω hω
            rw [bulkCost_def, bulkCostResampled_def, ← Finset.sum_sub_distrib]
            have hterm : ∀ i ∈ J,
                |weibullMatchedCost d i ω - weibullMatchedCostResampled d k i ω| ≤
                  if k ≤ i then
                    ((2 : ℝ) ^ (1 - 1 / d) / d * (expMean n i) ^ (1 / d - 1)) *
                      |expStep k ω - expStepCopy k ω|
                  else 0 := by
              intro i hi
              obtain ⟨hi_lam, hi_m⟩ := Finset.mem_Icc.mp hi
              by_cases hki : k ≤ i
              · simp only [hki, ite_true]
                have hi_mem := (mem_iInter₂.mp hω) i hi
                obtain ⟨_, _, hrad_le⟩ := internalRadius_bounds hα0 hn4 hL24 hLα hκ_log hi_lam
                  (by rwa [bulkCutoff_def] at hi_m)
                have hmean_pos : 0 < expMean n i := by
                  rw [expMean_eq_sum_Icc (by rw [bulkCutoff_def] at hi_m; omega)]
                  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹)
                    (Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) ^ 2)⁻¹)
                      (fun _ _ ↦ by positivity)
                      (Finset.mem_Icc.mpr ⟨by rw [bulkCutoff_def] at hi_m; omega, le_rfl⟩))
                have hYi_ge : (1 / 2 : ℝ) * expMean n i ≤ expMatchedCost i ω := by
                  linarith [(abs_le.mp hi_mem.1).1]
                have hYki_ge : (1 / 2 : ℝ) * expMean n i ≤ expMatchedCostResampled k i ω := by
                  linarith [(abs_le.mp hi_mem.2).1]
                have hmvt := abs_rpow_sub_rpow_le hd (by positivity) hYi_ge hYki_ge
                rw [← weibullMatchedCost_def, ← weibullMatchedCostResampled_def,
                  expMatchedCost_sub_expMatchedCostResampled hk1 hki ω] at hmvt
                have hhalf_pow : ((1 / 2 : ℝ) * expMean n i) ^ (1 / d - 1) =
                    (2 : ℝ) ^ (1 - 1 / d) * (expMean n i) ^ (1 / d - 1) := by
                  rw [Real.mul_rpow (by norm_num) hmean_pos.le, one_div,
                    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                  congr 2; ring
                rw [hhalf_pow] at hmvt
                exact hmvt.trans_eq (by ring)
              · simp only [hki, ite_false]
                have hlt : i < k := lt_of_not_ge hki
                rw [weibullMatchedCost_def, weibullMatchedCostResampled_def,
                  expMatchedCostResampled_def, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hlt).elim),
                  sub_self, abs_zero]
            calc |∑ i ∈ J, (weibullMatchedCost d i ω - weibullMatchedCostResampled d k i ω)|
                ≤ ∑ i ∈ J, |weibullMatchedCost d i ω - weibullMatchedCostResampled d k i ω| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i ∈ J, (if k ≤ i then
                    ((2 : ℝ) ^ (1 - 1 / d) / d * (expMean n i) ^ (1 / d - 1)) *
                      |expStep k ω - expStepCopy k ω| else 0) := Finset.sum_le_sum hterm
              _ = ((2 : ℝ) ^ (1 - 1 / d) / d * xiSum n κ d k') *
                    |expStep k ω - expStepCopy k ω| := by
                  rw [← Finset.sum_filter]
                  have hfilt : J.filter (fun i ↦ k ≤ i) = Finset.Icc k' (bulkCutoff n κ) := by
                    ext i; simp only [J, k', Finset.mem_filter, Finset.mem_Icc, max_le_iff]
                    tauto
                  rw [hfilt, xiSum_def, Finset.mul_sum, Finset.sum_mul]
          let A_xi : ℝ := ((2 : ℝ) ^ (1 - 1 / d) / d * xiSum n κ d k') ^ r
          have hAxi_nn : 0 ≤ A_xi := pow_nonneg (mul_nonneg (by positivity)
            (xiSum_nonneg n κ d k')) r
          have hcopy_eq : expStepCopy (n := n) k = expStep (n := n) k ∘ expSwap n k := by
            ext ω; rw [Function.comp_apply, expStepCopy_def, expStep_def, expSwap_def]
            simp [hk1, hkn]
          have hmp_sw := measurePreserving_expSwap n k
          have hstep_r : Integrable (fun ω ↦ (expStep (n := n) k ω) ^ r) (expResampleMeasure n) :=
            integrable_pow_expStep n k r
          have hcopy_r : Integrable (fun ω ↦ (expStepCopy (n := n) k ω) ^ r)
              (expResampleMeasure n) := by
            have heq : (fun ω ↦ (expStepCopy (n := n) k ω) ^ r) =
                (fun ω ↦ (expStep (n := n) k ω) ^ r) ∘ expSwap n k :=
              funext fun ω ↦ by simp [hcopy_eq]
            rw [heq]; exact hmp_sw.integrable_comp_of_integrable hstep_r
          have hcopy_int_eq : ∫ ω, (expStepCopy (n := n) k ω) ^ r ∂expResampleMeasure n =
              ∫ ω, (expStep (n := n) k ω) ^ r ∂expResampleMeasure n := by
            let H : ExpResampleSample n → ℝ := fun u ↦ (expStep (n := n) k u) ^ r
            have heq : (fun ω ↦ (expStepCopy (n := n) k ω) ^ r) = H ∘ expSwap n k :=
              funext fun ω ↦ by simp [H, hcopy_eq]
            rw [heq]
            calc ∫ ω, (H ∘ expSwap n k) ω ∂expResampleMeasure n
                = ∫ u, H u ∂(expResampleMeasure n).map (expSwap n k) :=
                  (integral_map hmp_sw.measurable.aemeasurable
                    (hmp_sw.map_eq.symm ▸ hstep_r.aestronglyMeasurable)).symm
              _ = ∫ u, H u ∂expResampleMeasure n := by rw [hmp_sw.map_eq]
          let dom_good : ExpResampleSample n → ℝ := fun ω ↦
            A_xi * ((2 : ℝ) ^ r * ((expStep k ω) ^ r + (expStepCopy k ω) ^ r))
          have hdom_good_int : Integrable dom_good (expResampleMeasure n) :=
            ((hstep_r.add hcopy_r).const_mul ((2 : ℝ) ^ r)).const_mul A_xi
          have hae_good : ∀ᵐ ω ∂expResampleMeasure n,
              E.indicator
                (fun ω ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r) ω ≤
                dom_good ω := by
            filter_upwards [ae_nonneg_expStep (n := n) k,
              ae_nonneg_expStepCopy (n := n) k] with ω h1 h2
            by_cases hω : ω ∈ E
            · rw [indicator_of_mem hω]
              have habs_le : |expStep k ω - expStepCopy k ω| ≤ expStep k ω + expStepCopy k ω :=
                (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
              calc |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
                  ≤ (((2 : ℝ) ^ (1 - 1 / d) / d * xiSum n κ d k') *
                      |expStep k ω - expStepCopy k ω|) ^ r :=
                    pow_le_pow_left₀ (abs_nonneg _) (hpt_good ω hω) r
                _ = A_xi * |expStep k ω - expStepCopy k ω| ^ r := mul_pow _ _ r
                _ ≤ A_xi * (expStep k ω + expStepCopy k ω) ^ r :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs_le r) hAxi_nn
                _ ≤ dom_good ω :=
                    mul_le_mul_of_nonneg_left (add_pow_le_mul_pow h1 h2 r) hAxi_nn
            · rw [indicator_of_notMem hω]
              exact mul_nonneg hAxi_nn (mul_nonneg (by positivity)
                (add_nonneg (pow_nonneg h1 r) (pow_nonneg h2 r)))
          have hxi_bound : xiSum n κ d k' ≤ C_xi * ((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d) := by
            refine (hxi n κ k' (by omega) hk'1 hk'm).trans ?_
            have hsub_le : ((n - k' + 1 : ℕ) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
              have hk_le_k' : k ≤ k' := le_max_left _ _
              exact Nat.cast_le.mpr (by omega)
            have hexp_nn : 0 ≤ 2 - 1 / d := by
              have : 1 / d ≤ 1 := (div_le_one hd_pos).mpr hd.le
              linarith
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hsub_le hexp_nn) hCxi_pos.le
          have hAxi_le : A_xi ≤ ((2 : ℝ) ^ (1 - 1 / d) / d * C_xi) ^ r *
              (((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d)) ^ r := by
            dsimp only [A_xi]
            rw [← mul_pow]
            refine pow_le_pow_left₀ (mul_nonneg (by positivity) (xiSum_nonneg n κ d k')) ?_ r
            calc (2 : ℝ) ^ (1 - 1 / d) / d * xiSum n κ d k'
                ≤ (2 : ℝ) ^ (1 - 1 / d) / d * (C_xi * ((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d)) :=
                  mul_le_mul_of_nonneg_left hxi_bound (by positivity)
              _ = ((2 : ℝ) ^ (1 - 1 / d) / d * C_xi) *
                    ((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d) := by ring
          have hexp_cancel :
              (((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d)) ^ r / (((n - k + 1 : ℕ) : ℝ) ^ (2 * r)) =
                ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
            rw [← Real.rpow_natCast (((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d)) r,
              ← Real.rpow_mul hMk_pos.le,
              ← Real.rpow_natCast ((n - k + 1 : ℕ) : ℝ) (2 * r),
              div_eq_mul_inv, ← Real.rpow_neg hMk_pos.le, ← Real.rpow_add hMk_pos]
            congr 1; push_cast; ring
          calc ∫ ω in E, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
                  ∂expResampleMeasure n
              = ∫ ω, E.indicator
                  (fun ω ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r) ω
                  ∂expResampleMeasure n := (integral_indicator hE_meas).symm
            _ ≤ ∫ ω, dom_good ω ∂expResampleMeasure n :=
                integral_mono_ae (hint_r.indicator hE_meas) hdom_good_int hae_good
            _ = A_xi * ((2 : ℝ) ^ (r + 1) * ((Nat.factorial r : ℝ) /
                  (((n - k + 1 : ℕ) : ℝ) ^ (2 * r)))) := by
                dsimp only [dom_good]
                rw [integral_const_mul, integral_const_mul, integral_add hstep_r hcopy_r,
                  hcopy_int_eq, integral_pow_expStep r hk1 hkn, pow_succ]
                ring
            _ ≤ (((2 : ℝ) ^ (1 - 1 / d) / d * C_xi) ^ r *
                  (((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d)) ^ r) *
                  ((2 : ℝ) ^ (r + 1) * ((Nat.factorial r : ℝ) /
                    (((n - k + 1 : ℕ) : ℝ) ^ (2 * r)))) :=
                mul_le_mul_of_nonneg_right hAxi_le (by positivity)
            _ = C_good * ((((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d)) ^ r /
                  (((n - k + 1 : ℕ) : ℝ) ^ (2 * r))) := by dsimp only [C_good]; ring
            _ = C_good * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by rw [hexp_cancel]
        have hbad_le :
            ∫ ω in Eᶜ, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
              ∂expResampleMeasure n ≤
              ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
          let a : ℝ := L ^ ((4 : ℝ) / 7)
          have ha_sq : a ^ 2 = L ^ ((8 : ℝ) / 7) := by
            rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hL_pos.le]; norm_num
          let A' : ℕ → Set (ExpResampleSample n) :=
            fun i ↦ {ω | internalRadius n i ≤ |expMatchedCost i ω - expMean n i|}
          let B' : ℕ → Set (ExpResampleSample n) :=
            fun i ↦ {ω | internalRadius n i ≤ |expMatchedCostResampled k i ω - expMean n i|}
          have hEc_sub : Eᶜ ⊆ ⋃ i ∈ J, (A' i ∪ B' i) := by
            intro ω hω
            simp only [E, compl_iInter, mem_iUnion] at hω
            obtain ⟨i, hiJ, hnot⟩ := hω
            rw [mem_compl_iff, mem_ofPred_eq, not_and_or] at hnot
            refine mem_iUnion₂.mpr ⟨i, hiJ, ?_⟩
            rcases hnot with h1 | h2
            · exact Or.inl (le_of_not_ge h1)
            · exact Or.inr (le_of_not_ge h2)
          have hlam1 : 1 ≤ lambdaCutoff α n := by
            rw [lambdaCutoff_def]
            exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne'
          have hterm_tail : ∀ i ∈ J,
              (expResampleMeasure n).real (A' i ∪ B' i) ≤
                2 * C_tail * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7)) := by
            intro i hi
            obtain ⟨hi_lam, hi_m⟩ := Finset.mem_Icc.mp hi
            have hi_bulk : i ≤ n - κ := by rwa [bulkCutoff_def] at hi_m
            obtain ⟨_, ha_le, _⟩ := internalRadius_bounds hα0 hn4 hL24 hLα hκ_log hi_lam hi_bulk
            have hi1 : 1 ≤ i := le_trans hlam1 hi_lam
            have hin : i ≤ n := by omega
            have hAi_le : (expResampleMeasure n).real (A' i) ≤
                C_tail * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7)) := by
              simpa only [A', internalRadius, a, ha_sq, L] using
                htail n i a hi1 hin (by positivity) ha_le
            have hAi_meas : MeasurableSet (A' i) :=
              measurableSet_Ici.preimage (((measurable_expMatchedCost i).sub measurable_const).norm)
            have hBi_eq : B' i = expSwap n k ⁻¹' (A' i) := by
              ext ω; simp only [B', A', mem_preimage, mem_ofPred_eq,
                expMatchedCostResampled_eq_comp_expSwap hk1 ω]
            have hBi_meas_eq :
                (expResampleMeasure n).real (B' i) = (expResampleMeasure n).real (A' i) := by
              rw [hBi_eq, ← map_measureReal_apply (measurePreserving_expSwap n k).measurable
                hAi_meas, (measurePreserving_expSwap n k).map_eq]
            calc (expResampleMeasure n).real (A' i ∪ B' i)
                ≤ (expResampleMeasure n).real (A' i) + (expResampleMeasure n).real (B' i) :=
                  measureReal_union_le _ _
              _ = 2 * (expResampleMeasure n).real (A' i) := by rw [hBi_meas_eq]; ring
              _ ≤ 2 * C_tail * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7)) := by linarith
          have hJ_card : (J.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show J.card ≤ n by
              have : bulkCutoff n κ ≤ n := by rw [bulkCutoff_def]; exact Nat.sub_le n κ
              dsimp [J]; rw [Nat.card_Icc]; omega)
          let B_val : ℝ := 2 * C_tail * (n : ℝ) * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7))
          have hB_pos : 0 < B_val := by positivity
          have hEc_le : (expResampleMeasure n).real Eᶜ ≤ B_val := by
            calc (expResampleMeasure n).real Eᶜ
                ≤ (expResampleMeasure n).real (⋃ i ∈ J, (A' i ∪ B' i)) :=
                  measureReal_mono hEc_sub (measure_ne_top (expResampleMeasure n) _)
              _ ≤ ∑ i ∈ J, (expResampleMeasure n).real (A' i ∪ B' i) :=
                  measureReal_biUnion_finset_le _ J _
              _ ≤ ∑ _ ∈ J, (2 * C_tail * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7))) :=
                  Finset.sum_le_sum hterm_tail
              _ = (J.card : ℝ) * (2 * C_tail * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7))) := by
                  simp [nsmul_eq_mul]
              _ ≤ (n : ℝ) * (2 * C_tail * Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7))) :=
                  mul_le_mul_of_nonneg_right hJ_card (by positivity)
              _ = B_val := by dsimp [B_val]; ring
          let M_val : ℝ := C_2r * (n : ℝ) ^ (((2 * r : ℕ) : ℝ) * (1 + 1 / d))
          have hM_pos : 0 < M_val := by positivity
          obtain ⟨hint_2r, hM_le⟩ := hpoly_2r n κ k hk1 hkm
          have hcs := setIntegral_pow_le_sqrt_mul hE_meas.compl hM_pos hB_pos
            hint_r hint_2r hM_le hEc_le
          refine hcs.trans ((Real.sqrt_le_left (by positivity)).mpr ?_)
          have hC_le_exp : 2 * C_2r * C_tail ≤ Real.exp (2 * L) := by
            have hsqrt_le : Real.sqrt (2 * C_2r * C_tail) ≤ L := by dsimp [A_tail] at hLA; linarith
            have hL_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
            calc 2 * C_2r * C_tail
                = (Real.sqrt (2 * C_2r * C_tail)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
              _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hsqrt_le 2
              _ ≤ (Real.exp L) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_exp 2
              _ = Real.exp (2 * L) := by rw [← Real.exp_nat_mul]; simp
          have hn_exp : (n : ℝ) ^ (((2 * r : ℕ) : ℝ) * (1 + 1 / d)) * (n : ℝ) =
              Real.exp ((2 * (r : ℝ) * (1 + 1 / d) + 1) * L) := by
            rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hn_pos, ← Real.exp_add]
            congr 1; dsimp [L]; simp only [Real.log_exp]; push_cast; ring
          have h2K_le : 2 * (K + 1) ≤ (3 / 2 : ℝ) * L ^ ((1 : ℝ) / 7) := by
            have h1 : 2 * (K + 1) ≤ L ^ ((1 : ℝ) / 7) := by
              calc 2 * (K + 1)
                  = ((2 * (K + 1)) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := by
                    rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul (by positivity)]; norm_num
                _ ≤ L ^ ((1 : ℝ) / 7) := Real.rpow_le_rpow (by positivity) hLK (by norm_num)
            have hpos7 : 0 < L ^ ((1 : ℝ) / 7) := by positivity
            linarith
          have hexp_le : (2 * (r : ℝ) * (1 + 1 / d) + 3) * L - (3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7) ≤
              -(2 * (r : ℝ) / d) * L := by
            have hL87 : L ^ ((8 : ℝ) / 7) = L * L ^ ((1 : ℝ) / 7) := by
              rw [← Real.rpow_one_add' hL_pos.le (by norm_num)]; congr 1; norm_num
            have hmul := mul_le_mul_of_nonneg_left h2K_le hL_pos.le
            have hK_id : L * (2 * (K + 1)) =
                (2 * (r : ℝ) * (1 + 1 / d) + 3) * L + (2 * (r : ℝ) / d) * L := by
              dsimp [K]; ring
            rw [hL87]; linarith
          have hn_le_Mk : ((n : ℝ) ^ (-(r : ℝ) / d)) ^ 2 ≤
              (((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d)) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact Real.rpow_le_rpow_of_nonpos hMk_pos (Nat.cast_le.mpr (by omega))
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) hd_pos.le)
          calc M_val * B_val
              = (2 * C_2r * C_tail) *
                  ((n : ℝ) ^ (((2 * r : ℕ) : ℝ) * (1 + 1 / d)) * (n : ℝ)) *
                  Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7)) := by
                dsimp [M_val, B_val]; ring
            _ ≤ Real.exp (2 * L) * Real.exp ((2 * (r : ℝ) * (1 + 1 / d) + 1) * L) *
                  Real.exp (-(3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7)) := by
                rw [hn_exp]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_le_exp (Real.exp_pos _).le) (Real.exp_pos _).le
            _ = Real.exp ((2 * (r : ℝ) * (1 + 1 / d) + 3) * L -
                  (3 / 2 : ℝ) * L ^ ((8 : ℝ) / 7)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(2 * (r : ℝ) / d) * L) := Real.exp_le_exp.mpr hexp_le
            _ = ((n : ℝ) ^ (-(r : ℝ) / d)) ^ 2 := by
                rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]; congr 1; dsimp [L]; ring
            _ ≤ (((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d)) ^ 2 := hn_le_Mk
        rw [hsplit_int]
        calc (∫ ω in E, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
                ∂expResampleMeasure n) +
              (∫ ω in Eᶜ, |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r
                ∂expResampleMeasure n)
            ≤ (C_good + 1) * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
              linarith [hgood_le, hbad_le]
          _ ≤ max (C_good + 1) C_small * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hempty : Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ) = ∅ :=
          Finset.Icc_eq_empty hlam_cut
        have hzero : (fun ω : ExpResampleSample n ↦
            |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r) = fun _ ↦ 0 := by
          ext ω
          rw [bulkCost_def, bulkCostResampled_def, hempty, Finset.sum_empty, Finset.sum_empty,
            sub_self, abs_zero, zero_pow hr_pos.ne']
        rw [hzero, integral_zero]
        positivity

/-- Lemma 3.1 (`\label{Lww}`, raw-power form): for $d > 1$, $0 < \alpha < 1/2$, and
$r \in \mathbb{N}$, $\mathbb{E}[(W_{n,2} - W_{n,2}^k)^r] \le C (n - k + 1)^{-r/d}$. -/
theorem integral_bulkCost_sub_pow_le {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / 2) (r : ℕ) :
    ∃ C > 0, ∀ (n κ k : ℕ), (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      1 ≤ k → k ≤ bulkCutoff n κ →
      Integrable (fun ω ↦ (bulkCost d α κ ω - bulkCostResampled d α κ k ω) ^ r)
        (expResampleMeasure n) ∧
        ∫ ω, (bulkCost d α κ ω - bulkCostResampled d α κ k ω) ^ r ∂expResampleMeasure n ≤
          C * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
  obtain ⟨C, hC_pos, h_abs⟩ := integral_abs_bulkCost_sub_pow_le hd hα0 hα r
  refine ⟨C, hC_pos, fun n κ k hκ hk1 hkm ↦ ?_⟩
  obtain ⟨hint_abs, hle⟩ := h_abs n κ k hκ hk1 hkm
  have hint : Integrable (fun ω ↦ (bulkCost d α κ ω - bulkCostResampled d α κ k ω) ^ r)
      (expResampleMeasure n) :=
    hint_abs.mono'
      ((((measurable_bulkCost d α κ).sub (measurable_bulkCostResampled d α κ k)).pow_const
        r).aestronglyMeasurable)
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_pow])
  refine ⟨hint, (integral_mono hint hint_abs fun ω ↦ ?_).trans hle⟩
  exact (le_abs_self _).trans_eq (abs_pow _ r)

/-! ### Martingale Difference Moment Bounds (Lemma 3.6) -/

/-- Lemma 3.6 (`\label{Led}`, absolute-moment form): for $d > 1$, $0 < \alpha < 1/2$, and
$r \in \mathbb{N}$, there exists $C > 0$ such that for all $n, \kappa, k$ with
$\kappa \ge \log^4 n$ and $1 \le k \le m_n$,
$\mathbb{E}[|\widehat{\Delta}_{n,k}|^r] \le C (n - k + 1)^{-r/d}$. -/
theorem integral_abs_martingaleDiff_pow_le {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / 2) (r : ℕ) :
    ∃ C > 0, ∀ (n κ k : ℕ), (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      1 ≤ k → k ≤ bulkCutoff n κ →
      Integrable (fun ω ↦ |martingaleDiff d α κ k ω| ^ r) (expResampleMeasure n) ∧
        ∫ ω, |martingaleDiff d α κ k ω| ^ r ∂expResampleMeasure n ≤
          C * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
  have hd_pos : 0 < d := by linarith
  obtain ⟨C, hC_pos, h_res⟩ := integral_abs_bulkCost_sub_pow_le hd hα0 hα r
  refine ⟨C, hC_pos, fun n κ k hκ hk1 hkm ↦ ?_⟩
  let D : ExpResampleSample n → ℝ := fun u ↦ bulkCost d α κ u - bulkCostResampled d α κ k u
  have hD_meas : Measurable D :=
    (measurable_bulkCost d α κ).sub (measurable_bulkCostResampled d α κ k)
  obtain ⟨hD_int, hD_le⟩ := h_res n κ k hκ hk1 hkm
  have hmp_fst : MeasurePreserving Prod.fst
      ((expResampleMeasure n).prod (expResampleMeasure n)) (expResampleMeasure n) :=
    measurePreserving_fst
  have hmp := hmp_fst.comp (measurePreserving_coupleSpliceSwap n k)
  have hprod_int : Integrable
      (fun q : ExpResampleSample n × ExpResampleSample n ↦
        |D (spliceExp k q.1.1 q.2.1, q.2.2)| ^ r)
      ((expResampleMeasure n).prod (expResampleMeasure n)) := by
    have hcomp : (fun ω ↦ |bulkCost d α κ ω - bulkCostResampled d α κ k ω| ^ r) ∘
        (Prod.fst ∘ coupleSpliceSwap n k) =
        fun q ↦ |D (spliceExp k q.1.1 q.2.1, q.2.2)| ^ r := by
      ext q; simp only [D, Function.comp_apply, coupleSpliceSwap_fst]
    rw [← hcomp]
    exact hmp.integrable_comp_of_integrable hD_int
  have hae_slice : ∀ᵐ ω ∂expResampleMeasure n,
      Integrable (fun z ↦ |D (spliceExp k ω.1 z.1, z.2)| ^ r) (expResampleMeasure n) :=
    ((integrable_prod_iff hprod_int.aestronglyMeasurable).mp hprod_int).1
  have houter_int : Integrable
      (fun ω ↦ ∫ z, |D (spliceExp k ω.1 z.1, z.2)| ^ r ∂expResampleMeasure n)
      (expResampleMeasure n) := hprod_int.integral_prod_left
  have hae_jensen : ∀ᵐ ω ∂expResampleMeasure n,
      |martingaleDiff d α κ k ω| ^ r ≤
        ∫ z, |D (spliceExp k ω.1 z.1, z.2)| ^ r ∂expResampleMeasure n := by
    filter_upwards [hae_slice] with ω hω_int
    rw [martingaleDiff_eq_integral_sub hd_pos α κ k hk1 ω]
    have hmeas_slice : Measurable (fun z : ExpResampleSample n ↦ D (spliceExp k ω.1 z.1, z.2)) :=
      hD_meas.comp
        (((measurable_spliceExp k).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd)
    exact pow_abs_integral_le_integral_abs_pow r hmeas_slice.aestronglyMeasurable hω_int
  have hint_Δ : Integrable (fun ω ↦ |martingaleDiff d α κ k ω| ^ r) (expResampleMeasure n) :=
    houter_int.mono'
      (((stronglyMeasurable_martingaleDiff_ambient d α κ k).norm.pow r).aestronglyMeasurable)
      (hae_jensen.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r)])
  refine ⟨hint_Δ, ?_⟩
  let H : ExpResampleSample n → ℝ := fun u ↦ |D u| ^ r
  have hH_eq : (fun q : ExpResampleSample n × ExpResampleSample n ↦
      |D (spliceExp k q.1.1 q.2.1, q.2.2)| ^ r) = H ∘ (Prod.fst ∘ coupleSpliceSwap n k) := by
    ext q; simp only [H, Function.comp_apply, coupleSpliceSwap_fst]
  calc ∫ ω, |martingaleDiff d α κ k ω| ^ r ∂expResampleMeasure n
      ≤ ∫ ω, ∫ z, |D (spliceExp k ω.1 z.1, z.2)| ^ r ∂expResampleMeasure n
          ∂expResampleMeasure n := integral_mono_ae hint_Δ houter_int hae_jensen
    _ = ∫ q, |D (spliceExp k q.1.1 q.2.1, q.2.2)| ^ r
          ∂(expResampleMeasure n).prod (expResampleMeasure n) := (integral_prod _ hprod_int).symm
    _ = ∫ q, (H ∘ (Prod.fst ∘ coupleSpliceSwap n k)) q
          ∂(expResampleMeasure n).prod (expResampleMeasure n) := by rw [hH_eq]
    _ = ∫ u, H u ∂((expResampleMeasure n).prod (expResampleMeasure n)).map
          (Prod.fst ∘ coupleSpliceSwap n k) :=
        (integral_map hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hD_int.aestronglyMeasurable)).symm
    _ = ∫ u, |D u| ^ r ∂expResampleMeasure n := by rw [hmp.map_eq]
    _ ≤ C * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := hD_le

/-- Lemma 3.6 (`\label{Led}`, raw-power form): for $d > 1$, $0 < \alpha < 1/2$, and
$r \in \mathbb{N}$, $\mathbb{E}[\widehat{\Delta}_{n,k}^r] \le C (n - k + 1)^{-r/d}$. -/
theorem integral_martingaleDiff_pow_le {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / 2) (r : ℕ) :
    ∃ C > 0, ∀ (n κ k : ℕ), (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) →
      1 ≤ k → k ≤ bulkCutoff n κ →
      Integrable (fun ω ↦ (martingaleDiff d α κ k ω) ^ r) (expResampleMeasure n) ∧
        ∫ ω, (martingaleDiff d α κ k ω) ^ r ∂expResampleMeasure n ≤
          C * ((n - k + 1 : ℕ) : ℝ) ^ (-(r : ℝ) / d) := by
  obtain ⟨C, hC_pos, h_abs⟩ := integral_abs_martingaleDiff_pow_le hd hα0 hα r
  refine ⟨C, hC_pos, fun n κ k hκ hk1 hkm ↦ ?_⟩
  obtain ⟨hint_abs, hle⟩ := h_abs n κ k hκ hk1 hkm
  have hint : Integrable (fun ω ↦ (martingaleDiff d α κ k ω) ^ r) (expResampleMeasure n) :=
    hint_abs.mono'
      (((stronglyMeasurable_martingaleDiff_ambient d α κ k).pow r).aestronglyMeasurable)
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_pow])
  refine ⟨hint, (integral_mono hint hint_abs fun ω ↦ ?_).trans hle⟩
  exact (le_abs_self _).trans_eq (abs_pow _ r)

end Papers.arxiv_2510_22701
