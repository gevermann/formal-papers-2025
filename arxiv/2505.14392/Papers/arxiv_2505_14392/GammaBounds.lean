module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2505_14392.GammaKernel
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Gamma-Kernel Tail Bounds and Remainder Convergence Helpers

This module provides uniform tail bounds on `|gammaKernelSum|` along linear parameter trajectories
and asymptotic remainder/summability lemmas used in `Papers.arxiv_2505_14392.MainTheorems`.

## Main declarations

* `abs_gammaKernelTerm_eq_mul_prod`, `abs_tsum_le_mul_tsum`: factorial expansion of
  `|gammaKernelTerm|` and uniform `tsum` comparison.
* `abs_gammaKernelSum_le_of_shift`, `exists_uniform_abs_gammaKernelSum_le`,
  `abs_gammaKernelSum_le_quad_of_pos`, `exists_uniform_abs_gammaKernelSum_le_neg`: uniform tail
  bounds along all linear parameter trajectories of the iterative WZ accelerations.
* `tendsto_prod_mul_poly_of_eventually_le`, `summable_prod_mul_poly_of_eventually_le`,
  `tendsto_prod_mul_of_ratio_lt_one`, `summable_prod_mul_of_ratio_lt_one`,
  `prod_range_linear_div_isBigO`, `prod_range_linear_two_step_div_isBigO`: geometric and
  polynomial-decay remainder-vanishing and summability helpers.
-/

public section

open Filter Topology

namespace Papers.arxiv_2505_14392

/-- Helper: `|(n : ℝ)| = n`. -/
private theorem abs_natCast_real (n : ℕ) : |(n : ℝ)| = n :=
  abs_of_nonneg (Nat.cast_nonneg n)

/-- Helper: `∏ i ∈ s, f i ≤ 1` when `0 ≤ f i ≤ 1` on `s`. -/
private theorem prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _ ∈ s, (1 : ℝ) := Finset.prod_le_prod₀ h0 h1
    _ = 1 := by simp

/-- Exact factorial-product expansion of `|gammaKernelTerm u₁ u₂ l₁ l₂ k|` relative to `k = 0`. -/
theorem abs_gammaKernelTerm_eq_mul_prod {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ k : ℕ, u₁ + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hl₁ : ∀ k : ℕ, l₁ + k ≠ 0) (hl₂ : ∀ k : ℕ, l₂ + k ≠ 0) (k : ℕ) :
    |gammaKernelTerm u₁ u₂ l₁ l₂ k| =
      |gammaKernelTerm u₁ u₂ l₁ l₂ 0| *
        ∏ i ∈ Finset.range k, (|u₁ + i| / |l₁ + i|) * (|u₂ + i| / |l₂ + i|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have hstep : gammaKernelTerm u₁ u₂ l₁ l₂ (k + 1) =
        gammaKernelTerm u₁ u₂ l₁ l₂ k * ((u₁ + k) / (l₁ + k)) * ((u₂ + k) / (l₂ + k)) := by
      have hk1 : gammaKernelTerm u₁ u₂ l₁ l₂ (k + 1) =
          (u₁ + k) * (u₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k :=
        gammaKernelTerm_succ (hu₁ k) (hu₂ k)
      have hl1 : l₁ + k ≠ 0 := hl₁ k
      have hl2 : l₂ + k ≠ 0 := hl₂ k
      have hk0 : gammaKernelTerm u₁ u₂ l₁ l₂ k =
          (l₁ + k) * (l₂ + k) * gammaKernelTerm u₁ u₂ (l₁ + 1) (l₂ + 1) k := by
        rw [← mul_gammaKernelTerm_add_l2 u₁ u₂ l₁ l₂ k,
          ← mul_gammaKernelTerm_add_l1 u₁ u₂ l₁ (l₂ + 1) k]
        ring
      rw [hk1, hk0]
      field_simp
    rw [hstep, abs_mul, abs_mul, abs_div, abs_div]
    ring

/-- Auxiliary `tsum` comparison: if `∀ k, |f k| ≤ C * g k` with `Summable f` and `Summable g`, then
`|∑' k, f k| ≤ C * ∑' k, g k`. -/
theorem abs_tsum_le_mul_tsum {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) {C : ℝ}
    (_hC : 0 ≤ C) (hbound : ∀ k : ℕ, |f k| ≤ C * g k) :
    |∑' k : ℕ, f k| ≤ C * ∑' k : ℕ, g k := by
  have hnorm : Summable (fun k : ℕ ↦ ‖f k‖) := by simpa [Real.norm_eq_abs] using hf.abs
  calc |∑' k : ℕ, f k|
      = ‖∑' k : ℕ, f k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' k : ℕ, |f k| := by simp [Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, C * g k := hf.abs.tsum_le_tsum hbound (hg.mul_left C)
    _ = C * ∑' k : ℕ, g k := tsum_mul_left

/-- Uniform bound on `|gammaKernelSum u₁ u₂ l₁ l₂|` when `0 < u₁ ≤ l₁ + N` (`N : ℕ`), `1 ≤ l₁`,
`|u₂| + N + 2 ≤ l₂`, and `u₂ ∉ -ℕ`: the constant depends **only** on `u₂` and `N`. -/
theorem abs_gammaKernelSum_le_of_shift {u₁ u₂ l₁ l₂ : ℝ} (N : ℕ)
    (hu₁ : 0 < u₁) (hl₁ : 1 ≤ l₁) (hu₁_le : u₁ ≤ l₁ + N)
    (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) (hl₂ : |u₂| + N + 2 ≤ l₂) :
    |gammaKernelSum u₁ u₂ l₁ l₂| ≤
      ((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N *
          ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2) *
        |gammaKernelTerm u₁ u₂ l₁ l₂ 0| := by
  have hu₂_abs : 0 < |u₂| := abs_pos.mpr (by simpa using hu₂ 0)
  have hl₁_pos : 0 < l₁ := by linarith
  have hl₂_pos : 0 < l₂ := by linarith
  have hu₁_ne : ∀ k : ℕ, u₁ + k ≠ 0 := fun k ↦ by positivity
  have hl₁_ne : ∀ k : ℕ, l₁ + k ≠ 0 := fun k ↦ by positivity
  have hl₂_ne : ∀ k : ℕ, l₂ + k ≠ 0 := fun k ↦ by positivity
  have hs : 1 < l₁ + l₂ - u₁ - u₂ := by
    have := le_abs_self u₂
    linarith
  have hsum_f := summable_gammaKernelTerm hs
  have hsum_g : Summable (fun k : ℕ ↦ (1 : ℝ) / (|u₂| + k) ^ 2) := by
    have h2 := (Real.summable_one_div_nat_add_rpow |u₂| (2 : ℝ)).mpr (by norm_num)
    refine h2.congr fun k ↦ ?_
    simp [add_comm (k : ℝ) |u₂|]
  have hM : 0 ≤ max 1 (1 / |u₂|) := le_max_of_le_left zero_le_one
  have hterm : ∀ k : ℕ, |gammaKernelTerm u₁ u₂ l₁ l₂ k| ≤
      (((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N) * |gammaKernelTerm u₁ u₂ l₁ l₂ 0|) *
        ((1 : ℝ) / (|u₂| + k) ^ 2) := by
    intro k
    rw [abs_gammaKernelTerm_eq_mul_prod hu₁_ne hu₂ hl₁_ne hl₂_ne k, Finset.prod_mul_distrib]
    have hp1 : (∏ i ∈ Finset.range k, |u₁ + i| / |l₁ + i|) ≤ (1 + (k : ℝ)) ^ N := by
      calc ∏ i ∈ Finset.range k, |u₁ + i| / |l₁ + i|
          ≤ ∏ i ∈ Finset.range k, (l₁ + N + i) / (l₁ + i) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
            rw [abs_of_pos (by positivity : 0 < u₁ + i),
              abs_of_pos (by positivity : 0 < l₁ + i)]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (1 + (k : ℝ) / l₁) ^ N := prod_range_add_div_le hl₁_pos N k
        _ ≤ (1 + (k : ℝ)) ^ N := by
            gcongr
            exact div_le_self (Nat.cast_nonneg k) hl₁
    have hp2 : (∏ i ∈ Finset.range k, |u₂ + i| / |l₂ + i|) ≤
        ((|u₂| + N + 2) / (|u₂| + k)) ^ (N + 2) := by
      calc ∏ i ∈ Finset.range k, |u₂ + i| / |l₂ + i|
          ≤ ∏ i ∈ Finset.range k, (|u₂| + i) / (|u₂| + (N + 2 : ℕ) + i) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
            rw [abs_of_pos (by positivity : 0 < l₂ + i)]
            refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
            · exact (abs_add_le _ _).trans_eq (by rw [abs_natCast_real])
            · push_cast; linarith
        _ ≤ ((|u₂| + (N + 2 : ℕ)) / (|u₂| + k)) ^ (N + 2) :=
            prod_range_div_add_le hu₂_abs le_rfl k
        _ = ((|u₂| + N + 2) / (|u₂| + k)) ^ (N + 2) := by push_cast; ring_nf
    have hcomb : (1 + (k : ℝ)) ^ N * ((|u₂| + N + 2) / (|u₂| + k)) ^ (N + 2) ≤
        ((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N) * ((1 : ℝ) / (|u₂| + k) ^ 2) := by
      have hk0 : 0 < |u₂| + k := by positivity
      have hrat : (1 + (k : ℝ)) / (|u₂| + k) ≤ max 1 (1 / |u₂|) := by
        rw [div_le_iff₀ hk0]
        by_cases hle : |u₂| ≤ 1
        · have h1 : (1 / |u₂|) * |u₂| = 1 := one_div_mul_cancel hu₂_abs.ne'
          calc 1 + (k : ℝ) = (1 / |u₂|) * |u₂| + 1 * (k : ℝ) := by rw [h1, one_mul]
            _ ≤ max 1 (1 / |u₂|) * |u₂| + max 1 (1 / |u₂|) * (k : ℝ) := by
              gcongr
              · exact le_max_right _ _
              · exact le_max_left _ _
            _ = max 1 (1 / |u₂|) * (|u₂| + k) := by ring
        · push Not at hle
          calc 1 + (k : ℝ) ≤ |u₂| + k := by linarith
            _ = 1 * (|u₂| + k) := (one_mul _).symm
            _ ≤ max 1 (1 / |u₂|) * (|u₂| + k) := by gcongr; exact le_max_left _ _
      rw [div_pow, pow_add (|u₂| + k) N 2]
      calc (1 + (k : ℝ)) ^ N * ((|u₂| + N + 2) ^ (N + 2) / ((|u₂| + k) ^ N * (|u₂| + k) ^ 2))
          = (|u₂| + N + 2) ^ (N + 2) * ((1 + (k : ℝ)) / (|u₂| + k)) ^ N *
              ((1 : ℝ) / (|u₂| + k) ^ 2) := by rw [div_pow]; field_simp
        _ ≤ (|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N * ((1 : ℝ) / (|u₂| + k) ^ 2) := by
            gcongr
        _ = ((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N) *
              ((1 : ℝ) / (|u₂| + k) ^ 2) := by ring
    calc |gammaKernelTerm u₁ u₂ l₁ l₂ 0| *
          ((∏ i ∈ Finset.range k, |u₁ + i| / |l₁ + i|) *
            (∏ i ∈ Finset.range k, |u₂ + i| / |l₂ + i|))
        ≤ |gammaKernelTerm u₁ u₂ l₁ l₂ 0| *
            ((1 + (k : ℝ)) ^ N * ((|u₂| + N + 2) / (|u₂| + k)) ^ (N + 2)) := by gcongr
      _ ≤ |gammaKernelTerm u₁ u₂ l₁ l₂ 0| *
            (((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N) *
              ((1 : ℝ) / (|u₂| + k) ^ 2)) := by gcongr
      _ = (((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N) *
            |gammaKernelTerm u₁ u₂ l₁ l₂ 0|) * ((1 : ℝ) / (|u₂| + k) ^ 2) := by ring
  rw [gammaKernelSum_def]
  calc |∑' k : ℕ, gammaKernelTerm u₁ u₂ l₁ l₂ k|
      ≤ (((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N) *
          |gammaKernelTerm u₁ u₂ l₁ l₂ 0|) * ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2 :=
        abs_tsum_le_mul_tsum hsum_f hsum_g (by positivity) hterm
    _ = ((|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N *
          ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2) * |gammaKernelTerm u₁ u₂ l₁ l₂ 0| := by ring

/-- Archetype 1 uniform bound: for `du₁ ≤ dl₁` and `1 ≤ dl₂`, along the trajectory
`(u₁₀ + du₁ * m, u₂, l₁₀ + dl₁ * m, l₂₀ + dl₂ * m)` there exist `M₀` and `C` independent of `m`
such that `|gammaKernelSum ...| ≤ C * |gammaKernelTerm ... 0|` for all `m ≥ M₀`. -/
theorem exists_uniform_abs_gammaKernelSum_le (u₁₀ u₂ l₁₀ l₂₀ : ℝ) {du₁ dl₁ dl₂ : ℕ}
    (hdu : du₁ ≤ dl₁) (hdl₁ : 1 ≤ dl₁) (hdl₂ : 1 ≤ dl₂) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0)
    (hu₁₀ : du₁ = 0 → ∀ k : ℕ, u₁₀ + k ≠ 0) :
    ∃ M₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, M₀ ≤ m →
      |gammaKernelSum (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m)| ≤
        C * |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| := by
  have hu₂_abs : 0 < |u₂| := abs_pos.mpr (by simpa using hu₂ 0)
  have hsum_g : Summable (fun k : ℕ ↦ (1 : ℝ) / (|u₂| + k) ^ 2) := by
    refine ((Real.summable_one_div_nat_add_rpow |u₂| (2 : ℝ)).mpr (by norm_num)).congr fun k ↦ ?_
    simp [add_comm (k : ℝ) |u₂|]
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2 :=
    tsum_nonneg fun k ↦ by positivity
  by_cases hdu0 : du₁ = 0
  · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max (|u₁₀| - l₁₀) (1 - l₁₀)) (|u₂| + 2 - l₂₀))
    refine ⟨M₀, (|u₂| + 2) ^ 2 * ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2, by positivity, fun m hm ↦ ?_⟩
    have hm' : (M₀ : ℝ) ≤ m := by exact_mod_cast hm
    have hdl1' : (1 : ℝ) ≤ dl₁ := by exact_mod_cast hdl₁
    have hdl2' : (1 : ℝ) ≤ dl₂ := by exact_mod_cast hdl₂
    have hm1 : (dl₁ : ℝ) * m ≥ m := by nlinarith
    have hm2 : (dl₂ : ℝ) * m ≥ m := by nlinarith
    have hgt1 : |u₁₀| - l₁₀ < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
      (lt_of_lt_of_le hM₀ hm')
    have hgt2 : 1 - l₁₀ < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (lt_of_lt_of_le hM₀ hm')
    have hgt3 : |u₂| + 2 - l₂₀ < m := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM₀ hm')
    have hl1 : 1 ≤ l₁₀ + dl₁ * m := by linarith
    have hl2 : |u₂| + 2 ≤ l₂₀ + dl₂ * m := by linarith
    have hu1_abs : |u₁₀| ≤ l₁₀ + dl₁ * m := by linarith
    have hl2_pos : 0 < l₂₀ + dl₂ * m := by linarith
    have hdu0_m : (du₁ : ℝ) * m = 0 := by rw [hdu0]; simp
    have hsum_f := summable_gammaKernelTerm (u₁ := u₁₀ + du₁ * m) (u₂ := u₂)
      (l₁ := l₁₀ + dl₁ * m) (l₂ := l₂₀ + dl₂ * m) (by
        have h1 : u₁₀ ≤ |u₁₀| := le_abs_self _
        have h2 : u₂ ≤ |u₂| := le_abs_self _
        linarith)
    have hterm : ∀ k : ℕ,
        |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) k| ≤
          ((|u₂| + 2) ^ 2 *
            |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) *
            ((1 : ℝ) / (|u₂| + k) ^ 2) := by
      intro k
      have hu1' : ∀ k : ℕ, u₁₀ + du₁ * (m : ℝ) + k ≠ 0 := by
        simpa [hdu0] using hu₁₀ hdu0
      rw [abs_gammaKernelTerm_eq_mul_prod hu1' hu₂
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) k, Finset.prod_mul_distrib]
      have hp1 : (∏ i ∈ Finset.range k, |u₁₀ + du₁ * (m : ℝ) + i| / |l₁₀ + dl₁ * m + i|) ≤ 1 := by
        refine prod_le_one_real _ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
        rw [hdu0_m, add_zero, div_le_one (by positivity),
          abs_of_pos (by positivity : 0 < l₁₀ + dl₁ * m + i)]
        exact (abs_add_le _ _).trans (by rw [abs_natCast_real]; linarith)
      have hp2 : (∏ i ∈ Finset.range k, |u₂ + i| / |l₂₀ + dl₂ * m + i|) ≤
          ((|u₂| + 2) / (|u₂| + k)) ^ 2 := by
        calc ∏ i ∈ Finset.range k, |u₂ + i| / |l₂₀ + dl₂ * m + i|
            ≤ ∏ i ∈ Finset.range k, (|u₂| + i) / (|u₂| + (2 : ℕ) + i) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
              rw [abs_of_pos (by positivity : 0 < l₂₀ + dl₂ * m + i)]
              exact div_le_div₀ (by positivity)
                ((abs_add_le _ _).trans_eq (by rw [abs_natCast_real])) (by positivity)
                (by push_cast; linarith)
          _ ≤ ((|u₂| + (2 : ℕ)) / (|u₂| + k)) ^ 2 :=
              prod_range_div_add_le hu₂_abs le_rfl k
          _ = ((|u₂| + 2) / (|u₂| + k)) ^ 2 := by norm_num
      calc |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| *
            ((∏ i ∈ Finset.range k, |u₁₀ + du₁ * m + i| / |l₁₀ + dl₁ * m + i|) *
              (∏ i ∈ Finset.range k, |u₂ + i| / |l₂₀ + dl₂ * m + i|))
          ≤ |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| *
              (1 * ((|u₂| + 2) / (|u₂| + k)) ^ 2) := by gcongr
        _ = ((|u₂| + 2) ^ 2 *
              |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) *
              ((1 : ℝ) / (|u₂| + k) ^ 2) := by rw [div_pow]; ring
    rw [gammaKernelSum_def]
    calc |∑' k : ℕ, gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) k|
        ≤ ((|u₂| + 2) ^ 2 *
            |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) *
            ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2 :=
          abs_tsum_le_mul_tsum hsum_f hsum_g (by positivity) hterm
      _ = ((|u₂| + 2) ^ 2 * ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2) *
            |gammaKernelTerm (u₁₀ + du₁ * m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| := by ring
  · have hdu_pos : (1 : ℝ) ≤ du₁ := by exact_mod_cast Nat.pos_of_ne_zero hdu0
    have hM_nonneg : 0 ≤ max 1 (1 / |u₂|) := le_max_of_le_left zero_le_one
    obtain ⟨N, hN⟩ := exists_nat_gt (u₁₀ - l₁₀)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt
      (max (max (1 - u₁₀) (1 - l₁₀)) (|u₂| + N + 2 - l₂₀))
    refine ⟨M₀, (|u₂| + N + 2) ^ (N + 2) * (max 1 (1 / |u₂|)) ^ N *
        ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2, by positivity, fun m hm ↦ ?_⟩
    have hm' : (M₀ : ℝ) ≤ m := by exact_mod_cast hm
    have hdl1' : (1 : ℝ) ≤ dl₁ := by exact_mod_cast hdl₁
    have hdl2' : (1 : ℝ) ≤ dl₂ := by exact_mod_cast hdl₂
    have hdu_le' : (du₁ : ℝ) ≤ dl₁ := by exact_mod_cast hdu
    have hgt1 : 1 - u₁₀ < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
      (lt_of_lt_of_le hM₀ hm')
    have hgt2 : 1 - l₁₀ < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (lt_of_lt_of_le hM₀ hm')
    have hgt3 : |u₂| + N + 2 - l₂₀ < m :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM₀ hm')
    have hm_du : (m : ℝ) ≤ du₁ * m := by nlinarith
    have hm_dl1 : (m : ℝ) ≤ dl₁ * m := by nlinarith
    have hm_dl2 : (m : ℝ) ≤ dl₂ * m := by nlinarith
    have hdu_dl_m : (du₁ : ℝ) * m ≤ dl₁ * m := by gcongr
    exact abs_gammaKernelSum_le_of_shift N (by linarith) (by linarith) (by linarith)
      hu₂ (by linarith)

/-- Archetype 2 bound (`ternary`, `sec5_1`): when `1 ≤ u₁`, `u₁ + 2 ≤ l₁`, `0 < u₂`, `u₂ ≤ l₂`,
`|gammaKernelSum u₁ u₂ l₁ l₂| ≤ ((u₁ + 2) ^ 2 * ∑' k : ℕ, 1 / (1 + k) ^ 2) *
|gammaKernelTerm u₁ u₂ l₁ l₂ 0|`. -/
theorem abs_gammaKernelSum_le_quad_of_pos {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : 1 ≤ u₁)
    (hl₁ : u₁ + 2 ≤ l₁) (hu₂ : 0 < u₂) (hl₂ : u₂ ≤ l₂) :
    |gammaKernelSum u₁ u₂ l₁ l₂| ≤
      ((u₁ + 2) ^ 2 * ∑' k : ℕ, (1 : ℝ) / (1 + k) ^ 2) * |gammaKernelTerm u₁ u₂ l₁ l₂ 0| := by
  have hu₁_pos : 0 < u₁ := by linarith
  have hl₁_pos : 0 < l₁ := by linarith
  have hl₂_pos : 0 < l₂ := by linarith
  have hs : 1 < l₁ + l₂ - u₁ - u₂ := by linarith
  have hsum_f := summable_gammaKernelTerm hs
  have hsum_g : Summable (fun k : ℕ ↦ (1 : ℝ) / (1 + k) ^ 2) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)).mpr (by norm_num)).congr fun k ↦ ?_
    simp [add_comm (k : ℝ) 1]
  have hterm : ∀ k : ℕ, |gammaKernelTerm u₁ u₂ l₁ l₂ k| ≤
      ((u₁ + 2) ^ 2 * |gammaKernelTerm u₁ u₂ l₁ l₂ 0|) * ((1 : ℝ) / (1 + k) ^ 2) := by
    intro k
    rw [abs_gammaKernelTerm_eq_mul_prod (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) k, Finset.prod_mul_distrib]
    have hp1 : (∏ i ∈ Finset.range k, |u₁ + i| / |l₁ + i|) ≤ ((u₁ + 2) / (1 + k)) ^ 2 := by
      calc ∏ i ∈ Finset.range k, |u₁ + i| / |l₁ + i|
          ≤ ∏ i ∈ Finset.range k, (u₁ + i) / (u₁ + (2 : ℕ) + i) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
            rw [abs_of_pos (by positivity : 0 < u₁ + i),
              abs_of_pos (by positivity : 0 < l₁ + i)]
            exact div_le_div_of_nonneg_left (by positivity) (by push_cast; positivity)
              (by push_cast; linarith)
        _ ≤ ((u₁ + (2 : ℕ)) / (u₁ + k)) ^ 2 := prod_range_div_add_le hu₁_pos le_rfl k
        _ ≤ ((u₁ + 2) / (1 + k)) ^ 2 := by
            push_cast
            gcongr
    have hp2 : (∏ i ∈ Finset.range k, |u₂ + i| / |l₂ + i|) ≤ 1 := by
      refine prod_le_one_real _ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
      rw [abs_of_pos (by positivity : 0 < u₂ + i), abs_of_pos (by positivity : 0 < l₂ + i),
        div_le_one (by positivity)]
      linarith
    calc |gammaKernelTerm u₁ u₂ l₁ l₂ 0| *
          ((∏ i ∈ Finset.range k, |u₁ + i| / |l₁ + i|) *
            (∏ i ∈ Finset.range k, |u₂ + i| / |l₂ + i|))
        ≤ |gammaKernelTerm u₁ u₂ l₁ l₂ 0| * (((u₁ + 2) / (1 + k)) ^ 2 * 1) := by gcongr
      _ = ((u₁ + 2) ^ 2 * |gammaKernelTerm u₁ u₂ l₁ l₂ 0|) * ((1 : ℝ) / (1 + k) ^ 2) := by
          rw [div_pow]; ring
  rw [gammaKernelSum_def]
  calc |∑' k : ℕ, gammaKernelTerm u₁ u₂ l₁ l₂ k|
      ≤ ((u₁ + 2) ^ 2 * |gammaKernelTerm u₁ u₂ l₁ l₂ 0|) * ∑' k : ℕ, (1 : ℝ) / (1 + k) ^ 2 :=
        abs_tsum_le_mul_tsum hsum_f hsum_g (by positivity) hterm
    _ = ((u₁ + 2) ^ 2 * ∑' k : ℕ, (1 : ℝ) / (1 + k) ^ 2) * |gammaKernelTerm u₁ u₂ l₁ l₂ 0| := by
        ring

/-- Archetype 3 uniform bound (`unary2`, `sec5_3`): along
`(u₁₀ - m, u₂, l₁₀ + dl₁ * m, l₂₀ + dl₂ * m)` with `1 ≤ dl₁`, `1 ≤ dl₂`, `u₁₀ ∉ ℤ`, and
`u₂ ∉ -ℕ`, there exist `M₀` and `C` independent of `m` such that
`|gammaKernelSum ...| ≤ C * |gammaKernelTerm ... 0|` for all `m ≥ M₀`. -/
theorem exists_uniform_abs_gammaKernelSum_le_neg (u₁₀ u₂ l₁₀ l₂₀ : ℝ) {dl₁ dl₂ : ℕ}
    (hdl₁ : 1 ≤ dl₁) (hdl₂ : 1 ≤ dl₂)
    (hu₁ : ∀ m k : ℕ, u₁₀ - m + k ≠ 0) (hu₂ : ∀ k : ℕ, u₂ + k ≠ 0) :
    ∃ M₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, M₀ ≤ m →
      |gammaKernelSum (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m)| ≤
        C * |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| := by
  have hu₂_abs : 0 < |u₂| := abs_pos.mpr (by simpa using hu₂ 0)
  have hsum_g : Summable (fun k : ℕ ↦ (1 : ℝ) / (|u₂| + k) ^ 2) := by
    refine ((Real.summable_one_div_nat_add_rpow |u₂| (2 : ℝ)).mpr (by norm_num)).congr fun k ↦ ?_
    simp [add_comm (k : ℝ) |u₂|]
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2 :=
    tsum_nonneg fun k ↦ by positivity
  let I₀ : ℕ := ⌈|u₁₀| - l₁₀⌉₊ + 1
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt
    (max (max (|u₁₀| + I₀ + 1 - l₁₀) (|u₁₀| - 2 * l₁₀)) (max (1 - l₁₀) (|u₂| + 2 - l₂₀)))
  refine ⟨M₀, (2 : ℝ) ^ I₀ * (|u₂| + 2) ^ 2 * ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2,
    by positivity, fun m hm ↦ ?_⟩
  have hm' : (M₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hdl1' : (1 : ℝ) ≤ dl₁ := by exact_mod_cast hdl₁
  have hdl2' : (1 : ℝ) ≤ dl₂ := by exact_mod_cast hdl₂
  have hm_dl1 : (m : ℝ) ≤ dl₁ * m := by nlinarith
  have hm_dl2 : (m : ℝ) ≤ dl₂ * m := by nlinarith
  have hgt_a : |u₁₀| + I₀ + 1 - l₁₀ < m :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_of_lt_of_le hM₀ hm')
  have hgt_b : |u₁₀| - 2 * l₁₀ < m :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_of_lt_of_le hM₀ hm')
  have hgt_c : 1 - l₁₀ < m :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_of_lt_of_le hM₀ hm')
  have hgt_d : |u₂| + 2 - l₂₀ < m :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_of_lt_of_le hM₀ hm')
  have hl1 : 1 ≤ l₁₀ + dl₁ * m := by linarith
  have hl2 : |u₂| + 2 ≤ l₂₀ + dl₂ * m := by linarith
  have hl2_pos : 0 < l₂₀ + dl₂ * m := by linarith
  have hs : 1 < (l₁₀ + dl₁ * m) + (l₂₀ + dl₂ * m) - (u₁₀ - m) - u₂ := by
    have h1 : u₁₀ ≤ |u₁₀| := le_abs_self _
    have h2 : u₂ ≤ |u₂| := le_abs_self _
    linarith
  have hsum_f := summable_gammaKernelTerm hs
  have hI₀ : |u₁₀| - l₁₀ ≤ I₀ := by
    have hceil : |u₁₀| - l₁₀ ≤ ⌈|u₁₀| - l₁₀⌉₊ := Nat.le_ceil _
    have hI : (⌈|u₁₀| - l₁₀⌉₊ : ℝ) ≤ I₀ := by exact_mod_cast Nat.le_succ _
    linarith
  have hterm : ∀ k : ℕ,
      |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) k| ≤
        ((2 : ℝ) ^ I₀ * (|u₂| + 2) ^ 2 *
          |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) *
          ((1 : ℝ) / (|u₂| + k) ^ 2) := by
    intro k
    rw [abs_gammaKernelTerm_eq_mul_prod (hu₁ m) hu₂
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) k, Finset.prod_mul_distrib]
    have hp1 : (∏ i ∈ Finset.range k, |u₁₀ - m + i| / |l₁₀ + dl₁ * m + i|) ≤ (2 : ℝ) ^ I₀ := by
      let w : ℕ → ℝ := fun i ↦ if i < I₀ then 2 else 1
      have hw_ge : ∀ i : ℕ, 1 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> norm_num
      have hfactor : ∀ i : ℕ, |u₁₀ - m + i| / |l₁₀ + dl₁ * m + i| ≤ w i := by
        intro i
        rw [abs_of_pos (by positivity : 0 < l₁₀ + dl₁ * m + i)]
        dsimp [w]
        split_ifs with hi
        · rw [div_le_iff₀ (by positivity)]
          have hi' : (i : ℝ) ≤ I₀ := by exact_mod_cast hi.le
          have hab : |u₁₀ - m + i| ≤ |u₁₀| + m + i := by
            calc |u₁₀ - m + i| = |u₁₀ + ((i : ℝ) - m)| := by ring_nf
              _ ≤ |u₁₀| + |(i : ℝ) - m| := abs_add_le _ _
              _ ≤ |u₁₀| + (|(i : ℝ)| + |(m : ℝ)|) := by gcongr; exact abs_sub _ _
              _ = |u₁₀| + m + i := by rw [abs_natCast_real, abs_natCast_real]; ring
          linarith
        · push Not at hi
          rw [div_le_one (by positivity)]
          have hi' : (I₀ : ℝ) ≤ i := by exact_mod_cast hi
          by_cases him : i ≤ m
          · have him' : (i : ℝ) ≤ m := by exact_mod_cast him
            have hab : |u₁₀ - m + i| ≤ |u₁₀| + (m - i) := by
              have hle_im : (i : ℝ) - m ≤ 0 := by linarith
              calc |u₁₀ - m + i| = |u₁₀ + ((i : ℝ) - m)| := by ring_nf
                _ ≤ |u₁₀| + |(i : ℝ) - m| := abs_add_le _ _
                _ = |u₁₀| + (m - i) := by rw [abs_of_nonpos hle_im]; ring
            linarith
          · push Not at him
            have him' : (m : ℝ) ≤ i := by exact_mod_cast him.le
            have hab : |u₁₀ - m + i| ≤ |u₁₀| + (i - m) := by
              have hge_im : 0 ≤ (i : ℝ) - m := by linarith
              calc |u₁₀ - m + i| = |u₁₀ + ((i : ℝ) - m)| := by ring_nf
                _ ≤ |u₁₀| + |(i : ℝ) - m| := abs_add_le _ _
                _ = |u₁₀| + (i - m) := by rw [abs_of_nonneg hge_im]
            linarith
      calc ∏ i ∈ Finset.range k, |u₁₀ - m + i| / |l₁₀ + dl₁ * m + i|
          ≤ ∏ i ∈ Finset.range k, w i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hfactor i)
        _ ≤ ∏ i ∈ Finset.range (max k I₀), w i := by
            have hsub0 := Finset.prod_sdiff (s₁ := Finset.range k)
              (s₂ := Finset.range (max k I₀)) (f := w)
              (Finset.range_subset_range.mpr (le_max_left _ _))
            rw [← hsub0]
            refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ ↦ by linarith [hw_ge i]) ?_
            calc (1 : ℝ) = ∏ _ ∈ Finset.range (max k I₀) \ Finset.range k, (1 : ℝ) := by simp
              _ ≤ ∏ i ∈ Finset.range (max k I₀) \ Finset.range k, w i :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun i _ ↦ hw_ge i)
        _ = (2 : ℝ) ^ I₀ := by
            have hsub := Finset.prod_sdiff (s₁ := Finset.range I₀)
              (s₂ := Finset.range (max k I₀)) (f := w)
              (Finset.range_subset_range.mpr (le_max_right _ _))
            rw [← hsub]
            have h1 : (∏ i ∈ Finset.range (max k I₀) \ Finset.range I₀, w i) = 1 := by
              refine Finset.prod_eq_one fun i hi ↦ ?_
              have hnot : ¬(i < I₀) :=
                fun hlt ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr hlt)
              simp [w, hnot]
            have h2 : (∏ i ∈ Finset.range I₀, w i) = (2 : ℝ) ^ I₀ := by
              calc ∏ i ∈ Finset.range I₀, w i
                  = ∏ _ ∈ Finset.range I₀, (2 : ℝ) := by
                    refine Finset.prod_congr rfl fun i hi ↦ ?_
                    simp [w, Finset.mem_range.mp hi]
                _ = (2 : ℝ) ^ I₀ := by simp
            rw [h1, h2, one_mul]
    have hp2 : (∏ i ∈ Finset.range k, |u₂ + i| / |l₂₀ + dl₂ * m + i|) ≤
        ((|u₂| + 2) / (|u₂| + k)) ^ 2 := by
      calc ∏ i ∈ Finset.range k, |u₂ + i| / |l₂₀ + dl₂ * m + i|
          ≤ ∏ i ∈ Finset.range k, (|u₂| + i) / (|u₂| + (2 : ℕ) + i) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
            rw [abs_of_pos (by positivity : 0 < l₂₀ + dl₂ * m + i)]
            exact div_le_div₀ (by positivity)
              ((abs_add_le _ _).trans_eq (by rw [abs_natCast_real])) (by positivity)
              (by push_cast; linarith)
        _ ≤ ((|u₂| + (2 : ℕ)) / (|u₂| + k)) ^ 2 := prod_range_div_add_le hu₂_abs le_rfl k
        _ = ((|u₂| + 2) / (|u₂| + k)) ^ 2 := by norm_num
    calc |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| *
          ((∏ i ∈ Finset.range k, |u₁₀ - m + i| / |l₁₀ + dl₁ * m + i|) *
            (∏ i ∈ Finset.range k, |u₂ + i| / |l₂₀ + dl₂ * m + i|))
        ≤ |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| *
            ((2 : ℝ) ^ I₀ * ((|u₂| + 2) / (|u₂| + k)) ^ 2) := by gcongr
      _ = ((2 : ℝ) ^ I₀ * (|u₂| + 2) ^ 2 *
            |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) *
            ((1 : ℝ) / (|u₂| + k) ^ 2) := by rw [div_pow]; ring
  rw [gammaKernelSum_def]
  calc |∑' k : ℕ, gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) k|
      ≤ ((2 : ℝ) ^ I₀ * (|u₂| + 2) ^ 2 *
          |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0|) *
          ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2 :=
        abs_tsum_le_mul_tsum hsum_f hsum_g (by positivity) hterm
    _ = ((2 : ℝ) ^ I₀ * (|u₂| + 2) ^ 2 * ∑' k : ℕ, (1 : ℝ) / (|u₂| + k) ^ 2) *
          |gammaKernelTerm (u₁₀ - m) u₂ (l₁₀ + dl₁ * m) (l₂₀ + dl₂ * m) 0| := by ring

/-- Helper bounding `∏ i ∈ range m, |step i|` by `K * q ^ m` when `∀ i ≥ M, |step i| ≤ q` and
`0 < q`. -/
private theorem prod_range_abs_le_mul_pow {step : ℕ → ℝ} {M : ℕ} {q : ℝ} (hq : 0 < q)
    (hstep : ∀ i, M ≤ i → |step i| ≤ q) {m : ℕ} (hm : M ≤ m) :
    (∏ i ∈ Finset.range m, |step i|) ≤ (∏ i ∈ Finset.range M, max (|step i| / q) 1) * q ^ m := by
  let K : ℝ := ∏ i ∈ Finset.range M, max (|step i| / q) 1
  have hsub := Finset.prod_sdiff (s₁ := Finset.range M) (s₂ := Finset.range m)
    (f := fun i ↦ |step i|) (Finset.range_subset_range.mpr hm)
  rw [← hsub]
  have hcard : (Finset.range m \ Finset.range M).card = m - M := by
    rw [Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr hm),
      Finset.card_range, Finset.card_range]
  have h1 : (∏ i ∈ Finset.range m \ Finset.range M, |step i|) ≤ q ^ (m - M) := by
    calc ∏ i ∈ Finset.range m \ Finset.range M, |step i|
        ≤ ∏ _ ∈ Finset.range m \ Finset.range M, q := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ ?_)
          have hi_ge : M ≤ i := by
            by_contra hlt
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr (by omega))
          exact hstep i hi_ge
      _ = q ^ (Finset.range m \ Finset.range M).card := Finset.prod_const q
      _ = q ^ (m - M) := by rw [hcard]
  have h2 : (∏ i ∈ Finset.range M, |step i|) ≤ K * q ^ M := by
    calc ∏ i ∈ Finset.range M, |step i|
        = ∏ i ∈ Finset.range M, (|step i| / q * q) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          field_simp
      _ = (∏ i ∈ Finset.range M, |step i| / q) * q ^ M := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ K * q ^ M := by
          gcongr
          exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ le_max_left _ _)
  calc (∏ i ∈ Finset.range m \ Finset.range M, |step i|) * (∏ i ∈ Finset.range M, |step i|)
      ≤ q ^ (m - M) * (K * q ^ M) := by gcongr
    _ = K * (q ^ (m - M) * q ^ M) := by ring
    _ = K * q ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]

/-- Geometric product + polynomial decay lemma: if `∀ᶠ i in atTop, |step i| ≤ q` with `0 ≤ q < 1`
and `|tail m| ≤ C * (1 + m : ℝ) ^ D` eventually, then
`(∏ i ∈ Finset.range m, step i) * tail m → 0` as `m → ∞`. -/
theorem tendsto_prod_mul_poly_of_eventually_le {step tail : ℕ → ℝ} {q C : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (D : ℕ)
    (hstep : ∀ᶠ i in atTop, |step i| ≤ q)
    (htail : ∀ᶠ m in atTop, |tail m| ≤ C * (1 + (m : ℝ)) ^ D) :
    Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, step i) * tail m) atTop (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hstep
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp htail
  let M := max M₁ M₂
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hq0' : q = 0 := hq_zero.symm
    subst hq0'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (M₁ + 1)] with m hm
    have hm' : M₁ < m := by omega
    have hzero : step M₁ = 0 := abs_nonpos_iff.mp (by linarith [hM₁ M₁ le_rfl])
    simp [Finset.prod_eq_zero (Finset.mem_range.mpr hm') hzero]
  · let K : ℝ := ∏ i ∈ Finset.range M, max (|step i| / q) 1
    have hbound : ∀ᶠ m in atTop,
        |(∏ i ∈ Finset.range m, step i) * tail m| ≤
          (K * max C 0) * ((1 + (m : ℝ)) ^ D * q ^ m) := by
      filter_upwards [eventually_ge_atTop M] with m hm
      have hM_prod : (∏ i ∈ Finset.range m, |step i|) ≤ K * q ^ m :=
        prod_range_abs_le_mul_pow hq_pos (fun i hi ↦ hM₁ i (le_trans (le_max_left _ _) hi)) hm
      have htail_m : |tail m| ≤ max C 0 * (1 + (m : ℝ)) ^ D :=
        (hM₂ m (le_trans (le_max_right _ _) hm)).trans (by gcongr; exact le_max_left _ _)
      rw [abs_mul, Finset.abs_prod]
      calc (∏ i ∈ Finset.range m, |step i|) * |tail m|
          ≤ (K * q ^ m) * (max C 0 * (1 + (m : ℝ)) ^ D) := by gcongr
        _ = (K * max C 0) * ((1 + (m : ℝ)) ^ D * q ^ m) := by ring
    have hpoly : Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)) ^ D * q ^ m) atTop (𝓝 0) := by
      have h1 : ∀ m : ℕ, (1 + (m : ℝ)) ^ D ≤ (2 : ℝ) ^ D * ((m : ℝ) ^ D + 1) := by
        intro m
        rcases m with _ | m
        · simp only [Nat.cast_zero, add_zero, one_pow]
          have h0D : (0 : ℝ) ≤ (0 : ℝ) ^ D := by positivity
          have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
          nlinarith
        · have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          calc (1 + ((m + 1 : ℕ) : ℝ)) ^ D
              ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ D := by gcongr; linarith
            _ = (2 : ℝ) ^ D * ((m + 1 : ℕ) : ℝ) ^ D := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ D * (((m + 1 : ℕ) : ℝ) ^ D + 1) := by gcongr; linarith
      have hlim1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ D * q ^ m + q ^ m)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one D hq0 hq1).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      have hlim2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ D * ((m : ℝ) ^ D * q ^ m + q ^ m))
          atTop (𝓝 0) := by
        simpa using hlim1.const_mul ((2 : ℝ) ^ D)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
        (Eventually.of_forall fun m ↦ by positivity) (Eventually.of_forall fun m ↦ ?_)
      calc (1 + (m : ℝ)) ^ D * q ^ m
          ≤ (2 : ℝ) ^ D * ((m : ℝ) ^ D + 1) * q ^ m := by gcongr; exact h1 m
        _ = (2 : ℝ) ^ D * ((m : ℝ) ^ D * q ^ m + q ^ m) := by ring
    refine squeeze_zero_norm' ?_ (by simpa using hpoly.const_mul (K * max C 0))
    filter_upwards [hbound] with m hm
    rw [Real.norm_eq_abs]
    exact hm

/-- Summability companion to `tendsto_prod_mul_poly_of_eventually_le`: if `∀ᶠ i, |step i| ≤ q`
with `0 ≤ q < 1` and `|poly j| ≤ C * (1 + j) ^ D` eventually, then
`Summable (fun j ↦ (∏ i ∈ Finset.range j, step i) * poly j)`. -/
theorem summable_prod_mul_poly_of_eventually_le {step poly : ℕ → ℝ} {q C : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (D : ℕ)
    (hstep : ∀ᶠ i in atTop, |step i| ≤ q)
    (hpoly : ∀ᶠ j in atTop, |poly j| ≤ C * (1 + (j : ℝ)) ^ D) :
    Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, step i) * poly j) := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hstep
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hpoly
  let M := max M₁ M₂
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hq0' : q = 0 := hq_zero.symm
    subst hq0'
    refine summable_of_ne_finset_zero (s := Finset.range (M₁ + 1)) fun j hj ↦ ?_
    have hj' : M₁ < j := by
      have := Finset.mem_range.not.mp hj
      omega
    have hzero : step M₁ = 0 := abs_nonpos_iff.mp (by linarith [hM₁ M₁ le_rfl])
    simp [Finset.prod_eq_zero (Finset.mem_range.mpr hj') hzero]
  · let K : ℝ := ∏ i ∈ Finset.range M, max (|step i| / q) 1
    have hMaj : Summable (fun j : ℕ ↦ (K * max C 0 * (2 : ℝ) ^ D) *
        ((j : ℝ) ^ D * q ^ j + q ^ j)) := by
      have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) ^ D * q ^ j) :=
        summable_pow_mul_geometric_of_norm_lt_one D
          (by simpa [Real.norm_eq_abs, abs_of_nonneg hq0])
      have hs2 : Summable (fun j : ℕ ↦ q ^ j) :=
        summable_geometric_of_lt_one hq0 hq1
      exact (hs1.add hs2).mul_left _
    refine Summable.of_norm_bounded_eventually_nat hMaj ?_
    filter_upwards [eventually_ge_atTop M] with j hj
    have hM_prod : (∏ i ∈ Finset.range j, |step i|) ≤ K * q ^ j :=
      prod_range_abs_le_mul_pow hq_pos (fun i hi ↦ hM₁ i (le_trans (le_max_left _ _) hi)) hj
    have hpoly_j : |poly j| ≤ max C 0 * (1 + (j : ℝ)) ^ D :=
      (hM₂ j (le_trans (le_max_right _ _) hj)).trans (by gcongr; exact le_max_left _ _)
    have h1 : (1 + (j : ℝ)) ^ D ≤ (2 : ℝ) ^ D * ((j : ℝ) ^ D + 1) := by
      rcases j with _ | j
      · simp only [Nat.cast_zero, add_zero, one_pow]
        have h0D : (0 : ℝ) ≤ (0 : ℝ) ^ D := by positivity
        have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
        nlinarith
      · have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        calc (1 + ((j + 1 : ℕ) : ℝ)) ^ D
            ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ D := by gcongr; linarith
          _ = (2 : ℝ) ^ D * ((j + 1 : ℕ) : ℝ) ^ D := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ D * (((j + 1 : ℕ) : ℝ) ^ D + 1) := by gcongr; linarith
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    calc (∏ i ∈ Finset.range j, |step i|) * |poly j|
        ≤ (K * q ^ j) * (max C 0 * (1 + (j : ℝ)) ^ D) := by gcongr
      _ ≤ (K * q ^ j) * (max C 0 * ((2 : ℝ) ^ D * ((j : ℝ) ^ D + 1))) := by gcongr
      _ = (K * max C 0 * (2 : ℝ) ^ D) * ((j : ℝ) ^ D * q ^ j + q ^ j) := by ring

/-- Exact Gamma-ratio asymptotic for any finite product of ratios
`∏ i ∈ Finset.range m, ((u + i) / (l + i))`: for `u ∉ -ℕ` and `l ∉ -ℕ`,
`|∏ i < m, (u + i) / (l + i)| ~ C * m ^ (u - l)` so it is `O(m ^ (u - l))` at `atTop`. -/
theorem prod_range_linear_div_isBigO {u l : ℝ} (hu : ∀ i : ℕ, u + i ≠ 0)
    (hl : ∀ i : ℕ, l + i ≠ 0) :
    (fun m : ℕ ↦ ∏ i ∈ Finset.range m, (u + i) / (l + i)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (u - l)) := by
  have hGamma : ∀ m : ℕ,
      (∏ i ∈ Finset.range m, (u + i) / (l + i)) =
        (Real.Gamma l / Real.Gamma u) * (Real.Gamma (u + m) / Real.Gamma (l + m)) := by
    intro m
    have gu : Real.Gamma u ≠ 0 := Real.Gamma_ne_zero (fun k hk ↦ hu k (by linarith))
    have gl : Real.Gamma l ≠ 0 := Real.Gamma_ne_zero (fun k hk ↦ hl k (by linarith))
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
      field_simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm, Nat.cast_succ,
        show u + ((m : ℝ) + 1) = (u + m) + 1 by ring,
        show l + ((m : ℝ) + 1) = (l + m) + 1 by ring,
        Real.Gamma_add_one (hu m), Real.Gamma_add_one (hl m)]
      have g_lm : Real.Gamma (l + m) ≠ 0 :=
        Real.Gamma_ne_zero (fun k hk ↦ hl (k + m) (by push_cast; linarith))
      have hm_l : l + m ≠ 0 := hl m
      field_simp
  have hO := (gamma_add_div_gamma_add_isEquivalent u l).isBigO.const_mul_left
    (Real.Gamma l / Real.Gamma u)
  exact hO.congr' (Eventually.of_forall fun m ↦ (hGamma m).symm) (Eventually.of_forall fun _ ↦ rfl)

/-- Exact Gamma-ratio asymptotic for step-2 ratios:
`∏ i < m, ((u₁ + 2 * i) * (u₂ + 2 * i)) / ((l₁ + 2 * i) * (l₂ + 2 * i))` is
`O(m ^ ((u₁ + u₂ - l₁ - l₂) / 2))` as `m → ∞`. -/
theorem prod_range_linear_two_step_div_isBigO {u₁ u₂ l₁ l₂ : ℝ}
    (hu₁ : ∀ i : ℕ, u₁ + 2 * i ≠ 0) (hu₂ : ∀ i : ℕ, u₂ + 2 * i ≠ 0)
    (hl₁ : ∀ i : ℕ, l₁ + 2 * i ≠ 0) (hl₂ : ∀ i : ℕ, l₂ + 2 * i ≠ 0) :
    (fun m : ℕ ↦ ∏ i ∈ Finset.range m,
        ((u₁ + 2 * i) * (u₂ + 2 * i)) / ((l₁ + 2 * i) * (l₂ + 2 * i))) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ ((u₁ + u₂ - l₁ - l₂) / 2)) := by
  have hrew : ∀ m : ℕ,
      (∏ i ∈ Finset.range m, ((u₁ + 2 * i) * (u₂ + 2 * i)) / ((l₁ + 2 * i) * (l₂ + 2 * i))) =
        (∏ i ∈ Finset.range m, (u₁ / 2 + i) / (l₁ / 2 + i)) *
          (∏ i ∈ Finset.range m, (u₂ / 2 + i) / (l₂ / 2 + i)) := by
    intro m
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : l₁ + 2 * (i : ℝ) ≠ 0 := hl₁ i
    have h2 : l₂ + 2 * (i : ℝ) ≠ 0 := hl₂ i
    have h3 : l₁ / 2 + (i : ℝ) ≠ 0 := by intro h; apply h1; linarith
    have h4 : l₂ / 2 + (i : ℝ) ≠ 0 := by intro h; apply h2; linarith
    field_simp
  have hO1 := prod_range_linear_div_isBigO (u := u₁ / 2) (l := l₁ / 2)
    (fun i h ↦ hu₁ i (by linarith)) (fun i h ↦ hl₁ i (by linarith))
  have hO2 := prod_range_linear_div_isBigO (u := u₂ / 2) (l := l₂ / 2)
    (fun i h ↦ hu₂ i (by linarith)) (fun i h ↦ hl₂ i (by linarith))
  have hmul := hO1.mul hO2
  refine hmul.congr' (Eventually.of_forall fun m ↦ (hrew m).symm) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.succ_le_iff.mp hm
  rw [← Real.rpow_add hm0]
  congr 1
  ring

/-- Telescoping gauge identity from an index `M`: if `w i ≠ 0` for all `i ≥ M`, then for `m ≥ M`,
`(∏ i ∈ range m, B i) * w m = (∏ i ∈ range M, B i) * w M *
  ∏ i ∈ range m \ range M, (B i * (w (i + 1) / w i))`.
Combined with `tendsto_prod_mul_poly_of_eventually_le`, this proves remainder vanishing whenever
`|B i * (w (i + 1) / w i)| → r < 1` and `|f m| ≤ C * (1 + m) ^ D * |w m|`. -/
theorem tendsto_prod_mul_of_ratio_lt_one {B f w : ℕ → ℝ} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (D : ℕ)
    (hw : ∀ᶠ i in atTop, w i ≠ 0)
    (hratio : Tendsto (fun i : ℕ ↦ |B i * (w (i + 1) / w i)|) atTop (𝓝 r))
    (hf : ∀ᶠ m in atTop, |f m| ≤ C * (1 + (m : ℝ)) ^ D * |w m|) :
    Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B i) * f m) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hw
  let step : ℕ → ℝ := fun i ↦ if M₀ ≤ i then |B i * (w (i + 1) / w i)| else 1
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hstep_nn : ∀ i : ℕ, 0 ≤ step i := fun i ↦ by
    dsimp [step]; split_ifs <;> positivity
  have hstep : ∀ᶠ i in atTop, |step i| ≤ q := by
    have hlt : ∀ᶠ i in atTop, |B i * (w (i + 1) / w i)| < q :=
      (tendsto_order.mp hratio).2 q (by dsimp [q]; linarith)
    filter_upwards [eventually_ge_atTop M₀, hlt] with i hi hq_lt
    rw [abs_of_nonneg (hstep_nn i)]
    simp only [step, hi, ↓reduceIte]
    exact hq_lt.le
  have htel : ∀ m : ℕ, M₀ ≤ m →
      |(∏ i ∈ Finset.range m, B i) * w m| =
        |(∏ i ∈ Finset.range M₀, B i) * w M₀| * ∏ i ∈ Finset.range m, step i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hs : (∏ i ∈ Finset.range M₀, step i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hnot : ¬(M₀ ≤ i) := not_le.mpr (Finset.mem_range.mp hi)
        simp [step, hnot]
      simp [hs]
    | succ m hm ihm =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ _ m]
      have hstep_m : step m = |B m * (w (m + 1) / w m)| := by simp [step, hm]
      have hwm : w m ≠ 0 := hM₀ m hm
      have heq1 : (∏ i ∈ Finset.range m, B i) * B m * w (m + 1) =
          ((∏ i ∈ Finset.range m, B i) * w m) * (B m * (w (m + 1) / w m)) := by
        field_simp
      rw [heq1, abs_mul, ihm, ← hstep_m, mul_assoc]
  let K₀ : ℝ := |(∏ i ∈ Finset.range M₀, B i) * w M₀|
  have hK₀ : 0 ≤ K₀ := abs_nonneg _
  have hzero := tendsto_prod_mul_poly_of_eventually_le hq0 hq1 D hstep
    (tail := fun m : ℕ ↦ K₀ * max C 0 * (1 + (m : ℝ)) ^ D)
    (C := K₀ * max C 0) (Eventually.of_forall fun m ↦ by
      rw [abs_of_nonneg (by positivity)])
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop M₀, hf] with m hm hfm
  rw [Real.norm_eq_abs, abs_mul]
  calc |∏ i ∈ Finset.range m, B i| * |f m|
      ≤ |∏ i ∈ Finset.range m, B i| * (max C 0 * (1 + (m : ℝ)) ^ D * |w m|) := by
        gcongr
        exact hfm.trans (by gcongr; exact le_max_left _ _)
    _ = |(∏ i ∈ Finset.range m, B i) * w m| * (max C 0 * (1 + (m : ℝ)) ^ D) := by
        rw [abs_mul]; ring
    _ = (∏ i ∈ Finset.range m, step i) * (K₀ * max C 0 * (1 + (m : ℝ)) ^ D) := by
        rw [htel m hm]; ring

/-- Summability companion to `tendsto_prod_mul_of_ratio_lt_one`: if `v i ≠ 0` eventually,
`|B i * (v (i + 1) / v i)| → r < 1`, and `|A j| ≤ C * (1 + j) ^ D * |v j|` eventually, then
`Summable (fun j ↦ (∏ i ∈ Finset.range j, B i) * A j)`. -/
theorem summable_prod_mul_of_ratio_lt_one {B A v : ℕ → ℝ} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (D : ℕ)
    (hv : ∀ᶠ i in atTop, v i ≠ 0)
    (hratio : Tendsto (fun i : ℕ ↦ |B i * (v (i + 1) / v i)|) atTop (𝓝 r))
    (hA : ∀ᶠ j in atTop, |A j| ≤ C * (1 + (j : ℝ)) ^ D * |v j|) :
    Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B i) * A j) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hv
  let step : ℕ → ℝ := fun i ↦ if M₀ ≤ i then |B i * (v (i + 1) / v i)| else 1
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hstep_nn : ∀ i : ℕ, 0 ≤ step i := fun i ↦ by
    dsimp [step]; split_ifs <;> positivity
  have hstep : ∀ᶠ i in atTop, |step i| ≤ q := by
    have hlt : ∀ᶠ i in atTop, |B i * (v (i + 1) / v i)| < q :=
      (tendsto_order.mp hratio).2 q (by dsimp [q]; linarith)
    filter_upwards [eventually_ge_atTop M₀, hlt] with i hi hq_lt
    rw [abs_of_nonneg (hstep_nn i)]
    simp only [step, hi, ↓reduceIte]
    exact hq_lt.le
  have htel : ∀ j : ℕ, M₀ ≤ j →
      |(∏ i ∈ Finset.range j, B i) * v j| =
        |(∏ i ∈ Finset.range M₀, B i) * v M₀| * ∏ i ∈ Finset.range j, step i := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have hs : (∏ i ∈ Finset.range M₀, step i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hnot : ¬(M₀ ≤ i) := not_le.mpr (Finset.mem_range.mp hi)
        simp [step, hnot]
      simp [hs]
    | succ j hj ihj =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ _ j]
      have hstep_j : step j = |B j * (v (j + 1) / v j)| := by simp [step, hj]
      have hvj : v j ≠ 0 := hM₀ j hj
      have heq1 : (∏ i ∈ Finset.range j, B i) * B j * v (j + 1) =
          ((∏ i ∈ Finset.range j, B i) * v j) * (B j * (v (j + 1) / v j)) := by
        field_simp
      rw [heq1, abs_mul, ihj, ← hstep_j, mul_assoc]
  let K₀ : ℝ := |(∏ i ∈ Finset.range M₀, B i) * v M₀|
  have hK₀ : 0 ≤ K₀ := abs_nonneg _
  have hMaj := summable_prod_mul_poly_of_eventually_le hq0 hq1 D hstep
    (poly := fun j : ℕ ↦ K₀ * max C 0 * (1 + (j : ℝ)) ^ D)
    (C := K₀ * max C 0) (Eventually.of_forall fun j ↦ by
      rw [abs_of_nonneg (by positivity)])
  refine Summable.of_norm_bounded_eventually_nat hMaj ?_
  filter_upwards [eventually_ge_atTop M₀, hA] with j hj hAj
  rw [Real.norm_eq_abs, abs_mul]
  calc |∏ i ∈ Finset.range j, B i| * |A j|
      ≤ |∏ i ∈ Finset.range j, B i| * (max C 0 * (1 + (j : ℝ)) ^ D * |v j|) := by
        gcongr
        exact hAj.trans (by gcongr; exact le_max_left _ _)
    _ = |(∏ i ∈ Finset.range j, B i) * v j| * (max C 0 * (1 + (j : ℝ)) ^ D) := by
        rw [abs_mul]; ring
    _ = (∏ i ∈ Finset.range j, step i) * (K₀ * max C 0 * (1 + (j : ℝ)) ^ D) := by
        rw [htel j hj]; ring

/-- Limit of a ratio of linear expressions `(α * i + β) / (γ * i + δ) → α / γ` as `i → ∞` when
`γ ≠ 0`. -/
theorem tendsto_linear_div_linear (α β γ δ : ℝ) (hγ : γ ≠ 0) :
    Tendsto (fun i : ℕ ↦ (α * (i : ℝ) + β) / (γ * (i : ℝ) + δ)) atTop (𝓝 (α / γ)) := by
  have hinv : Tendsto (fun i : ℕ ↦ ((i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun i : ℕ ↦ α + β * ((i : ℝ))⁻¹) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul β)
  have hden : Tendsto (fun i : ℕ ↦ γ + δ * ((i : ℝ))⁻¹) atTop (𝓝 γ) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul δ)
  have hdiv : Tendsto (fun i : ℕ ↦ (α + β * ((i : ℝ))⁻¹) / (γ + δ * ((i : ℝ))⁻¹))
      atTop (𝓝 (α / γ)) := hnum.div hden hγ
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hi
  field_simp

/-- Linear factor bound `|α * j + β| ≤ (|α| + |β|) * (1 + j)` for all `j : ℕ`. -/
theorem abs_linear_le_one_add (α β : ℝ) (j : ℕ) :
    |α * (j : ℝ) + β| ≤ (|α| + |β|) * (1 + (j : ℝ)) := by
  calc |α * (j : ℝ) + β|
      ≤ |α * (j : ℝ)| + |β| := abs_add_le _ _
    _ = |α| * (j : ℝ) + |β| * 1 := by rw [abs_mul, abs_natCast_real, mul_one]
    _ ≤ |α| * (1 + (j : ℝ)) + |β| * (1 + (j : ℝ)) := by
        gcongr
        · linarith
        · linarith [Nat.cast_nonneg (α := ℝ) j]
    _ = (|α| + |β|) * (1 + (j : ℝ)) := by ring

/-- Eventual upper bound `|(γ * j + δ)⁻¹| ≤ 2 / |γ|` for `γ ≠ 0` and large `j : ℕ`. -/
theorem eventually_abs_inv_linear_le {γ : ℝ} (δ : ℝ) (hγ : γ ≠ 0) :
    ∀ᶠ j : ℕ in atTop, |(γ * (j : ℝ) + δ)⁻¹| ≤ 2 / |γ| := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp ((tendsto_linear_div_linear 0 1 γ δ hγ).abs)).2 (2 / |γ|)
      (by rw [zero_div, abs_zero]; have := abs_pos.mpr hγ; positivity))
  filter_upwards [eventually_ge_atTop M] with j hj
  have := hM j hj
  simpa [zero_mul, zero_add, one_div] using this.le

end Papers.arxiv_2505_14392
