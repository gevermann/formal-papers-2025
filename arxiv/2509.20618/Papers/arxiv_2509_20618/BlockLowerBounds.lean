module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.MinimaxReduction

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Block Arithmetic, Pair Positivity, and Asymptotic Horizon Bridge

Shared finite-block Khintchine lower bounds, positive-complexities for `α`-separated function
pairs, and `0 < p` asymptotic scale-to-horizon bridge lemmas for `arXiv:2509.20618v1`:

- **Block length & Khintchine arithmetic**: `rademacherBlockLen_bounds`,
  `rademacherBlock_pointwise_lower`, and `rademacherBlock_avg_drift`.
- **Pair positivity**: `expectedNonseqOffsetRademacher_pos_of_pair` and
  `expectedSeqOffsetRademacher_pos_of_pair`.
- **Asymptotic bridge**: `tildeOmegaNat_of_large` and `tildeOmegaNat_of_enat_block_bound`.

## Main declarations

- `Papers.arxiv_2509_20618.rademacherBlockLen_bounds`
- `Papers.arxiv_2509_20618.rademacherBlock_pointwise_lower`
- `Papers.arxiv_2509_20618.rademacherBlock_avg_drift`
- `Papers.arxiv_2509_20618.expectedNonseqOffsetRademacher_pos_of_pair`
- `Papers.arxiv_2509_20618.expectedSeqOffsetRademacher_pos_of_pair`
- `Papers.arxiv_2509_20618.tildeOmegaNat_of_large`
- `Papers.arxiv_2509_20618.tildeOmegaNat_of_enat_block_bound`

## Source correspondence

- `natarajan.tex` (`arXiv:2509.20618v1`):
  Appendix A.5 (`L620-679`) and Appendix B.3 (`L871-942`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Shared Block Arithmetic, Pair Positivity, and Asymptotic Bridge -/

section SharedHelpers

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Block-length bounds for `k = max ⌊1 / gap^2⌋ 1` when `0 < α ≤ gap ≤ 2`. -/
lemma rademacherBlockLen_bounds {α gap : ℝ} (hα : 0 < α) (hgap : α ≤ gap) (hgap2 : gap ≤ 2) :
    let k : ℕ := max (Nat.floor (1 / gap ^ 2)) 1
    1 ≤ k ∧ (k : ℝ) ≤ 4 / α ^ 2 ∧ 1 / (2 * gap ^ 2) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 4 / gap ^ 2 ∧ 1 / Real.sqrt 2 ≤ Real.sqrt (k : ℝ) * gap ∧
      Real.sqrt (k : ℝ) * gap ≤ 2 := by
  intro k
  have hk_ge1 : 1 ≤ k := le_max_right _ 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
  have hgap_pos : 0 < gap := lt_of_lt_of_le hα hgap
  have hk_le_gap : (k : ℝ) ≤ 4 / gap ^ 2 := by
    by_cases h1 : 1 ≤ 1 / gap ^ 2
    · have h1_inv : (1 : ℝ) ≤ (gap ^ 2)⁻¹ := by simpa [one_div] using h1
      have hk_eq : k = Nat.floor (1 / gap ^ 2) :=
        max_eq_left (Nat.le_floor (by simpa using h1_inv))
      rw [hk_eq]
      exact (Nat.floor_le (by positivity)).trans
        (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg gap))
    · have hfl0 : Nat.floor (1 / gap ^ 2) = 0 := Nat.floor_eq_zero.mpr (not_le.mp h1)
      have hk_eq : k = 1 := by dsimp [k]; rw [hfl0]; rfl
      rw [hk_eq, Nat.cast_one]
      exact (one_le_div (sq_pos_of_pos hgap_pos)).mpr (by nlinarith)
  have hk_le_α : (k : ℝ) ≤ 4 / α ^ 2 :=
    hk_le_gap.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hα)
      (pow_le_pow_left₀ hα.le hgap 2))
  have h_half_le_k : 1 / (2 * gap ^ 2) ≤ (k : ℝ) := by
    by_cases h1 : 1 ≤ 1 / gap ^ 2
    · have h1_inv : (1 : ℝ) ≤ (gap ^ 2)⁻¹ := by simpa [one_div] using h1
      have hk_eq : k = Nat.floor (1 / gap ^ 2) :=
        max_eq_left (Nat.le_floor (by simpa using h1_inv))
      have hlt : 1 / gap ^ 2 < ((Nat.floor (1 / gap ^ 2) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hge1 : (1 : ℝ) ≤ ((Nat.floor (1 / gap ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_floor (by simpa using h1_inv)
      rw [hk_eq, show 1 / (2 * gap ^ 2) = (1 / gap ^ 2) / 2 by ring]
      linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge1
      have hlt : 1 / gap ^ 2 < 1 := not_le.mp h1
      have h2 : 1 / (2 * gap ^ 2) ≤ 1 / gap ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hgap_pos)
          (by nlinarith [sq_nonneg gap])
      linarith
  have hsqrt_lo : 1 / Real.sqrt 2 ≤ Real.sqrt (k : ℝ) * gap := by
    have hprod : 1 / 2 ≤ (k : ℝ) * gap ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right h_half_le_k (sq_nonneg gap)
      rwa [div_mul_eq_mul_div, show 1 * gap ^ 2 / (2 * gap ^ 2) = 1 / 2 by
        field_simp [hgap_pos.ne']] at h1
    have hsq := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hk_pos.le,
      Real.sqrt_sq hgap_pos.le] at hsq
  have hsqrt_hi : Real.sqrt (k : ℝ) * gap ≤ 2 := by
    have hprod : (k : ℝ) * gap ^ 2 ≤ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hk_le_gap (sq_nonneg gap)
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hgap_pos).ne'] at h1
    have hsq := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_mul hk_pos.le, Real.sqrt_sq hgap_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two] at hsq
  exact ⟨hk_ge1, hk_le_α, h_half_le_k, hk_le_gap, hsqrt_lo, hsqrt_hi⟩

/-- Pointwise per-block lower bound on a block of length `k` for a `β`-close witness. -/
lemma rademacherBlock_pointwise_lower {C β gap : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hβ : β ≤ gap / 20) {sNeg sPos y μ : ℝ} (hgap_eq : sPos - sNeg = gap)
    (hμ_eq : μ = (sNeg + sPos) / 2) {k : ℕ} (hk : 1 ≤ k) (δ : Fin k → Bool)
    (hclose : |y - (if 0 ≤ (∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ) then sPos else sNeg)| ≤ β) :
    let hhat : ℝ := (∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)
    (k : ℝ) * (C * |hhat| * (9 / 10) * (gap / 2) - (121 / 100) * (gap / 2) ^ 2) ≤
      ∑ j : Fin k, (C * rademacherPM (δ j) * (y - μ) - (y - μ) ^ 2) := by
  intro hhat
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let b : Bool := decide (0 ≤ hhat)
  have hclose' : |y - (if b then sPos else sNeg)| ≤ β := by
    simpa [b, hhat] using hclose
  have hs_diff : (if b then sPos else sNeg) - μ = if b then gap / 2 else -(gap / 2) := by
    cases b <;> simp <;> linarith
  have hy_err : |(y - μ) - ((if b then sPos else sNeg) - μ)| ≤ gap / 20 := by
    simpa [sub_sub_sub_cancel_right] using hclose'.trans hβ
  have hle_err := abs_le.mp hy_err
  rw [hs_diff] at hle_err
  have habs_sq : (y - μ) ^ 2 ≤ (121 / 100) * (gap / 2) ^ 2 := by
    have habs : |y - μ| ≤ (11 / 10) * (gap / 2) := by
      cases hb_eq : b
      · rw [hb_eq] at hle_err
        simp only [Bool.false_eq_true, ↓reduceIte] at hle_err
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hb_eq] at hle_err
        simp only [↓reduceIte] at hle_err
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg (y - μ)) habs 2
    rw [sq_abs, mul_pow] at hsq
    linarith
  have hlin : C * |hhat| * (9 / 10) * (gap / 2) ≤ C * hhat * (y - μ) := by
    by_cases hnonneg : 0 ≤ hhat
    · have hb : b = true := decide_eq_true hnonneg
      rw [hb] at hle_err
      simp only [↓reduceIte] at hle_err
      rw [abs_of_nonneg hnonneg]
      have hlow : (9 / 10) * (gap / 2) ≤ y - μ := by linarith
      have h1 : (C * hhat) * ((9 / 10) * (gap / 2)) ≤ (C * hhat) * (y - μ) :=
        mul_le_mul_of_nonneg_left hlow (mul_nonneg hC hnonneg)
      linarith [h1]
    · have hneg_hat : hhat < 0 := lt_of_not_ge hnonneg
      have hb : b = false := decide_eq_false hnonneg
      rw [hb] at hle_err
      simp only [Bool.false_eq_true, ↓reduceIte] at hle_err
      rw [abs_of_neg hneg_hat]
      have hneg : (9 / 10) * (gap / 2) ≤ -(y - μ) := by linarith
      have h1 : (C * -hhat) * ((9 / 10) * (gap / 2)) ≤ (C * -hhat) * -(y - μ) :=
        mul_le_mul_of_nonneg_left hneg (mul_nonneg hC (by linarith : 0 ≤ -hhat))
      linarith [h1]
  have hsum_eq : ∑ j : Fin k, (C * rademacherPM (δ j) * (y - μ) - (y - μ) ^ 2) =
      (k : ℝ) * (C * hhat * (y - μ) - (y - μ) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hmul : (∑ j : Fin k, rademacherPM (δ j)) = (k : ℝ) * hhat := by
      dsimp [hhat]; rw [mul_div_cancel₀ _ hk_pos.ne']
    rw [hmul]; ring
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hlin habs_sq) hk_pos.le

/-- Khintchine block-average lower bound `(1 / 50)` for a block of length `k`. -/
lemma rademacherBlock_avg_drift {C gap : ℝ} (hC : 2 ≤ C) {k : ℕ} (hk : 1 ≤ k)
    (hlo : 1 / Real.sqrt 2 ≤ Real.sqrt (k : ℝ) * gap) (hhi : Real.sqrt (k : ℝ) * gap ≤ 2) :
    (1 : ℝ) / 50 ≤ (∑ δ : Fin k → Bool, (k : ℝ) *
      (C * |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)| * (9 / 10) * (gap / 2) -
        (121 / 100) * (gap / 2) ^ 2)) / (2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrt_k_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
  have hsqrt_2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt_2_lt : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgap_nonneg : 0 ≤ gap := by
    have h0 : 0 ≤ Real.sqrt (k : ℝ) * gap := le_trans (by positivity) hlo
    exact nonneg_of_mul_nonneg_right h0 hsqrt_k
  have havg_abs : Real.sqrt (1 / (2 * (k : ℝ))) ≤
      (∑ δ : Fin k → Bool, |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)|) / (2 : ℝ) ^ k :=
    sqrt_one_div_two_mul_le_avg_abs_rademacherMean hk
  have hsum_lin : (∑ δ : Fin k → Bool, (k : ℝ) *
      (C * |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)| * (9 / 10) * (gap / 2) -
        (121 / 100) * (gap / 2) ^ 2)) / (2 : ℝ) ^ k =
      (k : ℝ) * (C * ((∑ δ : Fin k → Bool,
          |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)|) / (2 : ℝ) ^ k) *
        (9 / 10) * (gap / 2) - (121 / 100) * (gap / 2) ^ 2) := by
    rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hmul : ∑ δ : Fin k → Bool, C * |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)| *
        (9 / 10) * (gap / 2) = (C * (9 / 10) * (gap / 2)) *
          ∑ δ : Fin k → Bool, |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2]
  have hstep : (k : ℝ) * (C * Real.sqrt (1 / (2 * (k : ℝ))) * (9 / 10) * (gap / 2) -
      (121 / 100) * (gap / 2) ^ 2) ≤ (k : ℝ) * (C * ((∑ δ : Fin k → Bool,
      |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)|) / (2 : ℝ) ^ k) *
      (9 / 10) * (gap / 2) - (121 / 100) * (gap / 2) ^ 2) := by
    have hC0 : 0 ≤ C := by linarith
    gcongr
  have hsqrt_div : Real.sqrt (1 / (2 * (k : ℝ))) = 1 / (Real.sqrt 2 * Real.sqrt (k : ℝ)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_two]
  have hid : (k : ℝ) * (C * Real.sqrt (1 / (2 * (k : ℝ))) * (9 / 10) * (gap / 2) -
      (121 / 100) * (gap / 2) ^ 2) = (Real.sqrt (k : ℝ) * gap) *
        (9 * C / (20 * Real.sqrt 2) - (121 / 400) * (Real.sqrt (k : ℝ) * gap)) := by
    rw [hsqrt_div]; field_simp [hsqrt_2_pos.ne', hsqrt_k.ne']; rw [sq, hsqrt_k_sq]; ring
  have h1 : 9 * 2 / (20 * 1.42) ≤ 9 * C / (20 * Real.sqrt 2) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hcoeff : (1 : ℝ) / 35 ≤
      9 * C / (20 * Real.sqrt 2) - (121 / 400) * (Real.sqrt (k : ℝ) * gap) := by linarith
  have hprod : (1 / Real.sqrt 2) * (1 / 35) ≤ (Real.sqrt (k : ℝ) * gap) *
      (9 * C / (20 * Real.sqrt 2) - (121 / 400) * (Real.sqrt (k : ℝ) * gap)) :=
    mul_le_mul hlo hcoeff (by norm_num) (le_trans (by positivity) hlo)
  have hfin : (1 : ℝ) / 50 ≤ (1 / Real.sqrt 2) * (1 / 35) := by
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]; linarith [hsqrt_2_lt]
  exact hfin.trans (hprod.trans_eq hid.symm |>.trans (hstep.trans_eq hsum_lin.symm))

/-- **Pair positivity for non-sequential offset Rademacher complexity**: if `C ≥ 2`, `n ≥ 1`,
and `F` contains two functions `f₀, f₁` whose difference at `x₀ : X` is at least `δ > 0` (with
values in `[-1, 1]`), then there exist constant `μ : Fin n → [-1, 1]` and `x : Fin n → X` with
`0 < expectedNonseqOffsetRademacher F C μ x`. -/
theorem expectedNonseqOffsetRademacher_pos_of_pair {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C : ℝ} (hC : 2 ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {f₀ f₁ : X → ℝ} (hf₀ : f₀ ∈ F) (hf₁ : f₁ ∈ F) {x₀ : X}
    {δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ |f₁ x₀ - f₀ x₀|) :
    ∃ (μ : Fin n → ℝ) (x : Fin n → X),
      (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧ 0 < expectedNonseqOffsetRademacher F C μ x := by
  obtain ⟨u, v, huF, hvF, hvu⟩ : ∃ u v : X → ℝ, u ∈ F ∧ v ∈ F ∧ δ ≤ v x₀ - u x₀ := by
    rcases le_total (f₀ x₀) (f₁ x₀) with hle | hle
    · exact ⟨f₀, f₁, hf₀, hf₁, by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap⟩
    · exact ⟨f₁, f₀, hf₁, hf₀, by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hgap⟩
  let η : ℝ := min (δ / 2) (δ * (2 : ℝ) ^ (-(n : ℤ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_half : η ≤ δ / 2 := min_le_left _ _
  have hη_le_pow : η ≤ δ * (2 : ℝ) ^ (-(n : ℤ)) := min_le_right _ _
  have hv_Icc := hFbdd v hvF x₀
  have hu_Icc := hFbdd u huF x₀
  let D : ℝ := v x₀ - u x₀
  have hD_hi : D ≤ 2 := by linarith [hu_Icc.1, hv_Icc.2]
  let μ₀ : ℝ := v x₀ - η
  have hμ₀_Icc : μ₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu_Icc.1], by linarith [hv_Icc.2]⟩
  let μ : Fin n → ℝ := fun _ ↦ μ₀
  let x : Fin n → X := fun _ ↦ x₀
  refine ⟨μ, x, fun _ ↦ hμ₀_Icc, ?_⟩
  rw [expectedNonseqOffsetRademacher_def]
  have hv_val : ∀ ε : Fin n → Bool,
      C * (∑ t : Fin n, rademacherPM (ε t)) * η - (n : ℝ) * η ^ 2 ≤
        nonseqOffsetRademacher F C μ x ε := fun ε ↦ by
    refine le_trans ?_ (le_nonseqOffsetRademacher C μ x ε hvF)
    refine le_of_eq ?_
    have hdiff : v x₀ - μ₀ = η := by simp [μ₀]
    dsimp [μ, x]; simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  let ε₀ : Fin n → Bool := fun _ ↦ false
  have hu_val : C * (∑ t : Fin n, rademacherPM (ε₀ t)) * η - (n : ℝ) * η ^ 2 +
      2 * (n : ℝ) * δ * η ≤ nonseqOffsetRademacher F C μ x ε₀ := by
    refine le_trans ?_ (le_nonseqOffsetRademacher C μ x ε₀ huF)
    have hdiff : u x₀ - μ₀ = -(D - η) := by dsimp [μ₀, D]; ring
    have hsum_pm : (∑ t : Fin n, rademacherPM (ε₀ t)) = -(n : ℝ) := by
      simp [ε₀]
    have hsum_u : ∑ t : Fin n, (C * rademacherPM (ε₀ t) * (u (x t) - μ t) -
        (u (x t) - μ t) ^ 2) = (n : ℝ) * (C * (D - η) - (D - η) ^ 2) := by
      have hterm : ∀ t : Fin n, C * rademacherPM (ε₀ t) * (u (x t) - μ t) -
          (u (x t) - μ t) ^ 2 = C * (D - η) - (D - η) ^ 2 := fun t ↦ by
        dsimp [ε₀, x, μ]; rw [rademacherPM_false, hdiff]; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_u, hsum_pm]
    have hn_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 ≤ D * (C - D) := mul_nonneg (by linarith) (by linarith)
    have h2 : 2 * δ * η ≤ 2 * D * η := by nlinarith
    nlinarith
  have hsum_rad_zero : (∑ ε : Fin n → Bool, ∑ t : Fin n, rademacherPM (ε t)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    let flipT : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun ε i ↦ if i = t then !(ε i) else ε i
        invFun := fun ε i ↦ if i = t then !(ε i) else ε i
        left_inv := fun ε ↦ funext fun i ↦ by by_cases hi : i = t <;> simp [hi]
        right_inv := fun ε ↦ funext fun i ↦ by by_cases hi : i = t <;> simp [hi] }
    have hneg : (∑ ε : Fin n → Bool, rademacherPM (ε t)) =
        -(∑ ε : Fin n → Bool, rademacherPM (ε t)) := by
      have hstep1 : (∑ ε : Fin n → Bool, rademacherPM (ε t)) =
          ∑ ε : Fin n → Bool, rademacherPM (flipT ε t) :=
        (Fintype.sum_equiv flipT (fun ε ↦ rademacherPM (flipT ε t))
          (fun ε ↦ rademacherPM (ε t)) (fun ε ↦ by
            show rademacherPM (flipT ε t) = rademacherPM (flipT ε t); rfl)).symm
      have hstep2 : (∑ ε : Fin n → Bool, rademacherPM (flipT ε t)) =
          ∑ ε : Fin n → Bool, -rademacherPM (ε t) :=
        Finset.sum_congr rfl fun ε _ ↦ by cases hεt : ε t <;> simp [flipT, hεt]
      have hstep3 : (∑ ε : Fin n → Bool, -rademacherPM (ε t)) =
          -(∑ ε : Fin n → Bool, rademacherPM (ε t)) := by
        rw [Finset.sum_neg_distrib]
      exact hstep1.trans (hstep2.trans hstep3)
    linarith
  have hsum_all : ((2 : ℝ) ^ n * (-(n : ℝ) * η ^ 2) + 2 * (n : ℝ) * δ * η) ≤
      ∑ ε : Fin n → Bool, nonseqOffsetRademacher F C μ x ε := by
    let g : (Fin n → Bool) → ℝ := fun ε ↦
      C * (∑ t : Fin n, rademacherPM (ε t)) * η - (n : ℝ) * η ^ 2 +
        (if ε = ε₀ then 2 * (n : ℝ) * δ * η else 0)
    have hsum_g : ∑ ε : Fin n → Bool, g ε =
        (2 : ℝ) ^ n * (-(n : ℝ) * η ^ 2) + 2 * (n : ℝ) * δ * η := by
      simp_rw [g, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hsum_rad_zero, mul_zero, zero_mul, zero_sub]
      simp [Finset.sum_const, Fintype.card_fin, Fintype.card_bool]; ring
    refine hsum_g ▸ Finset.sum_le_sum fun ε _ ↦ ?_
    dsimp [g]; split_ifs with hε
    · subst hε; exact hu_val
    · linarith [hv_val ε]
  have havg_pos : 0 < (n : ℝ) * η ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  have hdiv_ge : (n : ℝ) * η ^ 2 ≤
      (∑ ε : Fin n → Bool, nonseqOffsetRademacher F C μ x ε) / (2 : ℝ) ^ n := by
    rw [le_div_iff₀ (by positivity)]
    have hη_le : (2 : ℝ) ^ n * (2 * (n : ℝ) * η) ≤ 2 * (n : ℝ) * δ := by
      calc (2 : ℝ) ^ n * (2 * (n : ℝ) * η)
          ≤ (2 : ℝ) ^ n * (2 * (n : ℝ) * (δ * (2 : ℝ) ^ (-(n : ℤ)))) := by
              have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; gcongr
        _ = 2 * (n : ℝ) * δ := by
              rw [zpow_neg, zpow_natCast]
              have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
              calc (2 : ℝ) ^ n * (2 * (n : ℝ) * (δ * ((2 : ℝ) ^ n)⁻¹))
                  = ((2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹) * (2 * (n : ℝ) * δ) := by ring
                _ = 1 * (2 * (n : ℝ) * δ) := by rw [mul_inv_cancel₀ hpow]
                _ = 2 * (n : ℝ) * δ := one_mul _
    have hmul_eta : (2 : ℝ) ^ n * (2 * (n : ℝ) * η ^ 2) ≤ 2 * (n : ℝ) * δ * η := by
      calc (2 : ℝ) ^ n * (2 * (n : ℝ) * η ^ 2)
          = ((2 : ℝ) ^ n * (2 * (n : ℝ) * η)) * η := by ring
        _ ≤ (2 * (n : ℝ) * δ) * η := mul_le_mul_of_nonneg_right hη_le hη_pos.le
        _ = 2 * (n : ℝ) * δ * η := by ring
    linarith [hsum_all]
  exact lt_of_lt_of_le havg_pos hdiv_ge

/-- **Pair positivity for sequential offset Rademacher complexity**: if `C ≥ 2`, `n ≥ 1`, and `F`
contains two functions `f₀, f₁` whose difference at `x₀ : X` is at least `δ > 0` (with values in
`[-1, 1]`), then there exist depth-`n` trees `μ` in `[-1, 1]` and `x` in `X` with
`0 < expectedSeqOffsetRademacher F C μ x`. -/
theorem expectedSeqOffsetRademacher_pos_of_pair {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C : ℝ} (hC : 2 ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {f₀ f₁ : X → ℝ} (hf₀ : f₀ ∈ F) (hf₁ : f₁ ∈ F) {x₀ : X}
    {δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ |f₁ x₀ - f₀ x₀|) :
    ∃ (μ : MistakeTree ℝ n) (x : MistakeTree X n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧ 0 < expectedSeqOffsetRademacher F C μ x := by
  obtain ⟨μ₀, x₀', hμ₀, hpos⟩ :=
    expectedNonseqOffsetRademacher_pos_of_pair hFbdd hC hn hf₀ hf₁ hδ hgap
  exact ⟨tupleMistakeTree μ₀, tupleMistakeTree x₀',
    fun b t ↦ by simpa using hμ₀ t, by simpa using hpos⟩

private lemma neg_rpow_le_alpha0 {p α₀ : ℝ} (hp : 0 < p) (hα₀ : 0 < α₀) {n : ℕ}
    (hn : α₀ ^ (-(p + 2)) ≤ (n : ℝ)) : (n : ℝ) ^ (-(1 / (p + 2))) ≤ α₀ := by
  have hp2 : 0 < p + 2 := by linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hα₀ _) hn
  have h1 : ((n : ℝ) ^ (-(1 / (p + 2)))) ^ (p + 2) ≤ α₀ ^ (p + 2) := by
    rw [← Real.rpow_mul hn_pos.le, show -(1 / (p + 2)) * (p + 2) = -1 by field_simp [hp2.ne'],
      Real.rpow_neg_one, show α₀ ^ (p + 2) = (α₀ ^ (-(p + 2)))⁻¹ by
        rw [Real.rpow_neg hα₀.le, inv_inv]]
    exact inv_anti₀ (Real.rpow_pos_of_pos hα₀ _) hn
  by_contra! hgt
  linarith [Real.rpow_lt_rpow hα₀.le hgt hp2]

private lemma log_two_exp_mul_n_div_rpow_le {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * Real.exp 1 * (n : ℝ) / ((n : ℝ) ^ (-(1 / (p + 2))))) ≤
      2 * Real.log (Real.exp 1 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hexp : (2 : ℝ) ≤ Real.exp 1 := two_lt_exp_one.le
  have hpow_le : (n : ℝ) ^ (1 / (p + 2)) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (div_le_one_of_le₀ (by linarith) (by linarith))).trans_eq
      (Real.rpow_one _)
  have harg : 2 * Real.exp 1 * (n : ℝ) / ((n : ℝ) ^ (-(1 / (p + 2)))) ≤
      (Real.exp 1 * (n : ℝ)) ^ 2 := by
    rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le, inv_inv]
    calc 2 * Real.exp 1 * (n : ℝ) * (n : ℝ) ^ (1 / (p + 2))
        ≤ Real.exp 1 * Real.exp 1 * (n : ℝ) * (n : ℝ) := by gcongr
      _ = (Real.exp 1 * (n : ℝ)) ^ 2 := by ring
  simpa [Real.log_pow] using Real.log_le_log (by positivity) harg

private lemma exists_n0_of_polylog_growth {q c r B : ℝ} (hq : 0 < q) (hc : 0 < c) (hr : 0 < r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      B ≤ c * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r := by
  let δ : ℝ := q / (2 * r)
  have hδ : 0 < δ := by positivity
  let Clog : ℝ := (Real.exp 1 ^ δ / δ) ^ r
  have hClog : 0 < Clog := by positivity
  have hlog_bound : ∀ n : ℕ, 1 ≤ n →
      (Real.log (Real.exp 1 * (n : ℝ))) ^ r ≤ Clog * (n : ℝ) ^ (q / 2) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hen1 : 1 ≤ Real.exp 1 * (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (by exact_mod_cast hn)
    have h1 : Real.log (Real.exp 1 * (n : ℝ)) ≤ (Real.exp 1 ^ δ / δ) * (n : ℝ) ^ δ := by
      refine (Real.log_le_rpow_div (by positivity) hδ).trans_eq ?_
      rw [Real.mul_rpow (Real.exp_pos 1).le hn_pos.le]; ring
    have hpow := Real.rpow_le_rpow (Real.log_nonneg hen1) h1 hr.le
    rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show δ * r = q / 2 by dsimp [δ]; field_simp [hr.ne']] at hpow
  let T : ℝ := (max 1 ((max B 1) * Clog / c)) ^ (2 / q)
  refine ⟨Nat.ceil T + 1, by omega, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hT_le : T ≤ (n : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (by omega : Nat.ceil T ≤ n))
  have hM_le : (max B 1) * Clog / c ≤ (n : ℝ) ^ (q / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT_le (by positivity : 0 ≤ q / 2)
    dsimp [T] at h1
    rw [← Real.rpow_mul (by positivity), show (2 / q) * (q / 2) = 1 by field_simp [hq.ne'],
      Real.rpow_one] at h1
    exact (le_max_right _ _).trans h1
  have hlog_pos : 0 < Real.log (Real.exp 1 * (n : ℝ)) := by
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact Real.log_pos (by nlinarith [two_lt_exp_one])
  have hden : 0 < (Real.log (Real.exp 1 * (n : ℝ))) ^ r := Real.rpow_pos_of_pos hlog_pos r
  have hsplit : (n : ℝ) ^ q = (n : ℝ) ^ (q / 2) * (n : ℝ) ^ (q / 2) := by
    rw [← Real.rpow_add hn_pos]; ring_nf
  calc B ≤ max B 1 := le_max_left _ _
    _ = (max B 1 * Clog / c) * c / Clog := by field_simp [hc.ne', hClog.ne']
    _ ≤ (n : ℝ) ^ (q / 2) * c / Clog := by gcongr
    _ = c * ((n : ℝ) ^ (q / 2) * (n : ℝ) ^ (q / 2)) / (Clog * (n : ℝ) ^ (q / 2)) := by
        field_simp [hClog.ne', (Real.rpow_pos_of_pos hn_pos (q / 2)).ne']
    _ = c * (n : ℝ) ^ q / (Clog * (n : ℝ) ^ (q / 2)) := by rw [hsplit]
    _ ≤ c * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r := by
        gcongr; exact hlog_bound n hn1

/-- Tail-to-all-horizons `TildeOmegaNat` upgrade: if `G n > 0` for `1 ≤ n < n₀` and a polylog lower
bound holds for `n ≥ n₀`, then `TildeOmegaNat G q` holds for all `n ≥ 1`. -/
lemma tildeOmegaNat_of_large {G : ℕ → ℝ} {q : ℝ} {n₀ : ℕ}
    (hpos : ∀ n : ℕ, 1 ≤ n → n < n₀ → 0 < G n)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlarge : ∀ n : ℕ, n₀ ≤ n → c₀ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₀ ≤ G n) :
    TildeOmegaNat G q := by
  classical
  have hsmall_exist : ∀ n : ℕ, ∃ v : ℝ, (1 ≤ n ∧ n < n₀ → 0 < v ∧
      v * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₀ ≤ G n) := fun n ↦ by
    by_cases h : 1 ≤ n ∧ n < n₀
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.1
      have h1R : (1 : ℝ) ≤ n := by exact_mod_cast h.1
      have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
        have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
          le_mul_of_one_le_right (Real.exp_pos 1).le h1R
        linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
      have hden : 0 < (Real.log (Real.exp 1 * (n : ℝ))) ^ r₀ := by positivity
      have hnq : 0 < (n : ℝ) ^ q := Real.rpow_pos_of_pos hn_pos q
      let v : ℝ := G n * (Real.log (Real.exp 1 * (n : ℝ))) ^ r₀ / (n : ℝ) ^ q
      refine ⟨v, fun _ ↦ ⟨div_pos (mul_pos (hpos n h.1 h.2) hden) hnq, le_of_eq ?_⟩⟩
      dsimp [v]; field_simp [hnq.ne', hden.ne']
    · exact ⟨1, fun h' ↦ False.elim (h h')⟩
  choose vs hvs using hsmall_exist
  let S : Finset ℕ := (Finset.Ico 1 n₀).filter fun k ↦ vs k < c₀
  let c : ℝ := min c₀ (if hS : S.Nonempty then S.inf' hS vs else c₀)
  have hc : 0 < c := by
    refine lt_min hc₀ ?_
    split_ifs with hS
    · obtain ⟨k, hk, hvk⟩ := Finset.exists_mem_eq_inf' hS vs
      exact hvk ▸ (hvs k (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1)).1
    · exact hc₀
  rw [tildeOmegaNat_iff]
  refine ⟨c, hc, r₀, hr₀, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
      le_mul_of_one_le_right (Real.exp_pos 1).le hn1R
    linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
  have hden_pos : 0 < (Real.log (Real.exp 1 * (n : ℝ))) ^ r₀ := by positivity
  by_cases hlt : n < n₀
  · have hcle : c ≤ vs n := by
      by_cases hltc : vs n < c₀
      · have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, hltc⟩
        refine (min_le_right _ _).trans ?_
        have hS : S.Nonempty := ⟨n, hnS⟩
        rw [dite_eq_left_of_eq_true (eq_true hS)]
        exact Finset.inf'_le vs hnS
      · exact (min_le_left _ _).trans (not_lt.mp hltc)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcle (Real.rpow_nonneg hn_pos.le q)) hden_pos.le).trans
      (hvs n ⟨hn, hlt⟩).2
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn_pos.le q))
      hden_pos.le).trans (hlarge n (not_lt.mp hlt))

/-- Unified `0 < p` asymptotic bridge from an `ENat` scale-dimension lower bound and a
finite-`n` block bound `((d - 1 : ℝ) / 50 - 4) ≤ G n` under `4 * d / α^2 ≤ n` to
`TildeOmegaNat G (p / (p + 2))`. -/
lemma tildeOmegaNat_of_enat_block_bound (G : ℕ → ℝ) (dim : ℝ → ℕ → ℕ∞) {p : ℝ} (hp : 0 < p)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < G n)
    (hdim : ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ^ (-p) ≤ (n : ℝ) →
        ∃ d : ℕ, c * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r ≤ (d : ℝ) ∧
          (d : ℕ∞) ≤ dim α n)
    (hblock : ∀ α ∈ Set.Ioc (0 : ℝ) 2, ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
      (4 : ℝ) * (d : ℝ) / α ^ 2 ≤ (n : ℝ) → (d : ℕ∞) ≤ dim α n →
      ((d : ℝ) - 1) / 50 - 4 ≤ G n) :
    TildeOmegaNat G (p / (p + 2)) := by
  obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c₁, hc₁, r₁, hr₁, hdim_spec⟩ := hdim
  let c₂ : ℝ := min (1 / 4) (c₁ / 2 ^ r₁)
  have hc₂ : 0 < c₂ := lt_min (by norm_num) (by positivity)
  let q : ℝ := p / (p + 2)
  have hq : 0 < q := by positivity
  obtain ⟨n₁, hn₁, hn₁_spec⟩ := exists_n0_of_polylog_growth hq hc₂ hr₁ (B := 406)
  let n₀ : ℕ := max n₁ (Nat.ceil (α₀ ^ (-(p + 2))) + 1)
  have hn₀_1 : 1 ≤ n₀ := le_trans hn₁ (le_max_left _ _)
  let c₀ : ℝ := c₂ / 100
  have hc₀ : 0 < c₀ := by positivity
  refine tildeOmegaNat_of_large (n₀ := n₀) (fun n hn _ ↦ hpos n hn) hc₀ hr₁ (fun n hn ↦ ?_)
  have hn_ge1 : 1 ≤ n := le_trans hn₀_1 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge1
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
  let α : ℝ := (n : ℝ) ^ (-(1 / (p + 2)))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα_le_α₀ : α ≤ α₀ := neg_rpow_le_alpha0 hp hα₀_pos
    ((Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (Nat.le_succ _) (le_max_right n₁ _)) hn))
  have hα_le1 : α ≤ 1 := by
    have hneg : -(1 / (p + 2)) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1R hneg
  have hα_rpow_p : α ^ (-p) = (n : ℝ) ^ q := by
    dsimp [α, q]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hα_rpow_le_n : α ^ (-p) ≤ (n : ℝ) :=
    hα_rpow_p ▸ Real.rpow_le_self_of_one_le hn1R (div_le_one_of_le₀ (by linarith) (by linarith))
  obtain ⟨D, hD_lo, hD_dim⟩ := hdim_spec n hn_ge1 α ⟨hα_pos, hα_le_α₀⟩ hα_rpow_le_n
  have hlog_le : Real.log (2 * Real.exp 1 * (n : ℝ) / α) ≤ 2 * Real.log (Real.exp 1 * (n : ℝ)) :=
    log_two_exp_mul_n_div_rpow_le hp.le hn_ge1
  have hlog_pos1 : 0 < Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
    have hexp2 := two_lt_exp_one
    exact Real.log_pos ((lt_div_iff₀ hα_pos).mpr (by nlinarith))
  have hlog_pos2 : 0 < Real.log (Real.exp 1 * (n : ℝ)) :=
    Real.log_pos (by nlinarith [two_lt_exp_one])
  have hlog_pow : (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ ≤
      (2 : ℝ) ^ r₁ * (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ := by
    calc (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁
        ≤ (2 * Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ :=
          Real.rpow_le_rpow hlog_pos1.le hlog_le hr₁.le
      _ = (2 : ℝ) ^ r₁ * (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ :=
          Real.mul_rpow zero_le_two hlog_pos2.le
  have hD_c2 : c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ ≤ (D : ℝ) := by
    have h1 : (c₁ / (2 : ℝ) ^ r₁) * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ ≤
        c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ := by
      rw [hα_rpow_p, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (c₁ / (2 : ℝ) ^ r₁) * (n : ℝ) ^ q * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁
          ≤ (c₁ / (2 : ℝ) ^ r₁) * (n : ℝ) ^ q *
              ((2 : ℝ) ^ r₁ * (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁) := by gcongr
        _ = c₁ * (n : ℝ) ^ q * (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ := by
            field_simp [(Real.rpow_pos_of_pos two_pos r₁).ne']
    have hc2_le : c₂ ≤ c₁ / (2 : ℝ) ^ r₁ := min_le_right _ _
    have h2 : c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ ≤
        (c₁ / (2 : ℝ) ^ r₁) * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ := by gcongr
    exact h2.trans (h1.trans hD_lo)
  let M : ℕ := Nat.floor ((n : ℝ) * α ^ 2 / 4)
  let d : ℕ := min D M
  have hnα_eq : (n : ℝ) * α ^ 2 = (n : ℝ) ^ q := by
    dsimp [α, q]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / (p + 2)))) 2, ← Real.rpow_mul hn_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; field_simp; ring
  have hlog1 : 1 ≤ (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ := by
    have h1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
      have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hn1R
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
    exact Real.one_le_rpow h1 hr₁.le
  have hM_ge : (n : ℝ) ^ q / 4 - 1 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * α ^ 2 / 4)
    have hM_eq : (M : ℝ) = ((Nat.floor ((n : ℝ) * α ^ 2 / 4) : ℕ) : ℝ) := rfl
    have hfl_eq : Nat.floor ((n : ℝ) * α ^ 2 / 4) = Nat.floor ((n : ℝ) ^ q / 4) := by rw [hnα_eq]
    rw [hnα_eq] at hlt
    rw [hM_eq, hfl_eq]
    linarith
  have hM_c2 : c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ - 1 ≤ (M : ℝ) := by
    have hc2_le : c₂ ≤ 1 / 4 := min_le_left _ _
    have hnum0 : 0 ≤ c₂ * (n : ℝ) ^ q := mul_nonneg hc₂.le (Real.rpow_nonneg hn_pos.le q)
    have h1 : c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ ≤ (n : ℝ) ^ q / 4 := by
      calc c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁
          ≤ c₂ * (n : ℝ) ^ q / 1 := div_le_div_of_nonneg_left hnum0 zero_lt_one hlog1
        _ = c₂ * (n : ℝ) ^ q := div_one _
        _ ≤ (1 / 4) * (n : ℝ) ^ q := by gcongr
        _ = (n : ℝ) ^ q / 4 := by ring
    linarith
  have hd_lo : c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ - 1 ≤ (d : ℝ) := by
    dsimp [d]; rcases le_total D M with hDM | hMD
    · rw [min_eq_left hDM]; linarith
    · rw [min_eq_right hMD]; exact hM_c2
  have h402 : (406 : ℝ) ≤ c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ :=
    hn₁_spec n (le_trans (le_max_left _ _) hn)
  have hd_ge_401 : (401 : ℝ) ≤ (d : ℝ) := by linarith
  have hd_pos : 1 ≤ d := by
    by_contra hlt; have h0 : d = 0 := by omega
    rw [h0, Nat.cast_zero] at hd_ge_401; linarith
  have hbudget : 4 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) := by
    have h1 : (d : ℝ) ≤ (n : ℝ) * α ^ 2 / 4 :=
      (by exact_mod_cast min_le_right D M : (d : ℝ) ≤ M).trans (Nat.floor_le (by positivity))
    rw [div_le_iff₀ (sq_pos_of_pos hα_pos)]; linarith
  have hlow := hblock α ⟨hα_pos, by linarith⟩ d n hd_pos hn_ge1 hbudget
    ((Nat.cast_le.mpr (min_le_left D M)).trans hD_dim)
  have hd_lin : c₀ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ ≤
      ((d : ℝ) - 1) / 50 - 4 := by
    set X := c₂ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁
    have hX_402 : (406 : ℝ) ≤ X := h402
    have hX_d : X - 1 ≤ (d : ℝ) := hd_lo
    have hX_div : c₀ * (n : ℝ) ^ q / (Real.log (Real.exp 1 * (n : ℝ))) ^ r₁ = X / 100 := by
      dsimp [c₀, X]; ring
    rw [hX_div]
    have h1 : X / 100 ≤ (X - 2) / 50 - 4 := by
      linarith [hX_402]
    have h2 : (X - 2) / 50 - 4 ≤ ((d : ℝ) - 1) / 50 - 4 := by linarith [hX_d]
    exact h1.trans h2
  exact hd_lin.trans hlow

end SharedHelpers

end Papers.arxiv_2509_20618
