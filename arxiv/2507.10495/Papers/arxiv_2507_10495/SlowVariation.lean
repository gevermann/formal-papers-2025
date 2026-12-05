module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10495.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Slow-Variation Bounds, Extension to `(0, ∞)`, Non-Triviality, and Dyadic Partitions

This module establishes the slowly varying function estimates and radial partition tools from
Section 3 of A. A. Kon'kov and A. E. Shishkov (`arXiv:2507.10495`).

## Main declarations

- **Logarithmic growth and decay estimates (Lemma 3.3 / `(3.6)`)**:
  `Papers.arxiv_2507_10495.lemma_3_3_g`, `Papers.arxiv_2507_10495.lemma_3_3_h`.
- **Extension of slowly varying factors to `(0, ∞)`**:
  `Papers.arxiv_2507_10495.extendG`, `Papers.arxiv_2507_10495.extendG_eq_of_one_le`,
  `Papers.arxiv_2507_10495.extendG_pos`, `Papers.arxiv_2507_10495.monotoneOn_extendG`,
  `Papers.arxiv_2507_10495.continuousOn_extendG`,
  `Papers.arxiv_2507_10495.rpow_mul_extendG_le`,
  `Papers.arxiv_2507_10495.extendG_left_props`,
  `Papers.arxiv_2507_10495.extendG_right_props`.
- **Non-triviality propagation**:
  `Papers.arxiv_2507_10495.trivial_of_left_trivial`,
  `Papers.arxiv_2507_10495.trivial_of_right_trivial`,
  `Papers.arxiv_2507_10495.exists_ballMeanNorm_pos_of_nontrivial`,
  `Papers.arxiv_2507_10495.exists_ballNonlinIntegral_pos_of_nontrivial`,
  `Papers.arxiv_2507_10495.exists_pos_threshold_of_nontrivial`.
- **Continuity of radial integrals and dyadic radius partition**:
  `Papers.arxiv_2507_10495.continuousOn_ballMeanNorm`,
  `Papers.arxiv_2507_10495.continuousOn_ballNonlinIntegral`,
  `Papers.arxiv_2507_10495.dyadic_radius_partition`.

## Source correspondence

- Lemma 3.3 / `(3.6)` (`L3.3.1`): `lemma_3_3_g`, `lemma_3_3_h`.
- Lemma 3.4 proof, extension `(1.4)` to `(0, ∞)`: `extendG` and associated lemmas.
- Lemma 3.4 proof, non-triviality propagation and dyadic radius partition:
  `trivial_of_left_trivial`, `trivial_of_right_trivial`, `dyadic_radius_partition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section Lemma33

private lemma exists_positive_below_ereal {L : EReal} (hL : (0 : EReal) < L) :
    ∃ δ : ℝ, 0 < δ ∧ (δ : EReal) < L := by
  cases L with
  | bot => exact False.elim (not_lt_bot hL)
  | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  | coe r =>
    have hr : 0 < r := EReal.coe_pos.mp hL
    refine ⟨r / 2, half_pos hr, ?_⟩
    exact EReal.coe_lt_coe_iff.mpr (half_lt_self hr)

private lemma exists_log_rpow_bound_of_liminf_pos {g : ℝ → ℝ}
    (hg_pos : ∀ ζ : ℝ, 1 ≤ ζ → 0 < g ζ)
    (hg_mono : MonotoneOn g (Set.Ici 1))
    (hg_liminf : ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
      0 < Filter.liminf (fun ζ ↦ ((g (ζ ^ κ) / g ζ : ℝ) : EReal)) atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ ζ ≥ Real.exp 1, g ζ ≤ C * (Real.log ζ) ^ σ := by
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  let κ : ℝ := (Real.exp 1)⁻¹
  have hκ_mem : κ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (Real.exp_pos 1), inv_lt_one_of_one_lt₀ he_gt_one⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_positive_below_ereal (hg_liminf κ hκ_mem)
  have hev : ∀ᶠ ζ in atTop, (δ : EReal) < ((g (ζ ^ κ) / g ζ : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hδ_lt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let t : ℕ → ℝ := fun k ↦ Real.exp (Real.exp (k : ℝ))
  have ht_ge_e : ∀ k : ℕ, Real.exp 1 ≤ t k := by
    intro k
    refine Real.exp_le_exp.mpr ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hk
  have ht_ge_one : ∀ k : ℕ, 1 ≤ t k := fun k ↦ le_trans he_gt_one.le (ht_ge_e k)
  have ht_step : ∀ k : ℕ, (t (k + 1)) ^ κ = t k := by
    intro k
    dsimp [t, κ]
    rw [← Real.exp_mul, Nat.cast_add, Nat.cast_one, Real.exp_add, mul_assoc,
      mul_inv_cancel₀ (Real.exp_ne_zero 1), mul_one]
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max 1 M)
  let C₀ : ℝ := max 2 (max δ⁻¹ (∑ k ∈ Finset.range (K₀ + 1), g (t (k + 1)) / g (t k)))
  have hC₀_ge_two : 2 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀_ge_two
  have hC₀_gt_one : 1 < C₀ := lt_of_lt_of_le one_lt_two hC₀_ge_two
  have hstep_le : ∀ k : ℕ, g (t (k + 1)) ≤ C₀ * g (t k) := by
    intro k
    have hgtk_pos : 0 < g (t k) := hg_pos (t k) (ht_ge_one k)
    by_cases hk : k ≤ K₀
    · have hmem : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hterm_nonneg : ∀ j ∈ Finset.range (K₀ + 1), 0 ≤ g (t (j + 1)) / g (t j) :=
        fun j _ ↦ div_nonneg (hg_pos _ (ht_ge_one _)).le (hg_pos _ (ht_ge_one _)).le
      have hratio : g (t (k + 1)) / g (t k) ≤ C₀ := by
        calc
          g (t (k + 1)) / g (t k)
            ≤ ∑ j ∈ Finset.range (K₀ + 1), g (t (j + 1)) / g (t j) :=
              Finset.single_le_sum hterm_nonneg hmem
          _ ≤ max δ⁻¹ (∑ j ∈ Finset.range (K₀ + 1), g (t (j + 1)) / g (t j)) := le_max_right _ _
          _ ≤ C₀ := le_max_right _ _
      exact (div_le_iff₀ hgtk_pos).mp hratio
    · push Not at hk
      have htk1_ge_M : M ≤ t (k + 1) := by
        have hk1_ge : max 1 M ≤ (k + 1 : ℕ) :=
          hK₀.trans (Nat.cast_le.mpr (Nat.le_succ_of_le hk.le))
        have hexp_ge : (k + 1 : ℕ) ≤ t (k + 1) := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ Real.exp ((k + 1 : ℕ) : ℝ) := by
            linarith [Real.add_one_le_exp (((k + 1 : ℕ) : ℝ))]
          have h2 : Real.exp ((k + 1 : ℕ) : ℝ) ≤ Real.exp (Real.exp ((k + 1 : ℕ) : ℝ)) := by
            linarith [Real.add_one_le_exp (Real.exp ((k + 1 : ℕ) : ℝ))]
          exact h1.trans h2
        exact (le_max_right 1 M).trans (hk1_ge.trans hexp_ge)
      have hδ_ratio : δ < g ((t (k + 1)) ^ κ) / g (t (k + 1)) :=
        EReal.coe_lt_coe_iff.mp (hM (t (k + 1)) htk1_ge_M)
      rw [ht_step k] at hδ_ratio
      have hgtk1_pos : 0 < g (t (k + 1)) := hg_pos (t (k + 1)) (ht_ge_one (k + 1))
      have hmul : δ * g (t (k + 1)) ≤ g (t k) := ((lt_div_iff₀ hgtk1_pos).mp hδ_ratio).le
      have hinv : g (t (k + 1)) ≤ δ⁻¹ * g (t k) := by
        calc
          g (t (k + 1)) = δ⁻¹ * (δ * g (t (k + 1))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
          _ ≤ δ⁻¹ * g (t k) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
      exact hinv.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right 2 _)) hgtk_pos.le)
  have hiter : ∀ k : ℕ, g (t k) ≤ C₀ ^ k * g (Real.exp 1) := by
    intro k
    induction k with
    | zero =>
      have ht0 : t 0 = Real.exp 1 := by simp [t]
      rw [ht0, pow_zero, one_mul]
    | succ k ih =>
      calc
        g (t (k + 1)) ≤ C₀ * g (t k) := hstep_le k
        _ ≤ C₀ * (C₀ ^ k * g (Real.exp 1)) := mul_le_mul_of_nonneg_left ih hC₀_pos.le
        _ = C₀ ^ (k + 1) * g (Real.exp 1) := by rw [pow_succ', mul_assoc]
  let σ : ℝ := Real.log C₀
  have hσ_pos : 0 < σ := Real.log_pos hC₀_gt_one
  refine ⟨C₀ * g (Real.exp 1), mul_pos hC₀_pos (hg_pos _ he_gt_one.le), σ, hσ_pos, ?_⟩
  intro ζ hζ
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (Real.exp_pos 1) hζ
  have hlogζ_ge_one : 1 ≤ Real.log ζ := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ζ := Real.log_le_log (Real.exp_pos 1) hζ
  have hlogζ_pos : 0 < Real.log ζ := lt_of_lt_of_le zero_lt_one hlogζ_ge_one
  let x : ℝ := Real.log (Real.log ζ)
  have hx_nonneg : 0 ≤ x := Real.log_nonneg hlogζ_ge_one
  let k : ℕ := Int.toNat (⌊x⌋ + 1)
  have hk_cast : (k : ℝ) = (⌊x⌋ : ℝ) + 1 := by
    have hfl_nonneg : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx_nonneg
    have hsum_nonneg : (0 : ℤ) ≤ ⌊x⌋ + 1 := by omega
    dsimp [k]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hsum_nonneg, Int.cast_add, Int.cast_one]
  have hζ_le_tk : ζ ≤ t k := by
    have hx_lt_k : x < (k : ℝ) := by
      rw [hk_cast]
      exact Int.lt_floor_add_one x
    have hlog_lt : Real.log ζ < Real.exp (k : ℝ) := by
      calc
        Real.log ζ = Real.exp x := (Real.exp_log hlogζ_pos).symm
        _ < Real.exp (k : ℝ) := Real.exp_lt_exp.mpr hx_lt_k
    calc
      ζ = Real.exp (Real.log ζ) := (Real.exp_log hζ_pos).symm
      _ ≤ t k := Real.exp_le_exp.mpr hlog_lt.le
  have hC₀_pow : C₀ ^ k ≤ C₀ * (Real.log ζ) ^ σ := by
    have hk_le : (k : ℝ) ≤ x + 1 := by
      rw [hk_cast]
      linarith [Int.floor_le x]
    calc
      C₀ ^ k = C₀ ^ (k : ℝ) := (Real.rpow_natCast C₀ k).symm
      _ ≤ C₀ ^ (x + 1) := Real.rpow_le_rpow_of_exponent_le hC₀_gt_one.le hk_le
      _ = C₀ ^ x * C₀ ^ (1 : ℝ) := Real.rpow_add hC₀_pos x 1
      _ = C₀ * C₀ ^ x := by rw [Real.rpow_one, mul_comm]
      _ = C₀ * (Real.log ζ) ^ σ := by
        congr 1
        dsimp [σ, x]
        rw [Real.rpow_def_of_pos hC₀_pos, Real.rpow_def_of_pos hlogζ_pos, mul_comm]
  have hζ_ge_one : 1 ≤ ζ := le_trans he_gt_one.le hζ
  calc
    g ζ ≤ g (t k) := hg_mono (mem_Ici.mpr hζ_ge_one) (mem_Ici.mpr (ht_ge_one k)) hζ_le_tk
    _ ≤ C₀ ^ k * g (Real.exp 1) := hiter k
    _ ≤ (C₀ * (Real.log ζ) ^ σ) * g (Real.exp 1) :=
      mul_le_mul_of_nonneg_right hC₀_pow (hg_pos _ he_gt_one.le).le
    _ = C₀ * g (Real.exp 1) * (Real.log ζ) ^ σ := by ring

/-- **Lemma 3.3 (`(3.6)` / `L3.3.1`, part 1)**: Under `HasAsymptoticBounds`, there exist `C > 0`
and `σ > 0` such that `g₁ ζ ≤ C (log ζ)^σ` and `g₂ ζ ≤ C (log ζ)^σ` for all `ζ ≥ e`. -/
theorem lemma_3_3_g {f₁ f₂ : ℝ → ℝ} {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ ζ ≥ Real.exp 1,
      g₁ ζ ≤ C * (Real.log ζ) ^ σ ∧ g₂ ζ ≤ C * (Real.log ζ) ^ σ := by
  obtain ⟨_, _, _, _, hg₁_pos, hg₂_pos, hg₁_mono, hg₂_mono, _, _,
    _, _, _, _, _, _, _, _, _, _, hg₁_lim, hg₂_lim, _, _⟩ := hb
  obtain ⟨C₁, hC₁, σ₁, hσ₁, hbound₁⟩ := exists_log_rpow_bound_of_liminf_pos hg₁_pos hg₁_mono hg₁_lim
  obtain ⟨C₂, hC₂, σ₂, hσ₂, hbound₂⟩ := exists_log_rpow_bound_of_liminf_pos hg₂_pos hg₂_mono hg₂_lim
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    max σ₁ σ₂, lt_of_lt_of_le hσ₁ (le_max_left _ _), ?_⟩
  intro ζ hζ
  have hlog_ge : 1 ≤ Real.log ζ := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ζ := Real.log_le_log (Real.exp_pos 1) hζ
  constructor
  · calc
      g₁ ζ ≤ C₁ * (Real.log ζ) ^ σ₁ := hbound₁ ζ hζ
      _ ≤ max C₁ C₂ * (Real.log ζ) ^ max σ₁ σ₂ :=
        mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le hlog_ge (le_max_left _ _))
          (Real.rpow_nonneg (zero_le_one.trans hlog_ge) σ₁)
          (le_trans hC₁.le (le_max_left _ _))
  · calc
      g₂ ζ ≤ C₂ * (Real.log ζ) ^ σ₂ := hbound₂ ζ hζ
      _ ≤ max C₁ C₂ * (Real.log ζ) ^ max σ₁ σ₂ :=
        mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_le hlog_ge (le_max_right _ _))
          (Real.rpow_nonneg (zero_le_one.trans hlog_ge) σ₂)
          (le_trans hC₁.le (le_max_left _ _))

private lemma exists_inv_log_rpow_bound_of_liminf_pos {h : ℝ → ℝ}
    (hh_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h ζ)
    (hh_mono : MonotoneOn h (Set.Ioc 0 1))
    (hh_liminf : ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
      0 < Filter.liminf (fun ζ ↦ ((h ζ / h (ζ ^ κ) : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))) :
    ∃ C : ℝ, 0 < C ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ ζ ≥ Real.exp 1, C * (Real.log ζ) ^ (-σ) ≤ h (1 / ζ) := by
  let g_tilde : ℝ → ℝ := fun ζ ↦ (h (1 / ζ))⁻¹
  have hinv_mem : ∀ ζ : ℝ, 1 ≤ ζ → 1 / ζ ∈ Set.Ioc (0 : ℝ) 1 := by
    intro ζ hζ
    have hζ_pos : 0 < ζ := lt_of_lt_of_le zero_lt_one hζ
    exact ⟨one_div_pos.mpr hζ_pos, (div_le_one hζ_pos).mpr hζ⟩
  have hg_pos : ∀ ζ : ℝ, 1 ≤ ζ → 0 < g_tilde ζ :=
    fun ζ hζ ↦ inv_pos.mpr (hh_pos (1 / ζ) (hinv_mem ζ hζ))
  have hg_mono : MonotoneOn g_tilde (Set.Ici 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ hle
    have hζ₁_pos : 0 < ζ₁ := lt_of_lt_of_le zero_lt_one (mem_Ici.mp hζ₁)
    have hdiv : 1 / ζ₂ ≤ 1 / ζ₁ := one_div_le_one_div_of_le hζ₁_pos hle
    have hh_le : h (1 / ζ₂) ≤ h (1 / ζ₁) :=
      hh_mono (hinv_mem ζ₂ (mem_Ici.mp hζ₂)) (hinv_mem ζ₁ (mem_Ici.mp hζ₁)) hdiv
    exact inv_anti₀ (hh_pos (1 / ζ₂) (hinv_mem ζ₂ (mem_Ici.mp hζ₂))) hh_le
  have hg_liminf : ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
      0 < Filter.liminf (fun ζ ↦ ((g_tilde (ζ ^ κ) / g_tilde ζ : ℝ) : EReal)) atTop := by
    intro κ hκ
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_positive_below_ereal (hh_liminf κ hκ)
    have hev_nhds : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (δ : EReal) < ((h y / h (y ^ κ) : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf hδ_lt
    have htendsto : Tendsto (fun ζ : ℝ ↦ 1 / ζ) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)
    have hev_top : ∀ᶠ ζ in atTop,
        (δ : EReal) < ((g_tilde (ζ ^ κ) / g_tilde ζ : ℝ) : EReal) := by
      filter_upwards [htendsto.eventually hev_nhds, Filter.eventually_ge_atTop (1 : ℝ)] with
        ζ hζ_lt hζ
      have hζ_nonneg : 0 ≤ ζ := zero_le_one.trans hζ
      have hpow_div : (1 / ζ) ^ κ = 1 / (ζ ^ κ) := by
        rw [one_div, one_div, Real.inv_rpow hζ_nonneg]
      have heq_ratio : h (1 / ζ) / h ((1 / ζ) ^ κ) = g_tilde (ζ ^ κ) / g_tilde ζ := by
        dsimp [g_tilde]
        rw [hpow_div, inv_div_inv]
      rwa [← heq_ratio]
    have hle_lim : (δ : EReal) ≤
        Filter.liminf (fun ζ ↦ ((g_tilde (ζ ^ κ) / g_tilde ζ : ℝ) : EReal)) atTop :=
      Filter.le_liminf_of_le (hf := ⟨⊤, fun _ _ ↦ le_top⟩)
        (Filter.Eventually.mono hev_top fun _ h ↦ h.le)
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hδ_pos) hle_lim
  obtain ⟨C₀, hC₀_pos, σ, hσ_pos, hbound⟩ :=
    exists_log_rpow_bound_of_liminf_pos hg_pos hg_mono hg_liminf
  refine ⟨C₀⁻¹, inv_pos.mpr hC₀_pos, σ, hσ_pos, ?_⟩
  intro ζ hζ
  have hζ_ge_one : 1 ≤ ζ := le_trans (le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)) hζ
  have hlogζ_pos : 0 < Real.log ζ := by
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ζ := Real.log_le_log (Real.exp_pos 1) hζ
  have hgt_pos : 0 < g_tilde ζ := hg_pos ζ hζ_ge_one
  have hle : g_tilde ζ ≤ C₀ * (Real.log ζ) ^ σ := hbound ζ hζ
  have hinv := inv_anti₀ hgt_pos hle
  dsimp [g_tilde] at hinv
  rw [inv_inv, mul_inv, ← Real.rpow_neg hlogζ_pos.le] at hinv
  exact hinv

/-- **Lemma 3.3 (`(3.6)` / `L3.3.1`, part 2)**: Under `HasAsymptoticBounds`, there exist `C > 0`
and `σ > 0` such that `h₁ (1 / ζ) ≥ C (log ζ)^(-σ)` and `h₂ (1 / ζ) ≥ C (log ζ)^(-σ)`
for all `ζ ≥ e`. -/
theorem lemma_3_3_h {f₁ f₂ : ℝ → ℝ} {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ ζ ≥ Real.exp 1,
      C * (Real.log ζ) ^ (-σ) ≤ h₁ (1 / ζ) ∧ C * (Real.log ζ) ^ (-σ) ≤ h₂ (1 / ζ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    hh₁_pos, hh₂_pos, hh₁_mono, hh₂_mono, _, _, _, _, _, _, _, _, hh₁_lim, hh₂_lim⟩ := hb
  obtain ⟨C₁, hC₁, σ₁, hσ₁, hbound₁⟩ :=
    exists_inv_log_rpow_bound_of_liminf_pos hh₁_pos hh₁_mono hh₁_lim
  obtain ⟨C₂, hC₂, σ₂, hσ₂, hbound₂⟩ :=
    exists_inv_log_rpow_bound_of_liminf_pos hh₂_pos hh₂_mono hh₂_lim
  refine ⟨min C₁ C₂, lt_min hC₁ hC₂,
    max σ₁ σ₂, lt_of_lt_of_le hσ₁ (le_max_left _ _), ?_⟩
  intro ζ hζ
  have hlog_ge : 1 ≤ Real.log ζ := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ζ := Real.log_le_log (Real.exp_pos 1) hζ
  constructor
  · calc
      min C₁ C₂ * (Real.log ζ) ^ (-max σ₁ σ₂)
        ≤ C₁ * (Real.log ζ) ^ (-σ₁) :=
          mul_le_mul (min_le_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hlog_ge (neg_le_neg (le_max_left _ _)))
            (Real.rpow_nonneg (zero_le_one.trans hlog_ge) _) hC₁.le
      _ ≤ h₁ (1 / ζ) := hbound₁ ζ hζ
  · calc
      min C₁ C₂ * (Real.log ζ) ^ (-max σ₁ σ₂)
        ≤ C₂ * (Real.log ζ) ^ (-σ₂) :=
          mul_le_mul (min_le_right _ _)
            (Real.rpow_le_rpow_of_exponent_le hlog_ge (neg_le_neg (le_max_right _ _)))
            (Real.rpow_nonneg (zero_le_one.trans hlog_ge) _) hC₂.le
      _ ≤ h₂ (1 / ζ) := hbound₂ ζ hζ

end Lemma33

section ExtendG

/-- Extension of `gᵢ : [1, ∞) → (0, ∞)` to `(0, ∞)` used in Lemma 3.4:
`extendG f g lam ζ = g ζ` for `1 ≤ ζ`, and
`min (g 1) (inf_{s ∈ [ζ, 1]} f(s) / s^λ)` for `0 < ζ < 1`. -/
noncomputable def extendG (f g : ℝ → ℝ) (lam : ℝ) (ζ : ℝ) : ℝ :=
  if 1 ≤ ζ then g ζ else min (g 1) (sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1))

lemma extendG_eq_of_one_le {f g : ℝ → ℝ} {lam ζ : ℝ} (hζ : 1 ≤ ζ) :
    extendG f g lam ζ = g ζ := by
  dsimp [extendG]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hζ)

/-- Positivity of `f` on `(0, ∞)` deduced from `(1.4)` on `[1, ∞)` and `(1.5)` on `(0, 1]`. -/
lemma f_pos_of_asymptotic {f g h : ℝ → ℝ} {lam mu : ℝ}
    (hg_pos : ∀ ζ : ℝ, 1 ≤ ζ → 0 < g ζ)
    (hh_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h ζ)
    (hf_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam * g ζ ≤ f ζ)
    (hf_small : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ζ ^ mu * h ζ ≤ f ζ) :
    ∀ ζ : ℝ, 0 < ζ → 0 < f ζ := by
  intro ζ hζ
  by_cases hζ1 : 1 ≤ ζ
  · exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hζ lam) (hg_pos ζ hζ1)) (hf_large ζ hζ1)
  · push Not at hζ1
    have hmem : ζ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hζ, hζ1.le⟩
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hζ mu) (hh_pos ζ hmem)) (hf_small ζ hmem)

private lemma ratio_bddBelow_on_Icc {f : ℝ → ℝ} {lam ζ : ℝ}
    (hζ : 0 < ζ) (hf_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s) :
    BddBelow ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs_nonneg : 0 ≤ s := hζ.le.trans hs.1
  exact div_nonneg (hf_nonneg s hs_nonneg) (Real.rpow_nonneg hs_nonneg lam)

private lemma ratio_continuousOn_Ioi {f : ℝ → ℝ} {lam : ℝ}
    (hf : IsConvexNonlinearity f) :
    ContinuousOn (fun s ↦ f s / s ^ lam) (Set.Ioi 0) := by
  refine (hf.continuousOn.mono Ioi_subset_Ici_self).div ?_ ?_
  · intro s hs
    exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt hs))).continuousWithinAt
  · intro s hs
    exact (Real.rpow_pos_of_pos hs lam).ne'

lemma extendG_eq_min_sInf_of_mem_Ioc {f g : ℝ → ℝ} {lam ζ : ℝ}
    (hf_large_one : 1 ^ lam * g 1 ≤ f 1) (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    extendG f g lam ζ = min (g 1) (sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1)) := by
  rcases lt_or_eq_of_le hζ.2 with hlt | rfl
  · dsimp [extendG]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hlt h)
  · rw [extendG_eq_of_one_le le_rfl, Set.Icc_self, Set.image_singleton, csInf_singleton,
      Real.one_rpow, div_one]
    rw [Real.one_rpow, one_mul] at hf_large_one
    exact (min_eq_left hf_large_one).symm

/-- `extendG f g lam ζ > 0` for every `ζ > 0`. -/
lemma extendG_pos {f g h : ℝ → ℝ} {lam mu : ℝ}
    (hf : IsConvexNonlinearity f)
    (hg_pos : ∀ ζ : ℝ, 1 ≤ ζ → 0 < g ζ)
    (hh_pos : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 < h ζ)
    (hf_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam * g ζ ≤ f ζ)
    (hf_small : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, ζ ^ mu * h ζ ≤ f ζ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    0 < extendG f g lam ζ := by
  by_cases hζ1 : 1 ≤ ζ
  · rw [extendG_eq_of_one_le hζ1]
    exact hg_pos ζ hζ1
  · push Not at hζ1
    dsimp [extendG]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hζ1 h)]
    refine lt_min (hg_pos 1 le_rfl) ?_
    have hcomp : IsCompact (Set.Icc ζ 1) := isCompact_Icc
    have hne : (Set.Icc ζ 1).Nonempty := nonempty_Icc.mpr hζ1.le
    have hsub : Set.Icc ζ 1 ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le hζ hs.1
    obtain ⟨s₀, hs₀, hmin⟩ := hcomp.exists_isMinOn hne ((ratio_continuousOn_Ioi hf).mono hsub)
    have hsInf_ge : f s₀ / s₀ ^ lam ≤ sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1) := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hmin hs
    have hs₀_pos : 0 < s₀ := hsub hs₀
    have hf_pos := f_pos_of_asymptotic hg_pos hh_pos hf_large hf_small s₀ hs₀_pos
    exact lt_of_lt_of_le (div_pos hf_pos (Real.rpow_pos_of_pos hs₀_pos lam)) hsInf_ge

/-- `extendG f g lam` is non-decreasing on `(0, ∞)`. -/
lemma monotoneOn_extendG {f g : ℝ → ℝ} {lam : ℝ}
    (hf : IsConvexNonlinearity f)
    (hg_mono : MonotoneOn g (Set.Ici 1))
    (hf_large_one : 1 ^ lam * g 1 ≤ f 1) :
    MonotoneOn (extendG f g lam) (Set.Ioi 0) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ hle
  by_cases h1 : 1 ≤ ζ₁
  · have h2 : 1 ≤ ζ₂ := h1.trans hle
    rw [extendG_eq_of_one_le h1, extendG_eq_of_one_le h2]
    exact hg_mono (mem_Ici.mpr h1) (mem_Ici.mpr h2) hle
  · push Not at h1
    by_cases h2 : 1 ≤ ζ₂
    · rw [extendG_eq_min_sInf_of_mem_Ioc hf_large_one ⟨hζ₁, h1.le⟩, extendG_eq_of_one_le h2]
      exact (min_le_left _ _).trans (hg_mono self_mem_Ici (mem_Ici.mpr h2) h2)
    · push Not at h2
      rw [extendG_eq_min_sInf_of_mem_Ioc hf_large_one ⟨hζ₁, h1.le⟩,
        extendG_eq_min_sInf_of_mem_Ioc hf_large_one ⟨hζ₂, h2.le⟩]
      refine min_le_min_left (g 1) ?_
      refine csInf_le_csInf (ratio_bddBelow_on_Icc hζ₁ hf.1)
        ((nonempty_Icc.mpr h2.le).image _) ?_
      exact Set.image_mono (Set.Icc_subset_Icc_left hle)

/-- `extendG f g lam` satisfies `ζ ^ lam * extendG f g lam ζ ≤ f ζ` for all `ζ > 0`. -/
lemma rpow_mul_extendG_le {f g : ℝ → ℝ} {lam : ℝ}
    (hf : IsConvexNonlinearity f)
    (hf_large : ∀ ζ : ℝ, 1 ≤ ζ → ζ ^ lam * g ζ ≤ f ζ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ζ ^ lam * extendG f g lam ζ ≤ f ζ := by
  by_cases hζ1 : 1 ≤ ζ
  · rw [extendG_eq_of_one_le hζ1]
    exact hf_large ζ hζ1
  · push Not at hζ1
    dsimp [extendG]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hζ1 h)]
    have hle_sInf : sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1) ≤ f ζ / ζ ^ lam :=
      csInf_le (ratio_bddBelow_on_Icc hζ hf.1) ⟨ζ, ⟨le_rfl, hζ1.le⟩, rfl⟩
    have hle_div : min (g 1) (sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1)) ≤ f ζ / ζ ^ lam :=
      (min_le_right _ _).trans hle_sInf
    rw [mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hζ lam)).mp hle_div

/-- `extendG f g lam` is continuous on `(0, ∞)`. -/
lemma continuousOn_extendG {f g : ℝ → ℝ} {lam : ℝ}
    (hf : IsConvexNonlinearity f)
    (hg_cont : ContinuousOn g (Set.Ici 1))
    (hf_large_one : 1 ^ lam * g 1 ≤ f 1) :
    ContinuousOn (extendG f g lam) (Set.Ioi 0) := by
  let ψ : ℝ → ℝ := fun ζ ↦ min (g 1) (sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc ζ 1))
  have hψ_cont : ContinuousOn ψ (Set.Ioc 0 1) := by
    refine continuousOn_const.inf ?_
    intro ζ₀ hζ₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let a : ℝ := ζ₀ / 2
    have ha_pos : 0 < a := half_pos hζ₀.1
    have hsub_Ioi : Set.Icc a 1 ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le ha_pos hs.1
    have huc : UniformContinuousOn (fun s ↦ f s / s ^ lam) (Set.Icc a 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous ((ratio_continuousOn_Ioi hf).mono hsub_Ioi)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨min a δ₁, lt_min ha_pos hδ₁_pos, ?_⟩
    intro ζ hζ hdist
    rw [Real.dist_eq] at hdist ⊢
    have hζ_ge_a : a ≤ ζ := by
      have h1 := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
      dsimp [a] at h1 ⊢
      linarith
    have hζ₀_ge_a : a ≤ ζ₀ := by
      dsimp [a]
      linarith [hζ₀.1]
    have hdist_lt : |ζ - ζ₀| < δ₁ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hstep : ∀ x y : ℝ, x ∈ Set.Icc a 1 → y ∈ Set.Icc a 1 → |x - y| < δ₁ →
        sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc y 1) ≤
          sInf ((fun s ↦ f s / s ^ lam) '' Set.Icc x 1) + ε / 2 := by
      intro x y hx hy hxy
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hx1 : x ≤ 1 := hx.2
      have hsub_x : Set.Icc x 1 ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le hx_pos hs.1
      obtain ⟨s, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx1)
        ((ratio_continuousOn_Ioi hf).mono hsub_x)
      have hsInf_x : sInf ((fun t ↦ f t / t ^ lam) '' Set.Icc x 1) = f s / s ^ lam := by
        refine le_antisymm (csInf_le (ratio_bddBelow_on_Icc hx_pos hf.1) ⟨s, hs_mem, rfl⟩) ?_
        refine le_csInf ((nonempty_Icc.mpr hx1).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hs_min ht
      let s' : ℝ := max s y
      have hs'_mem_y : s' ∈ Set.Icc y 1 := ⟨le_max_right s y, max_le hs_mem.2 hy.2⟩
      have hs_mem_a : s ∈ Set.Icc a 1 := ⟨hx.1.trans hs_mem.1, hs_mem.2⟩
      have hs'_mem_a : s' ∈ Set.Icc a 1 := ⟨hy.1.trans hs'_mem_y.1, hs'_mem_y.2⟩
      have hs'_dist : |s' - s| < δ₁ := by
        by_cases hsy : s ≤ y
        · have : s' = y := max_eq_right hsy
          rw [this, abs_of_nonneg (sub_nonneg.mpr hsy)]
          have h1 : -δ₁ < x - y := (abs_lt.mp hxy).1
          linarith [hs_mem.1]
        · push Not at hsy
          have : s' = s := max_eq_left hsy.le
          rw [this, sub_self, abs_zero]
          exact hδ₁_pos
      have hφ_diff : |f s' / s' ^ lam - f s / s ^ lam| < ε / 2 :=
        hδ₁ s' hs'_mem_a s hs_mem_a hs'_dist
      have hsInf_y : sInf ((fun t ↦ f t / t ^ lam) '' Set.Icc y 1) ≤ f s' / s' ^ lam :=
        csInf_le (ratio_bddBelow_on_Icc (lt_of_lt_of_le ha_pos hy.1) hf.1) ⟨s', hs'_mem_y, rfl⟩
      linarith [(abs_lt.mp hφ_diff).2]
    have h1 := hstep ζ ζ₀ ⟨hζ_ge_a, hζ.2⟩ ⟨hζ₀_ge_a, hζ₀.2⟩ hdist_lt
    have h2 := hstep ζ₀ ζ ⟨hζ₀_ge_a, hζ₀.2⟩ ⟨hζ_ge_a, hζ.2⟩ (by rwa [abs_sub_comm])
    rw [abs_lt]
    constructor <;> linarith
  have h1 : ContinuousOn (extendG f g lam) (Set.Ioc 0 1) :=
    hψ_cont.congr fun ζ hζ ↦ extendG_eq_min_sInf_of_mem_Ioc hf_large_one hζ
  have h2 : ContinuousOn (extendG f g lam) (Set.Ici 1) :=
    hg_cont.congr fun ζ hζ ↦ extendG_eq_of_one_le (mem_Ici.mp hζ)
  intro ζ hζ
  rcases lt_trichotomy ζ 1 with hlt | rfl | hgt
  · exact (((h1 ζ ⟨hζ, hlt.le⟩).mono Ioo_subset_Ioc_self).continuousAt
      (Ioo_mem_nhds hζ hlt)).continuousWithinAt
  · have hsup : nhdsWithin (1 : ℝ) (Set.Ioi 0) ≤
        nhdsWithin 1 (Set.Ioc 0 1) ⊔ nhdsWithin 1 (Set.Ici 1) := by
      rw [← nhdsWithin_union, Set.Ioc_union_Ici_eq_Ioi zero_lt_one]
    exact (Tendsto.sup (h1 1 ⟨zero_lt_one, le_rfl⟩) (h2 1 self_mem_Ici)).mono_left hsup
  · exact (((h2 ζ hgt.le).mono Ioi_subset_Ici_self).continuousAt
      (Ioi_mem_nhds hgt)).continuousWithinAt

/-- Bundled properties of `extendG f₁ g₁ lam₁` under `IsConvexNonlinearity f₁` and
`HasAsymptoticBounds`. -/
theorem extendG_left_props {f₁ f₂ : ℝ → ℝ} {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hf₁ : IsConvexNonlinearity f₁)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂) :
    (∀ ζ : ℝ, 1 ≤ ζ → extendG f₁ g₁ lam₁ ζ = g₁ ζ) ∧
    (∀ ζ : ℝ, 0 < ζ → 0 < extendG f₁ g₁ lam₁ ζ) ∧
    MonotoneOn (extendG f₁ g₁ lam₁) (Set.Ioi 0) ∧
    ContinuousOn (extendG f₁ g₁ lam₁) (Set.Ioi 0) ∧
    (∀ ζ : ℝ, 0 < ζ → ζ ^ lam₁ * extendG f₁ g₁ lam₁ ζ ≤ f₁ ζ) := by
  obtain ⟨_, _, _, _, hg₁_pos, _, hg₁_mono, _, hg₁_cont, _,
    hh₁_pos, _, _, _, _, _, hf₁_large, _, hf₁_small, _, _, _, _, _⟩ := hb
  exact ⟨fun _ hζ ↦ extendG_eq_of_one_le hζ,
    fun _ hζ ↦ extendG_pos hf₁ hg₁_pos hh₁_pos hf₁_large hf₁_small hζ,
    monotoneOn_extendG hf₁ hg₁_mono (hf₁_large 1 le_rfl),
    continuousOn_extendG hf₁ hg₁_cont (hf₁_large 1 le_rfl),
    fun _ hζ ↦ rpow_mul_extendG_le hf₁ hf₁_large hζ⟩

/-- Bundled properties of `extendG f₂ g₂ lam₂` under `IsConvexNonlinearity f₂` and
`HasAsymptoticBounds`. -/
theorem extendG_right_props {f₁ f₂ : ℝ → ℝ} {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hf₂ : IsConvexNonlinearity f₂)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂) :
    (∀ ζ : ℝ, 1 ≤ ζ → extendG f₂ g₂ lam₂ ζ = g₂ ζ) ∧
    (∀ ζ : ℝ, 0 < ζ → 0 < extendG f₂ g₂ lam₂ ζ) ∧
    MonotoneOn (extendG f₂ g₂ lam₂) (Set.Ioi 0) ∧
    ContinuousOn (extendG f₂ g₂ lam₂) (Set.Ioi 0) ∧
    (∀ ζ : ℝ, 0 < ζ → ζ ^ lam₂ * extendG f₂ g₂ lam₂ ζ ≤ f₂ ζ) := by
  obtain ⟨_, _, _, _, _, hg₂_pos, _, hg₂_mono, _, hg₂_cont,
    _, hh₂_pos, _, _, _, _, _, hf₂_large, _, hf₂_small, _, _, _, _⟩ := hb
  exact ⟨fun _ hζ ↦ extendG_eq_of_one_le hζ,
    fun _ hζ ↦ extendG_pos hf₂ hg₂_pos hh₂_pos hf₂_large hf₂_small hζ,
    monotoneOn_extendG hf₂ hg₂_mono (hf₂_large 1 le_rfl),
    continuousOn_extendG hf₂ hg₂_cont (hf₂_large 1 le_rfl),
    fun _ hζ ↦ rpow_mul_extendG_le hf₂ hf₂_large hζ⟩

end ExtendG

section NonTriviality

private lemma ae_zero_of_weak_eq_zero {n m : ℕ}
    {c : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : ℝ → ℝ} {A : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbound : ∀ᵐ x ∂volume, ∀ ζ : ℝ, ∀ α : MultiIndex n,
      multiIndexOrder α = m → |c α x ζ| ≤ A * |ζ|)
    (hf_nonneg : ∀ ζ : ℝ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_pos : ∀ ζ : ℝ, 0 < ζ → 0 < f ζ)
    (hfv_loc : LocallyIntegrable (fun x ↦ f |v x|) volume)
    (hineq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x, f |v x| * φ x ≤
        (-1 : ℝ) ^ m * ∫ x, ∑ α ∈ multiIndices n m, c α x (u x) * partialMultiIndex α φ x)
    (hu : u =ᵐ[volume] 0) :
    v =ᵐ[volume] 0 := by
  have hball_ae : ∀ k : ℕ,
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)),
        v x = 0 := by
    intro k
    let R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      { rIn := R
        rOut := R + 1
        rIn_pos := hR
        rIn_lt_rOut := lt_add_one R }
    have h_rhs_zero :
        (∫ x, ∑ α ∈ multiIndices n m, c α x (u x) * partialMultiIndex α b x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu, hbound] with x hux hbx
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hα_ord : multiIndexOrder α = m := mem_multiIndices.mp hα
      have hu0 : u x = 0 := hux
      have hc0 : c α x (u x) = 0 := by
        have hle := hbx (u x) α hα_ord
        have habs0 : A * |u x| = 0 := by rw [hu0, abs_zero, mul_zero]
        rw [habs0] at hle
        exact abs_nonpos_iff.mp hle
      rw [hc0, zero_mul]
    have h_lhs_le : ∫ x, f |v x| * b x ≤ 0 := by
      calc
        ∫ x, f |v x| * b x
          ≤ (-1 : ℝ) ^ m * ∫ x, ∑ α ∈ multiIndices n m, c α x (u x) * partialMultiIndex α b x :=
            hineq b b.contDiff b.hasCompactSupport b.nonneg'
        _ = 0 := by rw [h_rhs_zero, mul_zero]
    have h_prod_nonneg : ∀ x, 0 ≤ f |v x| * b x :=
      fun x ↦ mul_nonneg (hf_nonneg _ (abs_nonneg _)) (b.nonneg' x)
    have h_lhs_eq : ∫ x, f |v x| * b x = 0 :=
      le_antisymm h_lhs_le (integral_nonneg h_prod_nonneg)
    have h_supp : Function.support (fun x ↦ f |v x| * b x) ⊆ Metric.closedBall 0 (R + 1) := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hb0 : b x = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hnot.le)
      exact hx (by rw [hb0, mul_zero])
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
      isCompact_closedBall 0 (R + 1)
    have h_int_on : IntegrableOn (fun x ↦ f |v x| * b x) (Metric.closedBall 0 (R + 1)) volume := by
      have hcomm : IntegrableOn (fun x ↦ b x * f |v x|) (Metric.closedBall 0 (R + 1)) volume := by
        refine (hfv_loc.integrableOn_isCompact hcomp).bdd_mul (c := 1)
          b.continuous.aestronglyMeasurable ?_
        exact ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg' x)]
          exact b.le_one
      exact hcomm.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_closedBall
    have h_prod_int : Integrable (fun x ↦ f |v x| * b x) volume :=
      (integrableOn_iff_integrable_of_support_subset h_supp).mp h_int_on
    have h_ae_zero : ∀ᵐ x ∂volume, f |v x| * b x = 0 :=
      (integral_eq_zero_iff_of_nonneg h_prod_nonneg h_prod_int).mp h_lhs_eq
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [h_ae_zero] with x hx_zero hx_ball
    have hx_closed : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) b.rIn :=
      Metric.ball_subset_closedBall hx_ball
    have hb_one : b x = 1 := b.one_of_mem_closedBall hx_closed
    rw [hb_one, mul_one] at hx_zero
    by_contra hvx
    have hpos := hf_pos |v x| (abs_pos.mpr hvx)
    linarith
  have huniv : (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by linarith⟩
  rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := volume), ← huniv,
    ae_restrict_iUnion_iff]
  exact hball_ae

/-- If `u₁ = 0` a.e. in `ℝⁿ`, then any weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem trivial_of_left_trivial {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {A lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    (hf₁ : IsConvexNonlinearity f₁)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hu₁ : u₁ =ᵐ[volume] 0) :
    IsTrivialSolution u₁ u₂ := by
  refine ⟨hu₁, ?_⟩
  obtain ⟨_, _, _, hbound⟩ := hcoeff
  obtain ⟨_, _, _, _, hg₁_pos, _, _, _, _, _, hh₁_pos, _, _, _, _, _,
    hf₁_large, _, hf₁_small, _, _, _, _, _⟩ := hb
  obtain ⟨_, _, hfu₂_loc, _, hineq₁, _⟩ := hsol
  have hbound_a : ∀ᵐ x ∂volume, ∀ ζ : ℝ, ∀ α : MultiIndex n,
      multiIndexOrder α = m₁ → |a α x ζ| ≤ A * |ζ| := by
    filter_upwards [hbound] with x hx ζ α hα
    exact (hx ζ).1 α hα
  exact ae_zero_of_weak_eq_zero hbound_a hf₁.1
    (f_pos_of_asymptotic hg₁_pos hh₁_pos hf₁_large hf₁_small) hfu₂_loc hineq₁ hu₁

/-- If `u₂ = 0` a.e. in `ℝⁿ`, then any weak solution `(u₁, u₂)` of `(1.1)` is trivial. -/
theorem trivial_of_right_trivial {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {A lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    (hf₂ : IsConvexNonlinearity f₂)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hu₂ : u₂ =ᵐ[volume] 0) :
    IsTrivialSolution u₁ u₂ := by
  refine ⟨?_, hu₂⟩
  obtain ⟨_, _, _, hbound⟩ := hcoeff
  obtain ⟨_, _, _, _, _, hg₂_pos, _, _, _, _, _, hh₂_pos, _, _, _, _,
    _, hf₂_large, _, hf₂_small, _, _, _, _⟩ := hb
  obtain ⟨_, _, _, hfu₁_loc, _, hineq₂⟩ := hsol
  have hbound_b : ∀ᵐ x ∂volume, ∀ ζ : ℝ, ∀ β : MultiIndex n,
      multiIndexOrder β = m₂ → |b β x ζ| ≤ A * |ζ| := by
    filter_upwards [hbound] with x hx ζ β hβ
    exact (hx ζ).2 β hβ
  exact ae_zero_of_weak_eq_zero hbound_b hf₂.1
    (f_pos_of_asymptotic hg₂_pos hh₂_pos hf₂_large hf₂_small) hfu₁_loc hineq₂ hu₂

private lemma exists_ball_integral_pos_of_not_ae_zero {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_loc : LocallyIntegrable w volume)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_ne : ¬ (w =ᵐ[volume] 0)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, w x := by
  by_contra hall
  push Not at hall
  have hint_ball : ∀ r : ℝ,
      IntegrableOn w (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    fun r ↦ (hw_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set
      Metric.ball_subset_closedBall
  have hball_zero : ∀ k : ℕ,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1), w x = 0 := by
    intro k
    obtain ⟨R, hR_ge, hR_le⟩ := hall ((k : ℝ) + 1) (by positivity)
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
      Metric.ball_subset_ball hR_ge
    have hmono : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1), w x ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, w x :=
      setIntegral_mono_set (hint_ball R) (ae_of_all _ hw_nonneg) (ae_of_all _ fun _ hx ↦ hsub hx)
    have hnonneg_k : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1), w x :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦ hw_nonneg x
    linarith
  have hae_k : ∀ k : ℕ,
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)),
        w x = 0 := by
    intro k
    exact (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hw_nonneg)
      (hint_ball ((k : ℝ) + 1))).mp (hball_zero k)
  have huniv : (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by linarith⟩
  have hw_zero : w =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := volume), ← huniv,
      ae_restrict_iUnion_iff]
    exact hae_k
  exact hw_ne hw_zero

/-- For any non-trivial weak solution `(u₁, u₂)` of `(1.1)`, there exists `R₀ > 0` such that
`I₁(R) > 0` and `I₂(R) > 0` for all `R ≥ R₀`. -/
theorem exists_ballMeanNorm_pos_of_nontrivial {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {A lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    (hf₁ : IsConvexNonlinearity f₁)
    (hf₂ : IsConvexNonlinearity f₂)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      0 < ballMeanNorm n u₁ R R ∧ 0 < ballMeanNorm n u₂ R R := by
  have hu₁_ne : ¬ (u₁ =ᵐ[volume] 0) :=
    fun h ↦ hnontriv (trivial_of_left_trivial hcoeff hf₁ hb hsol h)
  have hu₂_ne : ¬ (u₂ =ᵐ[volume] 0) :=
    fun h ↦ hnontriv (trivial_of_right_trivial hcoeff hf₂ hb hsol h)
  have habs₁_ne : ¬ ((fun x ↦ |u₁ x|) =ᵐ[volume] 0) := by
    intro h
    apply hu₁_ne
    filter_upwards [h] with x hx
    exact abs_eq_zero.mp hx
  have habs₂_ne : ¬ ((fun x ↦ |u₂ x|) =ᵐ[volume] 0) := by
    intro h
    apply hu₂_ne
    filter_upwards [h] with x hx
    exact abs_eq_zero.mp hx
  obtain ⟨hu₁_loc, hu₂_loc, _, _, _, _⟩ := hsol
  have habs_loc : ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ},
      LocallyIntegrable w volume → LocallyIntegrable (fun x ↦ |w x|) volume := by
    intro w hw x
    obtain ⟨s, hs, hint⟩ := hw x
    have hnorm : Integrable (fun y ↦ |w y|) (volume.restrict s) := by
      simpa only [Real.norm_eq_abs] using hint.norm
    exact ⟨s, hs, hnorm⟩
  obtain ⟨R₁, hR₁, hpos₁⟩ := exists_ball_integral_pos_of_not_ae_zero (habs_loc hu₁_loc)
    (fun _ ↦ abs_nonneg _) habs₁_ne
  obtain ⟨R₂, hR₂, hpos₂⟩ := exists_ball_integral_pos_of_not_ae_zero (habs_loc hu₂_loc)
    (fun _ ↦ abs_nonneg _) habs₂_ne
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), ?_⟩
  intro R hR
  have hR_pos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le hR₁ (le_max_left _ _)) hR
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) := by
    refine ENNReal.toReal_pos ?_ measure_ball_ne_top
    exact (Metric.measure_ball_pos (μ := volume) 0 (by linarith)).ne'
  rw [ballMeanNorm_def, ballMeanNorm_def]
  exact ⟨mul_pos (inv_pos.mpr hvol_pos) (hpos₁ R ((le_max_left _ _).trans hR)),
    mul_pos (inv_pos.mpr hvol_pos) (hpos₂ R ((le_max_right _ _).trans hR))⟩

/-- For any non-trivial weak solution `(u₁, u₂)` of `(1.1)`, there exists `R₀ > 0` such that
`∫_{B_R} f₂(|u₁|) dx > 0` and `∫_{B_R} f₁(|u₂|) dx > 0` for all `R ≥ R₀`. -/
theorem exists_ballNonlinIntegral_pos_of_nontrivial {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {A lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    (hf₁ : IsConvexNonlinearity f₁)
    (hf₂ : IsConvexNonlinearity f₂)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      0 < ballNonlinIntegral n f₂ u₁ R ∧ 0 < ballNonlinIntegral n f₁ u₂ R := by
  have hu₁_ne : ¬ (u₁ =ᵐ[volume] 0) :=
    fun h ↦ hnontriv (trivial_of_left_trivial hcoeff hf₁ hb hsol h)
  have hu₂_ne : ¬ (u₂ =ᵐ[volume] 0) :=
    fun h ↦ hnontriv (trivial_of_right_trivial hcoeff hf₂ hb hsol h)
  obtain ⟨_, _, _, _, hg₁_pos, hg₂_pos, _, _, _, _, hh₁_pos, hh₂_pos, _, _, _, _,
    hf₁_large, hf₂_large, hf₁_small, hf₂_small, _, _, _, _⟩ := hb
  have hf₁_pos := f_pos_of_asymptotic hg₁_pos hh₁_pos hf₁_large hf₁_small
  have hf₂_pos := f_pos_of_asymptotic hg₂_pos hh₂_pos hf₂_large hf₂_small
  have hfu₁_ne : ¬ ((fun x ↦ f₂ |u₁ x|) =ᵐ[volume] 0) := by
    intro h
    apply hu₁_ne
    filter_upwards [h] with x hx
    rw [Pi.zero_apply] at hx
    by_contra hux
    have hpos := hf₂_pos |u₁ x| (abs_pos.mpr hux)
    linarith
  have hfu₂_ne : ¬ ((fun x ↦ f₁ |u₂ x|) =ᵐ[volume] 0) := by
    intro h
    apply hu₂_ne
    filter_upwards [h] with x hx
    rw [Pi.zero_apply] at hx
    by_contra hux
    have hpos := hf₁_pos |u₂ x| (abs_pos.mpr hux)
    linarith
  obtain ⟨_, _, hfu₂_loc, hfu₁_loc, _, _⟩ := hsol
  obtain ⟨R₁, hR₁, hpos₁⟩ := exists_ball_integral_pos_of_not_ae_zero hfu₁_loc
    (fun x ↦ hf₂.1 _ (abs_nonneg _)) hfu₁_ne
  obtain ⟨R₂, hR₂, hpos₂⟩ := exists_ball_integral_pos_of_not_ae_zero hfu₂_loc
    (fun x ↦ hf₁.1 _ (abs_nonneg _)) hfu₂_ne
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), ?_⟩
  intro R hR
  rw [ballNonlinIntegral_def, ballNonlinIntegral_def]
  exact ⟨hpos₁ R ((le_max_left _ _).trans hR), hpos₂ R ((le_max_right _ _).trans hR)⟩

/-- Combined positivity threshold `R₀ > 0` for both `ballMeanNorm` and `ballNonlinIntegral`. -/
theorem exists_pos_threshold_of_nontrivial {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {A lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    (hf₁ : IsConvexNonlinearity f₁)
    (hf₂ : IsConvexNonlinearity f₂)
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      0 < ballMeanNorm n u₁ R R ∧ 0 < ballMeanNorm n u₂ R R ∧
      0 < ballNonlinIntegral n f₂ u₁ R ∧ 0 < ballNonlinIntegral n f₁ u₂ R := by
  obtain ⟨R₁, hR₁, hmean⟩ := exists_ballMeanNorm_pos_of_nontrivial hcoeff hf₁ hf₂ hb hsol hnontriv
  obtain ⟨R₂, hR₂, hnonlin⟩ :=
    exists_ballNonlinIntegral_pos_of_nontrivial hcoeff hf₁ hf₂ hb hsol hnontriv
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), fun R hR ↦ ?_⟩
  exact ⟨(hmean R ((le_max_left _ _).trans hR)).1, (hmean R ((le_max_left _ _).trans hR)).2,
    (hnonlin R ((le_max_right _ _).trans hR)).1, (hnonlin R ((le_max_right _ _).trans hR)).2⟩

end NonTriviality

section ContinuityAndDyadicPartition

private lemma continuous_ball_setIntegral {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : LocallyIntegrable w volume) :
    Continuous (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, w x) := by
  have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace_fin]
    omega
  rw [continuous_iff_continuousAt]
  intro r₀
  refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  have hev_close : ∀ᶠ k in atTop, dist (u k - r₀) 0 < 1 :=
    (tendsto_sub_nhds_zero_iff.mpr hu).eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  rw [Filter.eventually_atTop] at hev_close
  obtain ⟨K, hK⟩ := hev_close
  rw [← tendsto_add_atTop_iff_nat K]
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (|r₀| + 2)
  have hw_norm : LocallyIntegrable (fun x ↦ ‖w x‖) volume := by
    intro x
    obtain ⟨s, hs, hint⟩ := hw x
    exact ⟨s, hs, hint.norm⟩
  have hB_int : IntegrableOn (fun x ↦ ‖w x‖) B volume :=
    (hw_norm.integrableOn_isCompact (isCompact_closedBall 0 (|r₀| + 2))).mono_set
      Metric.ball_subset_closedBall
  have h_eq_ind :
      (fun m : ℕ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (u (m + K)), w x) =
        fun m : ℕ ↦ ∫ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (u (m + K))).indicator w x :=
    funext fun m ↦ (integral_indicator measurableSet_ball).symm
  have h_eq_ind₀ :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀, w x) =
        ∫ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀).indicator w x :=
    (integral_indicator measurableSet_ball).symm
  dsimp only [Function.comp]
  rw [h_eq_ind, h_eq_ind₀]
  refine tendsto_integral_of_dominated_convergence (B.indicator (fun x ↦ ‖w x‖))
    (fun m ↦ hw.aestronglyMeasurable.indicator measurableSet_ball)
    (hB_int.integrable_indicator measurableSet_ball) ?_ ?_
  · intro m
    refine ae_of_all _ fun x ↦ ?_
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (u (m + K)) ⊆ B := by
      refine Metric.ball_subset_ball ?_
      have hdist : |u (m + K) - r₀| < 1 := by
        simpa only [Real.dist_eq, sub_zero] using hK (m + K) (Nat.le_add_left K m)
      have h1 : u (m + K) ≤ r₀ + 1 := by linarith [(abs_lt.mp hdist).2]
      have h2 : r₀ ≤ |r₀| := le_abs_self r₀
      linarith
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (u (m + K))
    · rw [indicator_of_mem hx, indicator_of_mem (hsub hx)]
    · rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  · have hsphere_null : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀) = 0 :=
      Measure.addHaar_sphere (μ := volume) 0 r₀
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hsphere_null
    rw [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_sphere]
    by_contra hne
    rcases lt_trichotomy (dist x 0) r₀ with hlt | heq | hgt
    · have hev_lt : ∀ᶠ m in atTop, dist x 0 < u (m + K) :=
        ((tendsto_add_atTop_iff_nat K).mpr hu).eventually (Ioi_mem_nhds hlt)
      have hlim : Tendsto
          (fun m ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (u (m + K))).indicator w x)
          atTop (nhds ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀).indicator w x)) := by
        rw [indicator_of_mem (Metric.mem_ball.mpr hlt)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_lt] with m hm
        exact (indicator_of_mem (Metric.mem_ball.mpr hm) w).symm
      exact hx hlim
    · exact hne heq
    · have hev_gt : ∀ᶠ m in atTop, u (m + K) < dist x 0 :=
        ((tendsto_add_atTop_iff_nat K).mpr hu).eventually (Iio_mem_nhds hgt)
      have hlim : Tendsto
          (fun m ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (u (m + K))).indicator w x)
          atTop (nhds ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀).indicator w x)) := by
        rw [indicator_of_notMem (Metric.mem_ball.not.mpr (not_lt.mpr hgt.le))]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_gt] with m hm
        exact (indicator_of_notMem (Metric.mem_ball.not.mpr (not_lt.mpr hm.le)) w).symm
      exact hx hlim

/-- Continuity of `r ↦ ballMeanNorm n u R r` on `[0, ∞)` for `n ≥ 1`. -/
theorem continuousOn_ballMeanNorm {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume) (R : ℝ) :
    ContinuousOn (fun r : ℝ ↦ ballMeanNorm n u R r) (Set.Ici 0) := by
  have habs_loc : LocallyIntegrable (fun x ↦ |u x|) volume := by
    intro x
    obtain ⟨s, hs, hint⟩ := hu x
    have hnorm : Integrable (fun y ↦ |u y|) (volume.restrict s) := by
      simpa only [Real.norm_eq_abs] using hint.norm
    exact ⟨s, hs, hnorm⟩
  have hcont : Continuous (fun r : ℝ ↦ ballMeanNorm n u R r) := by
    simp_rw [ballMeanNorm_def]
    exact continuous_const.mul (continuous_ball_setIntegral hn habs_loc)
  exact hcont.continuousOn

/-- Continuity of `r ↦ ballNonlinIntegral n f u r` on `[0, ∞)` for `n ≥ 1`. -/
theorem continuousOn_ballNonlinIntegral {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfu : LocallyIntegrable (fun x ↦ f |u x|) volume) :
    ContinuousOn (fun r : ℝ ↦ ballNonlinIntegral n f u r) (Set.Ici 0) := by
  have hcont : Continuous (fun r : ℝ ↦ ballNonlinIntegral n f u r) := by
    simp_rw [ballNonlinIntegral_def]
    exact continuous_ball_setIntegral hn hfu
  exact hcont.continuousOn

/-- **Dyadic radius partition**: Given a positive continuous non-decreasing function `Φ` on
`[R, 2 R]` (`R > 0`), there exist `l ≥ 1` and points `R = r₀ < r₁ < ⋯ < r_l = 2 R` such that
`Φ(r_{i+1}) = 2 Φ(r_i)` for `0 ≤ i < l - 1` and `Φ(r_l) ≤ 2 Φ(r_{l-1})`. -/
theorem dyadic_radius_partition {Φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hΦ_cont : ContinuousOn Φ (Set.Icc R (2 * R)))
    (hΦ_mono : MonotoneOn Φ (Set.Icc R (2 * R)))
    (hΦ_pos : 0 < Φ R) :
    ∃ (l : ℕ) (r : ℕ → ℝ),
      1 ≤ l ∧
      r 0 = R ∧
      r l = 2 * R ∧
      StrictMonoOn r (Set.Iic l) ∧
      (∀ i < l - 1, Φ (r (i + 1)) = 2 * Φ (r i)) ∧
      (∀ i ≤ l - 1, Φ (r i) = (2 : ℝ) ^ i * Φ R) ∧
      Φ (r l) ≤ 2 * Φ (r (l - 1)) ∧
      (2 ≤ l → Φ (r (l - 1)) < Φ (r l)) := by
  have h_ex : ∃ k : ℕ, 1 ≤ k ∧ Φ (2 * R) ≤ (2 : ℝ) ^ k * Φ R := by
    have htendsto : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hev := Filter.tendsto_atTop.mp htendsto (Φ (2 * R) / Φ R)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨max 1 K, le_max_left _ _, ?_⟩
    exact (div_le_iff₀ hΦ_pos).mp (hK (max 1 K) (le_max_right _ _))
  let l : ℕ := Nat.find h_ex
  have hl_spec : 1 ≤ l ∧ Φ (2 * R) ≤ (2 : ℝ) ^ l * Φ R := Nat.find_spec h_ex
  have hl_min : ∀ k : ℕ, 1 ≤ k → k < l → (2 : ℝ) ^ k * Φ R < Φ (2 * R) := by
    intro k hk1 hkl
    have hnot := Nat.find_min h_ex hkl
    push Not at hnot
    exact hnot hk1
  let step : ℝ → ℝ := fun prev ↦ sSup {t ∈ Set.Icc prev (2 * R) | Φ t ≤ 2 * Φ prev}
  let r_aux : ℕ → ℝ := Nat.rec R (fun _ prev ↦ step prev)
  let r : ℕ → ℝ := fun i ↦ if i < l then r_aux i else 2 * R
  have hr0 : r 0 = R := by
    dsimp [r, r_aux]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.lt_of_lt_of_le Nat.zero_lt_one hl_spec.1))
  have hrl : r l = 2 * R := by
    dsimp [r]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl l h)
  have hr_step_eq : ∀ i : ℕ, i + 1 < l → r (i + 1) = step (r i) := by
    intro i hi1
    have hi : i < l := Nat.lt_of_succ_lt hi1
    dsimp [r]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi1)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
  have h_ind : ∀ i : ℕ, i ≤ l - 1 →
      R ≤ r i ∧ r i < 2 * R ∧ Φ (r i) = (2 : ℝ) ^ i * Φ R := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hr0]
      exact ⟨le_rfl, by linarith, by simp⟩
    | succ i ih =>
      intro hi1_le
      have hl_ge2 : 2 ≤ l := by omega
      have hi_le : i ≤ l - 1 := Nat.le_of_succ_le hi1_le
      have hi1_lt : i + 1 < l := by omega
      obtain ⟨hri_ge, hri_lt, hΦri⟩ := ih hi_le
      have hΦri_pos : 0 < Φ (r i) := by
        rw [hΦri]
        exact mul_pos (pow_pos zero_lt_two i) hΦ_pos
      have htwo_lt : 2 * Φ (r i) < Φ (2 * R) := by
        have hpow_eq : 2 * Φ (r i) = (2 : ℝ) ^ (i + 1) * Φ R := by
          rw [hΦri, pow_succ', mul_assoc]
        rw [hpow_eq]
        exact hl_min (i + 1) (Nat.succ_pos i) hi1_lt
      let S : Set ℝ := {t ∈ Set.Icc (r i) (2 * R) | Φ t ≤ 2 * Φ (r i)}
      have hS_ne : S.Nonempty := ⟨r i, ⟨⟨le_rfl, hri_lt.le⟩, by linarith⟩⟩
      have hS_bdd : BddAbove S := ⟨2 * R, fun _ ht ↦ ht.1.2⟩
      have hivt_mem : 2 * Φ (r i) ∈ Set.Icc (Φ (r i)) (Φ (2 * R)) :=
        ⟨by linarith, htwo_lt.le⟩
      obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc hri_lt.le
        (hΦ_cont.mono (Set.Icc_subset_Icc_left hri_ge)) hivt_mem
      have hc_S : c ∈ S := ⟨hc_Icc, hc_eq.le⟩
      have hr1_eq : r (i + 1) = sSup S := hr_step_eq i hi1_lt
      have hc_le_r1 : c ≤ r (i + 1) := by
        rw [hr1_eq]
        exact le_csSup hS_bdd hc_S
      have hr1_le_2R : r (i + 1) ≤ 2 * R := by
        rw [hr1_eq]
        exact csSup_le hS_ne fun _ ht ↦ ht.1.2
      have hr1_ge_R : R ≤ r (i + 1) := hri_ge.trans (hc_Icc.1.trans hc_le_r1)
      have hr1_mem : r (i + 1) ∈ Set.Icc R (2 * R) := ⟨hr1_ge_R, hr1_le_2R⟩
      have hc_mem : c ∈ Set.Icc R (2 * R) := ⟨hri_ge.trans hc_Icc.1, hc_Icc.2⟩
      have hΦr1_ge : 2 * Φ (r i) ≤ Φ (r (i + 1)) := by
        rw [← hc_eq]
        exact hΦ_mono hc_mem hr1_mem hc_le_r1
      have hΦr1_le : Φ (r (i + 1)) ≤ 2 * Φ (r i) := by
        by_contra hnot_le
        push Not at hnot_le
        let ε : ℝ := (Φ (r (i + 1)) - 2 * Φ (r i)) / 2
        have hε : 0 < ε := half_pos (sub_pos.mpr hnot_le)
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuousWithinAt_iff.mp (hΦ_cont (r (i + 1)) hr1_mem) ε hε
        have hlt_sSup : r (i + 1) - δ < sSup S := by
          rw [← hr1_eq]
          linarith
        obtain ⟨t, ht_S, ht_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt_sSup
        have ht_le : t ≤ r (i + 1) := by
          rw [hr1_eq]
          exact le_csSup hS_bdd ht_S
        have ht_mem : t ∈ Set.Icc R (2 * R) := ⟨hri_ge.trans ht_S.1.1, ht_S.1.2⟩
        have ht_dist : dist t (r (i + 1)) < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]
          linarith
        have hΦt_dist : dist (Φ t) (Φ (r (i + 1))) < ε := hδ ht_mem ht_dist
        rw [Real.dist_eq, abs_lt] at hΦt_dist
        have ht_le_two : Φ t ≤ 2 * Φ (r i) := ht_S.2
        dsimp [ε] at hΦt_dist
        linarith [hΦt_dist.1]
      have hΦr1_eq : Φ (r (i + 1)) = (2 : ℝ) ^ (i + 1) * Φ R := by
        rw [le_antisymm hΦr1_le hΦr1_ge, hΦri, pow_succ', mul_assoc]
      have hr1_lt_2R : r (i + 1) < 2 * R := by
        refine lt_of_le_of_ne hr1_le_2R ?_
        intro heq
        have h2R_lt : (2 : ℝ) ^ (i + 1) * Φ R < Φ (2 * R) := by
          have : (2 : ℝ) ^ (i + 1) * Φ R = 2 * Φ (r i) := by
            rw [hΦri, pow_succ', mul_assoc]
          linarith
        rw [heq] at hΦr1_eq
        linarith
      exact ⟨hr1_ge_R, hr1_lt_2R, hΦr1_eq⟩
  have h_succ_lt : ∀ i : ℕ, i < l → r i < r (i + 1) := by
    intro i hi
    by_cases hi1 : i + 1 < l
    · obtain ⟨hri_ge, hri_lt, hΦri⟩ := h_ind i (by omega)
      have hΦri_pos : 0 < Φ (r i) := by
        rw [hΦri]
        exact mul_pos (pow_pos zero_lt_two i) hΦ_pos
      have htwo_lt : 2 * Φ (r i) < Φ (2 * R) := by
        have hpow_eq : 2 * Φ (r i) = (2 : ℝ) ^ (i + 1) * Φ R := by
          rw [hΦri, pow_succ', mul_assoc]
        rw [hpow_eq]
        exact hl_min (i + 1) (Nat.succ_pos i) hi1
      let S : Set ℝ := {t ∈ Set.Icc (r i) (2 * R) | Φ t ≤ 2 * Φ (r i)}
      have hS_bdd : BddAbove S := ⟨2 * R, fun _ ht ↦ ht.1.2⟩
      obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc hri_lt.le
        (hΦ_cont.mono (Set.Icc_subset_Icc_left hri_ge)) ⟨by linarith, htwo_lt.le⟩
      have hc_ne : c ≠ r i := by
        intro heq
        rw [heq] at hc_eq
        linarith
      have hri_lt_c : r i < c := lt_of_le_of_ne hc_Icc.1 hc_ne.symm
      have hc_le : c ≤ r (i + 1) := by
        rw [hr_step_eq i hi1]
        exact le_csSup hS_bdd ⟨hc_Icc, hc_eq.le⟩
      exact lt_of_lt_of_le hri_lt_c hc_le
    · have hil : i + 1 = l := by omega
      rw [hil, hrl]
      exact (h_ind i (by omega)).2.1
  have hstrict : StrictMonoOn r (Set.Iic l) := by
    intro a ha b hb hab
    have hb_le : b ≤ l := mem_Iic.mp hb
    clear ha hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero =>
      rw [add_zero]
      exact h_succ_lt a (Nat.lt_of_succ_le hb_le)
    | succ d ih =>
      calc
        r a < r (a + d + 1) := ih (by omega) (by omega)
        _ < r (a + (d + 1) + 1) := by
          have heq : a + (d + 1) + 1 = (a + d + 1) + 1 := by ring
          rw [heq]
          exact h_succ_lt (a + d + 1) (Nat.lt_of_succ_le hb_le)
  have hΦ_eq_two : ∀ i < l - 1, Φ (r (i + 1)) = 2 * Φ (r i) := by
    intro i hi
    have h1 := (h_ind (i + 1) (by omega)).2.2
    have h2 := (h_ind i (by omega)).2.2
    rw [h1, h2, pow_succ', mul_assoc]
  have hΦ_eq_pow : ∀ i ≤ l - 1, Φ (r i) = (2 : ℝ) ^ i * Φ R :=
    fun i hi ↦ (h_ind i hi).2.2
  have hΦ_last_le : Φ (r l) ≤ 2 * Φ (r (l - 1)) := by
    rw [hrl, hΦ_eq_pow (l - 1) le_rfl]
    have hpow : 2 * ((2 : ℝ) ^ (l - 1) * Φ R) = (2 : ℝ) ^ l * Φ R := by
      have hl_sub : l - 1 + 1 = l := Nat.sub_add_cancel hl_spec.1
      calc
        2 * ((2 : ℝ) ^ (l - 1) * Φ R) = (2 : ℝ) ^ (l - 1 + 1) * Φ R := by rw [pow_succ', mul_assoc]
        _ = (2 : ℝ) ^ l * Φ R := by rw [hl_sub]
    rw [hpow]
    exact hl_spec.2
  have hΦ_last_gt : 2 ≤ l → Φ (r (l - 1)) < Φ (r l) := by
    intro hl2
    rw [hrl, hΦ_eq_pow (l - 1) le_rfl]
    exact hl_min (l - 1) (by omega) (by omega)
  exact ⟨l, r, hl_spec.1, hr0, hrl, hstrict, hΦ_eq_two, hΦ_eq_pow, hΦ_last_le, hΦ_last_gt⟩

end ContinuityAndDyadicPartition

end Papers.arxiv_2507_10495

end
