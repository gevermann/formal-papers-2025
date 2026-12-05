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
public import Papers.arxiv_2507_10495.CutoffAndApriori
public import Papers.arxiv_2507_10495.SlowVariation
public import Papers.arxiv_2507_10495.AsymptoticDecay
public import Papers.arxiv_2507_10495.DyadicStep

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dyadic Iteration Inequalities for Superlinear and Critical Small-Scale Regimes

This module proves Lemmas 3.7 and 3.8 from A. A. Kon'kov and A. E. Shishkov (`arXiv:2507.10495`,
Section 3), establishing dyadic difference lower bounds for `J₁(R)^{1 - μ₁ μ₂}` (when
`μ₁ μ₂ > 1`) and `J₁(R)^{-δ}` (when `μ₁ = μ₂ = 1`).

## Main declarations

- **Lemma 3.7 (`(3.23)` / `L3.7.1`)**:
  `Papers.arxiv_2507_10495.lemma_3_7`.
- **Lemma 3.8 (`(3.41)` / `L3.8.1`)**:
  `Papers.arxiv_2507_10495.lemma_3_8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section Lemmas37And38

/-- Bernoulli power difference bound: for `0 < x ≤ y ≤ 2 * x` and `0 < α`,
`α * 2 ^ (-α - 1) * ((y - x) / x ^ (α + 1)) ≤ x ^ (-α) - y ^ (-α)`. -/
private lemma rpow_neg_sub_ge_of_le_two_mul {x y α : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy2x : y ≤ 2 * x) (hα : 0 < α) :
    α * (2 : ℝ) ^ (-α - 1) * ((y - x) / x ^ (α + 1)) ≤ x ^ (-α) - y ^ (-α) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hbern := one_add_mul_self_le_rpow_one_add
    (by linarith [(one_le_div hx).mpr hxy] : -1 ≤ y / x - 1) (by linarith : (1 : ℝ) ≤ α + 1)
  rw [add_sub_cancel, Real.div_rpow hy.le hx.le (α + 1),
    le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at hbern
  have hx_split : x ^ (α + 1) = x * x ^ α := by rw [Real.rpow_add hx, Real.rpow_one, mul_comm]
  have hy_split : y ^ (α + 1) = y * y ^ α := by rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
  have hmul_x : (1 + (α + 1) * (y / x - 1)) * x ^ (α + 1) = (y + α * (y - x)) * x ^ α := by
    rw [hx_split, ← mul_assoc]
    have h1 : (1 + (α + 1) * (y / x - 1)) * x = y + α * (y - x) := by
      field_simp [hx.ne']; ring
    rw [h1]
  rw [hmul_x, hy_split] at hbern
  have hmain : α * (y - x) * y ^ (-α - 1) ≤ x ^ (-α) - y ^ (-α) := by
    have hprod_pos : 0 < x ^ α * y ^ (α + 1) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    have h1 := mul_le_mul_of_nonneg_right hbern (inv_nonneg.mpr hprod_pos.le)
    have hxα_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hyα_ne : y ^ α ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hlhs_eq : (y + α * (y - x)) * x ^ α * (x ^ α * y ^ (α + 1))⁻¹ =
        y ^ (-α) + α * (y - x) * y ^ (-α - 1) := by
      rw [hy_split, Real.rpow_sub hy, Real.rpow_neg hy.le, Real.rpow_one]
      field_simp [hxα_ne, hyα_ne, hy.ne']
    have hrhs_eq : y * y ^ α * (x ^ α * y ^ (α + 1))⁻¹ = x ^ (-α) := by
      rw [hy_split, Real.rpow_neg hx.le]
      field_simp [hxα_ne, hyα_ne, hy.ne']
    rw [hlhs_eq, hrhs_eq] at h1
    linarith
  have hy_pow_ge : (2 : ℝ) ^ (-α - 1) * x ^ (-α - 1) ≤ y ^ (-α - 1) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hy hy2x (by linarith : -α - 1 ≤ 0)
    rwa [Real.mul_rpow zero_le_two hx.le] at h1
  calc
    α * (2 : ℝ) ^ (-α - 1) * ((y - x) / x ^ (α + 1))
      = α * (y - x) * ((2 : ℝ) ^ (-α - 1) * x ^ (-α - 1)) := by
        rw [Real.rpow_add hx, Real.rpow_sub hx, Real.rpow_neg hx.le, Real.rpow_one]
        have hxα_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        field_simp [hxα_ne, hx.ne']
    _ ≤ α * (y - x) * y ^ (-α - 1) :=
        mul_le_mul_of_nonneg_left hy_pow_ge (mul_nonneg hα.le (sub_nonneg.mpr hxy))
    _ ≤ x ^ (-α) - y ^ (-α) := hmain

/-- `1 - 2 ^ (-t) ≥ (Real.log 2 / 2) * t` for `0 ≤ t ≤ 1`. -/
private lemma one_sub_two_rpow_neg_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.log 2 / 2) * t ≤ 1 - (2 : ℝ) ^ (-t) := by
  let x : ℝ := t * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
  have hx0 : 0 ≤ x := mul_nonneg ht0 hlog2_pos.le
  have hx1 : x ≤ 1 := by
    simpa [x] using mul_le_mul ht1 hlog2_le_one hlog2_pos.le zero_le_one
  have hpos1 : 0 < 1 + x := by linarith
  have hexp_neg_le : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp x])).trans ?_
    rw [inv_eq_one_div, div_le_iff₀ hpos1]
    nlinarith
  have h2pow : (2 : ℝ) ^ (-t) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; dsimp [x]; ring_nf
  rw [h2pow]
  dsimp [x] at hexp_neg_le
  linarith

/-- Shared Case 1 bound (`l - 1 ∈ Ξ₂ ∧ R / 4 ≤ r l - r (l - 1)`) via Bernoulli's inequality. -/
private lemma dyadic_case1_bern_bound {n l : ℕ} {f₂ : ℝ → ℝ}
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℕ → ℝ} {R α K : ℝ}
    (hf₂ : IsConvexNonlinearity f₂) (hf₂u₁_loc : LocallyIntegrable (fun x ↦ f₂ |u₁ x|) volume)
    (hl : 1 ≤ l) (hR : 0 < R) (hr0 : r 0 = R) (hrl : r l = 2 * R)
    (hr_strict : StrictMonoOn r (Set.Iic l))
    (hJ₁_eq_pow : ∀ i ≤ l - 1, ballNonlinIntegral n f₂ u₁ (r i) =
      (2 : ℝ) ^ i * ballNonlinIntegral n f₂ u₁ R)
    (hJ₁_last_le : ballNonlinIntegral n f₂ u₁ (r l) ≤ 2 * ballNonlinIntegral n f₂ u₁ (r (l - 1)))
    (hJ₁_R_pos : 0 < ballNonlinIntegral n f₂ u₁ R)
    (hα : 0 < α)
    (hstep_l : K * (ballNonlinIntegral n f₂ u₁ (r (l - 1))) ^ (α + 1) ≤
      ballNonlinIntegral n f₂ u₁ (2 * R) - ballNonlinIntegral n f₂ u₁ (r (l - 1))) :
    (α * (2 : ℝ) ^ (-α - 1)) * K ≤
      (ballNonlinIntegral n f₂ u₁ R) ^ (-α) - (ballNonlinIntegral n f₂ u₁ (2 * R)) ^ (-α) := by
  let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
  have hrl1_ge_R : R ≤ r (l - 1) := by
    rw [← hr0]
    exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
      (mem_Iic.mpr (Nat.sub_le l 1)) (Nat.zero_le (l - 1))
  have hrl1_lt_rl : r (l - 1) < r l :=
    hr_strict (mem_Iic.mpr (Nat.sub_le l 1)) (mem_Iic.mpr le_rfl) (Nat.sub_lt hl zero_lt_one)
  have hrl1_pos : 0 < r (l - 1) := hR.trans_le hrl1_ge_R
  have hJ₁_rl1_pos : 0 < J₁ (r (l - 1)) := by
    dsimp [J₁]; rw [hJ₁_eq_pow (l - 1) le_rfl]
    exact mul_pos (pow_pos zero_lt_two (l - 1)) hJ₁_R_pos
  have hJ₁_rl1_le_rl := ballNonlinIntegral_le_of_le hf₂ hf₂u₁_loc hrl1_pos.le hrl1_lt_rl.le
  have hbern := rpow_neg_sub_ge_of_le_two_mul hJ₁_rl1_pos hJ₁_rl1_le_rl hJ₁_last_le hα
  rw [hrl] at hbern
  have hmono_left : (J₁ (r (l - 1))) ^ (-α) ≤ (J₁ R) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hJ₁_R_pos
      (ballNonlinIntegral_le_of_le hf₂ hf₂u₁_loc hR.le hrl1_ge_R) (neg_nonpos.mpr hα.le)
  have hJ_ne : (J₁ (r (l - 1))) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hJ₁_rl1_pos _).ne'
  calc
    (α * (2 : ℝ) ^ (-α - 1)) * K
      = (α * (2 : ℝ) ^ (-α - 1)) *
          ((K * (J₁ (r (l - 1))) ^ (α + 1)) / (J₁ (r (l - 1))) ^ (α + 1)) := by
        field_simp [hJ_ne]
    _ ≤ (α * (2 : ℝ) ^ (-α - 1)) *
          ((J₁ (2 * R) - J₁ (r (l - 1))) / (J₁ (r (l - 1))) ^ (α + 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hstep_l (Real.rpow_nonneg hJ₁_rl1_pos.le _)) (by positivity)
    _ ≤ (J₁ (r (l - 1))) ^ (-α) - (J₁ (2 * R)) ^ (-α) := hbern
    _ ≤ (J₁ R) ^ (-α) - (J₁ (2 * R)) ^ (-α) := by linarith

/-- Partition split helper: when `∑_{Ξ₁} Δ r_i < R / 2` and Case 1
(`l - 1 ∈ Ξ₂ ∧ R / 4 ≤ r l - r (l - 1)`) fails, `2 ≤ l` and `∑_{Ξ₂ ∩ {i ≤ l - 2}} Δ r_i ≥ R / 4`. -/
private lemma dyadic_case2_sum_ge {l : ℕ} {r : ℕ → ℝ} {R : ℝ} {P : ℕ → Prop} [DecidablePred P]
    (hl : 1 ≤ l) (hR : 0 < R) (hr0 : r 0 = R) (hrl : r l = 2 * R)
    (hsum_Ξ₁ : ∑ i ∈ (Finset.range l).filter P, (r (i + 1) - r i) < R / 2)
    (hnot_case1 : ¬ (l - 1 ∈ (Finset.range l).filter (fun i ↦ ¬ P i) ∧
      R / 4 ≤ r l - r (l - 1))) :
    2 ≤ l ∧
    R / 4 ≤ ∑ i ∈ ((Finset.range l).filter (fun i ↦ ¬ P i)).filter (· ≤ l - 2),
      (r (i + 1) - r i) := by
  let Ξ₁ : Finset ℕ := (Finset.range l).filter P
  let Ξ₂ : Finset ℕ := (Finset.range l).filter (fun i ↦ ¬ P i)
  have hsum_total : ∑ i ∈ Finset.range l, (r (i + 1) - r i) = R := by
    rw [Finset.sum_range_sub r l, hrl, hr0]; ring
  have hsum_part : (∑ i ∈ Ξ₁, (r (i + 1) - r i)) + (∑ i ∈ Ξ₂, (r (i + 1) - r i)) = R := by
    dsimp [Ξ₁, Ξ₂]; rw [Finset.sum_filter_add_sum_filter_not, hsum_total]
  have hsum_Ξ₂ : R / 2 < ∑ i ∈ Ξ₂, (r (i + 1) - r i) := by linarith
  have hsplit : ∑ i ∈ Ξ₂, (r (i + 1) - r i) =
      (∑ i ∈ Ξ₂.filter (· ≤ l - 2), (r (i + 1) - r i)) +
      (∑ i ∈ Ξ₂.filter (fun i ↦ ¬ i ≤ l - 2), (r (i + 1) - r i)) :=
    (Finset.sum_filter_add_sum_filter_not Ξ₂ (· ≤ l - 2) _).symm
  have hsub_last : Ξ₂.filter (fun i ↦ ¬ i ≤ l - 2) ⊆ {l - 1} := by
    intro i hi
    have hi_mem := Finset.mem_filter.mp hi
    have hi_lt : i < l := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem.1).1
    have hi_gt : ¬ i ≤ l - 2 := hi_mem.2
    rw [Finset.mem_singleton]; omega
  have hlast_le : ∑ i ∈ Ξ₂.filter (fun i ↦ ¬ i ≤ l - 2), (r (i + 1) - r i) ≤ R / 4 := by
    by_cases hl2 : 2 ≤ l
    · by_cases hmem_last : l - 1 ∈ Ξ₂
      · have hnot_len : ¬ (R / 4 ≤ r l - r (l - 1)) := fun hlen ↦ hnot_case1 ⟨hmem_last, hlen⟩
        push Not at hnot_len
        have hsum_eq : ∑ i ∈ Ξ₂.filter (fun i ↦ ¬ i ≤ l - 2), (r (i + 1) - r i) ≤
            ∑ i ∈ ({l - 1} : Finset ℕ), (r (i + 1) - r i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_last fun i hi hnot ↦ ?_
          have hi_eq : i = l - 1 := Finset.mem_singleton.mp hi
          exact False.elim (hnot (Finset.mem_filter.mpr
            ⟨hi_eq ▸ hmem_last, fun hle ↦ by omega⟩))
        rw [Finset.sum_singleton, Nat.sub_add_cancel hl] at hsum_eq
        linarith
      · have hemp : Ξ₂.filter (fun i ↦ ¬ i ≤ l - 2) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hi_eq : i = l - 1 := Finset.mem_singleton.mp (hsub_last hi)
          subst hi_eq
          exact hmem_last (Finset.mem_filter.mp hi).1
        rw [hemp, Finset.sum_empty]; linarith
    · have hemp : Ξ₂.filter (fun i ↦ ¬ i ≤ l - 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hi_mem := Finset.mem_filter.mp hi
        have hi_lt : i < l := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem.1).1
        exact hi_mem.2 (by omega)
      rw [hemp, Finset.sum_empty]; linarith
  have hsum_low : R / 4 ≤ ∑ i ∈ Ξ₂.filter (· ≤ l - 2), (r (i + 1) - r i) := by linarith
  have hl2 : 2 ≤ l := by
    by_contra hlt2
    have hl1 : l = 1 := by omega
    subst hl1
    have hmem0 : 0 ∈ Ξ₂ := by
      by_contra h0
      have hemp : Ξ₂.filter (· ≤ 1 - 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hi_mem := Finset.mem_filter.mp hi
        have hi_lt : i < 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem.1).1
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi_lt
        subst hi0
        exact h0 hi_mem.1
      rw [hemp, Finset.sum_empty] at hsum_low
      linarith
    apply hnot_case1
    refine ⟨hmem0, ?_⟩
    rw [hrl, hr0]; linarith
  exact ⟨hl2, hsum_low⟩

/-- Shared geometric-series bound for Case 2 of Lemmas 3.7 and 3.8. -/
private lemma dyadic_case2_geom_bound {l : ℕ} {r : ℕ → ℝ} {Ξ₂' : Finset ℕ}
    {R A B C_low ρ q : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C_low)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hq : 0 < q)
    (hsub : Ξ₂' ⊆ Finset.range (l - 1))
    (hsum_low : R / 4 ≤ ∑ i ∈ Ξ₂', (r (i + 1) - r i))
    (hterm : ∀ i ∈ Ξ₂',
      C_low ^ (1 / q) * (r (i + 1) - r i) * B ^ (1 / q) ≤ ρ ^ i * A ^ (1 / q)) :
    ((1 - ρ) * (C_low ^ (1 / q) / 4)) ^ q * (R ^ q * B) ≤ A := by
  have hden_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum_lower : (C_low ^ (1 / q) / 4) * (R ^ q * B) ^ (1 / q) ≤
      ∑ i ∈ Ξ₂', ρ ^ i * A ^ (1 / q) := by
    calc
      (C_low ^ (1 / q) / 4) * (R ^ q * B) ^ (1 / q)
        = C_low ^ (1 / q) * (R / 4) * B ^ (1 / q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hB,
            ← Real.rpow_mul hR.le, mul_one_div_cancel hq.ne', Real.rpow_one]; ring
      _ ≤ C_low ^ (1 / q) * (∑ i ∈ Ξ₂', (r (i + 1) - r i)) * B ^ (1 / q) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_low (Real.rpow_nonneg hC.le _))
            (Real.rpow_nonneg hB _)
      _ = ∑ i ∈ Ξ₂', C_low ^ (1 / q) * (r (i + 1) - r i) * B ^ (1 / q) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ i ∈ Ξ₂', ρ ^ i * A ^ (1 / q) := Finset.sum_le_sum hterm
  have hgeom : ∑ i ∈ Finset.range (l - 1), ρ ^ i ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 (l - 1)]) hden_pos.le
  have hsum_upper : ∑ i ∈ Ξ₂', ρ ^ i * A ^ (1 / q) ≤ (1 - ρ)⁻¹ * A ^ (1 / q) := by
    calc
      ∑ i ∈ Ξ₂', ρ ^ i * A ^ (1 / q)
        ≤ ∑ i ∈ Finset.range (l - 1), ρ ^ i * A ^ (1 / q) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (∑ i ∈ Finset.range (l - 1), ρ ^ i) * A ^ (1 / q) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - ρ)⁻¹ * A ^ (1 / q) :=
          mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg hA.le _)
  have h1 : (1 - ρ) * (C_low ^ (1 / q) / 4) * (R ^ q * B) ^ (1 / q) ≤ A ^ (1 / q) := by
    have hmul := mul_le_mul_of_nonneg_left (hsum_lower.trans hsum_upper) hden_pos.le
    rw [← mul_assoc (1 - ρ) (1 - ρ)⁻¹, mul_inv_cancel₀ hden_pos.ne', one_mul] at hmul
    rwa [mul_assoc (1 - ρ)]
  have hrpow_q := Real.rpow_le_rpow (by positivity) h1 hq.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hB) _),
    ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hR.le _) hB), one_div_mul_cancel hq.ne',
    Real.rpow_one, ← Real.rpow_mul hA.le, one_div_mul_cancel hq.ne', Real.rpow_one] at hrpow_q
  exact hrpow_q

/-- When `2 ≤ l` in a dyadic partition of `J₁`, `2 * J₁ R ≤ J₁ (2 * R)`. -/
private lemma two_mul_J₁_le_of_two_le_l {n l : ℕ} {f₂ : ℝ → ℝ}
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℕ → ℝ} {R : ℝ}
    (hf₂ : IsConvexNonlinearity f₂) (hf₂u₁_loc : LocallyIntegrable (fun x ↦ f₂ |u₁ x|) volume)
    (hl2 : 2 ≤ l) (hR : 0 < R) (hr0 : r 0 = R) (hrl : r l = 2 * R)
    (hr_strict : StrictMonoOn r (Set.Iic l))
    (hJ₁_eq_pow : ∀ i ≤ l - 1, ballNonlinIntegral n f₂ u₁ (r i) =
      (2 : ℝ) ^ i * ballNonlinIntegral n f₂ u₁ R) :
    2 * ballNonlinIntegral n f₂ u₁ R ≤ ballNonlinIntegral n f₂ u₁ (2 * R) := by
  have hrl1_le : r (l - 1) ≤ 2 * R := by
    rw [← hrl]
    exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.sub_le l 1)) (mem_Iic.mpr le_rfl) (Nat.sub_le l 1)
  have hrl1_ge : R ≤ r (l - 1) := by
    rw [← hr0]
    exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
      (mem_Iic.mpr (Nat.sub_le l 1)) (Nat.zero_le (l - 1))
  have hmono := ballNonlinIntegral_le_of_le hf₂ hf₂u₁_loc (hR.le.trans hrl1_ge) hrl1_le
  have hpow_ge : 2 * ballNonlinIntegral n f₂ u₁ R ≤ ballNonlinIntegral n f₂ u₁ (r (l - 1)) := by
    rw [hJ₁_eq_pow (l - 1) le_rfl]
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (l - 1) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (l - 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact mul_le_mul_of_nonneg_right h2pow (ballNonlinIntegral_nonneg hf₂ u₁ R)
  exact hpow_ge.trans hmono

/-- **Lemma 3.7 (`(3.23)` / `L3.7.1`)**: When `μ₁ μ₂ > 1` and `(2.1)` (`T2.1.1`) holds,
for all sufficiently large `R > 0`,
`C R^{n + m₁ μ₂ - (n - m₂) μ₁ μ₂} h₁(1/R)^{μ₂} h₂(1/R) ≤ J₁(R)^{1 - μ₁ μ₂} - J₁(2R)^{1 - μ₁ μ₂}`. -/
theorem lemma_3_7 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂)
    (hmu : 1 < mu₁ * mu₂) :
    ∃ C > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      0 < ballNonlinIntegral n f₂ u₁ R ∧
      C * R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
        (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) ≤
        (ballNonlinIntegral n f₂ u₁ R) ^ (1 - mu₁ * mu₂) -
          (ballNonlinIntegral n f₂ u₁ (2 * R)) ^ (1 - mu₁ * mu₂) := by
  have ⟨_, _, hmu₁, hmu₂, _, _, _, _, _, _, hh₁_pos, hh₂_pos,
    _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb
  have ⟨_, _, _, hf₂u₁_loc, _, _⟩ := hsol
  let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
  let ε : ℝ := 1 / (2 * ((m₁ : ℝ) + (m₂ : ℝ) * mu₁ - 1))
  obtain ⟨_, _, C_step, hC_step_pos, R_base, hR_base_ge_e, hstep_all⟩ :=
    dyadic_step_small_scale_bound hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint
  have hR_base_pos : 0 < R_base := lt_of_lt_of_le (Real.exp_pos 1) hR_base_ge_e
  let q : ℝ := 1 + (m₁ : ℝ) * mu₂ + ((m₂ : ℝ) - 1) * (mu₁ * mu₂)
  have hm₁_ge_one : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
  have hm₂_ge_one : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
  have hq_pos : 0 < q := by dsimp [q]; nlinarith
  have hα_pos : 0 < mu₁ * mu₂ - 1 := sub_pos.mpr hmu
  let C_case1 : ℝ :=
    (mu₁ * mu₂ - 1) * (2 : ℝ) ^ (-(mu₁ * mu₂)) * C_step * (1 / 4 : ℝ) ^ q
  have hC_case1_pos : 0 < C_case1 := by positivity
  let ρ_geom : ℝ := (2 : ℝ) ^ ((1 - mu₁ * mu₂) / q)
  have hρ_geom_lt_one : ρ_geom < 1 := by
    dsimp [ρ_geom]
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (div_neg_of_neg_of_pos (sub_neg.mpr hmu) hq_pos)
  have hgeom_den_pos : 0 < 1 - ρ_geom := sub_pos.mpr hρ_geom_lt_one
  have htwo_sub_pos : 0 < 1 - (2 : ℝ) ^ (1 - mu₁ * mu₂) := by
    have hlt : (2 : ℝ) ^ (1 - mu₁ * mu₂) < 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hmu)
    linarith
  let C_case2 : ℝ :=
    (1 - (2 : ℝ) ^ (1 - mu₁ * mu₂)) * ((1 - ρ_geom) * (C_step ^ (1 / q) / 4)) ^ q
  have hC_case2_pos : 0 < C_case2 := by positivity
  refine ⟨min C_case1 C_case2, lt_min hC_case1_pos hC_case2_pos, R_base, hR_base_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := hR_base_pos.trans_le hR
  have hR_ge_one : 1 ≤ R := (Real.one_le_exp zero_le_one).trans (hR_base_ge_e.trans hR)
  obtain ⟨hJ₁_R_pos, hstep_Ξ₂, hsum_Ξ₁_lt⟩ := hstep_all R hR
  refine ⟨hJ₁_R_pos, ?_⟩
  have hJ₁_cont : ContinuousOn J₁ (Set.Icc R (2 * R)) :=
    (continuousOn_ballNonlinIntegral hn hf₂u₁_loc).mono
      fun _ hx ↦ mem_Ici.mpr (hR_pos.le.trans hx.1)
  have hJ₁_mono : MonotoneOn J₁ (Set.Icc R (2 * R)) :=
    (ballNonlinIntegral_monotoneOn hf₂ hf₂u₁_loc).mono
      fun _ hx ↦ mem_Ici.mpr (hR_pos.le.trans hx.1)
  obtain ⟨l, r, hl, hr0, hrl, hr_strict, hJ₁_eq_two, hJ₁_eq_pow, hJ₁_last_le, _⟩ :=
    dyadic_radius_partition hR_pos hJ₁_cont hJ₁_mono hJ₁_R_pos
  let Ξ₂ : Finset ℕ :=
    (Finset.range l).filter (fun i ↦ ¬ (r (i + 1) - r i < R ^ ε * (J₁ (r i)) ^ (-ε)))
  have h1R_mem : 1 / R ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hR_pos, (div_le_one hR_pos).mpr hR_ge_one⟩
  have hh₁_pos_val : 0 < h₁ (1 / R) := hh₁_pos (1 / R) h1R_mem
  have hh₂_pos_val : 0 < h₂ (1 / R) := hh₂_pos (1 / R) h1R_mem
  have hexp_total : q + (1 - mu₁ * mu₂) * ((n : ℝ) - 1) =
      (n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂) := by dsimp [q]; ring
  by_cases hcase1 : l - 1 ∈ Ξ₂ ∧ R / 4 ≤ r l - r (l - 1)
  · obtain ⟨hl_mem, hlen_ge⟩ := hcase1
    have hΔ_ge : R ^ ε * (J₁ (r (l - 1))) ^ (-ε) ≤ r l - r (l - 1) := by
      have h1 := le_of_not_gt (Finset.mem_filter.mp hl_mem).2
      rwa [Nat.sub_add_cancel hl] at h1
    have hrl1_ge_R : R ≤ r (l - 1) := by
      rw [← hr0]
      exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
        (mem_Iic.mpr (Nat.sub_le l 1)) (Nat.zero_le (l - 1))
    have hrl1_lt_rl : r (l - 1) < r l :=
      hr_strict (mem_Iic.mpr (Nat.sub_le l 1)) (mem_Iic.mpr le_rfl) (Nat.sub_lt hl zero_lt_one)
    have hJ₁_rl1_pos : 0 < J₁ (r (l - 1)) := by
      rw [hJ₁_eq_pow (l - 1) le_rfl]
      exact mul_pos (pow_pos zero_lt_two (l - 1)) hJ₁_R_pos
    have hstep_l : C_step * (r l - r (l - 1)) ^ q *
        R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
        (J₁ (r (l - 1))) ^ (mu₁ * mu₂) ≤ J₁ (2 * R) - J₁ (r (l - 1)) := by
      have h1 := hstep_Ξ₂ (r (l - 1)) (r l) hrl1_ge_R hrl1_lt_rl (by rw [hrl]) hΔ_ge
      calc
        C_step * (r l - r (l - 1)) ^ q *
            R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
            (J₁ (r (l - 1))) ^ (mu₁ * mu₂)
          ≤ J₁ (r l) - J₁ (r (l - 1)) := h1
        _ = J₁ (2 * R) - J₁ (r (l - 1)) := by rw [hrl]
    have hΔ_pow : (1 / 4 : ℝ) ^ q * R ^ q ≤ (r l - r (l - 1)) ^ q := by
      rw [← Real.mul_rpow (by positivity) hR_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
    let K : ℝ := C_step * ((1 / 4 : ℝ) ^ q * R ^ q) *
      R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)
    have hstep_K : K * (J₁ (r (l - 1))) ^ ((mu₁ * mu₂ - 1) + 1) ≤
        J₁ (2 * R) - J₁ (r (l - 1)) := by
      rw [show (mu₁ * mu₂ - 1) + 1 = mu₁ * mu₂ by ring]
      calc
        K * (J₁ (r (l - 1))) ^ (mu₁ * mu₂)
          ≤ C_step * (r l - r (l - 1)) ^ q *
              R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
              (J₁ (r (l - 1))) ^ (mu₁ * mu₂) := by
            dsimp [K]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ₁_rl1_pos.le _)
            refine mul_le_mul_of_nonneg_right ?_ hh₂_pos_val.le
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh₁_pos_val.le _)
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR_pos.le _)
            exact mul_le_mul_of_nonneg_left hΔ_pow hC_step_pos.le
        _ ≤ J₁ (2 * R) - J₁ (r (l - 1)) := hstep_l
    have hbern := dyadic_case1_bern_bound hf₂ hf₂u₁_loc hl hR_pos hr0 hrl hr_strict
      hJ₁_eq_pow hJ₁_last_le hJ₁_R_pos hα_pos hstep_K
    have hbern' : ((mu₁ * mu₂ - 1) * (2 : ℝ) ^ (-(mu₁ * mu₂))) * K ≤
        (J₁ R) ^ (1 - mu₁ * mu₂) - (J₁ (2 * R)) ^ (1 - mu₁ * mu₂) := by
      have heq1 : -(mu₁ * mu₂ - 1) = 1 - mu₁ * mu₂ := by ring
      have heq2 : 1 - mu₁ * mu₂ - 1 = -(mu₁ * mu₂) := by ring
      dsimp [J₁] at *
      rw [heq1, heq2] at hbern
      exact hbern
    calc
      min C_case1 C_case2 *
          R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
          (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)
        ≤ C_case1 *
            R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
            (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh₁_pos_val.le _)) hh₂_pos_val.le
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hR_pos.le _)
      _ = ((mu₁ * mu₂ - 1) * (2 : ℝ) ^ (-(mu₁ * mu₂))) * K := by
          dsimp [C_case1, K]; rw [← hexp_total, Real.rpow_add hR_pos]; ring
      _ ≤ (J₁ R) ^ (1 - mu₁ * mu₂) - (J₁ (2 * R)) ^ (1 - mu₁ * mu₂) := hbern'
  · obtain ⟨hl2, hsum_low⟩ :=
      dyadic_case2_sum_ge hl hR_pos hr0 hrl (hsum_Ξ₁_lt l r hl hr0 hrl hJ₁_eq_pow) hcase1
    let Ξ₂' : Finset ℕ := Ξ₂.filter (· ≤ l - 2)
    have hsub_range : Ξ₂' ⊆ Finset.range (l - 1) := by
      intro i hi
      have hi_le : i ≤ l - 2 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    have hterm_ge : ∀ i ∈ Ξ₂',
        C_step ^ (1 / q) * (r (i + 1) - r i) *
          (R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)) ^ (1 / q) ≤
          ρ_geom ^ i * ((J₁ R) ^ (1 - mu₁ * mu₂)) ^ (1 / q) := by
      intro i hi
      have hi_mem := Finset.mem_filter.mp hi
      have hi_Ξ₂ := Finset.mem_filter.mp hi_mem.1
      have hi_lt : i < l := Finset.mem_range.mp hi_Ξ₂.1
      have hi_le : i ≤ l - 2 := hi_mem.2
      have hri_ge_R : R ≤ r i := by
        rw [← hr0]
        exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
          (mem_Iic.mpr hi_lt.le) (Nat.zero_le i)
      have hri_lt_ri1 : r i < r (i + 1) :=
        hr_strict (mem_Iic.mpr hi_lt.le)
          (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt)) (Nat.lt_succ_self i)
      have hri1_le_2R : r (i + 1) ≤ 2 * R := by
        rw [← hrl]
        exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt))
          (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hi_lt)
      have hΔ_nn : 0 ≤ r (i + 1) - r i := sub_nonneg.mpr hri_lt_ri1.le
      have hJ₁_ri_pos : 0 < J₁ (r i) := by
        rw [hJ₁_eq_pow i (by omega)]; exact mul_pos (pow_pos zero_lt_two i) hJ₁_R_pos
      have hstep := hstep_Ξ₂ (r i) (r (i + 1)) hri_ge_R hri_lt_ri1 hri1_le_2R
        (le_of_not_gt hi_Ξ₂.2)
      have hdiv_ge : C_step * (r (i + 1) - r i) ^ q *
          (R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)) ≤
          (J₁ (r i)) ^ (1 - mu₁ * mu₂) := by
        have hdiff_eq : J₁ (r (i + 1)) - J₁ (r i) = J₁ (r i) := by
          rw [hJ₁_eq_two i (by omega)]; ring
        rw [Real.rpow_sub hJ₁_ri_pos, Real.rpow_one,
          le_div_iff₀ (Real.rpow_pos_of_pos hJ₁_ri_pos _)]
        linarith [show C_step * (r (i + 1) - r i) ^ q *
            (R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)) *
            (J₁ (r i)) ^ (mu₁ * mu₂) =
            C_step * (r (i + 1) - r i) ^ q *
              R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) * (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) *
              (J₁ (r i)) ^ (mu₁ * mu₂) by ring]
      have hrpow_le := Real.rpow_le_rpow (by positivity) hdiv_ge (one_div_nonneg.mpr hq_pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC_step_pos.le (Real.rpow_nonneg hΔ_nn _),
        ← Real.rpow_mul hΔ_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow_le
      have hrhs_eq : ((J₁ (r i)) ^ (1 - mu₁ * mu₂)) ^ (1 / q) =
          ρ_geom ^ i * ((J₁ R) ^ (1 - mu₁ * mu₂)) ^ (1 / q) := by
        rw [hJ₁_eq_pow i (by omega),
          Real.mul_rpow (pow_nonneg zero_le_two i) hJ₁_R_pos.le,
          Real.mul_rpow (Real.rpow_nonneg (pow_nonneg zero_le_two i) _)
            (Real.rpow_nonneg hJ₁_R_pos.le _)]
        congr 1
        dsimp [ρ_geom]
        simpa only [div_eq_mul_inv, one_mul] using two_rpow_rpow_nat_mul (1 - mu₁ * mu₂) (1 / q) i
      rwa [hrhs_eq] at hrpow_le
    have hgeom_bound := dyadic_case2_geom_bound hR_pos (Real.rpow_pos_of_pos hJ₁_R_pos _)
      (by positivity) hC_step_pos (Real.rpow_nonneg zero_le_two _) hρ_geom_lt_one hq_pos
      hsub_range hsum_low hterm_ge
    have hR_exp : R ^ q * (R ^ ((1 - mu₁ * mu₂) * ((n : ℝ) - 1)) *
        (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)) =
        R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
          (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hR_pos, hexp_total]
    rw [hR_exp] at hgeom_bound
    have hJ₁_2R_rpow : (J₁ (2 * R)) ^ (1 - mu₁ * mu₂) ≤
        (2 : ℝ) ^ (1 - mu₁ * mu₂) * (J₁ R) ^ (1 - mu₁ * mu₂) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two hJ₁_R_pos)
        (two_mul_J₁_le_of_two_le_l hf₂ hf₂u₁_loc hl2 hR_pos hr0 hrl hr_strict hJ₁_eq_pow)
        (by linarith : 1 - mu₁ * mu₂ ≤ 0)
      rwa [Real.mul_rpow zero_le_two hJ₁_R_pos.le] at h1
    calc
      min C_case1 C_case2 *
          R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
          (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R)
        ≤ C_case2 *
            R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
            (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh₁_pos_val.le _)) hh₂_pos_val.le
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hR_pos.le _)
      _ = (1 - (2 : ℝ) ^ (1 - mu₁ * mu₂)) *
            (((1 - (2 : ℝ) ^ ((1 - mu₁ * mu₂) / q)) * (C_step ^ (1 / q) / 4)) ^ q *
              (R ^ ((n : ℝ) + (m₁ : ℝ) * mu₂ - ((n : ℝ) - (m₂ : ℝ)) * (mu₁ * mu₂)) *
                (h₁ (1 / R)) ^ mu₂ * h₂ (1 / R))) := by dsimp [C_case2, ρ_geom]; ring
      _ ≤ (1 - (2 : ℝ) ^ (1 - mu₁ * mu₂)) * (J₁ R) ^ (1 - mu₁ * mu₂) :=
          mul_le_mul_of_nonneg_left hgeom_bound htwo_sub_pos.le
      _ ≤ (J₁ R) ^ (1 - mu₁ * mu₂) - (J₁ (2 * R)) ^ (1 - mu₁ * mu₂) := by linarith

/-- **Lemma 3.8 (`(3.41)` / `L3.8.1`)**: When `μ₁ = μ₂ = 1` and `(2.1)` (`T2.1.1`) holds,
there exists `C > 0` (independent of `δ ∈ (0, 1)`) such that for every `δ ∈ (0, 1)` and all
sufficiently large `R > 0`,
`C δ^{m₁ + m₂ + 1} R^{m₁ + m₂ - δ (n - m₂)} h₁(1/R) h₂(1/R) ≤ J₁(R)^{-δ} - J₁(2R)^{-δ}`. -/
theorem lemma_3_8 {n m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {lam₁ lam₂ mu₁ mu₂ : ℝ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hb : HasAsymptoticBounds f₁ f₂ lam₁ lam₂ mu₁ mu₂ g₁ g₂ h₁ h₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂)
    (hnontriv : ¬ IsTrivialSolution u₁ u₂)
    (hint : largeScaleIntegralFinite m₁ m₂ lam₁ lam₂ g₁ g₂)
    (hmu₁ : mu₁ = 1) (hmu₂ : mu₂ = 1) :
    ∃ C > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ R₀ > 0, ∀ R ≥ R₀,
      0 < ballNonlinIntegral n f₂ u₁ R ∧
      C * δ ^ (m₁ + m₂ + 1) * R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) *
        h₁ (1 / R) * h₂ (1 / R) ≤
        (ballNonlinIntegral n f₂ u₁ R) ^ (-δ) -
          (ballNonlinIntegral n f₂ u₁ (2 * R)) ^ (-δ) := by
  subst hmu₁ hmu₂
  have ⟨_, _, _, _, _, _, _, _, _, _, hh₁_pos, hh₂_pos,
    _, _, _, _, _, _, _, _, _, _, _, _⟩ := hb
  have ⟨_, _, _, hf₂u₁_loc, _, _⟩ := hsol
  let J₁ : ℝ → ℝ := ballNonlinIntegral n f₂ u₁
  let ε : ℝ := 1 / (2 * ((m₁ : ℝ) + (m₂ : ℝ) * 1 - 1))
  obtain ⟨_, _, C_step, hC_step_pos, R_base, hR_base_ge_e, hstep_all⟩ :=
    dyadic_step_small_scale_bound hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint
  have hR_base_pos : 0 < R_base := lt_of_lt_of_le (Real.exp_pos 1) hR_base_ge_e
  let M : ℕ := m₁ + m₂
  have hM_ge_two : (2 : ℝ) ≤ (M : ℝ) := by
    dsimp [M]; rw [Nat.cast_add]
    have : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
    have : (1 : ℝ) ≤ (m₂ : ℝ) := Nat.one_le_cast.mpr hm₂
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  let c₁ : ℝ := C_step * (2 : ℝ) ^ (-(n : ℝ))
  have hc₁_pos : 0 < c₁ := by positivity
  let C_case1 : ℝ := c₁ * (1 / 4 : ℝ) ^ (M + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_case2 : ℝ := (Real.log 2 / 2) ^ (M + 1) / ((M : ℝ) ^ M) * (c₁ / (4 : ℝ) ^ M)
  have hJ₁_tendsto := tendsto_J1_div_rpow hn hm₁ hm₂ hab hf₁ hf₂ hb hsol hnontriv hint
  refine ⟨min C_case1 C_case2, lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  obtain ⟨hδ_pos, hδ_lt_one⟩ := hδ
  let c_r : ℝ := min 1 ((2 : ℝ) ^ ((n : ℝ) - (m₂ : ℝ)))
  have hc_r_pos : 0 < c_r := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
  have hev_small := (tendsto_order.mp
    (tendsto_const_mul_div_rpow_two_mul (c_r)⁻¹ hJ₁_tendsto)).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev_small
  obtain ⟨R_small, hR_small⟩ := hev_small
  let R₀ : ℝ := max R_base R_small
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hR_base_pos (le_max_left _ _)
  refine ⟨R₀, hR₀_pos, fun R hR ↦ ?_⟩
  have hR_ge_base : R_base ≤ R := (le_max_left _ _).trans hR
  have hR_ge_small : R_small ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hR_ge_one : 1 ≤ R := (Real.one_le_exp zero_le_one).trans (hR_base_ge_e.trans hR_ge_base)
  obtain ⟨hJ₁_R_pos, hstep_Ξ₂, hsum_Ξ₁_lt⟩ := hstep_all R hR_ge_base
  refine ⟨hJ₁_R_pos, ?_⟩
  have hJ₁_cont : ContinuousOn J₁ (Set.Icc R (2 * R)) :=
    (continuousOn_ballNonlinIntegral hn hf₂u₁_loc).mono
      fun _ hx ↦ mem_Ici.mpr (hR_pos.le.trans hx.1)
  have hJ₁_mono : MonotoneOn J₁ (Set.Icc R (2 * R)) :=
    (ballNonlinIntegral_monotoneOn hf₂ hf₂u₁_loc).mono
      fun _ hx ↦ mem_Ici.mpr (hR_pos.le.trans hx.1)
  obtain ⟨l, r, hl, hr0, hrl, hr_strict, hJ₁_eq_two, hJ₁_eq_pow, hJ₁_last_le, _⟩ :=
    dyadic_radius_partition hR_pos hJ₁_cont hJ₁_mono hJ₁_R_pos
  let Ξ₂ : Finset ℕ :=
    (Finset.range l).filter (fun i ↦ ¬ (r (i + 1) - r i < R ^ ε * (J₁ (r i)) ^ (-ε)))
  have h1R_mem : 1 / R ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hR_pos, (div_le_one hR_pos).mpr hR_ge_one⟩
  have hh₁_pos_val : 0 < h₁ (1 / R) := hh₁_pos (1 / R) h1R_mem
  have hh₂_pos_val : 0 < h₂ (1 / R) := hh₂_pos (1 / R) h1R_mem
  have hR_exp : R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) =
      R ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) := by
    rw [← Real.rpow_natCast R M, ← Real.rpow_add hR_pos]
    congr 1; dsimp [M]; rw [Nat.cast_add]; ring
  have hstep_δ : ∀ i ∈ Ξ₂,
      c₁ * (r (i + 1) - r i) ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
        h₁ (1 / R) * h₂ (1 / R) * (J₁ (r i)) ^ (1 + δ) ≤ J₁ (r (i + 1)) - J₁ (r i) := by
    intro i hi
    have hi_Ξ₂ := Finset.mem_filter.mp hi
    have hi_lt : i < l := Finset.mem_range.mp hi_Ξ₂.1
    have hri_ge_R : R ≤ r i := by
      rw [← hr0]
      exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.zero_le l))
        (mem_Iic.mpr hi_lt.le) (Nat.zero_le i)
    have hri_lt_ri1 : r i < r (i + 1) :=
      hr_strict (mem_Iic.mpr hi_lt.le)
        (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt)) (Nat.lt_succ_self i)
    have hri1_le_2R : r (i + 1) ≤ 2 * R := by
      rw [← hrl]
      exact hr_strict.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt))
        (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hi_lt)
    have hri_pos : 0 < r i := hR_pos.trans_le hri_ge_R
    have hri_le_2R : r i ≤ 2 * R := hri_lt_ri1.le.trans hri1_le_2R
    have hJ₁_ri_pos : 0 < J₁ (r i) := by
      rw [hJ₁_eq_pow i (Nat.le_pred_of_lt hi_lt)]; exact mul_pos (pow_pos zero_lt_two i) hJ₁_R_pos
    have hJ₁_ri_le_2R := ballNonlinIntegral_le_of_le hf₂ hf₂u₁_loc hri_pos.le hri_le_2R
    have hcr_le : c_r * R ^ ((n : ℝ) - (m₂ : ℝ)) ≤ (r i) ^ ((n : ℝ) - (m₂ : ℝ)) := by
      by_cases hexp_nn : 0 ≤ (n : ℝ) - (m₂ : ℝ)
      · simpa only [one_mul] using mul_le_mul (min_le_left _ _)
          (Real.rpow_le_rpow hR_pos.le hri_ge_R hexp_nn) (Real.rpow_nonneg hR_pos.le _) zero_le_one
      · push Not at hexp_nn
        calc
          c_r * R ^ ((n : ℝ) - (m₂ : ℝ))
            ≤ (2 : ℝ) ^ ((n : ℝ) - (m₂ : ℝ)) * R ^ ((n : ℝ) - (m₂ : ℝ)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hR_pos.le _)
          _ = (2 * R) ^ ((n : ℝ) - (m₂ : ℝ)) := (Real.mul_rpow zero_le_two hR_pos.le).symm
          _ ≤ (r i) ^ ((n : ℝ) - (m₂ : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hri_pos hri_le_2R hexp_nn.le
    have hratio_le_one : J₁ (r i) / (r i) ^ ((n : ℝ) - (m₂ : ℝ)) ≤ 1 := by
      calc
        J₁ (r i) / (r i) ^ ((n : ℝ) - (m₂ : ℝ))
          ≤ J₁ (2 * R) / (c_r * R ^ ((n : ℝ) - (m₂ : ℝ))) :=
            div_le_div₀ (ballNonlinIntegral_nonneg hf₂ u₁ (2 * R)) hJ₁_ri_le_2R
              (mul_pos hc_r_pos (Real.rpow_pos_of_pos hR_pos _)) hcr_le
        _ = (c_r)⁻¹ * (J₁ (2 * R) / R ^ ((n : ℝ) - (m₂ : ℝ))) := by ring
        _ ≤ 1 := (hR_small R hR_ge_small).le
    have hratio_pow := Real.rpow_le_self_of_le_one (y := 1 + δ)
      (div_pos hJ₁_ri_pos (Real.rpow_pos_of_pos hri_pos _)).le hratio_le_one (by linarith [hδ_pos])
    have hJ₁_δ_le : (r i) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * (J₁ (r i)) ^ (1 + δ) ≤ J₁ (r i) := by
      rw [Real.div_rpow hJ₁_ri_pos.le (Real.rpow_nonneg hri_pos.le _) (1 + δ),
        div_le_div_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hri_pos _) _)
          (Real.rpow_pos_of_pos hri_pos _)] at hratio_pow
      have hsplit_r : ((r i) ^ ((n : ℝ) - (m₂ : ℝ))) ^ (1 + δ) =
          (r i) ^ (δ * ((n : ℝ) - (m₂ : ℝ))) * (r i) ^ ((n : ℝ) - (m₂ : ℝ)) := by
        rw [← Real.rpow_mul hri_pos.le,
          show ((n : ℝ) - (m₂ : ℝ)) * (1 + δ) =
            δ * ((n : ℝ) - (m₂ : ℝ)) + ((n : ℝ) - (m₂ : ℝ)) by ring,
          Real.rpow_add hri_pos]
      rw [hsplit_r, ← mul_assoc (J₁ (r i))] at hratio_pow
      have hcancel := le_of_mul_le_mul_right hratio_pow (Real.rpow_pos_of_pos hri_pos _)
      have hmul := mul_le_mul_of_nonneg_left hcancel
        (Real.rpow_nonneg hri_pos.le (-δ * ((n : ℝ) - (m₂ : ℝ))))
      calc
        (r i) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * (J₁ (r i)) ^ (1 + δ)
          ≤ (r i) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
              (J₁ (r i) * (r i) ^ (δ * ((n : ℝ) - (m₂ : ℝ)))) := hmul
        _ = J₁ (r i) * ((r i) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
              (r i) ^ (δ * ((n : ℝ) - (m₂ : ℝ)))) := by ring
        _ = J₁ (r i) := by
            rw [← Real.rpow_add hri_pos, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
    have hR_δ_le : (2 : ℝ) ^ (-(n : ℝ)) * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) ≤
        (r i) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) := by
      by_cases hexp_nn : 0 ≤ -δ * ((n : ℝ) - (m₂ : ℝ))
      · simpa only [one_mul] using mul_le_mul
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp))
          (Real.rpow_le_rpow hR_pos.le hri_ge_R hexp_nn) (Real.rpow_nonneg hR_pos.le _) zero_le_one
      · push Not at hexp_nn
        have hexp_ge : -(n : ℝ) ≤ -δ * ((n : ℝ) - (m₂ : ℝ)) := by
          have : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg m₂
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        calc
          (2 : ℝ) ^ (-(n : ℝ)) * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ)))
            ≤ (2 : ℝ) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge) (Real.rpow_nonneg hR_pos.le _)
          _ = (2 * R) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) := (Real.mul_rpow zero_le_two hR_pos.le).symm
          _ ≤ (r i) ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) :=
              Real.rpow_le_rpow_of_nonpos hri_pos hri_le_2R hexp_nn.le
    have hbase := hstep_Ξ₂ (r i) (r (i + 1)) hri_ge_R hri_lt_ri1 hri1_le_2R
      (le_of_not_gt hi_Ξ₂.2)
    have hexp_M : 1 + (m₁ : ℝ) * 1 + ((m₂ : ℝ) - 1) * (1 * 1) = (M : ℝ) := by
      dsimp [M]; rw [Nat.cast_add]; ring
    have hR_zero : R ^ ((1 - 1 * 1) * ((n : ℝ) - 1)) = 1 := by
      rw [show (1 - (1 : ℝ) * 1) * ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    rw [hexp_M, Real.rpow_natCast, hR_zero, mul_one, mul_one, Real.rpow_one, Real.rpow_one] at hbase
    calc
      c₁ * (r (i + 1) - r i) ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
          h₁ (1 / R) * h₂ (1 / R) * (J₁ (r i)) ^ (1 + δ)
        = C_step * (r (i + 1) - r i) ^ M * h₁ (1 / R) * h₂ (1 / R) *
            (((2 : ℝ) ^ (-(n : ℝ)) * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ)))) *
              (J₁ (r i)) ^ (1 + δ)) := by dsimp [c₁]; ring
      _ ≤ C_step * (r (i + 1) - r i) ^ M * h₁ (1 / R) * h₂ (1 / R) * J₁ (r i) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hR_δ_le
            (Real.rpow_nonneg hJ₁_ri_pos.le _)).trans hJ₁_δ_le) (by positivity)
      _ ≤ J₁ (r (i + 1)) - J₁ (r i) := hbase
  by_cases hcase1 : l - 1 ∈ Ξ₂ ∧ R / 4 ≤ r l - r (l - 1)
  · obtain ⟨hl_mem, hlen_ge⟩ := hcase1
    have hstep_l := hstep_δ (l - 1) hl_mem
    rw [Nat.sub_add_cancel hl] at hstep_l
    have hΔ_pow : (1 / 4 : ℝ) ^ M * R ^ M ≤ (r l - r (l - 1)) ^ M := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) M
    let K : ℝ := c₁ * ((1 / 4 : ℝ) ^ M * R ^ M) *
      R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)
    have hstep_K : K * (J₁ (r (l - 1))) ^ (δ + 1) ≤ J₁ (2 * R) - J₁ (r (l - 1)) := by
      rw [show δ + 1 = 1 + δ by ring]
      calc
        K * (J₁ (r (l - 1))) ^ (1 + δ)
          ≤ c₁ * (r l - r (l - 1)) ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
              h₁ (1 / R) * h₂ (1 / R) * (J₁ (r (l - 1))) ^ (1 + δ) := by
            dsimp [K]
            refine mul_le_mul_of_nonneg_right ?_
              (Real.rpow_nonneg (ballNonlinIntegral_nonneg hf₂ u₁ _) _)
            refine mul_le_mul_of_nonneg_right ?_ hh₂_pos_val.le
            refine mul_le_mul_of_nonneg_right ?_ hh₁_pos_val.le
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR_pos.le _)
            exact mul_le_mul_of_nonneg_left hΔ_pow hc₁_pos.le
        _ ≤ J₁ (r l) - J₁ (r (l - 1)) := hstep_l
        _ = J₁ (2 * R) - J₁ (r (l - 1)) := by rw [hrl]
    have hbern := dyadic_case1_bern_bound hf₂ hf₂u₁_loc hl hR_pos hr0 hrl hr_strict
      hJ₁_eq_pow hJ₁_last_le hJ₁_R_pos hδ_pos hstep_K
    have htwo_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-δ - 1) := by
      have h1 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = (1 / 4 : ℝ) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num
      exact h2.symm.trans_le h1
    have hδ_pow_le : δ ^ (M + 1) ≤ δ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hδ_pos.le hδ_lt_one.le (by omega : 1 ≤ M + 1)
    calc
      min C_case1 C_case2 * δ ^ (m₁ + m₂ + 1) *
          R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)
        ≤ C_case1 * δ ^ (M + 1) *
            R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hh₁_pos_val.le)
            hh₂_pos_val.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hδ_pos.le _))
            (Real.rpow_nonneg hR_pos.le _)
      _ ≤ (δ * (2 : ℝ) ^ (-δ - 1)) * K := by
          rw [hR_exp]; dsimp [C_case1, K]; rw [pow_succ']
          have hrew : (δ * (2 : ℝ) ^ (-δ - 1)) *
              (c₁ * ((1 / 4 : ℝ) ^ M * R ^ M) * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
                h₁ (1 / R) * h₂ (1 / R)) =
              (c₁ * (1 / 4 : ℝ) ^ M * (2 : ℝ) ^ (-δ - 1)) * δ *
                (R ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ)))) * h₁ (1 / R) * h₂ (1 / R) := by ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hh₁_pos_val.le)
            hh₂_pos_val.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hconst_le : c₁ * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ M) ≤
              c₁ * (1 / 4 : ℝ) ^ M * (2 : ℝ) ^ (-δ - 1) := by
            have hassoc : c₁ * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ M) =
                c₁ * (1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) := by ring
            rw [hassoc]
            exact mul_le_mul_of_nonneg_left htwo_ge (by positivity)
          exact mul_le_mul hconst_le hδ_pow_le (pow_nonneg hδ_pos.le _) (by positivity)
      _ ≤ (J₁ R) ^ (-δ) - (J₁ (2 * R)) ^ (-δ) := hbern
  · obtain ⟨hl2, hsum_low⟩ :=
      dyadic_case2_sum_ge hl hR_pos hr0 hrl (hsum_Ξ₁_lt l r hl hr0 hrl hJ₁_eq_pow) hcase1
    let Ξ₂' : Finset ℕ := Ξ₂.filter (· ≤ l - 2)
    have hM_rpow : (M : ℝ) ≠ 0 := hM_pos.ne'
    let ρ_δ : ℝ := (2 : ℝ) ^ (-δ / (M : ℝ))
    have hρ_δ_lt_one : ρ_δ < 1 := by
      dsimp [ρ_δ]
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ_pos) hM_pos)
    have hsub_range : Ξ₂' ⊆ Finset.range (l - 1) := by
      intro i hi
      have hi_le : i ≤ l - 2 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    have hterm_ge : ∀ i ∈ Ξ₂',
        c₁ ^ (1 / (M : ℝ)) * (r (i + 1) - r i) *
          (R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) ^ (1 / (M : ℝ)) ≤
          ρ_δ ^ i * ((J₁ R) ^ (-δ)) ^ (1 / (M : ℝ)) := by
      intro i hi
      have hi_mem := Finset.mem_filter.mp hi
      have hi_le : i ≤ l - 2 := hi_mem.2
      have hJ₁_ri_pos : 0 < J₁ (r i) := by
        rw [hJ₁_eq_pow i (by omega)]; exact mul_pos (pow_pos zero_lt_two i) hJ₁_R_pos
      have hΔ_nn : 0 ≤ r (i + 1) - r i := sub_nonneg.mpr
        (hr_strict (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (Nat.lt_succ_self i)).le
      have hstep := hstep_δ i hi_mem.1
      have hdiff_eq : J₁ (r (i + 1)) - J₁ (r i) = J₁ (r i) := by
        rw [hJ₁_eq_two i (by omega)]; ring
      have hsplit_J₁ : (J₁ (r i)) ^ (1 + δ) = J₁ (r i) * (J₁ (r i)) ^ δ := by
        rw [Real.rpow_add hJ₁_ri_pos, Real.rpow_one]
      rw [hdiff_eq, hsplit_J₁] at hstep
      have hle_one : c₁ * (r (i + 1) - r i) ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
          h₁ (1 / R) * h₂ (1 / R) * (J₁ (r i)) ^ δ ≤ 1 :=
        le_of_mul_le_mul_right (by linarith) hJ₁_ri_pos
      have hle_neg : c₁ * (r (i + 1) - r i) ^ M *
          (R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) ≤ (J₁ (r i)) ^ (-δ) := by
        rw [Real.rpow_neg hJ₁_ri_pos.le, inv_eq_one_div,
          le_div_iff₀ (Real.rpow_pos_of_pos hJ₁_ri_pos _)]
        linarith [show c₁ * (r (i + 1) - r i) ^ M *
            (R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) * (J₁ (r i)) ^ δ =
            c₁ * (r (i + 1) - r i) ^ M * R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) *
              h₁ (1 / R) * h₂ (1 / R) * (J₁ (r i)) ^ δ by ring]
      have hrpow_M := Real.rpow_le_rpow (by positivity) hle_neg (one_div_nonneg.mpr hM_pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hc₁_pos.le (pow_nonneg hΔ_nn M),
        ← Real.rpow_natCast (r (i + 1) - r i) M, ← Real.rpow_mul hΔ_nn,
        mul_one_div_cancel hM_rpow, Real.rpow_one] at hrpow_M
      have hrhs_eq : ((J₁ (r i)) ^ (-δ)) ^ (1 / (M : ℝ)) =
          ρ_δ ^ i * ((J₁ R) ^ (-δ)) ^ (1 / (M : ℝ)) := by
        rw [hJ₁_eq_pow i (by omega),
          Real.mul_rpow (pow_nonneg zero_le_two i) hJ₁_R_pos.le,
          Real.mul_rpow (Real.rpow_nonneg (pow_nonneg zero_le_two i) _)
            (Real.rpow_nonneg hJ₁_R_pos.le _)]
        congr 1
        dsimp [ρ_δ]
        simpa only [neg_div, mul_one_div] using two_rpow_rpow_nat_mul (-δ) (1 / (M : ℝ)) i
      rwa [hrhs_eq] at hrpow_M
    have hgeom_bound := dyadic_case2_geom_bound hR_pos (Real.rpow_pos_of_pos hJ₁_R_pos _)
      (by positivity) hc₁_pos (Real.rpow_nonneg zero_le_two _) hρ_δ_lt_one hM_pos
      hsub_range hsum_low hterm_ge
    have hR_exp' : R ^ (M : ℝ) * (R ^ (-δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) =
        R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R) := by
      rw [Real.rpow_natCast, hR_exp]; ring
    rw [Real.rpow_natCast, hR_exp', mul_pow, div_pow, ← Real.rpow_natCast (c₁ ^ (1 / (M : ℝ))) M,
      ← Real.rpow_mul hc₁_pos.le, one_div_mul_cancel hM_rpow, Real.rpow_one] at hgeom_bound
    have hJ₁_2R_rpow : (J₁ (2 * R)) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) * (J₁ R) ^ (-δ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two hJ₁_R_pos)
        (two_mul_J₁_le_of_two_le_l hf₂ hf₂u₁_loc hl2 hR_pos hr0 hrl hr_strict hJ₁_eq_pow)
        (neg_nonpos.mpr hδ_pos.le)
      rwa [Real.mul_rpow zero_le_two hJ₁_R_pos.le] at h1
    have hsub1 := one_sub_two_rpow_neg_ge hδ_pos.le hδ_lt_one.le
    have htwo_sub_nn : 0 ≤ 1 - (2 : ℝ) ^ (-δ) :=
      sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hδ_pos.le))
    have hsub2 : (Real.log 2 / 2) * (δ / (M : ℝ)) ≤ 1 - ρ_δ := by
      have h1 := one_sub_two_rpow_neg_ge (div_nonneg hδ_pos.le hM_pos.le)
        ((div_le_one hM_pos).mpr (by linarith))
      dsimp [ρ_δ]; rwa [neg_div]
    have hsub2_pow : ((Real.log 2 / 2) ^ M / (M : ℝ) ^ M) * δ ^ M ≤ (1 - ρ_δ) ^ M := by
      have h1 := pow_le_pow_left₀ (by positivity) hsub2 M
      have heq_lhs : ((Real.log 2 / 2) * (δ / (M : ℝ))) ^ M =
          ((Real.log 2 / 2) ^ M / (M : ℝ) ^ M) * δ ^ M := by
        rw [mul_pow, div_pow]; ring
      rwa [heq_lhs] at h1
    have hρ_sub_nn : 0 ≤ (1 - ρ_δ) ^ M := pow_nonneg (sub_nonneg.mpr hρ_δ_lt_one.le) M
    have hprod_δ : C_case2 * δ ^ (M + 1) ≤
        (1 - (2 : ℝ) ^ (-δ)) * ((1 - ρ_δ) ^ M * (c₁ / (4 : ℝ) ^ M)) := by
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hsub1 hsub2_pow (by positivity) htwo_sub_nn)
        (by positivity : 0 ≤ c₁ / (4 : ℝ) ^ M)
      have heq_l : ((Real.log 2 / 2) * δ) * (((Real.log 2 / 2) ^ M / (M : ℝ) ^ M) * δ ^ M) *
          (c₁ / (4 : ℝ) ^ M) = C_case2 * δ ^ (M + 1) := by
        dsimp [C_case2]; rw [pow_succ', pow_succ']; ring
      have heq_r : ((1 - (2 : ℝ) ^ (-δ)) * (1 - ρ_δ) ^ M) * (c₁ / (4 : ℝ) ^ M) =
          (1 - (2 : ℝ) ^ (-δ)) * ((1 - ρ_δ) ^ M * (c₁ / (4 : ℝ) ^ M)) := by ring
      rwa [heq_l, heq_r] at h2
    have hgoal_eq : min C_case1 C_case2 * δ ^ (m₁ + m₂ + 1) *
        R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R) =
        (min C_case1 C_case2 * δ ^ (M + 1)) *
          (R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) := by
      dsimp [M]; ring
    rw [hgoal_eq]
    dsimp [ρ_δ] at hgeom_bound hρ_sub_nn
    calc
      (min C_case1 C_case2 * δ ^ (M + 1)) *
          (R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R))
        ≤ (C_case2 * δ ^ (M + 1)) *
            (R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hδ_pos.le _))
            (by positivity)
      _ ≤ ((1 - (2 : ℝ) ^ (-δ)) *
            ((1 - (2 : ℝ) ^ (-δ / (M : ℝ))) ^ M * (c₁ / (4 : ℝ) ^ M))) *
            (R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) * h₁ (1 / R) * h₂ (1 / R)) :=
          mul_le_mul_of_nonneg_right hprod_δ (by positivity)
      _ = (1 - (2 : ℝ) ^ (-δ)) *
            ((1 - (2 : ℝ) ^ (-δ / (M : ℝ))) ^ M * (c₁ / (4 : ℝ) ^ M) *
              (R ^ ((m₁ : ℝ) + (m₂ : ℝ) - δ * ((n : ℝ) - (m₂ : ℝ))) *
                h₁ (1 / R) * h₂ (1 / R))) := by ring
      _ ≤ (1 - (2 : ℝ) ^ (-δ)) * (J₁ R) ^ (-δ) :=
          mul_le_mul_of_nonneg_left hgeom_bound htwo_sub_nn
      _ ≤ (J₁ R) ^ (-δ) - (J₁ (2 * R)) ^ (-δ) := by linarith

end Lemmas37And38

end Papers.arxiv_2507_10495

end
