module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.MellinDefs

import Papers.arxiv_2505_09645.AltDigammaDefs
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Discrete Volterra Identity and Digamma Representation

This module formalizes Section 2.2 and Proposition 2.3 of Benoit Cloitre's *On the
Orthorecursive Expansion of Unity*
(`arXiv:2505.09645`), entirely within `namespace Papers.arxiv_2505_09645`:
1. The discrete Volterra identity `A_g(x) = A(x) + 2x ∫_1^x A(t) / (x + t)² dt = (A + A ⋆ k)(x)`
   relating `weightedSumStep orthorecursiveKernel` and `partialSumStep`.
2. The digamma representation `g^*(z) = z(ψ(-z/2) - ψ((1 - z)/2))` for `Re(z) < 0` and the
   vertical-strip asymptotic expansion `g^*(-s) = 1 + 1 / (2s) + O(‖s‖⁻²)`.

## Main declarations

- `Papers.arxiv_2505_09645.weightedSumStep_eq_partialSumStep_add_integral`,
  `weightedSumStep_eq_partialSumStep_add_multConv`: discrete Volterra identity.
- `Papers.arxiv_2505_09645.modifiedMellin_orthorecursiveKernel_eq_orthorecursiveMellin`,
  `orthorecursiveMellin_neg_sub_asymp_isBigO`: digamma representation and vertical-strip
  asymptotics.

## Source correspondence

- Section 2.2:
  `weightedSumStep_eq_partialSumStep_add_integral`,
  `weightedSumStep_eq_partialSumStep_add_multConv`.
- Section 2.3:
  `modifiedMellin_orthorecursiveKernel_eq_orthorecursiveMellin`,
  `orthorecursiveMellin_neg_sub_asymp_isBigO`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. Discrete Volterra identity -/

private theorem add_ofReal_ne_zero_of_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (x : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre; linarith

private theorem intervalIntegrable_ite_div_add_sq (c : ℂ) {x : ℝ} (hx : 1 ≤ x) {n : ℕ}
    (hn1 : 1 ≤ n) (hnx : n ≤ ⌊x⌋₊) :
    IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) ≤ t then c / ((x : ℂ) + (t : ℂ)) ^ 2 else 0)
      volume 1 x ∧
    ∫ t in (1 : ℝ)..x, (if (n : ℝ) ≤ t then c / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) =
      c * (1 / ((x : ℂ) + (n : ℂ)) - 1 / (2 * (x : ℂ))) := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnxR : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hnx
  have hae1 : (fun t : ℝ ↦ if (n : ℝ) ≤ t then c / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) =ᶠ[
      ae (volume.restrict (Set.uIoc 1 (n : ℝ)))] fun _ ↦ (0 : ℂ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le h1n]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (n : ℝ))] with t hne ht
    simp [not_le.mpr (lt_of_le_of_ne ht.2 hne)]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ if (n : ℝ) ≤ t then c / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) volume 1 n :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr_ae hae1.symm
  have hcont2 : ContinuousOn (fun t : ℝ ↦ c / ((x : ℂ) + (t : ℂ)) ^ 2) (Set.Icc (n : ℝ) x) :=
    continuousOn_const.div ((continuousOn_const.add Complex.continuous_ofReal.continuousOn).pow 2)
      fun t ht ↦ pow_ne_zero 2 (add_ofReal_ne_zero_of_pos (by linarith) (by linarith [ht.1]))
  have hae2 : (fun t : ℝ ↦ if (n : ℝ) ≤ t then c / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) =ᶠ[
      ae (volume.restrict (Set.uIoc (n : ℝ) x))] fun t : ℝ ↦ c / ((x : ℂ) + (t : ℂ)) ^ 2 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hnxR]
    exact Filter.Eventually.of_forall fun t ht ↦ by simp [ht.1.le]
  have hint2 := (hcont2.intervalIntegrable_of_Icc hnxR).congr_ae hae2.symm
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae1),
    intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae2)]
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (n : ℝ) x) :
      HasDerivAt (fun s : ℝ ↦ -c / ((x : ℂ) + (s : ℂ))) (c / ((x : ℂ) + (t : ℂ)) ^ 2) t := by
    rw [Set.uIcc_of_le hnxR] at ht
    have hne : (x : ℂ) + (t : ℂ) ≠ 0 :=
      add_ofReal_ne_zero_of_pos (by linarith) (by linarith [ht.1])
    have h0 : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_add (x : ℂ)).comp_ofReal
    have h1 := ((h0.inv hne).neg).const_mul c
    simpa [div_eq_mul_inv, mul_neg, neg_mul] using h1.congr_deriv
      (show c * -(-1 / ((x : ℂ) + (t : ℂ)) ^ 2) = c / ((x : ℂ) + (t : ℂ)) ^ 2 by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont2.intervalIntegrable_of_Icc hnxR),
    show (x : ℂ) + (x : ℂ) = 2 * (x : ℂ) by ring]
  push_cast; ring

/-- Discrete Volterra identity: for `a : ℕ → ℂ`
and `x ≥ 1`, `A_g(x) = A(x) + 2x ∫_1^x A(t) / (x + t)² dt`. -/
theorem weightedSumStep_eq_partialSumStep_add_integral (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    weightedSumStep orthorecursiveKernel a x =
      partialSumStep a x +
        2 * (x : ℂ) * ∫ t in (1 : ℝ)..x, partialSumStep a t / ((x : ℂ) + t) ^ 2 := by
  have hint_eq :
      ∫ t in (1 : ℝ)..x, partialSumStep a t / ((x : ℂ) + (t : ℂ)) ^ 2 =
        ∫ t in (1 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (1 : ℝ)) (b := x) hx]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [partialSumStep_eq_sum_ite a ht.2, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  have hsum_int :
      (∫ t in (1 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∫ t in (1 : ℝ)..x, if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0 := by
    suffices hgen : ∀ s : Finset ℕ,
        (∀ n ∈ s, IntervalIntegrable
          (fun t : ℝ ↦ if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) volume 1 x) →
        (∫ t in (1 : ℝ)..x, ∑ n ∈ s,
          if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) =
        ∑ n ∈ s, ∫ t in (1 : ℝ)..x, if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0 from
      hgen _ fun n hn ↦ by
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
        exact (intervalIntegrable_ite_div_add_sq (a n) hx hn1 hnx).1
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k s hk ih =>
      intro hmem
      simp_rw [Finset.sum_insert hk]
      have hint_s : IntervalIntegrable
          (fun t : ℝ ↦ ∑ n ∈ s, if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0)
          volume 1 x := by
        have h1 := IntervalIntegrable.sum s fun n hn ↦ hmem n (Finset.mem_insert_of_mem hn)
        have hfn : (∑ i ∈ s, fun t : ℝ ↦ if (i : ℝ) ≤ t then a i / ((x : ℂ) + (t : ℂ)) ^ 2 else 0) =
            fun t : ℝ ↦ ∑ n ∈ s, if (n : ℝ) ≤ t then a n / ((x : ℂ) + (t : ℂ)) ^ 2 else 0 :=
          funext fun t ↦ Finset.sum_apply t s _
        rwa [hfn] at h1
      rw [intervalIntegral.integral_add (hmem k (Finset.mem_insert_self k s)) hint_s,
        ih fun n hn ↦ hmem n (Finset.mem_insert_of_mem hn)]
  rw [hint_eq, hsum_int, Finset.mul_sum, weightedSumStep_of_one_le hx, partialSumStep_of_one_le hx,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  rw [(intervalIntegrable_ite_div_add_sq (a n) hx hn1 hnx).2, orthorecursiveKernel_apply]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hxn : (x : ℂ) + (n : ℂ) ≠ 0 := add_ofReal_ne_zero_of_pos (by linarith) (by positivity)
  have h1nx : (1 : ℂ) + (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := by
    push_cast; intro h
    have hmul := congrArg (· * (x : ℂ)) h
    simp only [add_mul, one_mul, div_mul_cancel₀ _ hx0, zero_mul] at hmul; exact hxn hmul
  push_cast; field_simp [hx0, hxn, h1nx]; ring

/-- Multiplicative Volterra convolution form `A_g(x) = A(x) + (A ⋆ k)(x)` (`x ≥ 1`) of the discrete
Volterra identity. -/
theorem weightedSumStep_eq_partialSumStep_add_multConv (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    weightedSumStep orthorecursiveKernel a x =
      partialSumStep a x + multConv (partialSumStep a) volterraKernel x := by
  rw [weightedSumStep_eq_partialSumStep_add_integral a hx, multConv_of_one_le hx]
  congr 1
  have hx0 : x ≠ 0 := by linarith
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  let g : ℝ → ℂ := fun t ↦ partialSumStep a t / ((x : ℂ) + (t : ℂ)) ^ 2
  have hsub1 : (∫ u in (x⁻¹)..(1 : ℝ), (x : ℂ) * g (x * u)) = ∫ t in (1 : ℝ)..x, g t := by
    have hmul := intervalIntegral.integral_comp_mul_left g (a := x⁻¹) (b := 1) hx0
    rw [mul_inv_cancel₀ hx0, mul_one] at hmul
    rw [intervalIntegral.integral_const_mul, hmul, Complex.real_smul, Complex.ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ hxc, one_mul]
  have hsub2 : (∫ y in (1 : ℝ)..x, (y ^ 2)⁻¹ • ((x : ℂ) * g (x * y⁻¹))) =
      ∫ u in (x⁻¹)..(1 : ℝ), (x : ℂ) * g (x * u) := by
    rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (inv_le_one_of_one_le₀ hx), ← integral_Icc_eq_integral_Ioc]
    have himg : Inv.inv '' Set.Icc (1 : ℝ) x = Set.Icc x⁻¹ 1 :=
      Set.Subset.antisymm
        (fun _ ⟨_, hy, he⟩ ↦ he ▸ ⟨inv_anti₀ (by linarith [hy.1]) hy.2, inv_le_one_of_one_le₀ hy.1⟩)
        (fun u hu ↦ by
          have hu0 : 0 < u := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hu.1
          exact ⟨u⁻¹, ⟨(one_le_inv₀ hu0).mpr hu.2, (inv_le_comm₀ (by linarith) hu0).mp hu.1⟩,
            inv_inv u⟩)
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun y hy ↦ (hasDerivAt_inv (by linarith [hy.1] : y ≠ 0)).hasDerivWithinAt)
      inv_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rw [abs_neg, abs_inv, abs_of_pos (sq_pos_of_ne_zero (by linarith [hy.1] : y ≠ 0))]
  rw [← hsub1, ← hsub2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (a := (1 : ℝ)) (b := x) hx]
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
  have h1y : (1 : ℂ) + (y : ℂ) ≠ 0 := add_ofReal_ne_zero_of_pos zero_lt_one (by linarith [hy.1])
  rw [volterraKernel_of_one_le_eq_div hy.1.le]; dsimp only [g]
  rw [Complex.real_smul, div_eq_mul_inv]; push_cast
  have hden : (x : ℂ) + (x : ℂ) * (y : ℂ)⁻¹ = (x : ℂ) * (1 + (y : ℂ)) * (y : ℂ)⁻¹ := by
    field_simp [hyc]; ring
  rw [hden]; field_simp [hxc, hyc, h1y]

/-! ### 2. Digamma representation and vertical-strip asymptotics -/

private theorem integrableOn_Ioo_rpow_of_pos {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)) |>.mono_set Set.Ioo_subset_Ioc_self

private theorem integral_Ioo_cpow_sub_one {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (w - 1) = 1 / w := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simpa [sub_add_cancel, hw0] using
    integral_cpow (a := (0 : ℝ)) (b := (1 : ℝ)) (r := w - 1) (Or.inl (by simpa using hw))

private theorem integral_Ioo_rpow_sub_one {α : ℝ} (hα : 0 < α) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (α - 1) = 1 / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simpa [sub_add_cancel, hα.ne'] using
    integral_rpow (a := (0 : ℝ)) (b := (1 : ℝ)) (r := α - 1) (Or.inl (by linarith))

/-- Digamma representation: for `Re(z) < 0`, the
modified Mellin transform of `g(t) = 2 / (1 + t)` agrees with the meromorphic normal-form
continuation `g^*(z) = z(ψ(-z/2) - ψ((1 - z)/2))`. -/
theorem modifiedMellin_orthorecursiveKernel_eq_orthorecursiveMellin {z : ℂ} (hz : z.re < 0) :
    modifiedMellin orthorecursiveKernel z = orthorecursiveMellin z := by
  have hz_nat : ∀ n : ℕ, z ≠ (n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  let f : ℕ → ℝ → ℂ := fun k t ↦ 2 * (1 - (t : ℂ)) * (t : ℂ) ^ (2 * (k : ℂ) - z - 1)
  have hmeas (k : ℕ) : AEStronglyMeasurable (f k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((continuousOn_const.mul (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)).mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr (Set.mem_Ioo.mp ht).1)).aestronglyMeasurable
      measurableSet_Ioo
  have hlint_k (k : ℕ) : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖ₑ) ≤
      ENNReal.ofReal (2 / ((2 * (k : ℝ) - z.re) * (2 * (k : ℝ) + 1 - z.re))) := by
    let α : ℝ := 2 * (k : ℝ) - z.re
    have hα : 0 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hα1 : 0 < α + 1 := by linarith
    have hnorm_eq : Set.EqOn (fun t : ℝ ↦ ‖f k t‖) (fun t : ℝ ↦ 2 * (t ^ (α - 1) - t ^ α))
        (Set.Ioo (0 : ℝ) 1) := by
      intro t ht; dsimp only [f]
      rw [norm_mul, norm_mul, Complex.norm_ofNat,
        show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      have hre : (2 * (k : ℂ) - z - 1).re = α - 1 := by dsimp [α]; simp
      rw [hre, show t ^ α = t * t ^ (α - 1) by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add ht.1, Real.rpow_one]]; ring
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ α) (Set.Ioo (0 : ℝ) 1) := by
      simpa [add_sub_cancel_right] using integrableOn_Ioo_rpow_of_pos hα1
    have hint : IntegrableOn (fun t : ℝ ↦ ‖f k t‖) (Set.Ioo (0 : ℝ) 1) :=
      (((integrableOn_Ioo_rpow_of_pos hα).sub hint2).const_mul 2).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hnorm_eq ht).symm)
    simp_rw [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
      setIntegral_congr_fun measurableSet_Ioo hnorm_eq, integral_const_mul,
      integral_sub (integrableOn_Ioo_rpow_of_pos hα) hint2, integral_Ioo_rpow_sub_one hα,
      show (fun t : ℝ ↦ t ^ α) = fun t : ℝ ↦ t ^ ((α + 1) - 1) by ext t; ring_nf,
      integral_Ioo_rpow_sub_one hα1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hval : 2 * (1 / α - 1 / (α + 1)) = 2 / (α * (α + 1)) := by
      field_simp [hα.ne', hα1.ne']; ring
    rw [hval]; dsimp [α]; exact le_of_eq (by ring)
  have hsum_bound : (∑' k : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 / (-z.re))) ?_
    calc (∑' k : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖f k t‖ₑ)
        ≤ ∑' k : ℕ, ENNReal.ofReal (2 / ((k : ℝ) - z.re) - 2 / ((k : ℝ) + 1 - z.re)) := by
          refine tsum_le_tsum fun k ↦ (hlint_k k).trans (ENNReal.ofReal_le_ofReal ?_)
          have hk0 : 0 < (k : ℝ) - z.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hk1 : 0 < (k : ℝ) + 1 - z.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
          rw [show 2 / ((k : ℝ) - z.re) - 2 / ((k : ℝ) + 1 - z.re) =
              2 / (((k : ℝ) - z.re) * ((k : ℝ) + 1 - z.re)) by field_simp [hk0.ne', hk1.ne']; ring]
          gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = ENNReal.ofReal (2 / (-z.re)) := by
          have hnn (k : ℕ) : 0 ≤ 2 / ((k : ℝ) - z.re) - 2 / ((k : ℝ) + 1 - z.re) := by
            have hk0 : 0 < (k : ℝ) - z.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
            rw [sub_nonneg]; gcongr; linarith
          have htel : HasSum (fun k : ℕ ↦ 2 / ((k : ℝ) - z.re) - 2 / ((k : ℝ) + 1 - z.re))
              (2 / (-z.re)) := by
            rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
            have hpart (N : ℕ) : (∑ k ∈ Finset.range N,
                (2 / ((k : ℝ) - z.re) - 2 / ((k : ℝ) + 1 - z.re))) =
                2 / (-z.re) - 2 / ((N : ℝ) - z.re) := by
              induction N with
              | zero => simp
              | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
            simp_rw [hpart]
            have hden_top : Tendsto (fun N : ℕ ↦ (N : ℝ) - z.re) atTop atTop :=
              (tendsto_atTop_add_const_right atTop (-z.re) tendsto_natCast_atTop_atTop).congr
                fun n : ℕ ↦ (sub_eq_add_neg (n : ℝ) z.re).symm
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden_top)
          rw [← ENNReal.ofReal_tsum_of_nonneg hnn htel.summable, htel.tsum_eq]
  have hcongr : Set.EqOn (fun t : ℝ ↦ orthorecursiveKernel t * (t : ℂ) ^ (-z - 1))
      (fun t : ℝ ↦ ∑' k : ℕ, f k t) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht; dsimp only
    have hnorm : ‖(t : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le, sq]; nlinarith [ht.1, ht.2]
    have hmul := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (2 * (1 - (t : ℂ)))
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := add_ofReal_ne_zero_of_pos zero_lt_one ht.1
    have h1mt : (1 : ℂ) - (t : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [ht.2]
    have heq : 2 * (1 - (t : ℂ)) * (1 - (t : ℂ) ^ 2)⁻¹ = orthorecursiveKernel t := by
      rw [orthorecursiveKernel_apply, show 1 - (t : ℂ) ^ 2 = (1 - (t : ℂ)) * (1 + (t : ℂ)) by ring]
      field_simp [h1t, h1mt]
    rw [heq] at hmul
    rw [← (hmul.congr_fun fun k ↦ by rw [← pow_mul]).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_; dsimp only [f]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hpow : (t : ℂ) ^ (2 * k) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (2 * (k : ℂ) - z - 1) := by
      rw [← Complex.cpow_natCast (t : ℂ) (2 * k), ← Complex.cpow_add _ _ htc]; push_cast; ring_nf
    linear_combination 2 * (1 - (t : ℂ)) * hpow
  have hterm_int (k : ℕ) : ∫ t in Set.Ioo (0 : ℝ) 1, f k t =
      -2 * (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1)) := by
    have hw0 : 0 < (2 * (k : ℂ) - z).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hw1 : 0 < (2 * (k : ℂ) + 1 - z).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint_a : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * (k : ℂ) - z - 1)) (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_cpow' (by simpa using hw0))).mono_set
        Set.Ioo_subset_Ioc_self
    have hint_b :
        IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * (k : ℂ) + 1 - z - 1)) (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_cpow' (by simpa using hw1))).mono_set
        Set.Ioo_subset_Ioc_self
    have hsplit : Set.EqOn (f k) (fun t : ℝ ↦ 2 * ((t : ℂ) ^ (2 * (k : ℂ) - z - 1) -
        (t : ℂ) ^ (2 * (k : ℂ) + 1 - z - 1))) (Set.Ioo (0 : ℝ) 1) := by
      intro t ht; dsimp only [f]
      have hpow : (t : ℂ) * (t : ℂ) ^ (2 * (k : ℂ) - z - 1) =
          (t : ℂ) ^ (2 * (k : ℂ) + 1 - z - 1) := by
        conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]; congr 1; ring
      linear_combination -2 * hpow
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_const_mul,
      integral_sub hint_a hint_b, integral_Ioo_cpow_sub_one hw0, integral_Ioo_cpow_sub_one hw1]
    have hne0 : z - 2 * (k : ℂ) ≠ 0 := fun h ↦ hz_nat (2 * k) (by push_cast; linear_combination h)
    have hne1 : z - 2 * (k : ℂ) - 1 ≠ 0 :=
      fun h ↦ hz_nat (2 * k + 1) (by push_cast; linear_combination h)
    have hne0' : 2 * (k : ℂ) - z ≠ 0 := fun h ↦ hne0 (by linear_combination -h)
    have hne1' : 2 * (k : ℂ) + 1 - z ≠ 0 := fun h ↦ hne1 (by linear_combination -h)
    field_simp [hne0, hne1, hne0', hne1']; ring
  rw [modifiedMellin_def, setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.integral_tsum hmeas hsum_bound]
  simp_rw [hterm_int]
  rw [tsum_mul_left, ← altDigammaSeries_of_forall_ne_nat hz_nat,
    orthorecursiveMellin_eq_two_mul_altDigammaSeries hz_nat]; ring

/-- Vertical-strip asymptotic expansion: on any
fixed vertical strip `σ₁ ≤ Re(s) ≤ σ₂`, `g^*(-s) = 1 + 1 / (2s) + O(‖s‖⁻²)` as `|s| → ∞`. -/
theorem orthorecursiveMellin_neg_sub_asymp_isBigO (σ₁ σ₂ : ℝ) :
    (fun s : ℂ ↦ orthorecursiveMellin (-s) - (1 + 1 / (2 * s)))
      =O[Filter.cocompact ℂ ⊓ Filter.principal {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂}]
        (fun s : ℂ ↦ ‖s‖ ^ (-2 : ℝ)) := by
  let M : ℝ := max |σ₁| |σ₂|
  have hsum2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
    ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr fun k ↦ by simp
  let C : ℝ := 16 * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (2 * M + 4)] with
    s hs_norm hs_strip
  have hre_abs : |s.re| ≤ M := abs_le.mpr
    ⟨by linarith [(abs_le.mp (le_max_left |σ₁| |σ₂|)).1, hs_strip.1],
      by linarith [(abs_le.mp (le_max_right |σ₁| |σ₂|)).2, hs_strip.2]⟩
  have him_gt : M + 4 < |s.im| := by
    have := (Complex.norm_le_abs_re_add_abs_im s).trans_lt' hs_norm; linarith
  have him_half : ‖s‖ / 2 ≤ |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s; linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_norm; linarith [abs_nonneg s.re]
  have him_ne : s.im ≠ 0 := fun h ↦ by simp [h] at him_gt; linarith [abs_nonneg s.re]
  have hs_ne (n : ℕ) : s + (n : ℂ) ≠ 0 := fun h ↦ by
    have hi : s.im = 0 := by simpa using congrArg Complex.im h
    exact him_ne hi
  have hshift_half (k j : ℕ) : ‖s‖ / 2 ≤ ‖s + 2 * (k : ℂ) + (j : ℂ)‖ := by
    refine him_half.trans ?_
    have : (s + 2 * (k : ℂ) + (j : ℂ)).im = s.im := by simp
    rw [← this]; exact Complex.abs_im_le_norm _
  have hshift_nat (k j : ℕ) : (k : ℝ) + 1 ≤ ‖s + 2 * (k : ℂ) + (j : ℂ)‖ := by
    rcases le_or_gt (k : ℝ) (M + 1) with _ | _
    · refine (by linarith : (k : ℝ) + 1 ≤ |s.im|).trans ?_
      have : (s + 2 * (k : ℂ) + (j : ℂ)).im = s.im := by simp
      rw [← this]; exact Complex.abs_im_le_norm _
    · have hre : (k : ℝ) + 1 ≤ (s + 2 * (k : ℂ) + (j : ℂ)).re := by
        simp; linarith [(abs_le.mp hre_abs).1, Nat.cast_nonneg (α := ℝ) j]
      exact hre.trans (Complex.re_le_norm _)
  have hp1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h ↦ by
    have hi : s.im / 2 = 0 := by simpa using congrArg Complex.im h
    exact him_ne (by linarith)
  have hp2 : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := fun m h ↦ by
    have hi : s.im / 2 = 0 := by simpa using congrArg Complex.im h
    exact him_ne (by linarith)
  have hterm_g (k : ℕ) : (1 / ((k : ℂ) + 1) - 1 / ((s + 1) / 2 + (k : ℂ))) -
      (1 / ((k : ℂ) + 1) - 1 / (s / 2 + (k : ℂ))) =
        2 * (1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 1)) := by
    have hw0 : s + 2 * (k : ℂ) ≠ 0 := by simpa [Nat.cast_mul] using hs_ne (2 * k)
    have hw1 : s + 2 * (k : ℂ) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hs_ne (2 * k + 1)
    have h1 : (s + 1) / 2 + (k : ℂ) ≠ 0 := fun h ↦ hw1 (by linear_combination 2 * h)
    have h2 : s / 2 + (k : ℂ) ≠ 0 := fun h ↦ hw0 (by linear_combination 2 * h)
    field_simp [hw0, hw1, h1, h2]; ring
  let g_tel : ℕ → ℂ := fun k ↦ (1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 2)) +
    (1 / (2 * (s + 2 * (k : ℂ)) ^ 2) - 1 / (2 * (s + 2 * (k : ℂ) + 2) ^ 2))
  have hlow (k : ℕ) : (k : ℝ) + 1 ≤ ‖s + 2 * (k : ℂ)‖ := by
    simpa using hshift_nat k 0
  have hlow2 (k : ℕ) : (k : ℝ) + 1 ≤ ‖s + 2 * (k : ℂ) + 2‖ := by
    simpa using hshift_nat k 2
  have hsum_tel : Summable g_tel := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (3 : ℝ) / ((k : ℝ) + 1) ^ 2)
      (hsum2.mul_left 3 |>.congr fun _ ↦ by ring) fun k ↦ ?_
    have hw0 : s + 2 * (k : ℂ) ≠ 0 := by simpa [Nat.cast_mul] using hs_ne (2 * k)
    have hw2 : s + 2 * (k : ℂ) + 2 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hs_ne (2 * k + 2)
    have hid1 : 1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 2) =
        2 / ((s + 2 * (k : ℂ)) * (s + 2 * (k : ℂ) + 2)) := by field_simp [hw0, hw2]; ring
    have h0 := hlow k; have h2 := hlow2 k; have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    dsimp only [g_tel]; refine (norm_add_le _ _).trans ?_
    rw [hid1, norm_div, Complex.norm_ofNat, norm_mul]
    have hb1 : 2 / (‖s + 2 * (k : ℂ)‖ * ‖s + 2 * (k : ℂ) + 2‖) ≤ 2 / ((k : ℝ) + 1) ^ 2 := by
      calc 2 / (‖s + 2 * (k : ℂ)‖ * ‖s + 2 * (k : ℂ) + 2‖)
          ≤ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by gcongr
        _ = 2 / ((k : ℝ) + 1) ^ 2 := by ring
    have hb2 : ‖1 / (2 * (s + 2 * (k : ℂ)) ^ 2) - 1 / (2 * (s + 2 * (k : ℂ) + 2) ^ 2)‖ ≤
        1 / ((k : ℝ) + 1) ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [one_div, norm_inv, norm_mul, Complex.norm_two, norm_pow]
      calc (2 * ‖s + 2 * (k : ℂ)‖ ^ 2)⁻¹ + (2 * ‖s + 2 * (k : ℂ) + 2‖ ^ 2)⁻¹
          ≤ (2 * ((k : ℝ) + 1) ^ 2)⁻¹ + (2 * ((k : ℝ) + 1) ^ 2)⁻¹ := by gcongr
        _ = (((k : ℝ) + 1) ^ 2)⁻¹ := by field_simp [hk_pos.ne']; ring
    calc 2 / (‖s + 2 * (k : ℂ)‖ * ‖s + 2 * (k : ℂ) + 2‖) +
          ‖1 / (2 * (s + 2 * (k : ℂ)) ^ 2) - 1 / (2 * (s + 2 * (k : ℂ) + 2) ^ 2)‖
        ≤ 2 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1) ^ 2 := add_le_add hb1 hb2
      _ = 3 / ((k : ℝ) + 1) ^ 2 := by ring
  have htel_sum : ∑' k : ℕ, g_tel k = 1 / s + 1 / (2 * s ^ 2) := by
    refine HasSum.tsum_eq (hsum_tel.hasSum_iff_tendsto_nat.mpr ?_)
    have hpart (N : ℕ) : (∑ k ∈ Finset.range N, g_tel k) =
        1 / s + 1 / (2 * s ^ 2) - (1 / (s + 2 * (N : ℂ)) + 1 / (2 * (s + 2 * (N : ℂ)) ^ 2)) := by
      induction N with
      | zero => simp
      | succ N ih => dsimp only [g_tel]; rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    have ht1 : Tendsto (fun N : ℕ ↦ 1 / (s + 2 * (N : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [one_div, norm_inv]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono hlow
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    have ht2 : Tendsto (fun N : ℕ ↦ 1 / (2 * (s + 2 * (N : ℂ)) ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [one_div, norm_inv, norm_mul, Complex.norm_two, norm_pow]
      exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_atTop_mono hlow
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))))
    simpa using tendsto_const_nhds.sub (ht1.add ht2)
  have hsum_g := ((Complex.summable_gaussSeries ((s + 1) / 2)).sub
    (Complex.summable_gaussSeries (s / 2))).congr hterm_g
  rw [orthorecursiveMellin_eq_digamma (neg_ne_zero.mpr hs0) fun n h ↦
      hs_ne (n + 1) (by push_cast; linear_combination -h),
    show -(-s) / 2 = s / 2 by ring, show (1 - -s) / 2 = (s + 1) / 2 by ring,
    show (-s) * (digamma (s / 2) - digamma ((s + 1) / 2)) - (1 + 1 / (2 * s)) =
      s * ((digamma ((s + 1) / 2) - digamma (s / 2)) - (1 / s + 1 / (2 * s ^ 2))) by
      field_simp [hs0]; ring,
    Complex.digamma_eq_gaussSeries hp2, Complex.digamma_eq_gaussSeries hp1,
    show (-Real.eulerMascheroniConstant +
        ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((s + 1) / 2 + (k : ℂ)))) -
      (-Real.eulerMascheroniConstant + ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (s / 2 + (k : ℂ)))) =
      (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((s + 1) / 2 + (k : ℂ)))) -
        ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (s / 2 + (k : ℂ))) by ring,
    ← (Complex.summable_gaussSeries ((s + 1) / 2)).tsum_sub (Complex.summable_gaussSeries (s / 2)),
    tsum_congr hterm_g, ← htel_sum, ← hsum_g.tsum_sub hsum_tel, norm_mul]
  have hterm_bd (k : ℕ) :
      ‖2 * (1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 1)) - g_tel k‖ ≤
        (16 / ‖s‖ ^ 3) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    dsimp only [g_tel]
    have hw0 : s + 2 * (k : ℂ) ≠ 0 := by simpa [Nat.cast_mul] using hs_ne (2 * k)
    have hw1 : s + 2 * (k : ℂ) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hs_ne (2 * k + 1)
    have hw2 : s + 2 * (k : ℂ) + 2 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hs_ne (2 * k + 2)
    have halg : 2 * (1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 1)) -
        ((1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 2)) +
          (1 / (2 * (s + 2 * (k : ℂ)) ^ 2) - 1 / (2 * (s + 2 * (k : ℂ) + 2) ^ 2))) =
        -2 / ((s + 2 * (k : ℂ)) ^ 2 * (s + 2 * (k : ℂ) + 1) * (s + 2 * (k : ℂ) + 2) ^ 2) := by
      field_simp [hw0, hw1, hw2]; ring
    rw [halg, norm_div, norm_neg, Complex.norm_ofNat, norm_mul, norm_mul, norm_pow, norm_pow]
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have h0 := hshift_half k 0; have h1 := hshift_half k 1; have h2 := hshift_half k 2
    have h0n := hlow k; have h2n := hlow2 k
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    have ha : (‖s‖ / 2) * ((k : ℝ) + 1) ≤ ‖s + 2 * (k : ℂ)‖ ^ 2 := by nlinarith
    have hb : (‖s‖ / 2) * ((k : ℝ) + 1) ≤ ‖s + 2 * (k : ℂ) + 2‖ ^ 2 := by nlinarith
    have hden : (‖s‖ / 2) ^ 3 * ((k : ℝ) + 1) ^ 2 ≤
        ‖s + 2 * (k : ℂ)‖ ^ 2 * ‖s + 2 * (k : ℂ) + 1‖ * ‖s + 2 * (k : ℂ) + 2‖ ^ 2 := by
      calc (‖s‖ / 2) ^ 3 * ((k : ℝ) + 1) ^ 2
          = ((‖s‖ / 2) * ((k : ℝ) + 1)) * (‖s‖ / 2) * ((‖s‖ / 2) * ((k : ℝ) + 1)) := by ring
        _ ≤ ‖s + 2 * (k : ℂ)‖ ^ 2 * ‖s + 2 * (k : ℂ) + 1‖ * ‖s + 2 * (k : ℂ) + 2‖ ^ 2 := by
            gcongr
    rw [show (16 / ‖s‖ ^ 3) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) =
        2 / ((‖s‖ / 2) ^ 3 * ((k : ℝ) + 1) ^ 2) by field_simp [hs_pos.ne', hk_pos.ne']; ring]
    gcongr
  have hsum_term := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (hsum2.mul_left _)
  have htsum_bd : ‖∑' k : ℕ, (2 * (1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 1)) - g_tel k)‖ ≤
      C / ‖s‖ ^ 3 :=
    (norm_tsum_le_tsum_norm hsum_term).trans
      ((hsum_term.tsum_le_tsum hterm_bd (hsum2.mul_left _)).trans_eq (by
        rw [tsum_mul_left]; dsimp only [C]; ring))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _),
    Real.rpow_neg (norm_nonneg s), Real.rpow_two, ← div_eq_mul_inv]
  have hsn : ‖s‖ ≠ 0 := (norm_pos_iff.mpr hs0).ne'
  calc ‖s‖ * ‖∑' k : ℕ, (2 * (1 / (s + 2 * (k : ℂ)) - 1 / (s + 2 * (k : ℂ) + 1)) - g_tel k)‖
      ≤ ‖s‖ * (C / ‖s‖ ^ 3) := by gcongr
    _ = C / ‖s‖ ^ 2 := by field_simp [hsn]


end Papers.arxiv_2505_09645
