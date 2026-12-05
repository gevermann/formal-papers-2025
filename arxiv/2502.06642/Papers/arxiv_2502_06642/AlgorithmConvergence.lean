module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Simeon Reich, Rafał
   Zalas, "Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond
   Two", arXiv:2502.06642, https://arxiv.org/abs/2502.06642v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06642.RegularityMain

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Extrapolated Product-of-Cutters Algorithms

This module formalizes Section 4 of Cegielski, Reich, and Zalas:

1. The extrapolated product iteration `relaxedProdSeq`:
   `x (k + 1) = x k + (α k / ν) • (U (T (x k)) - x k)`, where `α k ∈ [ε, 2 - ε]`, and its
   reformulated step sequence `refProdSeq` using `ᾱ k ∈ [ε̄, 1 + ρ - ε̄]` with
   `ρ = (2 - ν) / ν`.
2. **Theorem `thm:main2`**: Fejér monotonicity w.r.t. `Fix(T) ∩ Fix(U)`, asymptotic vanishing of
   `‖U(T(x^k)) - x^k‖`, and weak, norm, and Q-linear convergence at rate
   `√(1 - (ε δ / (2 ν)) ^ 2)`.
3. **Remark `rem:refForXk`**: exact formula `-1 < ρ` and equivalence of the normalized and
   unnormalized relaxation parameter ranges.
4. **Corollary `cor:main4` and Remark `rem:GRDM`**: weak, norm, and Q-linear convergence for the
   relaxed alternating-projection method and generalized Douglas–Rachford iteration, plus
   counterexamples at the boundary cases `λ = μ = 1` and `λ = μ = 2`.

## Main declarations

- `relaxedProdSeq`, `relaxedProdSeq_def`, `relaxedProdSeq_zero`, `relaxedProdSeq_succ`
- `refProdSeq`, `refProdSeq_def`, `refProdSeq_zero`, `refProdSeq_succ`
- `relaxExcessParam`, `relaxExcessParam_def`, `relaxExcessParam_apply`
- `relaxedProdSeq_fejerMonotone`, `relaxedProdSeq_mem_closedBall`,
  `relaxedProdSeq_tendsto_residual_zero`
- `thm_main2_i`, `thm_main2_ii`, `thm_main2_iii_of_comp`, `thm_main2_iii_uncond`, `thm_main2_iii`,
  `thm_main2_iii_of_two_le_max`, `thm_main2_iii_rate_pos`, `thm_main2_iii_counterexample`
- `rem_refForXk_rho`, `rem_refForXk_equiv`
- `cor_main4_i`, `cor_main4_ii`, `cor_main4_iii_uncond`, `cor_main4_iii`,
  `cor_main4_iii_of_two_le_max`, `cor_main4_iii_counterexample`
- `rem_GRDM_a`, `rem_GRDM_b_counterexample`

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`), Section 4:
- `\label{thm:main2:xk}`: `relaxedProdSeq`, `relaxedProdSeq_fejerMonotone`,
  `relaxedProdSeq_mem_closedBall`, `relaxedProdSeq_tendsto_residual_zero`
- `\label{thm:main2}`: `thm_main2_i`, `thm_main2_ii`, `thm_main2_iii_uncond`, `thm_main2_iii`,
  `thm_main2_iii_of_two_le_max`, `thm_main2_iii_rate_pos`, `thm_main2_iii_counterexample`,
  `thm_main2_iii_radicand_counterexample`
- `\label{rem:refForXk}`: `relaxExcessParam`, `refProdSeq`, `rem_refForXk_rho`,
  `rem_refForXk_equiv`
- `\label{cor:main4}`: `cor_main4_i`, `cor_main4_ii`, `cor_main4_iii_uncond`, `cor_main4_iii`,
  `cor_main4_iii_of_two_le_max`, `cor_main4_iii_counterexample`
- `\label{rem:GRDM}`: `rem_GRDM_a`, `rem_GRDM_b_counterexample`

## Formalization Notes

- In `\label{thm:main2}`(iii) and `\label{cor:main4}`(iii), when `λ = μ ∈ (0, 2)`, the stated
  modulus `δ` vanishes (`α = 0`), making the Q-linear rate formula `√(1 - (ε δ / (2 ν))^2)` equal
  to `1` (`thm_main2_iii_counterexample`, `cor_main4_iii_counterexample` on `ℝ²`). Adding `λ ≠ μ`
  (or `2 ≤ max λ μ`) restores `0 < δ`, while `thmMainDeltaStar` yields strict `< 1` contraction
  unconditionally.
- In `\label{thm:main2}`(iii) and `\label{cor:main4}`(iii), the proof step asserting
  `ε δ / (2 ν) < 1` fails when `closedBall z ‖x₀ - z‖ ⊆ Fix(T) ∩ Fix(U)`, where arbitrarily small
  `κ > 0` makes `1 - (ε δ / (2 ν)) ^ 2 < 0` (`thm_main2_iii_radicand_counterexample` on `ℝ²` at
  `λ = 3, μ = 1`). Requiring `∃ w ∈ closedBall z ‖x₀ - z‖, w ∉ Fix(T) ∩ Fix(U)` forces `δ ≤ ν`,
  hence `ε δ / (2 ν) ≤ 1 / 2 < 1` and `0 < 1 - (ε δ / (2 ν)) ^ 2` (`thm_main2_iii_rate_pos`).
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_06642

/-! ### Iterative Sequence Definitions and Fejér Monotonicity -/

section SequenceDefs

/-- Extrapolated product-of-cutters sequence defined by
`x (k + 1) = x k + (α k / ν(λ, μ)) • (U (T (x k)) - x k)`. -/
@[expose] noncomputable def relaxedProdSeq {H : Type*} [AddCommGroup H] [Module ℝ H] (lam mu : ℝ)
    (T U : H → H) (α : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let xk := relaxedProdSeq lam mu T U α x₀ k
    xk + (α k / prodRelaxParam lam mu) • (U (T xk) - xk)

/-- Definitional equality for `relaxedProdSeq`. -/
theorem relaxedProdSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H] (lam mu : ℝ)
    (T U : H → H) (α : ℕ → ℝ) (x₀ : H) :
    relaxedProdSeq lam mu T U α x₀ = fun n ↦ Nat.rec x₀ (fun k xk ↦
      xk + (α k / prodRelaxParam lam mu) • (U (T xk) - xk)) n := by
  ext n; induction n with
  | zero => rfl
  | succ k ih => simp [relaxedProdSeq, ih]

/-- Initial term of `relaxedProdSeq`. -/
@[simp, grind =] theorem relaxedProdSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (lam mu : ℝ) (T U : H → H) (α : ℕ → ℝ) (x₀ : H) :
    relaxedProdSeq lam mu T U α x₀ 0 = x₀ := rfl

/-- Step recurrence of `relaxedProdSeq`. -/
@[simp, grind =] theorem relaxedProdSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (lam mu : ℝ) (T U : H → H) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    relaxedProdSeq lam mu T U α x₀ (k + 1) =
      relaxedProdSeq lam mu T U α x₀ k +
        (α k / prodRelaxParam lam mu) •
          (U (T (relaxedProdSeq lam mu T U α x₀ k)) - relaxedProdSeq lam mu T U α x₀ k) := rfl

/-- Unnormalized relaxed product iteration defined by
`x (k + 1) = x k + ᾱ k • (U (T (x k)) - x k)`. -/
@[expose] def refProdSeq {H : Type*} [AddCommGroup H] [Module ℝ H] (T U : H → H) (αBar : ℕ → ℝ)
    (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let xk := refProdSeq T U αBar x₀ k
    xk + αBar k • (U (T xk) - xk)

/-- Definitional equality for `refProdSeq`. -/
theorem refProdSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H] (T U : H → H) (αBar : ℕ → ℝ)
    (x₀ : H) :
    refProdSeq T U αBar x₀ = fun n ↦ Nat.rec x₀ (fun k xk ↦ xk + αBar k • (U (T xk) - xk)) n := by
  ext n; induction n with
  | zero => rfl
  | succ k ih => simp [refProdSeq, ih]

/-- Initial term of `refProdSeq`. -/
@[simp, grind =] theorem refProdSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T U : H → H) (αBar : ℕ → ℝ) (x₀ : H) :
    refProdSeq T U αBar x₀ 0 = x₀ := rfl

/-- Step recurrence of `refProdSeq`. -/
@[simp, grind =] theorem refProdSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T U : H → H) (αBar : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    refProdSeq T U αBar x₀ (k + 1) =
      refProdSeq T U αBar x₀ k +
        αBar k • (U (T (refProdSeq T U αBar x₀ k)) - refProdSeq T U αBar x₀ k) := rfl

/-- Excess relaxation parameter `ρ(λ, μ) = (2 - ν(λ, μ)) / ν(λ, μ)` for unnormalized step sizes. -/
@[expose] noncomputable def relaxExcessParam (lam mu : ℝ) : ℝ :=
  (2 - prodRelaxParam lam mu) / prodRelaxParam lam mu

/-- Definitional equality for `relaxExcessParam`. -/
theorem relaxExcessParam_def (lam mu : ℝ) :
    relaxExcessParam lam mu = (2 - prodRelaxParam lam mu) / prodRelaxParam lam mu := rfl

/-- Evaluation formula for `relaxExcessParam`. -/
@[simp, grind =] theorem relaxExcessParam_apply (lam mu : ℝ) :
    relaxExcessParam lam mu = (2 - prodRelaxParam lam mu) / prodRelaxParam lam mu := rfl

end SequenceDefs

section DescentEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma relaxedProdSeq_sq_descent {lam mu ε : ℝ} {T U : H → H} {α : ℕ → ℝ} {x₀ w : H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    (hw : w ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (k : ℕ) :
    let x := relaxedProdSeq lam mu T U α x₀
    (ε / prodRelaxParam lam mu) ^ 2 * ‖U (T (x k)) - x k‖ ^ 2 ≤
      ‖x k - w‖ ^ 2 - ‖x (k + 1) - w‖ ^ 2 := by
  intro x
  set nu := prodRelaxParam lam mu
  have hnu_pos : 0 < nu := prodRelaxParam_pos hlam hmu hprod
  have hαk : ε ≤ α k ∧ α k ≤ 2 - ε := hα k
  have hαk_pos : 0 < α k := hε.trans_le hαk.1
  have hαk_lt2 : α k < 2 := hαk.2.trans_lt (by linarith)
  set V : H → H := krasnoselskiiAvg nu⁻¹ (U ∘ T)
  have hV_cut : IsCutter V := isCutter_krasnoselskiiAvg_comp hT hU hlam hmu hprod hfix
  set Vk : H → H := krasnoselskiiAvg (α k) V
  have hVk_rc : IsRelaxedCutter (α k) Vk :=
    isRelaxedCutter_iff.mpr ⟨hαk_pos.le, V, hV_cut, rfl⟩
  have hVk_dc := hVk_rc.isDemicontractive hαk_pos
  have hw_Vk : w ∈ Function.fixedPoints Vk := by
    dsimp only [Vk, V]
    rw [fixedPoints_krasnoselskiiAvg hαk_pos.ne',
      fixedPoints_krasnoselskiiAvg (inv_ne_zero hnu_pos.ne'),
      fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
    exact hw
  have hVk_eq : Vk (x k) = x (k + 1) := by
    dsimp only [x, Vk, V]
    rw [relaxedProdSeq_succ, krasnoselskiiAvg_eq_add_smul_sub, krasnoselskiiAvg_sub_self,
      smul_smul, Function.comp_apply, ← div_eq_mul_inv]
  have hdc := (isDemicontractive_iff.mp hVk_dc).2.2 (x k) w hw_Vk
  rw [hVk_eq] at hdc
  have hstep_sq : ‖x (k + 1) - x k‖ ^ 2 = (α k / nu) ^ 2 * ‖U (T (x k)) - x k‖ ^ 2 := by
    have hdiff : x (k + 1) - x k = (α k / nu) • (U (T (x k)) - x k) := by
      dsimp only [x]; rw [relaxedProdSeq_succ, add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hαk_pos.le hnu_pos.le), mul_pow]
  have hneg : -((α k - 2) / α k) = (2 - α k) / α k := by ring
  have hineq1 :
      ((2 - α k) / α k) * ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - w‖ ^ 2 - ‖x (k + 1) - w‖ ^ 2 := by
    rw [← hneg, neg_mul]
    linarith [hdc]
  have hcoef_eq : ((2 - α k) / α k) * (α k / nu) ^ 2 = α k * (2 - α k) / nu ^ 2 := by
    field_simp [hαk_pos.ne', hnu_pos.ne']
  have hprod_ge : ε ^ 2 ≤ α k * (2 - α k) := by nlinarith [hαk.1, hαk.2]
  calc (ε / nu) ^ 2 * ‖U (T (x k)) - x k‖ ^ 2
      = (ε ^ 2 / nu ^ 2) * ‖U (T (x k)) - x k‖ ^ 2 := by ring
    _ ≤ (α k * (2 - α k) / nu ^ 2) * ‖U (T (x k)) - x k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hprod_ge (sq_nonneg _))
          (sq_nonneg _)
    _ = ((2 - α k) / α k) * ‖x (k + 1) - x k‖ ^ 2 := by
        rw [hstep_sq, ← mul_assoc, hcoef_eq]
    _ ≤ ‖x k - w‖ ^ 2 - ‖x (k + 1) - w‖ ^ 2 := hineq1

/-- The sequence `relaxedProdSeq` is Fejér monotone with respect to `Fix(T) ∩ Fix(U)`. -/
theorem relaxedProdSeq_fejerMonotone {lam mu ε : ℝ} {T U : H → H} {α : ℕ → ℝ} {x₀ : H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) :
    Metric.IsFejerMonotone (Function.fixedPoints T ∩ Function.fixedPoints U)
      (relaxedProdSeq lam mu T U α x₀) := by
  rw [Metric.isFejerMonotone_iff]
  intro w hw k
  have hdesc := relaxedProdSeq_sq_descent (x₀ := x₀) hT hU hlam hmu hprod hfix hw hε hα k
  have hnonneg : 0 ≤ (ε / prodRelaxParam lam mu) ^ 2 *
      ‖U (T (relaxedProdSeq lam mu T U α x₀ k)) - relaxedProdSeq lam mu T U α x₀ k‖ ^ 2 := by
    positivity
  have hsq : ‖relaxedProdSeq lam mu T U α x₀ (k + 1) - w‖ ^ 2 ≤
      ‖relaxedProdSeq lam mu T U α x₀ k - w‖ ^ 2 := by linarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (relaxedProdSeq lam mu T U α x₀ (k + 1) - w),
    norm_nonneg (relaxedProdSeq lam mu T U α x₀ k - w)]

/-- Every iterate of `relaxedProdSeq` remains in `closedBall z ‖x₀ - z‖` for any
`z ∈ Fix(T) ∩ Fix(U)`. -/
theorem relaxedProdSeq_mem_closedBall {lam mu ε : ℝ} {T U : H → H} {α : ℕ → ℝ} {x₀ z : H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (k : ℕ) :
    relaxedProdSeq lam mu T U α x₀ k ∈ Metric.closedBall z ‖x₀ - z‖ := by
  have hfm := relaxedProdSeq_fejerMonotone (x₀ := x₀) hT hU hlam hmu hprod ⟨z, hz⟩ hε hα
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hle := hfm.dist_le_of_le hz (Nat.zero_le k)
  simpa only [dist_eq_norm, relaxedProdSeq_zero] using hle

/-- The product residual `‖U(T(x^k)) - x^k‖` converges to `0` along `relaxedProdSeq`. -/
theorem relaxedProdSeq_tendsto_residual_zero {lam mu ε : ℝ} {T U : H → H} {α : ℕ → ℝ} {x₀ : H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) :
    Tendsto (fun k ↦ ‖U (T (relaxedProdSeq lam mu T U α x₀ k)) - relaxedProdSeq lam mu T U α x₀ k‖)
      atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hfix
  set x := relaxedProdSeq lam mu T U α x₀
  have hfm := relaxedProdSeq_fejerMonotone (x₀ := x₀) hT hU hlam hmu hprod ⟨z, hz⟩ hε hα
  set f : ℕ → ℝ := fun k ↦ ‖x k - z‖ ^ 2
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun k ↦ by
    have h1 := Metric.isFejerMonotone_iff.mp hfm z hz k
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hf_lim : Tendsto f atTop (𝓝 (⨅ k, f k)) := tendsto_atTop_ciInf hf_anti hf_bdd
  have hdiff_lim : Tendsto (fun k ↦ f k - f (k + 1)) atTop (𝓝 0) := by
    have h1 := hf_lim.sub (hf_lim.comp (tendsto_add_atTop_nat 1))
    simpa only [sub_self, Function.comp_apply] using h1
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hc_pos : 0 < (ε / prodRelaxParam lam mu) ^ 2 := by positivity
  have hmul_lim : Tendsto (fun k ↦ (ε / prodRelaxParam lam mu) ^ 2 * ‖U (T (x k)) - x k‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun k ↦ relaxedProdSeq_sq_descent hT hU hlam hmu hprod ⟨z, hz⟩ hz hε hα k) hdiff_lim
  have hsq_lim : Tendsto (fun k ↦ ‖U (T (x k)) - x k‖ ^ 2) atTop (𝓝 0) := by
    have h1 := hmul_lim.const_mul ((ε / prodRelaxParam lam mu) ^ 2)⁻¹
    simpa only [mul_zero, inv_mul_cancel_left₀ hc_pos.ne'] using h1
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end DescentEstimates

/-! ### Convergence of Extrapolated Product-of-Cutters Algorithms -/

section MainConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under weak regularity of `T` on `closedBall z ‖x₀ - z‖` and `U` on
`closedBall z (max ‖x₀ - z‖ ((λ - 1) * ‖x₀ - z‖))`, `relaxedProdSeq` converges weakly to a common
fixed point in `Fix(T) ∩ Fix(U)`. -/
theorem thm_main2_i [CompleteSpace H] {lam mu ε : ℝ} {T U : H → H} {α : ℕ → ℝ} {x₀ z : H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hT_wr : IsWeaklyRegularOver T (Metric.closedBall z ‖x₀ - z‖))
    (hU_wr : IsWeaklyRegularOver U (Metric.closedBall z (max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖)))) :
    ∃ xStar ∈ Function.fixedPoints T ∩ Function.fixedPoints U,
      Tendsto (fun k ↦ toWeakSpace ℝ H (relaxedProdSeq lam mu T U α x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  have hfm := relaxedProdSeq_fejerMonotone (x₀ := x₀) hT hU hlam hmu hprod hfix hε hα
  have hwr := thm_main_i hT hU hlam hmu hprod hz hr hT_wr hU_wr
  have hres := relaxedProdSeq_tendsto_residual_zero (x₀ := x₀) hT hU hlam hmu hprod hfix hε hα
  refine (lem_FM_i hfix hfm).mpr fun φ y hφ hweak ↦ ?_
  rw [← fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  refine hwr.2 (fun k ↦ relaxedProdSeq lam mu T U α x₀ (φ k))
    (fun k ↦ relaxedProdSeq_mem_closedBall hT hU hlam hmu hprod hz hε hα (φ k))
    y hweak ?_
  exact hres.comp hφ.tendsto_atTop

/-- Under regularity of `T`, `U`, and `{Fix(T), Fix(U)}` on the respective closed balls,
`relaxedProdSeq` converges in norm to a common fixed point in `Fix(T) ∩ Fix(U)`. -/
theorem thm_main2_ii [CompleteSpace H] {lam mu ε : ℝ} {T U : H → H} {α : ℕ → ℝ} {x₀ z : H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hT_reg : IsRegularOver T (Metric.closedBall z ‖x₀ - z‖))
    (hU_reg : IsRegularOver U (Metric.closedBall z (max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖))))
    (hpair : IsRegularSetPairOver (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z ‖x₀ - z‖)) :
    ∃ xStar ∈ Function.fixedPoints T ∩ Function.fixedPoints U,
      Tendsto (relaxedProdSeq lam mu T U α x₀) atTop (𝓝 xStar) := by
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  have hfm := relaxedProdSeq_fejerMonotone (x₀ := x₀) hT hU hlam hmu hprod hfix hε hα
  have hclosed : IsClosed (Function.fixedPoints T ∩ Function.fixedPoints U) :=
    hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints
  have hreg := thm_main_ii hT hU hlam hmu hprod hz hr hT_reg hU_reg hpair
  have hres := relaxedProdSeq_tendsto_residual_zero (x₀ := x₀) hT hU hlam hmu hprod hfix hε hα
  refine (lem_FM_ii hfix hclosed hfm).mpr ?_
  rw [← fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  exact hreg.2.2 (relaxedProdSeq lam mu T U α x₀)
    (fun k ↦ relaxedProdSeq_mem_closedBall hT hU hlam hmu hprod hz hε hα k) hres

/-- Whenever `closedBall z ‖x₀ - z‖` contains at least one point outside `Fix(T) ∩ Fix(U)`, any
linear regularity modulus `δ` of `U ∘ T` over `closedBall z ‖x₀ - z‖` satisfies `δ ≤ ν`, hence
`ε δ / (2 ν) ≤ 1 / 2 < 1` and `0 < 1 - (ε δ / (2 ν)) ^ 2`. -/
theorem thm_main2_iii_rate_pos {lam mu ε δ : ℝ} {T U : H → H} {α : ℕ → ℝ}
    {x₀ z : H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hε : 0 < ε)
    (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε))
    (hUT_lr : IsLinearlyRegularOver δ (U ∘ T) (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ε * δ / (2 * prodRelaxParam lam mu) ≤ 1 / 2 ∧
      0 < 1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 := by
  obtain ⟨w, hw_ball, hw_not⟩ := hw_out
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hε_le : ε ≤ 1 := by linarith [(hα 0).1, (hα 0).2]
  have hcomp := isRelaxedCutter_comp hT hU hlam hmu hprod hfix
  have hinf_pos : 0 < Metric.infDist w (Function.fixedPoints T ∩ Function.fixedPoints U) :=
    ((hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints).notMem_iff_infDist_pos hfix).mp hw_not
  have hnorm_le : ‖U (T w) - w‖ ≤
      prodRelaxParam lam mu *
        Metric.infDist w (Function.fixedPoints T ∩ Function.fixedPoints U) := by
    rw [← div_le_iff₀' hnu_pos, Metric.le_infDist hfix]
    intro p hp
    have hp_comp : p ∈ Function.fixedPoints (U ∘ T) := by
      rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
    have hcondA := hcomp.norm_sub_sq_le_mul_inner hnu_pos w p hp_comp
    have hcs : ⟪p - w, U (T w) - w⟫_ℝ ≤ ‖p - w‖ * ‖U (T w) - w‖ := real_inner_le_norm _ _
    have hsq : ‖U (T w) - w‖ ^ 2 ≤ prodRelaxParam lam mu * (‖p - w‖ * ‖U (T w) - w‖) := by
      simpa only [Function.comp_apply] using hcondA.trans (mul_le_mul_of_nonneg_left hcs hnu_pos.le)
    have hpos_res : 0 < ‖U (T w) - w‖ := by
      by_contra h0; push Not at h0
      have h0' : ‖U (T w) - w‖ = 0 := le_antisymm h0 (norm_nonneg _)
      have hw_fix : w ∈ Function.fixedPoints (U ∘ T) :=
        Function.mem_fixedPoints_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp h0'))
      rw [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix] at hw_fix
      exact hw_not hw_fix
    have hle : ‖U (T w) - w‖ ≤ prodRelaxParam lam mu * ‖p - w‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos_res
    rw [div_le_iff₀' hnu_pos, dist_eq_norm, norm_sub_rev w p]
    exact hle
  have hlr_w := hUT_lr.2.2.2 w hw_ball
  rw [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix] at hlr_w
  have hδ_le : δ ≤ prodRelaxParam lam mu :=
    le_of_mul_le_mul_right (hlr_w.trans hnorm_le) hinf_pos
  have hδ_pos : 0 < δ := hUT_lr.2.2.1
  have hfrac_le : ε * δ / (2 * prodRelaxParam lam mu) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul hε_le hδ_le hδ_pos.le zero_le_one]
  refine ⟨hfrac_le, ?_⟩
  have hsq : (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfrac_le 2
  linarith

/-- Q-linear convergence of `relaxedProdSeq` derived directly from `δ`-linear regularity of
`U ∘ T` over `closedBall z ‖x₀ - z‖` when `closedBall z ‖x₀ - z‖` is not wholly contained in
`Fix(T) ∩ Fix(U)`. -/
theorem thm_main2_iii_of_comp [CompleteSpace H] {lam mu ε δ : ℝ} {T U : H → H} {α : ℕ → ℝ}
    {x₀ z : H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hε : 0 < ε)
    (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε))
    (hUT_lr : IsLinearlyRegularOver δ (U ∘ T) (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ∃ xStar ∈ Function.fixedPoints T ∩ Function.fixedPoints U,
      Tendsto (relaxedProdSeq lam mu T U α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu T U α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu T U α x₀ k - xStar‖ := by
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hδ_pos : 0 < δ := hUT_lr.2.2.1
  have hrad_pos : 0 < 1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 :=
    (thm_main2_iii_rate_pos hT hU hlam hmu hprod hz hε hα hUT_lr hw_out).2
  have hrate_lt : Real.sqrt (1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2) < 1 := by
    have hsq_pos : 0 < (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 := by positivity
    exact (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hfm := relaxedProdSeq_fejerMonotone (x₀ := x₀) hT hU hlam hmu hprod hfix hε hα
  have hclosed : IsClosed (Function.fixedPoints T ∩ Function.fixedPoints U) :=
    hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints
  have hUT_reg := hUT_lr.isRegularOver
  have hres := relaxedProdSeq_tendsto_residual_zero (x₀ := x₀) hT hU hlam hmu hprod hfix hε hα
  have hdist_lim : Tendsto (fun k ↦ Metric.infDist (relaxedProdSeq lam mu T U α x₀ k)
      (Function.fixedPoints T ∩ Function.fixedPoints U)) atTop (𝓝 0) := by
    rw [← fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
    exact hUT_reg.2.2 (relaxedProdSeq lam mu T U α x₀)
      (fun k ↦ relaxedProdSeq_mem_closedBall hT hU hlam hmu hprod hz hε hα k) hres
  obtain ⟨xStar, hxStar, hlim⟩ := (lem_FM_ii hfix hclosed hfm).mpr hdist_lim
  refine ⟨xStar, hxStar, hlim, hrad_pos, hrate_lt, fun k ↦ ?_⟩
  set x := relaxedProdSeq lam mu T U α x₀
  have hdesc := relaxedProdSeq_sq_descent (x₀ := x₀) hT hU hlam hmu hprod hfix hxStar hε hα k
  have hlr_k : δ * Metric.infDist (x k) (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
      ‖U (T (x k)) - x k‖ := by
    have h1 := hUT_lr.2.2.2 (x k)
      (relaxedProdSeq_mem_closedBall hT hU hlam hmu hprod hz hε hα k)
    rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix] at h1
  have hfm_iii := lem_FM_iii hfm hxStar hlim k
  have hres_lb : (δ / 2) * ‖x k - xStar‖ ≤ ‖U (T (x k)) - x k‖ := by
    calc (δ / 2) * ‖x k - xStar‖
        = δ * ((1 / 2 : ℝ) * ‖x k - xStar‖) := by ring
      _ ≤ δ * Metric.infDist (x k) (Function.fixedPoints T ∩ Function.fixedPoints U) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ ≤ ‖U (T (x k)) - x k‖ := hlr_k
  have hres_sq : ((δ / 2) * ‖x k - xStar‖) ^ 2 ≤ ‖U (T (x k)) - x k‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hres_lb 2
  have hrate_mul : (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 * ‖x k - xStar‖ ^ 2 ≤
      (ε / prodRelaxParam lam mu) ^ 2 * ‖U (T (x k)) - x k‖ ^ 2 := by
    have heq : (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2 * ‖x k - xStar‖ ^ 2 =
        (ε / prodRelaxParam lam mu) ^ 2 * ((δ / 2) * ‖x k - xStar‖) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hres_sq (sq_nonneg _)
  have hsq_step : ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2) * ‖x k - xStar‖ ^ 2 := by linarith
  have hsqrt_sq : (Real.sqrt (1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2) *
      ‖x k - xStar‖) ^ 2 =
      (1 - (ε * δ / (2 * prodRelaxParam lam mu)) ^ 2) * ‖x k - xStar‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (hsq_step.trans_eq hsqrt_sq.symm)

/-- Unconditional Q-linear convergence of `relaxedProdSeq` (valid without `λ ≠ μ`) at rate
`√(1 - (ε * thmMainDeltaStar λ μ δ₁ δ₂ κ / (2 ν)) ^ 2) < 1` with strictly positive radicand. -/
theorem thm_main2_iii_uncond [CompleteSpace H] {lam mu ε d1 d2 kap : ℝ} {T U : H → H}
    {α : ℕ → ℝ} {x₀ z : H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hε : 0 < ε)
    (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hd2_le : d2 ≤ 1) (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z ‖x₀ - z‖))
    (hU_lr : IsLinearlyRegularOver d2 U
      (Metric.closedBall z (max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ∃ xStar ∈ Function.fixedPoints T ∩ Function.fixedPoints U,
      Tendsto (relaxedProdSeq lam mu T U α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * thmMainDeltaStar lam mu d1 d2 kap /
        (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * thmMainDeltaStar lam mu d1 d2 kap /
        (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu T U α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * thmMainDeltaStar lam mu d1 d2 kap /
          (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu T U α x₀ k - xStar‖ :=
  thm_main2_iii_of_comp hT hU hlam hmu hprod hz hε hα
    (thm_main_iii_uncond hT hU hlam hmu hprod hz hr hd2_le hT_lr hU_lr hpair) hw_out

/-- Under `λ ≠ μ` and non-containment of `closedBall z ‖x₀ - z‖` in `Fix(T) ∩ Fix(U)`,
`relaxedProdSeq` converges Q-linearly to a point in `Fix(T) ∩ Fix(U)` with strictly positive
radicand and contraction factor `√(1 - (ε * thmMainDelta λ μ δ₁ δ₂ κ / (2 ν)) ^ 2) < 1`. -/
theorem thm_main2_iii [CompleteSpace H] {lam mu ε d1 d2 kap : ℝ} {T U : H → H} {α : ℕ → ℝ}
    {x₀ z : H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4) (hne : lam ≠ mu)
    (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hε : 0 < ε)
    (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hd2_le : d2 ≤ 1) (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z ‖x₀ - z‖))
    (hU_lr : IsLinearlyRegularOver d2 U
      (Metric.closedBall z (max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ∃ xStar ∈ Function.fixedPoints T ∩ Function.fixedPoints U,
      Tendsto (relaxedProdSeq lam mu T U α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * thmMainDelta lam mu d1 d2 kap /
        (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * thmMainDelta lam mu d1 d2 kap /
        (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu T U α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * thmMainDelta lam mu d1 d2 kap /
          (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu T U α x₀ k - xStar‖ :=
  thm_main2_iii_of_comp hT hU hlam hmu hprod hz hε hα
    (thm_main_iii hT hU hlam hmu hprod hne hz hr hd2_le hT_lr hU_lr hpair) hw_out

/-- When `max {λ, μ} ≥ 2` and `λ μ < 4`, `λ ≠ μ` holds automatically, yielding Q-linear
convergence of `relaxedProdSeq` with strictly positive radicand under `thmMainDelta`. -/
theorem thm_main2_iii_of_two_le_max [CompleteSpace H] {lam mu ε d1 d2 kap : ℝ} {T U : H → H}
    {α : ℕ → ℝ} {x₀ z : H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) (hmax : 2 ≤ max lam mu)
    (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hε : 0 < ε)
    (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hd2_le : d2 ≤ 1) (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z ‖x₀ - z‖))
    (hU_lr : IsLinearlyRegularOver d2 U
      (Metric.closedBall z (max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints T ∩ Function.fixedPoints U) :
    ∃ xStar ∈ Function.fixedPoints T ∩ Function.fixedPoints U,
      Tendsto (relaxedProdSeq lam mu T U α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * thmMainDelta lam mu d1 d2 kap /
        (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * thmMainDelta lam mu d1 d2 kap /
        (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu T U α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * thmMainDelta lam mu d1 d2 kap /
          (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu T U α x₀ k - xStar‖ :=
  thm_main2_iii_of_comp hT hU hlam hmu hprod hz hε hα
    (thm_main_iii_of_two_le_max hT hU hlam hmu hprod hmax hz hr hd2_le hT_lr hU_lr hpair) hw_out

/-- Counterexample on `ℝ²` showing that the `|α|` Q-linear contraction factor equals `1` when
`λ = μ = 1`: for orthogonal lines `A = ℝ(1, 0)` and `B = ℝ(0, 1)` with `z = 0`,
`x₀ = (1, 0) ∉ A ∩ B`, `ε = 1`, and `κ = 2`, all hypotheses hold while `thmMainDelta 1 1 1 1 2 = 0`
and `√(1 - (1 * thmMainDelta 1 1 1 1 2 / (2 * ν(1, 1))) ^ 2) = 1`. -/
theorem thm_main2_iii_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]} : Set H)
    let T : H → H := Optimization.metricProj A
    let U : H → H := Optimization.metricProj B
    let x₀ : H := WithLp.toLp 2 ![(1 : ℝ), 0]
    let z : H := 0
    A ≠ B ∧ IsRelaxedCutter 1 T ∧ IsRelaxedCutter 1 U ∧ (1 : ℝ) * 1 < 4 ∧
      z ∈ Function.fixedPoints T ∩ Function.fixedPoints U ∧ 0 < ‖x₀ - z‖ ∧
      x₀ ∈ Metric.closedBall z ‖x₀ - z‖ ∧ x₀ ∉ Function.fixedPoints T ∩ Function.fixedPoints U ∧
      IsLinearlyRegularOver 1 T (Metric.closedBall z ‖x₀ - z‖) ∧
      IsLinearlyRegularOver 1 U (Metric.closedBall z (max ‖x₀ - z‖ ((1 - 1) * ‖x₀ - z‖))) ∧
      IsLinearlyRegularSetPairOver 2 (Function.fixedPoints T) (Function.fixedPoints U)
        (Metric.closedBall z ‖x₀ - z‖) ∧
      thmMainDelta 1 1 1 1 2 = 0 ∧
      Real.sqrt (1 - ((1 : ℝ) * thmMainDelta 1 1 1 1 2 /
        (2 * prodRelaxParam 1 1)) ^ 2) = 1 := by
  intro H A B T U x₀ z
  obtain ⟨hAB_ne, hT_rc, hU_rc, hprod, hz, hT_lr, hU_lr, hpair, hδ0, -⟩ :=
    thm_main_iii_counterexample
  have hx₀_norm : ‖x₀ - z‖ = 1 := by
    rw [sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg x₀])
  have hx₀_not : x₀ ∉ Function.fixedPoints T ∩ Function.fixedPoints U := by
    intro hx
    let SB : Submodule ℝ H := Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]}
    have hx₀B : x₀ ∈ B := by
      have h2 := hx.2
      rwa [fixedPoints_metricProj ⟨0, SB.zero_mem⟩ SB.isClosed_of_finiteDimensional SB.convex] at h2
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx₀B
    have h0 := congrArg (fun w : H ↦ w.ofLp 0) ht
    simp [H, x₀] at h0
  refine ⟨hAB_ne, hT_rc, hU_rc, hprod, hz, by rw [hx₀_norm]; exact zero_lt_one,
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm]), hx₀_not, by rwa [hx₀_norm],
    by rwa [hx₀_norm], by rwa [hx₀_norm], hδ0, ?_⟩
  rw [hδ0, mul_zero, zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]

/-- Counterexample on `ℝ²` in the beyond-two regime `λ = 3, μ = 1` showing that without a point in
`closedBall z ‖x₀ - z‖` outside `Fix(T) ∩ Fix(U)`, all stated hypotheses hold while
`ε δ / (2 ν) > 1` and the square-root radicand `1 - (ε δ / (2 ν)) ^ 2` is strictly negative: take
`A = B = ℝ²`, `T = (P_A)_3 = id`, `U = (P_B)_1 = id`, `z = 0`, `x₀ = (1, 0)`, `ε = 1`, and
`κ = 1 / 100`. -/
theorem thm_main2_iii_radicand_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := Set.univ
    let B : Set H := Set.univ
    let T : H → H := krasnoselskiiAvg 3 (Optimization.metricProj A)
    let U : H → H := krasnoselskiiAvg 1 (Optimization.metricProj B)
    let z : H := 0
    let x₀ : H := WithLp.toLp 2 ![(1 : ℝ), 0]
    IsRelaxedCutter 3 T ∧ IsRelaxedCutter 1 U ∧ 2 < max (3 : ℝ) 1 ∧ (3 : ℝ) * 1 < 4 ∧
      z ∈ Function.fixedPoints T ∩ Function.fixedPoints U ∧ 0 < ‖x₀ - z‖ ∧
      IsLinearlyRegularOver 1 T (Metric.closedBall z ‖x₀ - z‖) ∧
      IsLinearlyRegularOver 1 U (Metric.closedBall z (max ‖x₀ - z‖ ((3 - 1) * ‖x₀ - z‖))) ∧
      IsLinearlyRegularSetPairOver (1 / 100) A B (Metric.closedBall z ‖x₀ - z‖) ∧
      thmMainDelta 3 1 3 1 (1 / 100) = thmMainDelta 3 1 1 1 (1 / 100) ∧
      1 < (1 : ℝ) * thmMainDelta 3 1 1 1 (1 / 100) / (2 * prodRelaxParam 3 1) ∧
      1 - ((1 : ℝ) * thmMainDelta 3 1 1 1 (1 / 100) / (2 * prodRelaxParam 3 1)) ^ 2 < 0 := by
  intro H A B T U z x₀
  have hPA (x : H) : Optimization.metricProj A x = x :=
    (Optimization.metricProj_eq_self_iff ⟨0, trivial⟩ isClosed_univ convex_univ).mpr trivial
  have hTx (x : H) : T x = x := by
    dsimp only [T]; rw [krasnoselskiiAvg_apply, hPA]; module
  have hUx (x : H) : U x = x := by
    dsimp only [U, B]; rw [krasnoselskiiAvg_one]; exact hPA x
  have hTeq : T = id := funext hTx
  have hUeq : U = id := funext hUx
  have hfixT : Function.fixedPoints T = Set.univ := by rw [hTeq]; ext x; simp
  have hfixU : Function.fixedPoints U = Set.univ := by rw [hUeq]; ext x; simp
  have hT_rc : IsRelaxedCutter 3 T :=
    isRelaxedCutter_iff.mpr ⟨by norm_num, Optimization.metricProj A,
      isCutter_metricProj ⟨0, trivial⟩ isClosed_univ convex_univ, rfl⟩
  have hU_rc : IsRelaxedCutter 1 U :=
    isRelaxedCutter_iff.mpr ⟨zero_le_one, Optimization.metricProj B,
      isCutter_metricProj ⟨0, trivial⟩ isClosed_univ convex_univ, rfl⟩
  have hx₀_norm : ‖x₀ - z‖ = 1 := by
    rw [sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg x₀])
  have hT_lr : IsLinearlyRegularOver 1 T (Metric.closedBall z ‖x₀ - z‖) := by
    refine ⟨⟨z, by rw [hfixT]; trivial⟩,
      ⟨z, Metric.mem_closedBall_self (by rw [hx₀_norm]; exact zero_le_one)⟩, zero_lt_one,
      fun x _ ↦ ?_⟩
    rw [hfixT, Metric.infDist_zero_of_mem trivial, mul_zero]; exact norm_nonneg _
  have hU_lr :
      IsLinearlyRegularOver 1 U (Metric.closedBall z (max ‖x₀ - z‖ ((3 - 1) * ‖x₀ - z‖))) := by
    refine ⟨⟨z, by rw [hfixU]; trivial⟩,
      ⟨z, Metric.mem_closedBall_self (by rw [hx₀_norm]; norm_num)⟩, zero_lt_one, fun x _ ↦ ?_⟩
    rw [hfixU, Metric.infDist_zero_of_mem trivial, mul_zero]; exact norm_nonneg _
  have hpair : IsLinearlyRegularSetPairOver (1 / 100) A B (Metric.closedBall z ‖x₀ - z‖) := by
    refine ⟨isClosed_univ, convex_univ, isClosed_univ, convex_univ, ⟨z, trivial, trivial⟩,
      ⟨z, Metric.mem_closedBall_self (by rw [hx₀_norm]; exact zero_le_one)⟩, by norm_num,
      fun x _ ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem (⟨trivial, trivial⟩ : x ∈ A ∩ B)]
    exact mul_nonneg (by norm_num) (le_max_of_le_left Metric.infDist_nonneg)
  have hmin_eq : thmMainDelta 3 1 3 1 (1 / 100) = thmMainDelta 3 1 1 1 (1 / 100) := by
    rw [thmMainDelta_apply, thmMainDelta_apply, min_eq_right (by norm_num : (1 : ℝ) ≤ 3), min_self]
  have hnu : prodRelaxParam 3 1 = 4 := by rw [prodRelaxParam_apply]; norm_num
  have hsqrt4 : Real.sqrt (prodRelaxParam 3 1) = 2 := by
    rw [hnu, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_lb : (3 / 4 : ℝ) ≤ Real.sqrt (1⁻¹ - (4 : ℝ)⁻¹) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_ub1 : Real.sqrt ((3 : ℝ)⁻¹ - (4 : ℝ)⁻¹) ≤ 1 / 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_ub2 : Real.sqrt ((1 : ℝ)⁻¹ - (4 : ℝ)⁻¹) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hα_lb : (1 / 3 : ℝ) ≤ |cutterAlpha 3 1| := by
    rw [cutterAlpha_apply, hnu]
    have hneg : (1 / 3 : ℝ) ≤ -(Real.sqrt ((3 : ℝ)⁻¹ - (4 : ℝ)⁻¹) -
        Real.sqrt ((1 : ℝ)⁻¹ - (4 : ℝ)⁻¹)) := by linarith
    exact hneg.trans (neg_le_abs _)
  have hbeta_ub : cutterBeta 3 1 ≤ 1 := by
    rw [cutterBeta_apply, hnu]
    exact max_le (hsqrt_ub1.trans (by norm_num)) hsqrt_ub2
  have hdelta_lb : 25 ≤ thmMainDelta 3 1 1 1 (1 / 100) := by
    rw [thmMainDelta_apply, hsqrt4, min_self, mul_one]
    have hden_pos : 0 < 2 * (1 / 100 : ℝ) * (1 + cutterBeta 3 1 * 2) := by
      have hb0 : 0 ≤ cutterBeta 3 1 := le_max_of_le_left (Real.sqrt_nonneg _)
      positivity
    have hden_ub : 2 * (1 / 100 : ℝ) * (1 + cutterBeta 3 1 * 2) ≤ 3 / 50 := by linarith
    have hquot : 5 ≤ |cutterAlpha 3 1| / (2 * (1 / 100 : ℝ) * (1 + cutterBeta 3 1 * 2)) := by
      rw [le_div_iff₀ hden_pos]; linarith
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hquot 2
    norm_num at hsq ⊢
    exact hsq
  have hfrac_gt : 1 < (1 : ℝ) * thmMainDelta 3 1 1 1 (1 / 100) / (2 * prodRelaxParam 3 1) := by
    rw [hnu]; linarith
  have hrad_neg :
      1 - ((1 : ℝ) * thmMainDelta 3 1 1 1 (1 / 100) / (2 * prodRelaxParam 3 1)) ^ 2 < 0 := by
    nlinarith
  exact ⟨hT_rc, hU_rc, by norm_num, by norm_num, ⟨by rw [hfixT]; trivial, by rw [hfixU]; trivial⟩,
    by rw [hx₀_norm]; exact zero_lt_one, hT_lr, hU_lr, hpair, hmin_eq, hfrac_gt, hrad_neg⟩

/-- For `λ, μ > 0` with `λ μ < 4`, `ρ = (2 - ν) / ν` satisfies `-1 < ρ` and equals
`(λ / (2 - λ) + μ / (2 - μ))⁻¹` when `λ ≠ 2` and `μ ≠ 2`, and `0` when `λ = 2` or `μ = 2`. -/
theorem rem_refForXk_rho {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) :
    -1 < relaxExcessParam lam mu ∧
      relaxExcessParam lam mu =
        if lam ≠ 2 ∧ mu ≠ 2 then (lam / (2 - lam) + mu / (2 - mu))⁻¹ else 0 := by
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hgt : -1 < relaxExcessParam lam mu := by
    rw [relaxExcessParam_apply]
    have h2 : 0 < 2 / prodRelaxParam lam mu := div_pos zero_lt_two hnu_pos
    rw [show (2 - prodRelaxParam lam mu) / prodRelaxParam lam mu =
        2 / prodRelaxParam lam mu - 1 by field_simp [hnu_pos.ne']]
    linarith
  refine ⟨hgt, ?_⟩
  split_ifs with hne
  · have h2lam : 2 - lam ≠ 0 := sub_ne_zero.mpr hne.1.symm
    have h2mu : 2 - mu ≠ 0 := sub_ne_zero.mpr hne.2.symm
    have hsum : lam + mu - lam * mu ≠ 0 := fun h0 ↦ by
      have hp := hnu_pos.ne'
      rw [prodRelaxParam_apply, h0, mul_zero, zero_div] at hp
      exact hp rfl
    have hd : 4 - lam * mu ≠ 0 := by linarith
    have hinv : (lam / (2 - lam) + mu / (2 - mu))⁻¹ =
        (2 - lam) * (2 - mu) / (2 * (lam + mu - lam * mu)) := by
      have hadd : lam / (2 - lam) + mu / (2 - mu) =
          2 * (lam + mu - lam * mu) / ((2 - lam) * (2 - mu)) := by
        field_simp [h2lam, h2mu]; ring
      rw [hadd, inv_div]
    rw [relaxExcessParam_apply, prodRelaxParam_apply, hinv]
    field_simp [h2lam, h2mu, hsum, hd]
    ring
  · push Not at hne
    have hmax : max lam mu = 2 := by
      by_cases hlam2 : lam = 2
      · subst hlam2
        have hmu2 : mu < 2 := by nlinarith
        exact max_eq_left hmu2.le
      · have hmu2 : mu = 2 := hne hlam2
        subst hmu2
        have hlam_lt : lam < 2 := by nlinarith
        exact max_eq_right hlam_lt.le
    have hnu2 : prodRelaxParam lam mu = 2 := (lem_ni_cases hlam hmu hprod).2.1 hmax
    rw [relaxExcessParam_apply, hnu2, sub_self, zero_div]

/-- `relaxedProdSeq` with `α k ∈ [ε, 2 - ε]` (`ε > 0`) and `refProdSeq` with
`ᾱ k ∈ [ε̄, 1 + ρ - ε̄]` (`ε̄ > 0`) are exact reparametrizations of the same iteration via
`ᾱ k = α k / ν` and `ε̄ = ε / ν`. -/
theorem rem_refForXk_equiv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (T U : H → H) (x₀ : H) :
    (∀ (ε : ℝ) (α : ℕ → ℝ), 0 < ε → (∀ k, α k ∈ Set.Icc ε (2 - ε)) →
      let εBar := ε / prodRelaxParam lam mu
      let αBar := fun k ↦ α k / prodRelaxParam lam mu
      0 < εBar ∧ (∀ k, αBar k ∈ Set.Icc εBar (1 + relaxExcessParam lam mu - εBar)) ∧
        relaxedProdSeq lam mu T U α x₀ = refProdSeq T U αBar x₀) ∧
    (∀ (εBar : ℝ) (αBar : ℕ → ℝ), 0 < εBar →
      (∀ k, αBar k ∈ Set.Icc εBar (1 + relaxExcessParam lam mu - εBar)) →
      let ε := εBar * prodRelaxParam lam mu
      let α := fun k ↦ αBar k * prodRelaxParam lam mu
      0 < ε ∧ (∀ k, α k ∈ Set.Icc ε (2 - ε)) ∧
        refProdSeq T U αBar x₀ = relaxedProdSeq lam mu T U α x₀) := by
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hupper_eq (e : ℝ) : 1 + relaxExcessParam lam mu - e / prodRelaxParam lam mu =
      (2 - e) / prodRelaxParam lam mu := by
    rw [relaxExcessParam_apply]
    field_simp [hnu_pos.ne']
    ring
  refine ⟨fun ε α hε hα ↦ ?_, fun εBar αBar hεBar hαBar ↦ ?_⟩
  · dsimp only
    refine ⟨div_pos hε hnu_pos, fun k ↦ ?_, ?_⟩
    · rw [hupper_eq ε]
      exact ⟨div_le_div_of_nonneg_right (hα k).1 hnu_pos.le,
        div_le_div_of_nonneg_right (hα k).2 hnu_pos.le⟩
    · ext n; induction n with
      | zero => rfl
      | succ k ih => simp [relaxedProdSeq_succ, refProdSeq_succ, ih]
  · dsimp only
    refine ⟨mul_pos hεBar hnu_pos, fun k ↦ ?_, ?_⟩
    · have h1 : 1 + relaxExcessParam lam mu - εBar =
          (2 - εBar * prodRelaxParam lam mu) / prodRelaxParam lam mu := by
        rw [relaxExcessParam_apply]; field_simp [hnu_pos.ne']; ring
      have hk := hαBar k
      rw [h1] at hk
      refine ⟨mul_le_mul_of_nonneg_right hk.1 hnu_pos.le, ?_⟩
      exact (le_div_iff₀ hnu_pos).mp hk.2
    · ext n; induction n with
      | zero => rfl
      | succ k ih =>
          simp only [refProdSeq_succ, relaxedProdSeq_succ, ih]
          rw [mul_div_cancel_right₀ _ hnu_pos.ne']

private lemma proj_cutter_pair [CompleteSpace H] {A B : Set H} (hAc : IsClosed A)
    (hAv : Convex ℝ A) (hBc : IsClosed B) (hBv : Convex ℝ B) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hAB : (A ∩ B).Nonempty) :
    IsRelaxedCutter lam (krasnoselskiiAvg lam (Optimization.metricProj A)) ∧
      IsRelaxedCutter mu (krasnoselskiiAvg mu (Optimization.metricProj B)) ∧
      Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) = A ∧
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) = B := by
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  refine ⟨isRelaxedCutter_iff.mpr ⟨hlam.le, Optimization.metricProj A,
      isCutter_metricProj hAne hAc hAv, rfl⟩,
    isRelaxedCutter_iff.mpr ⟨hmu.le, Optimization.metricProj B,
      isCutter_metricProj hBne hBc hBv, rfl⟩, ?_, ?_⟩
  · rw [fixedPoints_krasnoselskiiAvg hlam.ne', fixedPoints_metricProj hAne hAc hAv]
  · rw [fixedPoints_krasnoselskiiAvg hmu.ne', fixedPoints_metricProj hBne hBc hBv]

/-- The extrapolated alternating-projection sequence converges weakly to a point in `A ∩ B` for all
closed convex `A, B` with `A ∩ B ≠ ∅` and `λ, μ > 0`, `λ μ < 4`. -/
theorem cor_main4_i [CompleteSpace H] {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A)
    (hBc : IsClosed B) (hBv : Convex ℝ B) {lam mu ε : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) {α : ℕ → ℝ} {x₀ z : H} (hz : z ∈ A ∩ B) (hε : 0 < ε)
    (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖) :
    ∃ xStar ∈ A ∩ B,
      Tendsto (fun k ↦ toWeakSpace ℝ H (relaxedProdSeq lam mu
          (krasnoselskiiAvg lam (Optimization.metricProj A))
          (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hT_wr := (isWeaklyRegular_krasnoselskiiAvg_metricProj (C := A) hlam).isBoundedlyWeaklyRegular
    (Metric.closedBall z ‖x₀ - z‖) ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall
  have hR_pos : 0 < max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖) := lt_of_lt_of_le hr (le_max_left _ _)
  have hU_wr := (isWeaklyRegular_krasnoselskiiAvg_metricProj (C := B) hmu).isBoundedlyWeaklyRegular
    (Metric.closedBall z (max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖)))
    ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ Metric.isBounded_closedBall
  obtain ⟨xStar, hxStar, hlim⟩ := thm_main2_i hT hU hlam hmu hprod hz' hε hα hr hT_wr hU_wr
  rw [hfixA, hfixB] at hxStar
  exact ⟨xStar, hxStar, hlim⟩

/-- If `{A, B}` is regular over `closedBall z ‖x₀ - z‖`, then the extrapolated
alternating-projection sequence converges in norm to a point in `A ∩ B`. -/
theorem cor_main4_ii [CompleteSpace H] {A B : Set H} {lam mu ε : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4) {α : ℕ → ℝ} {x₀ z : H} (hz : z ∈ A ∩ B)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hpair : IsRegularSetPairOver A B (Metric.closedBall z ‖x₀ - z‖)) :
    ∃ xStar ∈ A ∩ B,
      Tendsto (relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
        (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀) atTop (𝓝 xStar) := by
  rcases hpair with ⟨hAc, hAv, hBc, hBv, hAB, hS, hlim_pair⟩
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hT_reg := IsRegularOver.mono ⟨z, Metric.mem_closedBall_self hr.le⟩ (Set.subset_univ _)
    (isLinearlyRegular_krasnoselskiiAvg_metricProj hlam ⟨z, hz.1⟩ hAc hAv).isRegular
  have hR_pos : 0 < max ‖x₀ - z‖ ((lam - 1) * ‖x₀ - z‖) := lt_of_lt_of_le hr (le_max_left _ _)
  have hU_reg := IsRegularOver.mono ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ (Set.subset_univ _)
    (isLinearlyRegular_krasnoselskiiAvg_metricProj hmu ⟨z, hz.2⟩ hBc hBv).isRegular
  have hpair' : IsRegularSetPairOver
      (Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)))
      (Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)))
      (Metric.closedBall z ‖x₀ - z‖) := by
    rw [hfixA, hfixB]; exact ⟨hAc, hAv, hBc, hBv, hAB, hS, hlim_pair⟩
  obtain ⟨xStar, hxStar, hlim⟩ :=
    thm_main2_ii hT hU hlam hmu hprod hz' hε hα hr hT_reg hU_reg hpair'
  rw [hfixA, hfixB] at hxStar
  exact ⟨xStar, hxStar, hlim⟩

/-- Unconditional Q-linear convergence of the extrapolated alternating-projection sequence (valid
for all `λ, μ > 0` with `λ μ < 4`, including `λ = μ` and `min{λ, μ} > 1`) with strictly positive
radicand under `thmMainDeltaStar`. -/
theorem cor_main4_iii_uncond [CompleteSpace H] {A B : Set H} {lam mu ε kap : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4) {α : ℕ → ℝ} {x₀ z : H} (hz : z ∈ A ∩ B)
    (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖, w ∉ A ∩ B) :
    ∃ xStar ∈ A ∩ B,
      Tendsto (relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
        (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * thmMainDeltaStar lam mu lam mu kap /
        (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * thmMainDeltaStar lam mu lam mu kap /
        (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
          (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * thmMainDeltaStar lam mu lam mu kap /
          (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
            (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ k - xStar‖ := by
  obtain ⟨hT, hU, hfixA, hfixB⟩ :=
    proj_cutter_pair hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2.1 hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hw_out' : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
        Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rwa [hfixA, hfixB]
  obtain ⟨xStar, hxStar, hlim, hrad, hrate, hstep⟩ := thm_main2_iii_of_comp hT hU hlam hmu hprod
    hz' hε hα (cor_main3_iii_uncond hlam hmu hprod hz hr hpair) hw_out'
  rw [hfixA, hfixB] at hxStar
  exact ⟨xStar, hxStar, hlim, hrad, hrate, hstep⟩

/-- Under `λ ≠ μ` and non-containment of `closedBall z ‖x₀ - z‖` in `A ∩ B`, the extrapolated
alternating-projection sequence converges Q-linearly to a point in `A ∩ B` with strictly positive
radicand and contraction factor `√(1 - (ε * thmMainDelta λ μ λ μ κ / (2 ν)) ^ 2) < 1`. -/
theorem cor_main4_iii [CompleteSpace H] {A B : Set H} {lam mu ε kap : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4) (hne : lam ≠ mu) {α : ℕ → ℝ} {x₀ z : H}
    (hz : z ∈ A ∩ B) (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε)) (hr : 0 < ‖x₀ - z‖)
    (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖, w ∉ A ∩ B) :
    ∃ xStar ∈ A ∩ B,
      Tendsto (relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
        (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * thmMainDelta lam mu lam mu kap /
        (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * thmMainDelta lam mu lam mu kap /
        (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
          (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * thmMainDelta lam mu lam mu kap /
          (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
            (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ k - xStar‖ := by
  obtain ⟨hT, hU, hfixA, hfixB⟩ :=
    proj_cutter_pair hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2.1 hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hw_out' : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖,
      w ∉ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
        Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rwa [hfixA, hfixB]
  obtain ⟨xStar, hxStar, hlim, hrad, hrate, hstep⟩ := thm_main2_iii_of_comp hT hU hlam hmu hprod
    hz' hε hα (cor_main3_iii hlam hmu hprod hne hz hr hpair) hw_out'
  rw [hfixA, hfixB] at hxStar
  exact ⟨xStar, hxStar, hlim, hrad, hrate, hstep⟩

/-- When `max {λ, μ} ≥ 2` and `λ μ < 4`, `λ ≠ μ` follows automatically, yielding Q-linear
convergence of the extrapolated alternating-projection sequence with strictly positive radicand. -/
theorem cor_main4_iii_of_two_le_max [CompleteSpace H] {A B : Set H} {lam mu ε kap : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4) (hmax : 2 ≤ max lam mu)
    {α : ℕ → ℝ} {x₀ z : H} (hz : z ∈ A ∩ B) (hε : 0 < ε) (hα : ∀ k, α k ∈ Set.Icc ε (2 - ε))
    (hr : 0 < ‖x₀ - z‖)
    (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z ‖x₀ - z‖))
    (hw_out : ∃ w ∈ Metric.closedBall z ‖x₀ - z‖, w ∉ A ∩ B) :
    ∃ xStar ∈ A ∩ B,
      Tendsto (relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
        (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀) atTop (𝓝 xStar) ∧
      0 < 1 - (ε * thmMainDelta lam mu lam mu kap /
        (2 * prodRelaxParam lam mu)) ^ 2 ∧
      Real.sqrt (1 - (ε * thmMainDelta lam mu lam mu kap /
        (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
          (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ (k + 1) - xStar‖ ≤
        Real.sqrt (1 - (ε * thmMainDelta lam mu lam mu kap /
          (2 * prodRelaxParam lam mu)) ^ 2) *
          ‖relaxedProdSeq lam mu (krasnoselskiiAvg lam (Optimization.metricProj A))
            (krasnoselskiiAvg mu (Optimization.metricProj B)) α x₀ k - xStar‖ := by
  have hne : lam ≠ mu := fun heq ↦ by
    subst heq; rw [max_self] at hmax; nlinarith
  exact cor_main4_iii hlam hmu hprod hne hz hε hα hr hpair hw_out

/-- Counterexample on `ℝ²` showing that the relaxed-projection Q-linear contraction factor equals
`1` when `λ = μ = 1`: for orthogonal lines `A = ℝ(1, 0)` and `B = ℝ(0, 1)` with `z = 0`,
`x₀ = (1, 0) ∉ A ∩ B`, `ε = 1`, and `κ = 2`, all hypotheses hold while `thmMainDelta 1 1 1 1 2 = 0`
and `√(1 - (1 * thmMainDelta 1 1 1 1 2 / (2 * ν(1, 1))) ^ 2) = 1`. -/
theorem cor_main4_iii_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]} : Set H)
    let x₀ : H := WithLp.toLp 2 ![(1 : ℝ), 0]
    let z : H := 0
    A ≠ B ∧ IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ z ∈ A ∩ B ∧ 0 < ‖x₀ - z‖ ∧
      x₀ ∈ Metric.closedBall z ‖x₀ - z‖ ∧ x₀ ∉ A ∩ B ∧
      IsLinearlyRegularSetPairOver 2 A B (Metric.closedBall z ‖x₀ - z‖) ∧
      thmMainDelta 1 1 1 1 2 = 0 ∧
      Real.sqrt (1 - ((1 : ℝ) * thmMainDelta 1 1 1 1 2 /
        (2 * prodRelaxParam 1 1)) ^ 2) = 1 := by
  intro H A B x₀ z
  obtain ⟨hAB_ne, hAc, hAv, hBc, hBv, hz, hpair, hδ0, -⟩ := cor_main3_iii_counterexample
  obtain ⟨-, -, -, -, -, hx₀_pos, hx₀_ball, hx₀_not, -, -, -, -, hrate1⟩ :=
    thm_main2_iii_counterexample
  have hx₀_norm : ‖x₀ - z‖ = 1 := by
    rw [sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg x₀])
  have hfixA : Function.fixedPoints (Optimization.metricProj A) = A :=
    fixedPoints_metricProj ⟨0, hz.1⟩ hAc hAv
  have hfixB : Function.fixedPoints (Optimization.metricProj B) = B :=
    fixedPoints_metricProj ⟨0, hz.2⟩ hBc hBv
  have hx₀_notAB : x₀ ∉ A ∩ B := by rwa [← hfixA, ← hfixB]
  exact ⟨hAB_ne, hAc, hAv, hBc, hBv, hz, hx₀_pos, hx₀_ball, hx₀_notAB, by rwa [hx₀_norm],
    hδ0, hrate1⟩

/-- The generalized Douglas–Rachford iteration with constant step size `ᾱ ∈ [ε̄, 1 + ρ - ε̄]`
(`ε̄ > 0`) inherits weak convergence unconditionally, norm convergence under regularity of `{A, B}`,
and Q-linear convergence with strictly positive radicand under `κ`-linear regularity of `{A, B}`
when `closedBall z ‖x₀ - z‖` is not contained in `A ∩ B`. -/
theorem rem_GRDM_a [CompleteSpace H] {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A)
    (hBc : IsClosed B) (hBv : Convex ℝ B) {lam mu barAlpha barEps : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4) (hba_eps : 0 < barEps)
    (hba : barAlpha ∈ Set.Icc barEps (1 + relaxExcessParam lam mu - barEps))
    {x₀ z : H} (hz : z ∈ A ∩ B) (hr : 0 < ‖x₀ - z‖) :
    let x := refProdSeq (krasnoselskiiAvg lam (Optimization.metricProj A))
      (krasnoselskiiAvg mu (Optimization.metricProj B)) (fun _ ↦ barAlpha) x₀
    let ε := barEps * prodRelaxParam lam mu
    (∃ xStar ∈ A ∩ B, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      (IsRegularSetPairOver A B (Metric.closedBall z ‖x₀ - z‖) →
        ∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar)) ∧
      (∀ kap : ℝ, IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z ‖x₀ - z‖) →
        (∃ w ∈ Metric.closedBall z ‖x₀ - z‖, w ∉ A ∩ B) →
        ∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar) ∧
          0 < 1 - (ε * thmMainDeltaStar lam mu lam mu kap /
            (2 * prodRelaxParam lam mu)) ^ 2 ∧
          Real.sqrt (1 - (ε * thmMainDeltaStar lam mu lam mu kap /
            (2 * prodRelaxParam lam mu)) ^ 2) < 1 ∧
          ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤
            Real.sqrt (1 - (ε * thmMainDeltaStar lam mu lam mu kap /
              (2 * prodRelaxParam lam mu)) ^ 2) * ‖x k - xStar‖) := by
  intro x ε
  obtain ⟨hε_pos, hα_mem, hseq_eq⟩ := (rem_refForXk_equiv hlam hmu hprod
    (krasnoselskiiAvg lam (Optimization.metricProj A))
    (krasnoselskiiAvg mu (Optimization.metricProj B)) x₀).2
    barEps (fun _ ↦ barAlpha) hba_eps (fun _ ↦ hba)
  dsimp only [x]
  rw [hseq_eq]
  refine ⟨cor_main4_i hAc hAv hBc hBv hlam hmu hprod hz hε_pos hα_mem hr,
    fun hpair ↦ cor_main4_ii hlam hmu hprod hz hε_pos hα_mem hr hpair,
    fun kap hpair hw_out ↦ cor_main4_iii_uncond hlam hmu hprod hz hε_pos hα_mem hr hpair hw_out⟩

/-- When `λ = μ = 2` (reflections), for `A = B = {0} ⊂ ℝ`, `ᾱ = 1/2`, and `x₀ = 1`, the
Douglas–Rachford sequence stays constant at `1 ∉ A ∩ B` and fails to converge to any point in
`A ∩ B`. -/
theorem rem_GRDM_b_counterexample :
    let A : Set ℝ := {(0 : ℝ)}
    let B : Set ℝ := {(0 : ℝ)}
    let x := refProdSeq (krasnoselskiiAvg 2 (Optimization.metricProj A))
      (krasnoselskiiAvg 2 (Optimization.metricProj B)) (fun _ ↦ (1 / 2 : ℝ)) (1 : ℝ)
    (0 : ℝ) ∈ A ∩ B ∧ (∀ k : ℕ, x k = 1) ∧ ¬ ∃ xStar ∈ A ∩ B, Tendsto x atTop (𝓝 xStar) := by
  intro A B x
  have hproj (y : ℝ) : Optimization.metricProj {(0 : ℝ)} y = 0 :=
    Optimization.metricProj_mem (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0) y
  have hconst (k : ℕ) : x k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [x] at ih ⊢
        rw [refProdSeq_succ, ih, krasnoselskiiAvg_apply, hproj, krasnoselskiiAvg_apply, hproj]
        norm_num
  refine ⟨⟨rfl, rfl⟩, hconst, ?_⟩
  rintro ⟨xStar, hxStar, hlim⟩
  have hx1 : xStar = 1 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
  have hx0 : xStar = 0 := hxStar.1
  linarith

end MainConvergence

end Papers.arxiv_2502_06642
