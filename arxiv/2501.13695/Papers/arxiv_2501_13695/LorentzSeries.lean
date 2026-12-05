module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13695.CompleteMonotonicity

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2: Power-Series Expansion of `e₂(a - s • w) ^ (-β)` Along Lorentz Rays

Helper module for `LorentzExtension.lean` proving the Taylor series convergence of
`s ↦ elemSymmTwo4 (a - s • w) ^ (-β)` for points in the open forward Lorentz cone `lorentzOpenX`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology
open scoped ContDiff NNReal ENNReal

section LorentzSeries

private def hadamardU0_s (x : Fin 4 → ℝ) : ℝ := (x 0 + x 1 + x 2 + x 3) / 2

/-- Open forward Lorentz cone `{y ∈ ℝ⁴ | (y₀ + y₁ + y₂ + y₃)/2 > 0 ∧ e₂(y) > 0}`. -/
def lorentzOpenX : Set (Fin 4 → ℝ) :=
  {y | 0 < (y 0 + y 1 + y 2 + y 3) / 2 ∧ 0 < elemSymmTwo4 y}

/-- Membership characterization for `lorentzOpenX`. -/
theorem mem_lorentzOpenX {y : Fin 4 → ℝ} :
    y ∈ lorentzOpenX ↔ 0 < (y 0 + y 1 + y 2 + y 3) / 2 ∧ 0 < elemSymmTwo4 y := Iff.rfl

private lemma elemSymmTwo4_nonpos_of_sum_zero {x : Fin 4 → ℝ}
    (h0 : x 0 + x 1 + x 2 + x 3 = 0) : elemSymmTwo4 x ≤ 0 := by
  have hsq : 2 * elemSymmTwo4 x = (x 0 + x 1 + x 2 + x 3) ^ 2 -
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    rw [elemSymmTwo4_def]; ring
  rw [h0] at hsq
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma eventuallyEq_iteratedFDeriv_s {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (n : ℕ) (h : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hrec : ∀ m : ℕ, iteratedFDeriv ℝ m f =ᶠ[𝓝 x] iteratedFDeriv ℝ m g := fun m ↦ by
    induction m with
    | zero =>
      filter_upwards [h] with y hy
      ext _; simp only [iteratedFDeriv_zero_apply, hy]
    | succ m ih =>
      have hfd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hfd] with y hy
      rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply, Function.comp_apply, hy]
  exact (hrec n).self_of_nhds

private lemma hasSum_one_sub_div_rpow {β r : ℝ} (hr : 1 < r) :
    let g : ℝ → ℝ := fun s ↦ (1 - s / r) ^ (-β)
    Summable (fun n : ℕ ↦ ‖(n.factorial : ℝ)⁻¹ * iteratedDeriv n g 0‖) ∧
      HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * iteratedDeriv n g 0) ((1 - 1 / r) ^ (-β)) := by
  intro g
  let u : ℝ →L[ℝ] ℝ := (-r⁻¹) • ContinuousLinearMap.id ℝ ℝ
  have hu_norm : ‖u‖ = r⁻¹ := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (by linarith))]
  have hbase : HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 + z) ^ (-β)) (binomialSeries ℝ (-β))
      (u 0) 1 := by
    simpa only [map_zero] using Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -β)
  have hfps := hbase.compContinuousLinearMap (u := u)
  have hcomp : (fun z : ℝ ↦ (1 + z) ^ (-β)) ∘ (u : ℝ → ℝ) = g := by
    ext s; simp only [Function.comp_apply, g, u, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; congr 1; ring
  rw [hcomp] at hfps
  have h1_mem : (1 : ℝ) ∈ Metric.eball (0 : ℝ) (1 / ‖u‖ₑ) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one, ← ofReal_norm, hu_norm,
      ENNReal.ofReal_inv_of_pos (by linarith), one_div, inv_inv]
    exact ENNReal.one_lt_ofReal.mpr hr
  have hterm : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n g 0 (fun _ ↦ (1 : ℝ)) =
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n g 0 := fun n ↦ by
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]; simp [smul_eq_mul]
  have hcoeff : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ * iteratedDeriv n g 0 =
      ((binomialSeries ℝ (-β)).compContinuousLinearMap u) n (fun _ ↦ (1 : ℝ)) := fun n ↦ by
    have h1 := hfps.factorial_smul (y := (1 : ℝ)) n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h1
    simp only [Finset.prod_const_one, one_smul, nsmul_eq_mul] at h1
    rw [← h1, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  refine ⟨?_, by simpa only [zero_add, hterm, g] using hfps.hasSum_iteratedFDeriv h1_mem⟩
  simp_rw [hcoeff]
  exact ((binomialSeries ℝ (-β)).compContinuousLinearMap u).summable_norm_apply
    (lt_of_lt_of_le (Metric.mem_eball.mp h1_mem) hfps.r_le)

private lemma contDiffAt_one_sub_div_rpow (n : ℕ) (β r : ℝ) :
    ContDiffAt ℝ (n : ℕ∞) (fun s : ℝ ↦ (1 - s / r) ^ (-β)) 0 := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ 1 - s / r) 0 :=
    contDiffAt_const.sub (contDiffAt_id.div_const r)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (1 - s / r) ^ (-β)) 0 :=
    h1.rpow_const_of_ne (by norm_num : (1 : ℝ) - 0 / r ≠ 0)
  exact h2.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma hasSum_iteratedDeriv_mul_one_sub_div_rpow {β r₁ r₂ : ℝ} (hr₁ : 1 < r₁)
    (hr₂ : 1 < r₂) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ *
        iteratedDeriv n (fun s : ℝ ↦ (1 - s / r₁) ^ (-β) * (1 - s / r₂) ^ (-β)) 0)
      ((1 - 1 / r₁) ^ (-β) * (1 - 1 / r₂) ^ (-β)) := by
  let g₁ : ℝ → ℝ := fun s ↦ (1 - s / r₁) ^ (-β)
  let g₂ : ℝ → ℝ := fun s ↦ (1 - s / r₂) ^ (-β)
  obtain ⟨hsn₁, hhs₁⟩ := hasSum_one_sub_div_rpow (β := β) hr₁
  obtain ⟨hsn₂, hhs₂⟩ := hasSum_one_sub_div_rpow (β := β) hr₂
  have hcp := hasSum_sum_range_mul_of_summable_norm hsn₁ hsn₂
  rw [hhs₁.tsum_eq, hhs₂.tsum_eq] at hcp
  refine hcp.congr_fun fun n ↦ ?_
  change (n.factorial : ℝ)⁻¹ * iteratedDeriv n (g₁ * g₂) 0 =
    ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g₁ 0) *
      (((n - k).factorial : ℝ)⁻¹ * iteratedDeriv (n - k) g₂ 0)
  rw [iteratedDeriv_mul (contDiffAt_one_sub_div_rpow n β r₁)
    (contDiffAt_one_sub_div_rpow n β r₂), Finset.mul_sum]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hcast : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hchoose : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    field_simp [hkf, hnkf]; linarith
  have hscal : (n.factorial : ℝ)⁻¹ * (n.choose k : ℝ) =
      (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹ := by
    rw [hchoose]; field_simp [hnf, hkf, hnkf]
  calc (n.factorial : ℝ)⁻¹ *
        ((n.choose k : ℝ) * iteratedDeriv k g₁ 0 * iteratedDeriv (n - k) g₂ 0)
      = ((n.factorial : ℝ)⁻¹ * (n.choose k : ℝ)) *
          (iteratedDeriv k g₁ 0 * iteratedDeriv (n - k) g₂ 0) := by ring
    _ = ((k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
          (iteratedDeriv k g₁ 0 * iteratedDeriv (n - k) g₂ 0) := by rw [hscal]
    _ = ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g₁ 0) *
          (((n - k).factorial : ℝ)⁻¹ * iteratedDeriv (n - k) g₂ 0) := by ring

private lemma exists_roots_elemSymmTwo4_line {y : Fin 4 → ℝ} (hy : y ∈ lorentzOpenX) :
    let w : Fin 4 → ℝ := fun i ↦ max 1 (2 - y i)
    let a : Fin 4 → ℝ := y + w
    0 < elemSymmTwo4 a ∧ ∃ r₁ r₂ : ℝ, 1 < r₁ ∧ 1 < r₂ ∧
      ∀ s : ℝ, elemSymmTwo4 (a - s • w) = elemSymmTwo4 a * (1 - s / r₁) * (1 - s / r₂) := by
  intro w a
  have hw_pos : w ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun i ↦
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have ha_pos : a ∈ (piPosCone 4 : Set (Fin 4 → ℝ)) := fun i ↦ by
    have hle : 2 - y i ≤ w i := le_max_right 1 (2 - y i); change 0 < y i + w i; linarith
  let c₀ : ℝ := elemSymmTwo4 a
  let c₂ : ℝ := elemSymmTwo4 w
  let c₁ : ℝ := -(a 0 * w 1 + w 0 * a 1 + a 0 * w 2 + w 0 * a 2 + a 0 * w 3 + w 0 * a 3 +
    a 1 * w 2 + w 1 * a 2 + a 1 * w 3 + w 1 * a 3 + a 2 * w 3 + w 2 * a 3)
  have hq_poly : ∀ s : ℝ, elemSymmTwo4 (a - s • w) = c₀ + c₁ * s + c₂ * s ^ 2 := fun s ↦ by
    simp only [c₀, c₁, c₂, elemSymmTwo4_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]; rw [elemSymmTwo4_def]; nlinarith [ha_pos 0, ha_pos 1, ha_pos 2, ha_pos 3]
  have hc₂ : 0 < c₂ := by
    dsimp only [c₂]; rw [elemSymmTwo4_def]; nlinarith [hw_pos 0, hw_pos 1, hw_pos 2, hw_pos 3]
  have hu0_w : 0 < hadamardU0_s w := by
    unfold hadamardU0_s; linarith [hw_pos 0, hw_pos 1, hw_pos 2, hw_pos 3]
  let sstar : ℝ := hadamardU0_s a / hadamardU0_s w
  have hsstar_gt : 1 < sstar := by
    have hu0_a : hadamardU0_s a = hadamardU0_s y + hadamardU0_s w := by
      simp only [a, hadamardU0_s, Pi.add_apply]; ring
    dsimp [sstar]; rw [hu0_a, one_lt_div hu0_w]; linarith [show 0 < hadamardU0_s y from hy.1]
  have hq_star : elemSymmTwo4 (a - sstar • w) ≤ 0 := by
    have hu0_star : hadamardU0_s (a - sstar • w) = 0 := by
      rw [show hadamardU0_s (a - sstar • w) = hadamardU0_s a - sstar * hadamardU0_s w by
        simp only [hadamardU0_s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
      dsimp [sstar]; field_simp [hu0_w.ne']; ring
    exact elemSymmTwo4_nonpos_of_sum_zero (by
      unfold hadamardU0_s at hu0_star; linarith)
  have hdisc : 0 ≤ c₁ ^ 2 - 4 * c₂ * c₀ := by
    have := hq_poly sstar; nlinarith [sq_nonneg (2 * c₂ * sstar + c₁)]
  set D := Real.sqrt (c₁ ^ 2 - 4 * c₂ * c₀)
  have hD : D ^ 2 = c₁ ^ 2 - 4 * c₂ * c₀ := Real.sq_sqrt hdisc
  let r₁ : ℝ := (-c₁ - D) / (2 * c₂)
  let r₂ : ℝ := (-c₁ + D) / (2 * c₂)
  have hfact : ∀ s : ℝ, elemSymmTwo4 (a - s • w) = c₂ * (r₁ - s) * (r₂ - s) := fun s ↦ by
    rw [hq_poly s]; dsimp [r₁, r₂]; field_simp [hc₂.ne']; linear_combination hD
  have hr₁_le_r₂ : r₁ ≤ r₂ := div_le_div_of_nonneg_right
    (by linarith [Real.sqrt_nonneg (c₁ ^ 2 - 4 * c₂ * c₀)]) (by linarith)
  have hprod_le : (r₁ - sstar) * (r₂ - sstar) ≤ 0 := by nlinarith [hfact sstar]
  have hstar_le_r₂ : sstar ≤ r₂ := by by_contra h; push Not at h; nlinarith
  have hr₂_gt1 : 1 < r₂ := lt_of_lt_of_le hsstar_gt hstar_le_r₂
  have ha1 : a - (1 : ℝ) • w = y := by ext i; simp [a]
  have hr₁_gt1 : 1 < r₁ := by
    have h1 : elemSymmTwo4 y = (c₂ * (r₂ - 1)) * (r₁ - 1) := by
      have := hfact 1; rw [ha1] at this; linarith
    have hpos_prod : 0 < c₂ * (r₂ - 1) := mul_pos hc₂ (by linarith)
    nlinarith [hy.2]
  refine ⟨hc₀, r₁, r₂, hr₁_gt1, hr₂_gt1, fun s ↦ ?_⟩
  have hc₀_eq : c₂ * r₁ * r₂ = elemSymmTwo4 a := by linarith [hfact 0, hq_poly 0]
  rw [hfact s, ← hc₀_eq]
  field_simp [(zero_lt_one.trans hr₁_gt1).ne', (zero_lt_one.trans hr₂_gt1).ne']

theorem hasSum_iteratedDeriv_elemSymmTwo4_line {β : ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ lorentzOpenX) :
    let w : Fin 4 → ℝ := fun i ↦ max 1 (2 - y i)
    let a : Fin 4 → ℝ := y + w
    HasSum (fun n : ℕ ↦
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun s : ℝ ↦ elemSymmTwo4 (a - s • w) ^ (-β)) 0)
      (elemSymmTwo4 y ^ (-β)) := by
  intro w a
  obtain ⟨hc₀, r₁, r₂, hr₁_gt1, hr₂_gt1, hfact_norm⟩ := exists_roots_elemSymmTwo4_line hy
  have ha1 : a - (1 : ℝ) • w = y := by ext i; simp [a]
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt1
  have hcp := (hasSum_iteratedDeriv_mul_one_sub_div_rpow (β := β) hr₁_gt1 hr₂_gt1).mul_left
    (elemSymmTwo4 a ^ (-β))
  have heq_nhds : (fun s : ℝ ↦ elemSymmTwo4 (a - s • w) ^ (-β)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ elemSymmTwo4 a ^ (-β) * ((1 - s / r₁) ^ (-β) * (1 - s / r₂) ^ (-β)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have h1 : 0 < 1 - s / r₁ := sub_pos.mpr ((div_lt_one hr₁_pos).mpr
      (lt_of_le_of_lt (le_abs_self s) (lt_trans hs hr₁_gt1)))
    have h2 : 0 < 1 - s / r₂ := sub_pos.mpr ((div_lt_one hr₂_pos).mpr
      (lt_of_le_of_lt (le_abs_self s) (lt_trans hs hr₂_gt1)))
    rw [hfact_norm s, mul_assoc, Real.mul_rpow hc₀.le (mul_pos h1 h2).le,
      Real.mul_rpow h1.le h2.le]
  have hval_eq : elemSymmTwo4 a ^ (-β) * ((1 - 1 / r₁) ^ (-β) * (1 - 1 / r₂) ^ (-β)) =
      elemSymmTwo4 y ^ (-β) := by
    have h1 : 0 < 1 - 1 / r₁ := sub_pos.mpr ((div_lt_one hr₁_pos).mpr hr₁_gt1)
    have h2 : 0 < 1 - 1 / r₂ := sub_pos.mpr ((div_lt_one hr₂_pos).mpr hr₂_gt1)
    rw [← Real.mul_rpow h1.le h2.le, ← Real.mul_rpow hc₀.le (mul_pos h1 h2).le, ← mul_assoc,
      ← hfact_norm 1, ha1]
  rw [hval_eq] at hcp
  refine hcp.congr_fun fun n ↦ ?_
  have h1 := congrArg (fun M ↦ M (fun _ ↦ (1 : ℝ))) (eventuallyEq_iteratedFDeriv_s n heq_nhds)
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at h1
  rw [h1, iteratedDeriv_const_mul_field]; ring


end LorentzSeries

end Papers.arxiv_2501_13695
