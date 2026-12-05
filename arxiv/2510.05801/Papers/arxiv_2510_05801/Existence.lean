module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.Analysis.Holder.Integral.Noncompactness
public import Papers.arxiv_2510_05801.OperatorNorm

import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.ODE.Gronwall

/-!
# Compactness, Continuity, and Existence Theory in Integral-Hölder Spaces

Noncompactness and compactness properties of the nonlinear Volterra operator `volterraOpJ` on
`IntegralHolder.IntegralHolderSpace α β`, continuity on `C(unitInterval, ℝ)` and
`IntegralHolder.IntegralHolderSpace α β`, Schauder closed-ball and global Grönwall–Schauder
existence theorems for nonlinear Volterra integral equations, and homogeneity scaling witnesses.

## Main declarations

* `Papers.arxiv_2510_05801.counterexample_prop2_literal_scaling`: homogeneity witness on small
  and large closed balls in `IntegralHolderSpace α β` (`α < 1`, `α < β`) showing that
  `tailModulusSupReal` scales as `χ(X) ^ (β / α)` rather than linearly in `χ(X)`.
* `Papers.arxiv_2510_05801.isBounded_volterraOpJ_image`,
  `Papers.arxiv_2510_05801.tailModulusSup_volterraOpJ_image_eq_zero`,
  `Papers.arxiv_2510_05801.tailModulusSup_volterraOpJ_image_subset_closedBall_eq_zero`,
  `Papers.arxiv_2510_05801.hausdorffNoncompactness_volterraOpJ_image_eq_zero`,
  `Papers.arxiv_2510_05801.isCompact_closure_volterraOpJ_image`: relative compactness and
  vanishing tail modulus of `volterraOpJ '' X` for bounded subsets `X` of
  `IntegralHolderSpace α β`.
* `Papers.arxiv_2510_05801.integralHolderFunctional_volterraOp_sub_le_of_bound`,
  `Papers.arxiv_2510_05801.norm_volterraOpJ_sub_le_of_bound`,
  `Papers.arxiv_2510_05801.norm_volterraOpJ_sub_le_supNorm`,
  `Papers.arxiv_2510_05801.norm_volterraOpJ_sub_le`,
  `Papers.arxiv_2510_05801.continuous_volterraOp`,
  `Papers.arxiv_2510_05801.continuous_volterraOpJ`: difference norm bounds and continuity of
  `volterraOp` and `volterraOpJ` without continuity assumptions on the nonlinearity modulus `φ`.
* `Papers.arxiv_2510_05801.exists_integralHolder_solution_closedBall`,
  `Papers.arxiv_2510_05801.exists_integralHolder_solution_closedBall_exact`,
  `Papers.arxiv_2510_05801.norm_le_of_isVolterraSolution`,
  `Papers.arxiv_2510_05801.exists_integralHolder_solution`: Schauder existence in an invariant
  closed ball, a priori uniform Grönwall bound for continuous solutions, and unconditional global
  existence in `IntegralHolderSpace α β` via truncation and Grönwall's inequality.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * Proposition 2 (`\cite{appell2021holder}`, lines 286–295):
    `IntegralHolder.hausdorffNoncompactness_rpow_bounds_tailModulusSupReal` (imported from
    `PaperLib.Analysis.Holder.Integral.Noncompactness`),
    `Papers.arxiv_2510_05801.counterexample_prop2_literal_scaling`.
  * `\label{prop:Noncompactness}`:
    `Papers.arxiv_2510_05801.tailModulusSup_volterraOpJ_image_eq_zero`,
    `Papers.arxiv_2510_05801.tailModulusSup_volterraOpJ_image_subset_closedBall_eq_zero`,
    `Papers.arxiv_2510_05801.hausdorffNoncompactness_volterraOpJ_image_eq_zero`,
    `Papers.arxiv_2510_05801.isCompact_closure_volterraOpJ_image`.
  * `\label{thm:Existence}` and difference bounds (lines 324–360):
    `Papers.arxiv_2510_05801.norm_volterraOpJ_sub_le`,
    `Papers.arxiv_2510_05801.continuous_volterraOpJ`,
    `Papers.arxiv_2510_05801.exists_integralHolder_solution_closedBall`,
    `Papers.arxiv_2510_05801.exists_integralHolder_solution_closedBall_exact`,
    `Papers.arxiv_2510_05801.norm_le_of_isVolterraSolution`,
    `Papers.arxiv_2510_05801.exists_integralHolder_solution`.

## Formalization Notes

* In `arXiv:2510.05801v1`, Proposition 2 (line 293) prints
  `2 ^ (-β / α) * χ(X) ≤ c(X) ≤ 2 ^ (β / α) * χ(X)` with linear `χ(X)` instead of
  `χ(X) ^ (β / α)`; for `α < 1` and `α < β`, `counterexample_prop2_literal_scaling` exhibits small
  and large closed balls violating the literal lower and upper inequalities respectively, while
  `IntegralHolder.hausdorffNoncompactness_rpow_bounds_tailModulusSupReal` establishes the
  homogeneous `χ(X) ^ (β / α)` bounds.
* In `arXiv:2510.05801v1`, the proof of `\label{thm:Existence}` (line 359) invokes continuity of
  `φ` at `0` (with `φ(0) = 0`), which is not assumed in `\eqref{eqn:AssumF}`; for continuous
  `f : C(unitInterval × ℝ, ℝ)`, `continuous_volterraOpJ` proves continuity of `volterraOpJ`
  directly via compact-open Nemytskii continuity without extra assumptions on `φ`, and
  `exists_integralHolder_solution` removes the invariant-ball radius hypothesis
  `\eqref{eqn:AssumR0}` via linear growth (`IsAdmissibleNonlinearity.abs_apply_le_linear`) and
  Grönwall's inequality.
-/

public section

namespace Papers.arxiv_2510_05801

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Scaling witness for the Appell tail-modulus comparison -/

section ScalingWitness

/-- For `0 < α < 1` and `α < β` (`1 < β / α`), there exist nonempty bounded closed balls `X_small`
and `X_large` in `IntegralHolderSpace α β` such that
`tailModulusSupReal α β X_small < 2 ^ (-(β / α)) * hausdorffNoncompactness X_small` and
`2 ^ (β / α) * hausdorffNoncompactness X_large < tailModulusSupReal α β X_large`, showing that
both two-sided comparisons between `c(X)` and `χ(X)` require the homogeneous exponent `β / α`. -/
theorem counterexample_prop2_literal_scaling {α β : ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1) (hαβ : α < β) :
    (∃ X_small : Set (IntegralHolder.IntegralHolderSpace α β),
      Bornology.IsBounded X_small ∧ X_small.Nonempty ∧
        IntegralHolder.tailModulusSupReal α β X_small <
          (2 : ℝ) ^ (-(β / α)) * Metric.hausdorffNoncompactness X_small) ∧
    (∃ X_large : Set (IntegralHolder.IntegralHolderSpace α β),
      Bornology.IsBounded X_large ∧ X_large.Nonempty ∧
        (2 : ℝ) ^ (β / α) * Metric.hausdorffNoncompactness X_large <
          IntegralHolder.tailModulusSupReal α β X_large) := by
  have hα0 : 0 < α := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hq : 0 < β / α - 1 := sub_pos.mpr ((one_lt_div hα0).mpr hαβ)
  refine ⟨?_, ?_⟩
  · let u : ℝ := (2 : ℝ) ^ (-(β / α)) / 2
    have hu : 0 < u := half_pos (Real.rpow_pos_of_pos zero_lt_two _)
    let r₁ : ℝ := u ^ (1 / (β / α - 1))
    have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos hu _
    refine ⟨Metric.closedBall 0 r₁, Metric.isBounded_closedBall,
      Metric.nonempty_closedBall.mpr hr₁.le, ?_⟩
    have hχ₁ := IntegralHolder.hausdorffNoncompactness_closedBall_integralHolderSpace
      (α := α) (β := β) hα1 hr₁
    have hc₁ := (IntegralHolder.tailModulusSupReal_closedBall_bounds
      (α := α) (β := β) hα1 hr₁).2
    have hr₁_q : r₁ ^ (β / α - 1) = u := by
      dsimp [r₁]; rw [← Real.rpow_mul hu.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hr₁_p : r₁ ^ (β / α) = u * r₁ := by
      rw [show β / α = (β / α - 1) + 1 by ring, Real.rpow_add hr₁, Real.rpow_one, hr₁_q]
    rw [hχ₁]
    exact hc₁.trans_lt (hr₁_p.trans_lt (mul_lt_mul_of_pos_right
      (half_lt_self (Real.rpow_pos_of_pos zero_lt_two _)) hr₁))
  · let v : ℝ := 2 * (2 : ℝ) ^ (2 * (β / α))
    have hv : 0 < v := mul_pos zero_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
    let r₂ : ℝ := v ^ (1 / (β / α - 1))
    have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos hv _
    refine ⟨Metric.closedBall 0 r₂, Metric.isBounded_closedBall,
      Metric.nonempty_closedBall.mpr hr₂.le, ?_⟩
    have hχ₂ := IntegralHolder.hausdorffNoncompactness_closedBall_integralHolderSpace
      (α := α) (β := β) hα1 hr₂
    have hc₂ := (IntegralHolder.tailModulusSupReal_closedBall_bounds
      (α := α) (β := β) hα1 hr₂).1
    have hr₂_q : r₂ ^ (β / α - 1) = v := by
      dsimp [r₂]; rw [← Real.rpow_mul hv.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hr₂_pow : r₂ ^ (β / α) = v * r₂ := by
      rw [show β / α = (β / α - 1) + 1 by ring, Real.rpow_add hr₂, Real.rpow_one, hr₂_q]
    have hr₂_p : (2 : ℝ) ^ (-(β / α)) * r₂ ^ (β / α) = 2 * ((2 : ℝ) ^ (β / α) * r₂) := by
      rw [hr₂_pow]
      dsimp [v]
      calc (2 : ℝ) ^ (-(β / α)) * (2 * (2 : ℝ) ^ (2 * (β / α)) * r₂)
          = 2 * ((2 : ℝ) ^ (-(β / α)) * (2 : ℝ) ^ (2 * (β / α))) * r₂ := by ring
        _ = 2 * (2 : ℝ) ^ (-(β / α) + 2 * (β / α)) * r₂ := by
            rw [← Real.rpow_add zero_lt_two]
        _ = 2 * ((2 : ℝ) ^ (β / α) * r₂) := by
            rw [show -(β / α) + 2 * (β / α) = β / α by ring, mul_assoc]
    have hpos : 0 < (2 : ℝ) ^ (β / α) * r₂ :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hr₂
    rw [hχ₂]
    exact (by linarith : (2 : ℝ) ^ (β / α) * r₂ < 2 * ((2 : ℝ) ^ (β / α) * r₂)).trans_le
      (hr₂_p.symm.trans_le hc₂)

end ScalingWitness

/-! ### Relative compactness of `volterraOpJ '' X` -/

section Noncompactness

private lemma embeddingConst_nonneg (α β : ℝ) [IntegralHolder.IsIntegralHolderExponent α β] :
    0 ≤ IntegralHolder.embeddingConst α β :=
  (zero_lt_one.trans (IntegralHolder.one_lt_embeddingConst
    (IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β))
    (IntegralHolder.IsIntegralHolderExponent.alpha_le_one (α := α) (β := β))
    (IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)))).le

/-- `volterraOpJ` maps every bounded subset `X` of `IntegralHolderSpace α β` to a bounded subset. -/
theorem isBounded_volterraOpJ_image {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {X : Set (IntegralHolder.IntegralHolderSpace α β)} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded (volterraOpJ hα1 hρ hG hf '' X) := by
  obtain ⟨R, hR⟩ := hX.subset_closedBall (0 : IntegralHolder.IntegralHolderSpace α β)
  let r : ℝ := max R 0
  have hr : 0 ≤ r := le_max_right R 0
  have hemb_nn : 0 ≤ IntegralHolder.embeddingConst α β := embeddingConst_nonneg α β
  let B : ℝ :=
    (φ (IntegralHolder.embeddingConst α β * r) + zeroSliceSup f) *
      volterraNormConst α β K_G ‖G‖ ρ
  refine (Metric.isBounded_closedBall
    (x := (0 : IntegralHolder.IntegralHolderSpace α β)) (r := B)).subset ?_
  rintro _ ⟨x, hxX, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_le : ‖x‖ ≤ r := (mem_closedBall_zero_iff.mp (hR hxX)).trans (le_max_left R 0)
  have hφ : φ (IntegralHolder.embeddingConst α β * ‖x‖) ≤
      φ (IntegralHolder.embeddingConst α β * r) :=
    hf.1 (mul_nonneg hemb_nn (norm_nonneg x)) (mul_nonneg hemb_nn hr)
      (mul_le_mul_of_nonneg_left hx_le hemb_nn)
  exact (norm_volterraOpJ_le hα1 hρ hG hf le_rfl le_rfl x).trans
    (mul_le_mul_of_nonneg_right (add_le_add hφ le_rfl) (volterraNormConst_nonneg α β K_G ‖G‖ ρ))

/-- For every bounded subset `X` of `IntegralHolderSpace α β`, the Appell tail modulus of the image
`volterraOpJ hα1 hρ hG hf '' X` vanishes. -/
theorem tailModulusSup_volterraOpJ_image_eq_zero {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {X : Set (IntegralHolder.IntegralHolderSpace α β)} (hX : Bornology.IsBounded X) :
    IntegralHolder.tailModulusSup α β (volterraOpJ hα1 hρ hG hf '' X) = 0 := by
  have hα := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hβ := IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  have hαβ := IntegralHolder.IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)
  obtain ⟨R, hR⟩ := hX.subset_closedBall (0 : IntegralHolder.IntegralHolderSpace α β)
  have hemb_nn : 0 ≤ IntegralHolder.embeddingConst α β := embeddingConst_nonneg α β
  let M : ℝ := IntegralHolder.embeddingConst α β * max R 0
  have hM_nn : 0 ≤ M := mul_nonneg hemb_nn (le_max_right R 0)
  let C : ℝ := (φ M + zeroSliceSup f) ^ (β / α)
  have hsup : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      IntegralHolder.tailModulusSup α β (volterraOpJ hα1 hρ hG hf '' X) ≤
        ENNReal.ofReal C * volterraKernelFactor α β K_G ‖G‖ ρ s := fun s hs ↦ by
    rw [IntegralHolder.tailModulusSup_def]
    refine (iInf₂_le s hs.1).trans (iSup₂_le ?_)
    rintro _ ⟨x, hxX, rfl⟩
    rw [toContinuousMap_volterraOpJ]
    have hnorm_le : ‖x.toContinuousMap‖ ≤ M :=
      x.norm_toContinuousMap_le.trans (mul_le_mul_of_nonneg_left
        ((mem_closedBall_zero_iff.mp (hR hxX)).trans (le_max_left R 0)) hemb_nn)
    have hφ_le : φ ‖x.toContinuousMap‖ + zeroSliceSup f ≤ φ M + zeroSliceSup f :=
      add_le_add (hf.1 (norm_nonneg _) hM_nn hnorm_le) le_rfl
    have hbase_nn : 0 ≤ φ ‖x.toContinuousMap‖ + zeroSliceSup f :=
      add_nonneg (hf.phi_nonneg (norm_nonneg _)) (zeroSliceSup_nonneg f)
    have hrpow : (φ ‖x.toContinuousMap‖ + zeroSliceSup f) ^ (β / α) ≤ C :=
      Real.rpow_le_rpow hbase_nn hφ_le (div_pos hβ hα).le
    exact (integralHolderFunctional_volterraOp_le hα hαβ hG hf x.toContinuousMap le_rfl le_rfl
      ⟨hs.1.le, hs.2.le⟩).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrpow) bot_le)
  have hlim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal C * volterraKernelFactor α β K_G ‖G‖ ρ s)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (tendsto_volterraKernelFactor_nhdsWithin_zero hα1 hρ hG.K_G_nonneg (norm_nonneg G))
      (Or.inr ENNReal.ofReal_ne_top)
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsup))

/-- Subset-of-ball specialization of `tailModulusSup_volterraOpJ_image_eq_zero`: for any radius
`r₀ : ℝ` and `X ⊆ Metric.closedBall 0 r₀`, `tailModulusSup α β (volterraOpJ '' X) = 0`. -/
theorem tailModulusSup_volterraOpJ_image_subset_closedBall_eq_zero {α β K_G r₀ : ℝ}
    {ρ φ : ℝ → ℝ} [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {X : Set (IntegralHolder.IntegralHolderSpace α β)} (hX : X ⊆ Metric.closedBall 0 r₀) :
    IntegralHolder.tailModulusSup α β (volterraOpJ hα1 hρ hG hf '' X) = 0 :=
  tailModulusSup_volterraOpJ_image_eq_zero hα1 hρ hG hf (Metric.isBounded_closedBall.subset hX)

/-- For every bounded subset `X` of `IntegralHolderSpace α β`, the Hausdorff measure of
noncompactness of `volterraOpJ hα1 hρ hG hf '' X` vanishes. -/
theorem hausdorffNoncompactness_volterraOpJ_image_eq_zero {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {X : Set (IntegralHolder.IntegralHolderSpace α β)} (hX : Bornology.IsBounded X) :
    Metric.hausdorffNoncompactness (volterraOpJ hα1 hρ hG hf '' X) = 0 :=
  (IntegralHolder.tailModulusSup_eq_zero_iff_hausdorffNoncompactness_eq_zero
    (isBounded_volterraOpJ_image hα1 hρ hG hf hX)).mp
    (tailModulusSup_volterraOpJ_image_eq_zero hα1 hρ hG hf hX)

/-- `volterraOpJ` is a compact nonlinear operator on `IntegralHolderSpace α β`: for every bounded
subset `X`, `closure (volterraOpJ hα1 hρ hG hf '' X)` is compact. -/
theorem isCompact_closure_volterraOpJ_image {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {X : Set (IntegralHolder.IntegralHolderSpace α β)} (hX : Bornology.IsBounded X) :
    IsCompact (closure (volterraOpJ hα1 hρ hG hf '' X)) :=
  (IntegralHolder.isCompact_closure_iff_tailModulusSup_eq_zero
    (isBounded_volterraOpJ_image hα1 hρ hG hf hX)).mpr
    (tailModulusSup_volterraOpJ_image_eq_zero hα1 hρ hG hf hX)

end Noncompactness

/-! ### Difference norm bounds and continuity of `volterraOp` and `volterraOpJ` -/

section Continuity

/-- Integral-Hölder functional bound for differences `volterraOp G f x - volterraOp G f y` on
`s ∈ [0, 1]` under a uniform state-increment bound `|f(u, x(u)) - f(u, y(u))| ≤ B`. -/
theorem integralHolderFunctional_volterraOp_sub_le_of_bound {α β K_G M_G B s : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) [IntegralHolder.IsModulusOfContinuity ρ]
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G) (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} {x y : C(unitInterval, ℝ)} (hB : 0 ≤ B)
    (hsub : ∀ u : unitInterval, |f (u, x u) - f (u, y u)| ≤ B) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegralHolder.integralHolderFunctional α β (volterraOp G f x - volterraOp G f y) s ≤
      ENNReal.ofReal (B ^ (β / α)) * volterraKernelFactor α β K_G M_G ρ s := by
  have hp : 0 ≤ β / α := (div_pos (hα.trans_le hαβ) hα).le
  have hMG0 : 0 ≤ M_G := (norm_nonneg G).trans hMG
  rw [IntegralHolder.integralHolderFunctional_def,
    IntegralHolder.integralHolderFunctionalOn_def, volterraKernelFactor_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)
  have hmod : (volterraOp G f x - volterraOp G f y).modulusOfContinuity σ ≤
      B * (K_G * ρ σ + σ * M_G) :=
    (modulusOfContinuity_volterraOp_sub_le hG hB hsub ⟨hσ.1, hσ.2.trans hs.2⟩).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMG hσ.1.le)) hB)
  have hker_nn : 0 ≤ K_G * ρ σ + σ * M_G :=
    add_nonneg (mul_nonneg hG.K_G_nonneg
      (IntegralHolder.IsModulusOfContinuity.nonneg_of_nonneg hσ.1.le))
      (mul_nonneg hσ.1.le hMG0)
  have hrpow : ((volterraOp G f x - volterraOp G f y).modulusOfContinuity σ) ^ (β / α) ≤
      B ^ (β / α) * (K_G * ρ σ + σ * M_G) ^ (β / α) :=
    (Real.rpow_le_rpow ((volterraOp G f x - volterraOp G f y).modulusOfContinuity_nonneg σ)
      hmod hp).trans_eq (Real.mul_rpow hB hker_nn)
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hσ.1.le (-(β + 1)))
  refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
  rw [← mul_assoc, mul_comm (σ ^ (-(β + 1))), mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]

/-- Difference norm bound `‖volterraOpJ x - volterraOpJ y‖ ≤ B * volterraNormConst α β K_G M_G ρ`
whenever `|f(u, x(u)) - f(u, y(u))| ≤ B` uniformly on `unitInterval`. -/
theorem norm_volterraOpJ_sub_le_of_bound {α β K_G M_G B : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G) (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {x y : IntegralHolder.IntegralHolderSpace α β} (hB : 0 ≤ B)
    (hsub : ∀ u : unitInterval, |f (u, x u) - f (u, y u)| ≤ B) :
    ‖volterraOpJ hα1 hρ hG hf x - volterraOpJ hα1 hρ hG hf y‖ ≤
      B * volterraNormConst α β K_G M_G ρ := by
  have hα := IntegralHolder.IsIntegralHolderExponent.alpha_pos (α := α) (β := β)
  have hβ := IntegralHolder.IsIntegralHolderExponent.beta_pos (α := α) (β := β)
  have hαβ := IntegralHolder.IsIntegralHolderExponent.alpha_le_beta (α := α) (β := β)
  have hfin : volterraKernelFactor α β K_G M_G ρ 1 ≠ ⊤ :=
    volterraKernelFactor_ne_top hα1 hρ hG.K_G_nonneg ((norm_nonneg G).trans hMG) le_rfl
  have hfunc := integralHolderFunctional_volterraOp_sub_le_of_bound hα hαβ hG hMG
    (x := x.toContinuousMap) (y := y.toContinuousMap) hB hsub ⟨zero_le_one, le_rfl⟩
  have htoReal :
      (IntegralHolder.integralHolderFunctional α β
        (volterraOp G f x.toContinuousMap - volterraOp G f y.toContinuousMap) 1).toReal ≤
        B ^ (β / α) * (volterraKernelFactor α β K_G M_G ρ 1).toReal := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hfunc).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hB _)]
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (div_pos hα hβ).le
  rw [Real.mul_rpow (Real.rpow_nonneg hB _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hB, show (β / α) * (α / β) = 1 by field_simp [hα.ne', hβ.ne'],
    Real.rpow_one] at hrpow
  rw [IntegralHolder.IntegralHolderSpace.norm_def, IntegralHolder.IntegralHolderSpace.sub_apply,
    volterraOpJ_apply_zero, volterraOpJ_apply_zero, sub_self, abs_zero, zero_add,
    IntegralHolder.IntegralHolderSpace.toContinuousMap_sub, toContinuousMap_volterraOpJ,
    toContinuousMap_volterraOpJ, IntegralHolder.integralHolderSemiNorm_def, volterraNormConst_def]
  exact hrpow

/-- Difference norm bound for `volterraOpJ` in terms of `φ ‖(x - y).toContinuousMap‖`. -/
theorem norm_volterraOpJ_sub_le_supNorm {α β K_G M_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G) (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x y : IntegralHolder.IntegralHolderSpace α β) :
    ‖volterraOpJ hα1 hρ hG hf x - volterraOpJ hα1 hρ hG hf y‖ ≤
      φ ‖(x - y).toContinuousMap‖ * volterraNormConst α β K_G M_G ρ := by
  refine norm_volterraOpJ_sub_le_of_bound hα1 hρ hG hMG hf (hf.phi_nonneg (norm_nonneg _))
    fun u ↦ (hf.2 u (x u) (y u)).trans (hf.1 (abs_nonneg _) (norm_nonneg _) ?_)
  simpa only [Real.norm_eq_abs, IntegralHolder.IntegralHolderSpace.toContinuousMap_sub,
    ContinuousMap.sub_apply, IntegralHolder.IntegralHolderSpace.toContinuousMap_apply] using
    (x - y).toContinuousMap.norm_coe_le_norm u

/-- Difference norm bound for `volterraOpJ` on `IntegralHolderSpace α β` incorporating
`IntegralHolder.embeddingConst α β`. -/
theorem norm_volterraOpJ_sub_le {α β K_G M_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G) (hMG : ‖G‖ ≤ M_G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (x y : IntegralHolder.IntegralHolderSpace α β) :
    ‖volterraOpJ hα1 hρ hG hf x - volterraOpJ hα1 hρ hG hf y‖ ≤
      φ (IntegralHolder.embeddingConst α β * ‖x - y‖) * volterraNormConst α β K_G M_G ρ := by
  have hemb_nn : 0 ≤ IntegralHolder.embeddingConst α β := embeddingConst_nonneg α β
  have hφ := hf.1 (norm_nonneg _) (mul_nonneg hemb_nn (norm_nonneg (x - y)))
    (x - y).norm_toContinuousMap_le
  exact (norm_volterraOpJ_sub_le_supNorm hα1 hρ hG hMG hf x y).trans
    (mul_le_mul_of_nonneg_right hφ (volterraNormConst_nonneg α β K_G M_G ρ))

private lemma continuous_nemytskiiMap (f : C(unitInterval × ℝ, ℝ)) :
    Continuous (fun u : C(unitInterval, ℝ) ↦
      f.comp ((ContinuousMap.id unitInterval).prodMk u)) := by
  have hlip : LipschitzWith 1
      (fun u : C(unitInterval, ℝ) ↦ (ContinuousMap.id unitInterval).prodMk u) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
      intro s
      rw [ContinuousMap.prod_eval, ContinuousMap.prod_eval, Prod.dist_eq, dist_self,
        max_eq_right dist_nonneg]
      exact ContinuousMap.dist_apply_le_dist s
  exact f.continuous_postcomp.comp hlip.continuous

/-- Continuity of the nonlinear Volterra operator `volterraOp G f` on `C(unitInterval, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_volterraOp (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) : Continuous (volterraOp G f) := by
  let Φ : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun u ↦ f.comp ((ContinuousMap.id unitInterval).prodMk u)
  have hΦ : Continuous Φ := continuous_nemytskiiMap f
  rw [continuous_iff_continuousAt]
  intro x
  have hlim : Tendsto (fun y : C(unitInterval, ℝ) ↦ ‖G‖ * ‖Φ y - Φ x‖) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖G‖)).mul
        (((hΦ.tendsto x).sub (tendsto_const_nhds (x := Φ x))).norm)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
  refine norm_volterraOp_sub_le_of_bound G (fun s ↦ ?_) (norm_nonneg _)
  simpa only [Φ, Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.prod_eval, ContinuousMap.id_apply] using (Φ y - Φ x).norm_coe_le_norm s

/-- Continuity of `volterraOpJ` on `IntegralHolderSpace α β`, requiring no continuity or
vanishing assumption at `0` on the nonlinearity modulus `φ`. -/
@[continuity, fun_prop]
theorem continuous_volterraOpJ {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f) :
    Continuous (volterraOpJ hα1 hρ hG hf) := by
  let Φ : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun u ↦ f.comp ((ContinuousMap.id unitInterval).prodMk u)
  have hΦ : Continuous (fun y : IntegralHolder.IntegralHolderSpace α β ↦ Φ y.toContinuousMap) :=
    (continuous_nemytskiiMap f).comp IntegralHolder.IntegralHolderSpace.continuous_toContinuousMap
  rw [continuous_iff_continuousAt]
  intro x
  have hlim : Tendsto (fun y : IntegralHolder.IntegralHolderSpace α β ↦
      ‖Φ y.toContinuousMap - Φ x.toContinuousMap‖ * volterraNormConst α β K_G ‖G‖ ρ)
      (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((hΦ.tendsto x).sub (tendsto_const_nhds (x := Φ x.toContinuousMap))).norm).mul
        (tendsto_const_nhds (x := volterraNormConst α β K_G ‖G‖ ρ))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
  refine norm_volterraOpJ_sub_le_of_bound hα1 hρ hG le_rfl hf (norm_nonneg _) fun s ↦ ?_
  simpa only [Φ, Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.prod_eval, ContinuousMap.id_apply,
    IntegralHolder.IntegralHolderSpace.toContinuousMap_apply] using
    (Φ y.toContinuousMap - Φ x.toContinuousMap).norm_coe_le_norm s

end Continuity

/-! ### Existence of integral-Hölder solutions -/

section Existence

/-- **Schauder existence of solutions in a closed ball of `J_{α, β}[0, 1]`**: if `0 ≤ r₀` satisfies
`(φ (embeddingConst α β * r₀) + M_f) * volterraNormConst α β K_G M_G ρ ≤ r₀`, then the nonlinear
Volterra equation `x = volterraOp G f x` admits a solution `x : IntegralHolderSpace α β` with
`‖x‖ ≤ r₀`. -/
theorem exists_integralHolder_solution_closedBall {α β K_G M_G M_f r₀ : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    (hMG : ‖G‖ ≤ M_G) (hMf : zeroSliceSup f ≤ M_f) (hr₀ : 0 ≤ r₀)
    (hball : (φ (IntegralHolder.embeddingConst α β * r₀) + M_f) *
      volterraNormConst α β K_G M_G ρ ≤ r₀) :
    ∃ x : IntegralHolder.IntegralHolderSpace α β,
      ‖x‖ ≤ r₀ ∧ IsVolterraSolution G f x.toContinuousMap := by
  obtain ⟨x, hx_mem, hx_fix⟩ := IntegralHolder.exists_isFixedPt_closedBall_of_tailModulusSup_eq_zero
    hr₀ (continuous_volterraOpJ hα1 hρ hG hf).continuousOn
    (mapsTo_closedBall_volterraOpJ hα1 hρ hG hf hMG hMf hr₀ hball)
    (tailModulusSup_volterraOpJ_image_eq_zero hα1 hρ hG hf Metric.isBounded_closedBall)
  refine ⟨x, mem_closedBall_zero_iff.mp hx_mem, ?_⟩
  rw [isVolterraSolution_iff, ← toContinuousMap_volterraOpJ hα1 hρ hG hf x, hx_fix.eq]

/-- Exact Schauder closed-ball existence theorem in terms of `‖G‖` and `zeroSliceSup f`: if
`0 ≤ r₀` and
`(φ (embeddingConst α β * r₀) + zeroSliceSup f) * volterraNormConst α β K_G ‖G‖ ρ ≤ r₀`, then
`x = volterraOp G f x` admits a solution `x : IntegralHolderSpace α β` with `‖x‖ ≤ r₀`. -/
theorem exists_integralHolder_solution_closedBall_exact {α β K_G r₀ : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f) (hr₀ : 0 ≤ r₀)
    (hball : (φ (IntegralHolder.embeddingConst α β * r₀) + zeroSliceSup f) *
      volterraNormConst α β K_G ‖G‖ ρ ≤ r₀) :
    ∃ x : IntegralHolder.IntegralHolderSpace α β,
      ‖x‖ ≤ r₀ ∧ IsVolterraSolution G f x.toContinuousMap :=
  exists_integralHolder_solution_closedBall hα1 hρ hG hf le_rfl le_rfl hr₀ hball

/-- **A priori uniform Grönwall bound**: every continuous solution `x : C(unitInterval, ℝ)` of
`IsVolterraSolution G f x` under `IsAdmissibleNonlinearity φ f` satisfies
`‖x‖ ≤ ‖G‖ * (zeroSliceSup f + φ 1) * Real.exp (‖G‖ * φ 1)`. -/
theorem norm_le_of_isVolterraSolution {φ : ℝ → ℝ} (G : C(unitInterval × unitInterval, ℝ))
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f)
    {x : C(unitInterval, ℝ)} (hx : IsVolterraSolution G f x) :
    ‖x‖ ≤ ‖G‖ * (zeroSliceSup f + φ 1) * Real.exp (‖G‖ * φ 1) := by
  let M₀ : ℝ := zeroSliceSup f + φ 1
  let M₁ : ℝ := φ 1
  have hM₁_nn : 0 ≤ M₁ := hf.phi_nonneg zero_le_one
  have hM₀_nn : 0 ≤ M₀ := add_nonneg (zeroSliceSup_nonneg f) hM₁_nn
  let c : ℝ := ‖G‖ * M₀
  let K : ℝ := ‖G‖ * M₁
  have hc_nn : 0 ≤ c := mul_nonneg (norm_nonneg G) hM₀_nn
  have hK_nn : 0 ≤ K := mul_nonneg (norm_nonneg G) hM₁_nn
  let g : ℝ → ℝ := fun t ↦ |x (unitClampIcc t)|
  have hg_cont : Continuous g := (x.continuous.comp continuous_unitClampIcc).abs
  have hg_int_ineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ c + K * ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    let t' : unitInterval := ⟨t, ht⟩
    have ht_eq : unitClampIcc t = t' := Subtype.ext (unitClampIcc_of_mem ht)
    have hxt : g t = |volterraOp G f x t'| := by
      change |x (unitClampIcc t)| = _
      rw [ht_eq, DFunLike.congr_fun (isVolterraSolution_iff.mp hx) t']
    rw [hxt, volterraOp_apply]
    have hcont_lhs : Continuous (fun s : ℝ ↦
        G (t', unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))) :=
      (G.continuous.comp (continuous_const.prodMk continuous_unitClampIcc)).mul
        (f.continuous.comp (continuous_unitClampIcc.prodMk
          (x.continuous.comp continuous_unitClampIcc)))
    have hcont_rhs : Continuous (fun s : ℝ ↦ c + K * g s) :=
      continuous_const.add (continuous_const.mul hg_cont)
    have hnorm_le : |∫ s in (0 : ℝ)..t,
          G (t', unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))| ≤
        ∫ s in (0 : ℝ)..t,
          |G (t', unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s : ℝ ↦ G (t', unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))) ht.1
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |G (t', unitClampIcc s) * f (unitClampIcc s, x (unitClampIcc s))| ≤ c + K * g s :=
      fun s _ ↦ by
        rw [abs_mul]
        calc |G (t', unitClampIcc s)| * |f (unitClampIcc s, x (unitClampIcc s))|
            ≤ ‖G‖ * (zeroSliceSup f + φ 1 * (g s + 1)) :=
              mul_le_mul (abs_kernel_le_norm G t' (unitClampIcc s))
                (hf.abs_apply_le_linear (unitClampIcc s) (x (unitClampIcc s)))
                (abs_nonneg _) (norm_nonneg G)
          _ = c + K * g s := by dsimp [c, K, M₀, M₁]; ring
    have hmono := intervalIntegral.integral_mono_on ht.1
      (hcont_lhs.abs.intervalIntegrable (μ := volume) 0 t)
      (hcont_rhs.intervalIntegrable (μ := volume) 0 t) hpt
    have heval : ∫ s in (0 : ℝ)..t, (c + K * g s) = c * t + K * ∫ s in (0 : ℝ)..t, g s := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hg_cont.const_mul K).intervalIntegrable (μ := volume) 0 t),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
        smul_eq_mul, mul_comm t c]
    have hct : c * t ≤ c := (mul_le_mul_of_nonneg_left ht.2 hc_nn).trans_eq (mul_one c)
    linarith [hnorm_le.trans hmono, heval]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hg_cont.continuousOn hK_nn hg_int_ineq
  refine (x.norm_le (mul_nonneg hc_nn (Real.exp_nonneg K))).mpr fun t ↦ ?_
  have ht := hgron (t : ℝ) ⟨t.2.1, t.2.2⟩
  have hgt : ‖x t‖ = g (t : ℝ) := by
    rw [Real.norm_eq_abs]; change |x t| = |x (unitClampIcc (t : ℝ))|; rw [unitClampIcc_coe]
  rw [hgt]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left t.2.2 hK_nn])) hc_nn)

private def clampSym (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma lipschitzWith_clampSym (R : ℝ) : LipschitzWith 1 (clampSym R) :=
  one_mul (1 : ℝ≥0) ▸ (LipschitzWith.id.const_max (-R)).comp (LipschitzWith.id.const_min R)

private lemma abs_clampSym_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampSym R u| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampSym_eq_self {R u : ℝ} (hu : |u| ≤ R) : clampSym R u = u := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  dsimp [clampSym]; rw [min_eq_right hhi, max_eq_right hlo]

/-- **Global existence of integral-Hölder solutions**: for `0 < α < 1`, `α ≤ β`, an admissible
kernel `G` with integrable modulus `ρ`, and an admissible nonlinearity `f`, the nonlinear Volterra
integral equation `x = volterraOp G f x` admits a solution `x : IntegralHolderSpace α β` without
any smallness or invariant-ball assumption on `φ`. -/
theorem exists_integralHolder_solution {α β K_G : ℝ} {ρ φ : ℝ → ℝ}
    [IntegralHolder.IsIntegralHolderExponent α β] (hα1 : α < 1)
    [IntegralHolder.IsModulusOfContinuity ρ] (hρ : HasIntegrableModulus α β ρ)
    {G : C(unitInterval × unitInterval, ℝ)} (hG : IsAdmissibleKernel ρ K_G G)
    {f : C(unitInterval × ℝ, ℝ)} (hf : IsAdmissibleNonlinearity φ f) :
    ∃ x : IntegralHolder.IntegralHolderSpace α β, IsVolterraSolution G f x.toContinuousMap := by
  let R : ℝ := ‖G‖ * (zeroSliceSup f + φ 1) * Real.exp (‖G‖ * φ 1)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (norm_nonneg G)
    (add_nonneg (zeroSliceSup_nonneg f) (hf.phi_nonneg zero_le_one))) (Real.exp_nonneg _)
  let fR : C(unitInterval × ℝ, ℝ) :=
    ⟨fun p ↦ f (p.1, clampSym R p.2),
      f.continuous.comp (continuous_fst.prodMk
        ((lipschitzWith_clampSym R).continuous.comp continuous_snd))⟩
  have hzero_fR : zeroSliceSup fR = zeroSliceSup f := by
    rw [zeroSliceSup_def, zeroSliceSup_def]
    congr 1; ext t; dsimp [fR]; rw [clampSym_eq_self (by simpa using hR)]
  have hfR_orig : IsAdmissibleNonlinearity φ fR := by
    refine ⟨hf.1, fun t u v ↦ (hf.2 t (clampSym R u) (clampSym R v)).trans
      (hf.1 (abs_nonneg _) (abs_nonneg _) ?_)⟩
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      (lipschitzWith_clampSym R).dist_le_mul u v
  let φR : ℝ → ℝ := fun d ↦ φ (min d (2 * R))
  have hfR_trunc : IsAdmissibleNonlinearity φR fR := by
    refine ⟨fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab ↦
      hf.1 (le_min ha (by positivity)) (le_min hb (by positivity)) (min_le_min_right _ hab),
      fun t u v ↦ (hf.2 t (clampSym R u) (clampSym R v)).trans
        (hf.1 (abs_nonneg _) (le_min (abs_nonneg _) (by positivity)) (le_min ?_ ?_))⟩
    · simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        (lipschitzWith_clampSym R).dist_le_mul u v
    · exact (abs_sub _ _).trans (by linarith [abs_clampSym_le hR u, abs_clampSym_le hR v])
  let rStar : ℝ := (φ (2 * R) + zeroSliceSup f) * volterraNormConst α β K_G ‖G‖ ρ
  have hrStar : 0 ≤ rStar := mul_nonneg (add_nonneg (hf.phi_nonneg (by positivity))
    (zeroSliceSup_nonneg f)) (volterraNormConst_nonneg α β K_G ‖G‖ ρ)
  have hemb_nn : 0 ≤ IntegralHolder.embeddingConst α β := embeddingConst_nonneg α β
  have h2R : 0 ≤ 2 * R := mul_nonneg zero_le_two hR
  have hball : (φR (IntegralHolder.embeddingConst α β * rStar) + zeroSliceSup f) *
      volterraNormConst α β K_G ‖G‖ ρ ≤ rStar := by
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl)
      (volterraNormConst_nonneg α β K_G ‖G‖ ρ)
    exact hf.1 (le_min (mul_nonneg hemb_nn hrStar) h2R) h2R (min_le_right _ _)
  obtain ⟨x, _, hx_fR⟩ := exists_integralHolder_solution_closedBall hα1 hρ hG hfR_trunc
    le_rfl hzero_fR.le hrStar hball
  have hx_norm : ‖x.toContinuousMap‖ ≤ R := by
    have hb := norm_le_of_isVolterraSolution G hfR_orig hx_fR
    rwa [hzero_fR] at hb
  refine ⟨x, ?_⟩
  rw [isVolterraSolution_iff] at hx_fR ⊢
  refine hx_fR.trans ?_
  ext t
  rw [volterraOp_apply, volterraOp_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hxs : |x (unitClampIcc s)| ≤ R := by
    have hpt : |x.toContinuousMap (unitClampIcc s)| ≤ ‖x.toContinuousMap‖ := by
      simpa only [Real.norm_eq_abs] using x.toContinuousMap.norm_coe_le_norm (unitClampIcc s)
    exact hpt.trans hx_norm
  dsimp [fR]; rw [clampSym_eq_self hxs]

end Existence

end Papers.arxiv_2510_05801
