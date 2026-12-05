/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.Embeddings

import Papers.arxiv_2506_04498.LocalWellPosednessNonlin
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Well-Posedness Helpers: Elliptic Inversion and ODE Vector Field

Helper module for Proposition 2.3 of `arXiv:2506.04498v3`:
- Lax-Milgram coercivity and inversion of the elliptic operator $\mathcal{A} = |x|^{-2} - \Delta$
  on $W^{1,2}_0(\Omega)$;
- Poincaré-type equivalence bound `norm_sq_le_mul_normEnergy` between the Hilbert norm and $L(u)$;
- local Lipschitz continuity, uniform boundedness on balls, and time continuity of the equivalent
  Banach-space ODE vector field $G(t, v) = \mathcal{A}^{-1} \mathcal{F}(t, v)$.

## Main declarations

- `Papers.arxiv_2506_04498.norm_sq_le_mul_normEnergy`
- `Papers.arxiv_2506_04498.odeRHS`
- `Papers.arxiv_2506_04498.satisfiesWeakEqAt_iff_eq_odeRHS`
- `Papers.arxiv_2506_04498.odeRHS_bdd`
- `Papers.arxiv_2506_04498.odeRHS_lipschitzOn`
- `Papers.arxiv_2506_04498.odeRHS_continuousOn`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section ODEVectorField

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Elliptic bilinear form, coercivity, and Poincaré energy equivalence -/

private def gradW1p0L {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp (w1p0Submodule volume Ω 2).subtypeL

private lemma gradW1p0L_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p0 volume Ω 2) :
    gradW1p0L Ω u = W1p.gradient (u : W1p volume Ω 2) :=
  W1p.gradientL_apply (u : W1p volume Ω 2)

private def gradDual {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2) :=
  ((innerSL ℝ).comp (gradW1p0L Ω)).flip.comp (gradW1p0L Ω)

private lemma gradDual_apply_inner {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v φ : W1p0 volume Ω 2) :
    gradDual Ω v φ =
      ⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ := by
  simp only [gradDual, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    innerSL_apply_apply, gradW1p0L_apply]
  exact real_inner_comm _ _

private lemma hardyGradBilin_norm_le {n : ℕ} (hn : 3 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v φ : W1p0 volume Ω 2) :
    ‖⟪hardyL hn Ω v, hardyL hn Ω φ⟫_ℝ +
        ⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ‖ ≤
      (‖hardyL hn Ω‖ ^ 2 + 1) * ‖v‖ * ‖φ‖ := by
  rw [Real.norm_eq_abs]
  have h1 : |⟪hardyL hn Ω v, hardyL hn Ω φ⟫_ℝ| ≤ ‖hardyL hn Ω‖ ^ 2 * ‖v‖ * ‖φ‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((hardyL hn Ω).le_opNorm v)
      ((hardyL hn Ω).le_opNorm φ) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : |⟪W1p.gradient (v : W1p volume Ω 2),
      W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ| ≤ 1 * ‖v‖ * ‖φ‖ := by
    rw [one_mul]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (W1p.norm_gradient_le _)
      (W1p.norm_gradient_le _) (norm_nonneg _) (norm_nonneg _))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private def hardyGradBilin {n : ℕ} (hn : 3 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun φ ↦ ⟪hardyL hn Ω v, hardyL hn Ω φ⟫_ℝ +
            ⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ
          map_add' := fun φ ψ ↦ by
            simp only [map_add, Submodule.coe_add, W1p.gradient_add, inner_add_right]; ring
          map_smul' := fun c φ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, map_smul, Submodule.coe_smul,
              W1p.gradient_smul, real_inner_smul_right]; ring }
      map_add' := fun v w ↦ by
        ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          Submodule.coe_add, W1p.gradient_add, inner_add_left]; ring
      map_smul' := fun c v ↦ by
        ext φ; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, smul_eq_mul, map_smul, Submodule.coe_smul, W1p.gradient_smul,
          real_inner_smul_left]; ring }
    (‖hardyL hn Ω‖ ^ 2 + 1) (hardyGradBilin_norm_le hn Ω)

private lemma hardyGradBilin_apply {n : ℕ} (hn : 3 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v φ : W1p0 volume Ω 2) :
    hardyGradBilin hn Ω v φ = ⟪hardyL hn Ω v, hardyL hn Ω φ⟫_ℝ +
      ⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ := by
  simp only [hardyGradBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

private lemma hardyGradBilin_apply_integral {n : ℕ} (hn : 3 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (v φ : W1p0 volume Ω 2) :
    hardyGradBilin hn Ω v φ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (v : W1p volume Ω 2) x * W1p.value (φ : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (v : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ) := by
  rw [hardyGradBilin_apply, L2.inner_def, L2.inner_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [hardyL_apply_ae hn v, hardyL_apply_ae hn φ] with x hv hφ
  simp only [hv, hφ, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_le_mul_norm_gradient_sq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ K > 0, ∀ v : W1p0 volume Ω 2,
      ‖v‖ ^ 2 ≤ K * ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R, hR⟩ := hΩ.subset_ball 0
  set R' : ℝ := max R 1
  refine ⟨(2 * R') ^ 2 + 1, by positivity, fun v ↦ ?_⟩
  have hval : ‖W1p.value (v : W1p volume Ω 2)‖ ≤ 2 * R' * ‖W1p.gradient (v : W1p volume Ω 2)‖ :=
    (W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hR v.2).trans
      (by gcongr; exact le_max_left R 1)
  have hval_sq : ‖W1p.value (v : W1p volume Ω 2)‖ ^ 2 ≤
      (2 * R') ^ 2 * ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hval 2).trans_eq (by ring)
  change ‖(v : W1p volume Ω 2)‖ ^ 2 ≤ _
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith

private lemma isCoercive_hardyGradBilin {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCoercive (hardyGradBilin hn Ω) := by
  obtain ⟨K, hK, hK_bound⟩ := norm_sq_le_mul_norm_gradient_sq hn hΩ
  refine ⟨K⁻¹, inv_pos.mpr hK, fun v ↦ ?_⟩
  have hB : ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 ≤ hardyGradBilin hn Ω v v := by
    rw [hardyGradBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖hardyL hn Ω v‖]
  have h1 : K⁻¹ * ‖v‖ ^ 2 ≤ ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 :=
    (inv_mul_le_iff₀ hK).mpr (hK_bound v)
  linarith [show K⁻¹ * ‖v‖ * ‖v‖ = K⁻¹ * ‖v‖ ^ 2 by ring]

private def coercC {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  (isCoercive_hardyGradBilin hn hΩ).choose

private lemma coercC_spec {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < coercC hn hΩ ∧
      ∀ u : W1p0 volume Ω 2, coercC hn hΩ * ‖u‖ * ‖u‖ ≤ hardyGradBilin hn Ω u u :=
  (isCoercive_hardyGradBilin hn hΩ).choose_spec

/-- Poincaré-type equivalence bound `‖v‖ ^ 2 ≤ C * L(v)` on bounded `Ω` for `n ≥ 3`. -/
theorem norm_sq_le_mul_normEnergy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ v : W1p0 volume Ω 2, ‖v‖ ^ 2 ≤ C * normEnergyFunctional hn v := by
  obtain ⟨K, hK, hK_bound⟩ := norm_sq_le_mul_norm_gradient_sq hn hΩ
  refine ⟨2 * K, by positivity, fun v ↦ ?_⟩
  have hgrad : ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 ≤ 2 * normEnergyFunctional hn v := by
    rw [normEnergyFunctional_def]; linarith [sq_nonneg ‖hardyL hn Ω v‖]
  calc ‖v‖ ^ 2 ≤ K * ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2 := hK_bound v
    _ ≤ K * (2 * normEnergyFunctional hn v) := by gcongr
    _ = 2 * K * normEnergyFunctional hn v := by ring

/-! ### Dual-space embedding and RHS functional $\mathcal{F}(t, v)$ -/

private lemma rpow_int_abs_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (r e : ℝ) :
    0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |f x| ^ r) ^ e :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) e

private def sobIntC {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) : ℝ :=
  (integral_abs_value_rpow_le_sobolev hn hΩ hq2 hq).choose

private lemma sobIntC_spec {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) :
    0 < sobIntC hn hΩ hq2 hq ∧ ∀ u : W1p0 volume Ω 2,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value (u : W1p volume Ω 2) x| ^ q ≤
        sobIntC hn hΩ hq2 hq * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ q :=
  (integral_abs_value_rpow_le_sobolev hn hΩ hq2 hq).choose_spec

private def sobRpowS {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 < q) (hq : q < sobolevStar n) : ℝ :=
  (sobIntC hn hΩ hq2.le hq) ^ (1 / q)

private lemma sobRpowS_spec {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 < q) (hq : q < sobolevStar n) :
    0 < sobRpowS hn hΩ hq2 hq ∧ ∀ φ : W1p0 volume Ω 2,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (φ : W1p volume Ω 2) x| ^ q) ^ (1 / q) ≤
        sobRpowS hn hΩ hq2 hq * ‖W1p.gradient (φ : W1p volume Ω 2)‖ := by
  have hC := sobIntC_spec hn hΩ hq2.le hq
  refine ⟨Real.rpow_pos_of_pos hC.1 _, fun φ ↦ ?_⟩
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hC.2 φ) (by positivity : 0 ≤ 1 / q)).trans_eq ?_
  rw [sobRpowS, Real.mul_rpow hC.1.le (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by linarith : q ≠ 0), Real.rpow_one]

private lemma abs_integral_mul_value_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 < q) (hq : q < sobolevStar n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_i : IntegrableOn (fun x ↦ |g x| ^ (q / (q - 1))) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (φ : W1p0 volume Ω 2) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value (φ : W1p volume Ω 2) x| ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x| ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) *
        sobRpowS hn hΩ hq2 hq * ‖φ‖ := by
  have hS := sobRpowS_spec hn hΩ hq2 hq
  have hhold := abs_integral_mul_le_rpow hq2 hg_m (Lp.aestronglyMeasurable _) hg_i
    (integrable_abs_value_rpow_of_lt_sobolevStar hn φ hq2.le hq)
  have hφ_norm : ‖W1p.gradient (φ : W1p volume Ω 2)‖ ≤ ‖φ‖ :=
    W1p.norm_gradient_le (φ : W1p volume Ω 2)
  have hφ_le := (hS.2 φ).trans (mul_le_mul_of_nonneg_left hφ_norm hS.1.le)
  exact (hhold.trans (mul_le_mul_of_nonneg_left hφ_le (rpow_int_abs_nonneg Ω g _ _))).trans_eq
    (by ring)

private def dualOfLpDual {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 < q) (hq : q < sobolevStar n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_int : IntegrableOn (fun x ↦ |g x| ^ (q / (q - 1)))
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) : StrongDual ℝ (W1p0 volume Ω 2) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value (φ : W1p volume Ω 2) x
      map_add' := fun φ ψ ↦ by
        have h1 := integrableOn_mul_of_rpow hq2 hg_meas (Lp.aestronglyMeasurable _) hg_int
          (integrable_abs_value_rpow_of_lt_sobolevStar hn φ hq2.le hq)
        have h2 := integrableOn_mul_of_rpow hq2 hg_meas (Lp.aestronglyMeasurable _) hg_int
          (integrable_abs_value_rpow_of_lt_sobolevStar hn ψ hq2.le hq)
        rw [← integral_add h1 h2]; refine integral_congr_ae ?_
        filter_upwards [W1p.value_add_ae (φ : W1p volume Ω 2) (ψ : W1p volume Ω 2)] with x hx
        rw [Submodule.coe_add]; simp only [Pi.add_apply] at hx; rw [hx, mul_add]
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hint : (fun x ↦ g x * W1p.value ((c • φ : W1p0 volume Ω 2) : W1p volume Ω 2) x)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
            fun x ↦ c * (g x * W1p.value (φ : W1p volume Ω 2) x) := by
          filter_upwards [W1p.value_smul_ae c (φ : W1p volume Ω 2)] with x hx
          rw [Submodule.coe_smul]; simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring
        rw [integral_congr_ae hint, integral_const_mul] }
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x| ^ (q / (q - 1))) ^
      (1 / (q / (q - 1))) * sobRpowS hn hΩ hq2 hq)
    (fun φ ↦ (Real.norm_eq_abs _).symm ▸
      abs_integral_mul_value_le hn hΩ hq2 hq hg_meas hg_int φ)

private lemma dualOfLpDual_apply {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {q : ℝ} (hq2 : 2 < q)
    (hq : q < sobolevStar n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_i : IntegrableOn (fun x ↦ |g x| ^ (q / (q - 1))) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (φ : W1p0 volume Ω 2) : dualOfLpDual hn hΩ hq2 hq hg_m hg_i φ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * W1p.value (φ : W1p volume Ω 2) x := rfl

private def rhsFunctional {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (k : ℝ → ℝ) (t : ℝ) (v : W1p0 volume Ω 2) :
    StrongDual ℝ (W1p0 volume Ω 2) :=
  let _ : Decidable (0 ≤ t) := Classical.dec (0 ≤ t)
  if ht : 0 ≤ t then -(gradDual Ω v) + k t • dualOfLpDual hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1
    (nonlinFn_meas hp ht (Lp.aestronglyMeasurable (W1p.value (v : W1p volume Ω 2))))
    (nonlinFn_rpow_integrableOn hΩ hp ht (Lp.aestronglyMeasurable
      (W1p.value (v : W1p volume Ω 2))) (integrable_abs_value_rpow_of_lt_sobolevStar hn v
        (hp.1.trans_le hp.2.1).le hp.2.2.1)).1
  else 0

private lemma rhsFunctional_apply_inner {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (k : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (v φ : W1p0 volume Ω 2) :
    rhsFunctional hn hΩ hp k t v φ =
      -⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ +
      k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x := by
  simp only [rhsFunctional]; split_ifs
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, gradDual_apply_inner,
    dualOfLpDual_apply]

private lemma rhsFunctional_apply {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (k : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (v φ : W1p0 volume Ω 2) :
    rhsFunctional hn hΩ hp k t v φ = -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (v : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ) +
      k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (v : W1p volume Ω 2) x| ^ (p x t - 2) *
          W1p.value (v : W1p volume Ω 2) x * W1p.value (φ : W1p volume Ω 2) x := by
  rw [rhsFunctional_apply_inner hn hΩ hp k ht, L2.inner_def]; simp only [nonlinFn_apply]

private lemma norm_le_of_hardyGradBilin {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    {u : W1p0 volume Ω 2} (hcoerc : c * ‖u‖ * ‖u‖ ≤ hardyGradBilin hn Ω u u)
    (hupper : |hardyGradBilin hn Ω u u| ≤ A * ‖u‖) : ‖u‖ ≤ c⁻¹ * A := by
  rcases (norm_nonneg u).eq_or_lt with hu0 | hupos
  · rw [← hu0]; positivity
  · exact (le_inv_mul_iff₀ hc).mpr
      (le_of_mul_le_mul_right (hcoerc.trans ((le_abs_self _).trans hupper)) hupos)

private lemma integrableOn_sub_rpow {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr : 0 < r) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁_m : AEStronglyMeasurable f₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf₂_m : AEStronglyMeasurable f₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf₁_i : IntegrableOn (fun x ↦ |f₁ x| ^ r) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf₂_i : IntegrableOn (fun x ↦ |f₂ x| ^ r) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ |f₁ x - f₂ x| ^ r) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ((hf₁_i.add hf₂_i).const_mul (2 ^ r)).mono'
    ((hf₁_m.sub hf₂_m).norm.aemeasurable.pow_const r).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hr.le).trans
    (add_rpow_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) hr.le)

private lemma abs_neg_grad_inner_sub_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (v w φ : W1p0 volume Ω 2) :
    |-⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ -
        -⟪W1p.gradient (w : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ| ≤
      ‖v - w‖ * ‖φ‖ := by
  have hsub : W1p.gradient ((v - w : W1p0 volume Ω 2) : W1p volume Ω 2) =
      W1p.gradient (v : W1p volume Ω 2) - W1p.gradient (w : W1p volume Ω 2) :=
    (gradW1p0L_apply Ω (v - w)).symm.trans ((map_sub (gradW1p0L Ω) v w).trans
      (congrArg₂ (· - ·) (gradW1p0L_apply Ω v) (gradW1p0L_apply Ω w)))
  have h1 : -⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ -
        -⟪W1p.gradient (w : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ =
      -⟪W1p.gradient ((v - w : W1p0 volume Ω 2) : W1p volume Ω 2),
          W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ := by
    have hi := (congrArg (⟪·, W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ) hsub).trans
      (inner_sub_left _ _ _)
    linarith
  rw [h1, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (W1p.norm_gradient_le _)
    (W1p.norm_gradient_le _) (norm_nonneg _) (norm_nonneg _))

private lemma abs_k_mul_integral_nonlin_sub_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v w φ : W1p0 volume Ω 2) :
    |a * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x))| ≤
      |a| * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x -
          nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1) * ‖φ‖ := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  have hgv_m := nonlinFn_meas hp hs (Lp.aestronglyMeasurable (W1p.value (v : W1p volume Ω 2)))
  have hgw_m := nonlinFn_meas hp ht (Lp.aestronglyMeasurable (W1p.value (w : W1p volume Ω 2)))
  have hgv_i := (nonlinFn_rpow_integrableOn hΩ hp hs (Lp.aestronglyMeasurable
    (W1p.value (v : W1p volume Ω 2))) (integrable_abs_value_rpow_of_lt_sobolevStar hn v
      hpMax2.le hp.2.2.1)).1
  have hgw_i := (nonlinFn_rpow_integrableOn hΩ hp ht (Lp.aestronglyMeasurable
    (W1p.value (w : W1p volume Ω 2))) (integrable_abs_value_rpow_of_lt_sobolevStar hn w
      hpMax2.le hp.2.2.1)).1
  have hφ_m := Lp.aestronglyMeasurable (W1p.value (φ : W1p volume Ω 2))
  have hφ_i := integrable_abs_value_rpow_of_lt_sobolevStar hn φ hpMax2.le hp.2.2.1
  have hint_sub : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x) -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (nonlinFn p s (W1p.value
        (v : W1p volume Ω 2)) x - nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x) *
          W1p.value (φ : W1p volume Ω 2) x :=
    (integral_sub (integrableOn_mul_of_rpow hpMax2 hgv_m hφ_m hgv_i hφ_i)
      (integrableOn_mul_of_rpow hpMax2 hgw_m hφ_m hgw_i hφ_i)).symm.trans
      (integral_congr_ae (.of_forall fun _ ↦ by ring))
  rw [hint_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_integral_mul_value_le hn hΩ hpMax2 hp.2.2.1
    (hgv_m.sub hgw_m) (integrableOn_sub_rpow (div_pos (by linarith) (by linarith))
      hgv_m hgw_m hgv_i hgw_i) φ) (abs_nonneg _)

private lemma abs_rhsFunctional_sub_space_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (k : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (v w φ : W1p0 volume Ω 2) :
    |rhsFunctional hn hΩ hp k t v φ - rhsFunctional hn hΩ hp k t w φ| ≤
      (‖v - w‖ + |k t| * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x -
          nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1)) * ‖φ‖ := by
  have heq : rhsFunctional hn hΩ hp k t v φ - rhsFunctional hn hΩ hp k t w φ =
      (-⟪W1p.gradient (v : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ -
        -⟪W1p.gradient (w : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ) +
      k t * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x)) := by
    rw [rhsFunctional_apply_inner hn hΩ hp k ht v φ, rhsFunctional_apply_inner hn hΩ hp k ht w φ]
    ring
  exact (congrArg abs heq).trans_le ((abs_add_le _ _).trans ((add_le_add
    (abs_neg_grad_inner_sub_le v w φ)
    (abs_k_mul_integral_nonlin_sub_le hn hΩ hp (k t) ht ht v w φ)).trans_eq (by ring)))

private lemma abs_rhsFunctional_sub_time_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (k : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v φ : W1p0 volume Ω 2) :
    |rhsFunctional hn hΩ hp k s v φ - rhsFunctional hn hΩ hp k t v φ| ≤
      (|k s - k t| * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1) +
        |k s| * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x -
            nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
          (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1)) *
        ‖φ‖ := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  have hb1 : |(k s - k t) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x| ≤
      |k s - k t| * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ hpMax2 hp.2.2.1) * ‖φ‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_integral_mul_value_le hn hΩ hpMax2 hp.2.2.1
      (nonlinFn_meas hp ht (Lp.aestronglyMeasurable (W1p.value (v : W1p volume Ω 2))))
      (nonlinFn_rpow_integrableOn hΩ hp ht (Lp.aestronglyMeasurable
        (W1p.value (v : W1p volume Ω 2))) (integrable_abs_value_rpow_of_lt_sobolevStar hn v
          hpMax2.le hp.2.2.1)).1 φ) (abs_nonneg _)
  have heq : rhsFunctional hn hΩ hp k s v φ - rhsFunctional hn hΩ hp k t v φ =
      (k s - k t) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x) +
      k s * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x * W1p.value (φ : W1p volume Ω 2) x)) := by
    rw [rhsFunctional_apply_inner hn hΩ hp k hs v φ, rhsFunctional_apply_inner hn hΩ hp k ht v φ]
    ring
  exact (congrArg abs heq).trans_le ((abs_add_le _ _).trans ((add_le_add hb1
    (abs_k_mul_integral_nonlin_sub_le hn hΩ hp (k s) hs ht v v φ)).trans_eq (by ring)))

/-! ### Equivalent Banach-space ODE vector field `odeRHS` and regularity -/

/-- The equivalent Banach-space ODE vector field
$G(t, v) = \mathcal{A}^{-1} \mathcal{F}(t, v)$ in $W^{1,2}_0(\Omega)$. -/
def odeRHS {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (k : ℝ → ℝ) (t : ℝ) (v : W1p0 volume Ω 2) : W1p0 volume Ω 2 :=
  (isCoercive_hardyGradBilin hn hΩ).solutionOfFunctional (rhsFunctional hn hΩ hp k t v)

private lemma hardyGradBilin_odeRHS {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) (k : ℝ → ℝ) (t : ℝ) (v φ : W1p0 volume Ω 2) :
    hardyGradBilin hn Ω (odeRHS hn hΩ hp k t v) φ = rhsFunctional hn hΩ hp k t v φ :=
  (isCoercive_hardyGradBilin hn hΩ).apply_solutionOfFunctional_eq (rhsFunctional hn hΩ hp k t v) φ

/-- Pointwise equivalence between the weak equation `\eqref{eq:weak-form}` at time `t ≥ 0` and the
ODE relation `w = odeRHS ... t v`. -/
theorem satisfiesWeakEqAt_iff_eq_odeRHS {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    (k : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (v w : W1p0 volume Ω 2) :
    SatisfiesWeakEqAt Ω p k v w t ↔ w = odeRHS hn hΩ hp k t v := by
  constructor
  · refine fun h ↦ (isCoercive_hardyGradBilin hn hΩ).eq_solutionOfFunctional fun φ ↦ ?_
    have hφ := h φ; have h1 := hardyGradBilin_apply_integral hn Ω w φ
    have h2 := rhsFunctional_apply hn hΩ hp k ht v φ; linarith
  · rintro rfl φ
    have hφ := hardyGradBilin_odeRHS hn hΩ hp k t v φ
    have h1 := hardyGradBilin_apply_integral hn Ω (odeRHS hn hΩ hp k t v) φ
    have h2 := rhsFunctional_apply hn hΩ hp k ht v φ; linarith

private lemma integral_value_rpow_le_of_norm_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {pMax C R : ℝ} (hpMax : 0 ≤ pMax) (hC : 0 ≤ C) {v : W1p0 volume Ω 2} (hv : ‖v‖ ≤ R)
    (hsob : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (v : W1p volume Ω 2) x| ^ pMax ≤
      C * ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ pMax) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (v : W1p volume Ω 2) x| ^ pMax ≤ C * R ^ pMax :=
  hsob.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ((W1p.norm_gradient_le _).trans hv) hpMax) hC)

private lemma norm_odeRHS_sub_le {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {k : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    {s t : ℝ} {v w : W1p0 volume Ω 2} (hsub : ∀ φ : W1p0 volume Ω 2,
      |rhsFunctional hn hΩ hp k s v φ - rhsFunctional hn hΩ hp k t w φ| ≤ A * ‖φ‖) :
    ‖odeRHS hn hΩ hp k s v - odeRHS hn hΩ hp k t w‖ ≤ (coercC hn hΩ)⁻¹ * A := by
  let a := odeRHS hn hΩ hp k s v; let b := odeRHS hn hΩ hp k t w; let d := a - b
  have hBd : hardyGradBilin hn Ω d d =
      rhsFunctional hn hΩ hp k s v d - rhsFunctional hn hΩ hp k t w d :=
    (congrArg (fun f : W1p0 volume Ω 2 →L[ℝ] ℝ ↦ f d)
      (map_sub (hardyGradBilin hn Ω) a b)).trans
      ((sub_apply (hardyGradBilin hn Ω a) (hardyGradBilin hn Ω b) d).trans
        (congrArg₂ (· - ·) (hardyGradBilin_odeRHS hn hΩ hp k s v d)
          (hardyGradBilin_odeRHS hn hΩ hp k t w d)))
  refine norm_le_of_hardyGradBilin hn (coercC_spec hn hΩ).1 hA ((coercC_spec hn hΩ).2 d) ?_
  rw [hBd]; exact hsub d

/-- Uniform boundedness of `odeRHS ... t v` on balls for all `t ≥ 0`. -/
theorem odeRHS_bdd {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ≥0, ∀ t ≥ 0, ∀ v ∈ closedBall (0 : W1p0 volume Ω 2) R,
      ‖odeRHS hn hΩ hp k t v‖ ≤ M := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  have hk_b := admissibleCoeff_bounds hk
  have hc := coercC_spec hn hΩ; have hS := sobRpowS_spec hn hΩ hpMax2 hp.2.2.1
  have hC := sobIntC_spec hn hΩ hpMax2.le hp.2.2.1
  let B : ℝ := 2 ^ (pMax / (pMax - 1)) * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
    sobIntC hn hΩ hpMax2.le hp.2.2.1 * R ^ pMax)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hC.1.le (Real.rpow_nonneg hR _)))
  have hA_nn := add_nonneg hR (mul_nonneg hk_b.2.2.2.le (mul_nonneg
    (Real.rpow_nonneg hB_nn (1 / (pMax / (pMax - 1)))) hS.1.le))
  refine ⟨⟨(coercC hn hΩ)⁻¹ * (R + kInf * (B ^ (1 / (pMax / (pMax - 1))) *
      sobRpowS hn hΩ hpMax2 hp.2.2.1)), mul_nonneg (inv_nonneg.mpr hc.1.le) hA_nn⟩,
    fun t ht v hv ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right] at hv
  have hv_m := Lp.aestronglyMeasurable (W1p.value (v : W1p volume Ω 2))
  have hI0 := nonlinFn_rpow_integrableOn hΩ hp ht hv_m
    (integrable_abs_value_rpow_of_lt_sobolevStar hn v hpMax2.le hp.2.2.1)
  have hI_pow : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |nonlinFn p t
      (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^ (1 / (pMax / (pMax - 1))) ≤
      B ^ (1 / (pMax / (pMax - 1))) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hI0.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (integral_value_rpow_le_of_norm_le
        (by linarith) hC.1.le hv (hC.2 v))) (by positivity)))
      (div_nonneg zero_le_one (div_nonneg (by linarith) (by linarith)))
  have hkt : |k t| ≤ kInf := (abs_of_nonneg (hk_b.2.2.1 t ht).1).trans_le (hk_b.2.2.1 t ht).2
  let u := odeRHS hn hΩ hp k t v
  refine norm_le_of_hardyGradBilin hn hc.1 hA_nn (hc.2 u) ?_
  rw [hardyGradBilin_odeRHS hn hΩ hp k t v u, rhsFunctional_apply_inner hn hΩ hp k ht v u]
  have hb1 : |-⟪W1p.gradient (v : W1p volume Ω 2),
      W1p.gradient (u : W1p volume Ω 2)⟫_ℝ| ≤ R * ‖u‖ :=
    (abs_neg _).trans_le ((abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((W1p.norm_gradient_le _).trans hv) (W1p.norm_gradient_le _) (norm_nonneg _) hR))
  have hb2 : |k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x * W1p.value (u : W1p volume Ω 2) x| ≤
      kInf * (B ^ (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ hpMax2 hp.2.2.1) * ‖u‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hkt ((abs_integral_mul_value_le hn hΩ hpMax2 hp.2.2.1
      (nonlinFn_meas hp ht hv_m) hI0.1 u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hI_pow hS.1.le) (norm_nonneg _)))
      (abs_nonneg _) hk_b.2.2.2.le
  exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

private lemma odeRHS_sub_norm_le_of_ball {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {k : ℝ → ℝ} {kInf : ℝ}
    (hk : IsAdmissibleCoeff k kInf) {R B : ℝ}
    (hB : B = 3 ^ pMax * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
      2 * sobIntC hn hΩ (hp.1.trans_le hp.2.1).le hp.2.2.1 * R ^ pMax))
    {t : ℝ} (ht : 0 ≤ t) {v w : W1p0 volume Ω 2} (hv_norm : ‖v‖ ≤ R) (hw_norm : ‖w‖ ≤ R) :
    ‖odeRHS hn hΩ hp k t v - odeRHS hn hΩ hp k t w‖ ≤ (coercC hn hΩ)⁻¹ *
      (1 + kInf * ((pMax - 1) * B ^ ((pMax - 2) / pMax) *
        sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1 *
        sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1)) * ‖v - w‖ := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  have hC := sobIntC_spec hn hΩ hpMax2.le hp.2.2.1
  have hS := sobRpowS_spec hn hΩ hpMax2 hp.2.2.1
  have hB_nn : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hC.1.le)
        (Real.rpow_nonneg ((norm_nonneg v).trans hv_norm) _)))
  have hk_b := admissibleCoeff_bounds hk
  have hdiff_ae : (fun x ↦ |W1p.value (v : W1p volume Ω 2) x - W1p.value (w : W1p volume Ω 2) x| ^
      pMax) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ |W1p.value ((v - w : W1p0 volume Ω 2) : W1p volume Ω 2) x| ^ pMax := by
    filter_upwards [W1p.value_sub_ae (v : W1p volume Ω 2) (w : W1p volume Ω 2)] with x hx
    rw [Submodule.coe_sub]; simp only [Pi.sub_apply] at hx; rw [hx]
  have hI0 := nonlinFn_sub_rpow_integral_le hΩ hp ht (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) (integrable_abs_value_rpow_of_lt_sobolevStar hn v hpMax2.le
      hp.2.2.1) (integrable_abs_value_rpow_of_lt_sobolevStar hn w hpMax2.le hp.2.2.1)
    ((integrable_abs_value_rpow_of_lt_sobolevStar hn (v - w) hpMax2.le hp.2.2.1).congr
      hdiff_ae.symm)
  have hB_le : 3 ^ pMax * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value (v : W1p volume Ω 2) x| ^ pMax) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |W1p.value (w : W1p volume Ω 2) x| ^ pMax)) ≤
      B := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl
      (integral_value_rpow_le_of_norm_le (by linarith) hC.1.le hv_norm (hC.2 v)))
      (integral_value_rpow_le_of_norm_le (by linarith) hC.1.le hw_norm (hC.2 w))).trans_eq
      (by ring)) (by positivity)
  have hvw_b : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (v : W1p volume Ω 2) x - W1p.value (w : W1p volume Ω 2) x| ^ pMax) ^ (1 / pMax) ≤
      sobRpowS hn hΩ hpMax2 hp.2.2.1 * ‖v - w‖ := by
    rw [integral_congr_ae hdiff_ae]
    exact (hS.2 (v - w)).trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) hS.1.le)
  have hI_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x -
          nonlinFn p t (W1p.value (w : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) ≤
      (pMax - 1) * B ^ ((pMax - 2) / pMax) * (sobRpowS hn hΩ hpMax2 hp.2.2.1 * ‖v - w‖) :=
    hI0.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hB_le
      (div_nonneg (by linarith) (by linarith))) (by linarith : 0 ≤ pMax - 1)) hvw_b
      (rpow_int_abs_nonneg Ω _ _ _)
      (mul_nonneg (by linarith : 0 ≤ pMax - 1) (Real.rpow_nonneg hB_nn _)))
  have hkt : |k t| ≤ kInf := by
    rw [abs_of_nonneg (hk_b.2.2.1 t ht).1]; exact (hk_b.2.2.1 t ht).2
  have hmul := (mul_le_mul hkt (mul_le_mul_of_nonneg_right hI_le hS.1.le)
    (mul_nonneg (rpow_int_abs_nonneg Ω _ _ _) hS.1.le) hk_b.2.2.2.le).trans_eq (by ring :
    kInf * ((pMax - 1) * B ^ ((pMax - 2) / pMax) *
      (sobRpowS hn hΩ hpMax2 hp.2.2.1 * ‖v - w‖) * sobRpowS hn hΩ hpMax2 hp.2.2.1) =
    kInf * ((pMax - 1) * B ^ ((pMax - 2) / pMax) *
      sobRpowS hn hΩ hpMax2 hp.2.2.1 * sobRpowS hn hΩ hpMax2 hp.2.2.1) * ‖v - w‖)
  have hK_nn := mul_nonneg (add_nonneg zero_le_one (mul_nonneg hk_b.2.2.2.le (mul_nonneg
    (mul_nonneg (mul_nonneg (by linarith : 0 ≤ pMax - 1)
      (Real.rpow_nonneg hB_nn ((pMax - 2) / pMax))) hS.1.le) hS.1.le))) (norm_nonneg (v - w))
  exact (norm_odeRHS_sub_le hn hΩ hp hK_nn fun φ ↦
    (abs_rhsFunctional_sub_space_le hn hΩ hp k ht v w φ).trans (mul_le_mul_of_nonneg_right
      ((add_le_add_right hmul ‖v - w‖).trans_eq (by ring)) (norm_nonneg φ))).trans_eq (by ring)

/-- Local Lipschitz continuity of `v ↦ odeRHS ... t v` on balls, uniform in `t ≥ 0`. -/
theorem odeRHS_lipschitzOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t ≥ 0,
      LipschitzOnWith K (odeRHS hn hΩ hp k t) (closedBall (0 : W1p0 volume Ω 2) R) := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  have hk_b := admissibleCoeff_bounds hk
  have hS := sobRpowS_spec hn hΩ hpMax2 hp.2.2.1
  let B : ℝ := 3 ^ pMax * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
    2 * sobIntC hn hΩ hpMax2.le hp.2.2.1 * R ^ pMax)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (sobIntC_spec hn hΩ hpMax2.le hp.2.2.1).1.le)
      (Real.rpow_nonneg hR _)))
  have hK_nn := mul_nonneg (inv_nonneg.mpr (coercC_spec hn hΩ).1.le) (add_nonneg zero_le_one
    (mul_nonneg hk_b.2.2.2.le (mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ pMax - 1)
      (Real.rpow_nonneg hB_nn ((pMax - 2) / pMax))) hS.1.le) hS.1.le)))
  refine ⟨⟨(coercC hn hΩ)⁻¹ * (1 + kInf * ((pMax - 1) * B ^ ((pMax - 2) / pMax) *
      sobRpowS hn hΩ hpMax2 hp.2.2.1 * sobRpowS hn hΩ hpMax2 hp.2.2.1)), hK_nn⟩,
    fun t ht ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun v hv w hw ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right] at hv hw
  exact (odeRHS_sub_norm_le_of_ball hn hΩ hp hk rfl ht hv hw).trans_eq rfl

private lemma odeRHS_time_sub_norm_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {k : ℝ → ℝ} {kInf : ℝ}
    (hk : IsAdmissibleCoeff k kInf) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : W1p0 volume Ω 2) :
    ‖odeRHS hn hΩ hp k s v - odeRHS hn hΩ hp k t v‖ ≤ (coercC hn hΩ)⁻¹ *
      (|k s - k t| * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1) +
        kInf * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x -
            nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
          (1 / (pMax / (pMax - 1))) * sobRpowS hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1)) := by
  have hk_b := admissibleCoeff_bounds hk
  have hS_nn := (sobRpowS_spec hn hΩ (hp.1.trans_le hp.2.1) hp.2.2.1).1.le
  have hks : |k s| ≤ kInf := (abs_of_nonneg (hk_b.2.2.1 s hs).1).trans_le (hk_b.2.2.1 s hs).2
  have hI_nn := mul_nonneg (rpow_int_abs_nonneg Ω (fun x ↦ nonlinFn p s
    (W1p.value (v : W1p volume Ω 2)) x - nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x)
    (pMax / (pMax - 1)) (1 / (pMax / (pMax - 1)))) hS_nn
  have hA_nn := add_nonneg (mul_nonneg (abs_nonneg (k s - k t)) (mul_nonneg (rpow_int_abs_nonneg Ω
    (nonlinFn p t (W1p.value (v : W1p volume Ω 2)))
    (pMax / (pMax - 1)) (1 / (pMax / (pMax - 1)))) hS_nn)) (mul_nonneg hk_b.2.2.2.le hI_nn)
  exact norm_odeRHS_sub_le hn hΩ hp hA_nn fun φ ↦
    (abs_rhsFunctional_sub_time_le hn hΩ hp k hs ht v φ).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hks hI_nn)) (norm_nonneg φ))

/-- Time continuity of `t ↦ odeRHS ... t v` on `[0, ∞)`. -/
theorem odeRHS_continuousOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    (v : W1p0 volume Ω 2) :
    ContinuousOn (fun t ↦ odeRHS hn hΩ hp k t v) (Ici 0) := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  have hk_b := admissibleCoeff_bounds hk
  let S := sobRpowS hn hΩ hpMax2 hp.2.2.1
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hrpow_lim := tendsto_integral_nonlinFn_sub_rpow hΩ hp (Lp.aestronglyMeasurable
    (W1p.value (v : W1p volume Ω 2))) (integrable_abs_value_rpow_of_lt_sobolevStar hn v
      hpMax2.le hp.2.2.1) ht
  have hk_lim : Tendsto (fun s ↦ |k s - k t|) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa only [sub_self, abs_zero] using
      ((hk_b.1 t ht).tendsto.sub (tendsto_const_nhds (x := k t))).abs
  let M_t : ℝ := (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |nonlinFn p t
    (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^ (1 / (pMax / (pMax - 1))) * S
  have hupper_lim : Tendsto (fun s ↦ (coercC hn hΩ)⁻¹ * (|k s - k t| * M_t + kInf * ((∫ x in
      (Ω : Set (EuclideanSpace ℝ (Fin n))), |nonlinFn p s (W1p.value (v : W1p volume Ω 2)) x -
        nonlinFn p t (W1p.value (v : W1p volume Ω 2)) x| ^ (pMax / (pMax - 1))) ^
      (1 / (pMax / (pMax - 1))) * S))) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hk_lim.mul_const M_t).add ((hrpow_lim.mul_const S).const_mul kInf)).const_mul
        (coercC hn hΩ)⁻¹
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hupper_lim
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact odeRHS_time_sub_norm_le hn hΩ hp hk hs ht v

end ODEVectorField

end Papers.arxiv_2506_04498
