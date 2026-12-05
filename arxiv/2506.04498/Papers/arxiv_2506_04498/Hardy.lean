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

public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hardy Inequality on $W^{1,2}_0(\Omega)$

Formalization of Lemma 2.1 of `arXiv:2506.04498v3` under standard Lean axioms: the $L^2$ Hardy
inequality on $W^{1,2}_0(\Omega)$ for $n \ge 3$ and construction of the canonical continuous
linear Hardy operator $u \mapsto u / \|\cdot\|$.

## Main declarations

- `Papers.arxiv_2506_04498.hardyL`: the continuous linear Hardy operator
  $W^{1,2}_0(\Omega) \to L^2(\Omega)$.
- `Papers.arxiv_2506_04498.hardyL_apply_ae`: a.e. characterization
  `(hardyL hn Ω u : E → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖`.
- `Papers.arxiv_2506_04498.norm_hardyL_le`: the sharp $L^2$ Hardy bound
  `‖hardyL hn Ω u‖ ≤ (2 / ((n : ℝ) - 2)) * ‖W1p.gradient (u : W1p volume Ω 2)‖`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Smoothness and regularized integration by parts on test functions -/

private lemma norm_sq_add_eps_sq_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) : 0 < ‖x‖ ^ 2 + ε ^ 2 := by
  positivity

private lemma continuous_norm_sq_add_eps_sq {n : ℕ} (ε : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 + ε ^ 2) :=
  (continuous_norm.pow 2).add continuous_const

private lemma contDiff_coord_div {n : ℕ} (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x j / (‖x‖ ^ 2 + ε ^ 2)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.div ((contDiff_norm_sq ℝ).add contDiff_const)
    fun x ↦ (norm_sq_add_eps_sq_pos hε x).ne'

private lemma lineDeriv_coord_div_single {n : ℕ} (j : Fin n) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j / (‖y‖ ^ 2 + ε ^ 2)) x
        (EuclideanSpace.single j (1 : ℝ)) =
      1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + ε ^ 2)
      ((2 • innerSL ℝ x) ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).norm_sq.add_const (ε ^ 2)
  have hr : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := (norm_sq_add_eps_sq_pos hε x).ne'
  have hinv := (hasDerivAt_inv hr).comp_hasFDerivAt x h2
  have hmul := h1.mul hinv
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j / (‖y‖ ^ 2 + ε ^ 2)) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) *
        ((fun y : ℝ ↦ y⁻¹) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + ε ^ 2) := by
    ext y; exact div_eq_mul_inv _ _
  rw [heq, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, smul_eq_mul]
  have hp : EuclideanSpace.proj (𝕜 := ℝ) j (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    simp [EuclideanSpace.proj]
  have hi : (innerSL ℝ x) (EuclideanSpace.single j (1 : ℝ)) = x j := by
    have h0 : (innerSL ℝ x) (EuclideanSpace.single j (1 : ℝ)) =
        ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := rfl
    rw [h0, EuclideanSpace.inner_single_right]
    simp
  rw [hp, hi]
  field_simp
  ring

private lemma integrableOn_coord_div_sq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x ↦
        (1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 := by
    have hden := continuous_norm_sq_add_eps_sq (n := n) ε
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    refine ((continuous_const.div hden fun x ↦ (norm_sq_add_eps_sq_pos hε x).ne').sub
      ((continuous_const.mul (hcoord.pow 2)).div (hden.pow 2) fun x ↦
        pow_ne_zero 2 (norm_sq_add_eps_sq_pos hε x).ne')).mul (φ.continuous.pow 2)
  have hsupp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := _))
      (closure_minimal (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))
        (isClosed_tsupport (f := _)))
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma integrableOn_coord_div_grad {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x ↦
        2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
          ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
    have hden := continuous_norm_sq_add_eps_sq (n := n) ε
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hdiv := hcoord.div hden fun x ↦ (norm_sq_add_eps_sq_pos hε x).ne'
    have hinner : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
      Continuous.inner continuous_const (continuous_gradient_testFunction φ)
    exact (((continuous_const.mul hdiv).mul φ.continuous).mul hinner)
  have hsupp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦
      2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := _))
      (closure_minimal (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))
        (isClosed_tsupport (f := _)))
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma integral_eps_identity_coord {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) (j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 +
          2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
            ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) = 0 := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x j / (‖x‖ ^ 2 + ε ^ 2)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω := (contDiff_coord_div j hε).contDiffOn
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hg φ
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hwk := (hasWeakFDerivOn_testFunction (μ := volume) φ).hasWeakLineDerivOn e
  have hibp := hwk.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hint1 : Integrable (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x)
      volume := by
    simpa [smul_eq_mul] using
      integrable_lineDeriv_smul_of_locallyIntegrableOn hwk.locallyIntegrableOn ψ e
  have hint2 : Integrable
      (fun x ↦ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) volume := by
    simpa [smul_eq_mul, real_inner_comm] using
      TestFunction.integrable_smul ψ hwk.locallyIntegrableOn_deriv
  have hzero_full :
      ∫ x, (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x +
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) = 0 := by
    rw [integral_add hint1 hint2]
    have h1 : ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x =
        -∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      have h : ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x =
          -∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (innerSL ℝ (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) e := by
        simpa only [smul_eq_mul] using hibp
      have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin n),
          (innerSL ℝ (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) e =
            ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := fun x ↦
        (real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) e).symm
      simpa only [hinner_eq] using h
    linarith
  have hzero_set :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x +
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
            ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) = 0 := by
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x =
        ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e * φ x := by
      simpa only [smul_eq_mul] using setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        (μ := volume) (w := (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ψ e
    have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      simpa only [smul_eq_mul] using setIntegral_smul_eq_integral_smul (μ := volume)
        (w := fun x ↦ ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) ψ
    rw [integral_add hint1.integrableOn hint2.integrableOn, h1, h2, ← integral_add hint1 hint2]
    exact hzero_full
  rw [← hzero_set]
  refine (integral_congr_ae (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x _ ↦ ?_)).symm
  have hld : lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x e =
      g x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e +
        fderiv ℝ g x e * φ x := by
    have hcoe : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) = fun y ↦ g y • φ y := hψ
    rw [hcoe, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (hg.differentiableOn (by simp)) φ x e]
    simp only [smul_eq_mul]
  have hφ_ld : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e =
      ⟪e, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
    rw [TestFunction.lineDeriv_eq_fderiv, ← inner_gradient_left, real_inner_comm]
  have hψx : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x = g x * φ x := by
    have hcoe := congrFun hψ x
    simpa only [smul_eq_mul] using hcoe
  rw [hld, hφ_ld, hψx]
  have hdg : fderiv ℝ g x e =
      1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 :=
    lineDeriv_coord_div_single j hε x
  rw [hdg]
  simp only [g]
  ring

private lemma integral_finset_sum_on {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ j ∈ s, IntegrableOn (f j) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ∑ j ∈ s, f j x =
      ∑ j ∈ s, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f j x := by
  classical
  have hint_sum : ∀ t : Finset (Fin n),
      (∀ j ∈ t, IntegrableOn (f j) (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      IntegrableOn (fun x ↦ ∑ j ∈ t, f j x) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k u hku ih =>
      simp only [Finset.sum_insert hku]
      exact (ht k (Finset.mem_insert_self k u)).add
        (ih fun m hm ↦ ht m (Finset.mem_insert_of_mem hm))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    rw [integral_add (hf j (Finset.mem_insert_self j t))
        (hint_sum t fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)),
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

private lemma integrableOn_sq_div_norm_sq_add_eps {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x ↦ (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) :=
    (φ.continuous.pow 2).div (continuous_norm_sq_add_eps_sq _) fun x ↦
      (norm_sq_add_eps_sq_pos hε x).ne'
  have hsupp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦
      (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := _))
      (closure_minimal (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))
        (isClosed_tsupport (f := _)))
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma integrableOn_rad_weight_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun x ↦ (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 :=
    ((((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).div
      ((continuous_norm_sq_add_eps_sq ε).pow 2) fun x ↦
        pow_ne_zero 2 (norm_sq_add_eps_sq_pos hε x).ne').mul (φ.continuous.pow 2))
  have hsupp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := _))
      (closure_minimal (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))
        (isClosed_tsupport (f := _)))
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma integrableOn_inner_grad_div {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun x ↦ 2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2) :=
    (((continuous_const.mul φ.continuous).mul
      (continuous_id.inner (continuous_gradient_testFunction φ))).div
      (continuous_norm_sq_add_eps_sq ε) fun x ↦ (norm_sq_add_eps_sq_pos hε x).ne')
  have hsupp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦
      2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2) :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := _))
      (closure_minimal (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))
        (isClosed_tsupport (f := _)))
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

private lemma integral_eps_identity {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2)) := by
  have hsum :
      ∑ j : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 +
          2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
            ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ integral_eps_identity_coord φ j hε
  rw [← integral_finset_sum_on Finset.univ
    (fun j x ↦
      (1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 +
        2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
          ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
    fun j _ ↦ (integrableOn_coord_div_sq φ j hε).add (integrableOn_coord_div_grad φ j hε)] at hsum
  have hcongr :
      (fun x ↦ ∑ j : Fin n,
        ((1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 +
          2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
            ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)) =
      fun x ↦
        (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 +
          2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2) := by
    ext x
    rw [Finset.sum_add_distrib]
    have hnorm : ∑ j : Fin n, x j ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
    have hinner :
        ∑ j : Fin n, x j *
            ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
          ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.inner_single_left]
      simp [mul_comm]
    have hpart1 :
        ∑ j : Fin n, (1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * (φ x) ^ 2 =
          (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hsub : ∑ j : Fin n, 2 * x j ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 =
          2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hnorm]
      rw [hsub]
      have hr : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := (norm_sq_add_eps_sq_pos hε x).ne'
      field_simp
      ring
    have hpart2 :
        ∑ j : Fin n, 2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
            ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
          2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2) := by
      calc ∑ j : Fin n, 2 * (x j / (‖x‖ ^ 2 + ε ^ 2)) * φ x *
              ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ
          = ∑ j : Fin n, (2 * φ x / (‖x‖ ^ 2 + ε ^ 2)) *
              (x j * ⟪EuclideanSpace.single j (1 : ℝ),
                ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = (2 * φ x / (‖x‖ ^ 2 + ε ^ 2)) * ∑ j : Fin n, x j *
              ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
            rw [← Finset.mul_sum]
        _ = 2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2) := by
            rw [hinner]; ring
    rw [hpart1, hpart2]
  rw [hcongr] at hsum
  have hintA := integrableOn_rad_weight_sq φ hε
  have hintB := integrableOn_inner_grad_div φ hε
  rw [integral_add hintA hintB] at hsum
  linarith

/-! ### Pointwise AM-GM and ε-regularized Hardy bound on test functions -/

private lemma integral_eps_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      (4 / ((n : ℝ) - 2) ^ 2) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hint_sq := integrableOn_sq_div_norm_sq_add_eps φ hε
  have hint_lhs := integrableOn_rad_weight_sq φ hε
  have hint_rhs := (integrableOn_inner_grad_div φ hε).neg
  have hint_grad : IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
      (continuous_gradient_testFunction φ).norm.pow 2
    have hsupp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
      φ.hasCompactSupport.gradient.of_isClosed_subset (isClosed_tsupport (f := _))
        (closure_minimal (fun x hx ↦ subset_tsupport _ (fun h0 ↦ hx (by simp [h0])))
          (isClosed_tsupport (f := _)))
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hlow :
      ((n : ℝ) - 2) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hint_sq.const_mul _) hint_lhs fun x ↦ ?_
    have hr := norm_sq_add_eps_sq_pos hε x
    have hnum : ((n : ℝ) - 2) * (‖x‖ ^ 2 + ε ^ 2) ≤ ((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2 := by
      nlinarith [sq_nonneg ε]
    have hfrac : ((n : ℝ) - 2) / (‖x‖ ^ 2 + ε ^ 2) ≤
        (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ hr (sq_pos_of_pos hr)]
      calc ((n : ℝ) - 2) * (‖x‖ ^ 2 + ε ^ 2) ^ 2
          = ((n : ℝ) - 2) * (‖x‖ ^ 2 + ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) := by ring
        _ ≤ (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) * (‖x‖ ^ 2 + ε ^ 2) := by gcongr
    calc ((n : ℝ) - 2) * ((φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2))
        = ((n : ℝ) - 2) / (‖x‖ ^ 2 + ε ^ 2) * (φ x) ^ 2 := by ring
      _ ≤ (((n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * ε ^ 2) / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * (φ x) ^ 2 := by
          gcongr
  have hup :
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2)) ≤
        ((n : ℝ) - 2) / 2 *
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
          2 / ((n : ℝ) - 2) *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_sq.const_mul _) (hint_grad.const_mul _)]
    refine integral_mono hint_rhs ((hint_sq.const_mul _).add (hint_grad.const_mul _)) fun x ↦ ?_
    have hr := norm_sq_add_eps_sq_pos hε x
    have hcs : |⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| ≤
        ‖x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ :=
      abs_real_inner_le_norm x _
    have hneg_le : -(2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ / (‖x‖ ^ 2 + ε ^ 2)) ≤
        2 * |φ x| * (‖x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖) / (‖x‖ ^ 2 + ε ^ 2) := by
      have h1 : -(2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) ≤
          2 * |φ x| * (‖x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖) := by
        calc -(2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
            ≤ |2 * φ x * ⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| := neg_le_abs _
          _ = 2 * |φ x| * |⟪x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * |φ x| * (‖x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖) := by gcongr
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h1 hr.le
    refine hneg_le.trans ?_
    rw [div_le_iff₀ hr]
    have hsq := sq_nonneg (((n : ℝ) - 2) * |φ x| -
      2 * ‖x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖)
    have hr_ge : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)
    have hgrad_sq : 4 * ‖x‖ ^ 2 * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 ≤
        4 * (‖x‖ ^ 2 + ε ^ 2) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by gcongr
    have hmul :
        2 * ((n : ℝ) - 2) * (2 * |φ x| * (‖x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖)) ≤
          2 * ((n : ℝ) - 2) * ((((n : ℝ) - 2) / 2 * ((φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
            2 / ((n : ℝ) - 2) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) *
            (‖x‖ ^ 2 + ε ^ 2)) := by
      have hclear :
          2 * ((n : ℝ) - 2) * ((((n : ℝ) - 2) / 2 * ((φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
            2 / ((n : ℝ) - 2) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) *
            (‖x‖ ^ 2 + ε ^ 2)) =
            ((n : ℝ) - 2) ^ 2 * (φ x) ^ 2 +
              4 * (‖x‖ ^ 2 + ε ^ 2) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
        have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
        have hr_ne : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := hr.ne'
        field_simp
        ring
      rw [hclear, ← sq_abs (φ x)]
      nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hid := integral_eps_identity φ hε
  have hmain :
      ((n : ℝ) - 2) / 2 *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
        2 / ((n : ℝ) - 2) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
    linarith [hlow, hup, hid]
  have hhalf_pos : 0 < ((n : ℝ) - 2) / 2 := by positivity
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2)
      = (2 / ((n : ℝ) - 2)) * (((n : ℝ) - 2) / 2 *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
        field_simp
    _ ≤ (2 / ((n : ℝ) - 2)) * (2 / ((n : ℝ) - 2) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) := by
        gcongr
    _ = (4 / ((n : ℝ) - 2) ^ 2) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
        field_simp; ring

/-! ### Passing ε → 0 via Monotone Convergence and extending to W^{1,2}_0(Ω) via Fatou -/

private lemma norm_gradient_ofTestFunction_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) φ ▸
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
  rw [hx]

private lemma lintegral_enorm_testFunction_div_norm_sq_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) :
    ∫⁻ x, ‖(φ x / ‖x‖ : ℝ)‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal ((2 / ((n : ℝ) - 2) *
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖) ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((φ x) ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦ by
    have hε : 0 < (1 / ((k : ℝ) + 1)) := by positivity
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        (φ x) ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) :=
      (φ.continuous.pow 2).div (continuous_norm_sq_add_eps_sq _) fun x ↦
        (norm_sq_add_eps_sq_pos hε x).ne'
    exact (ENNReal.continuous_ofReal.comp hcont).measurable
  have hF_mono : Monotone F := fun k₁ k₂ hk x ↦ by
    apply ENNReal.ofReal_le_ofReal
    have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
    have hle : (1 / ((k₂ : ℝ) + 1)) ^ 2 ≤ (1 / ((k₁ : ℝ) + 1)) ^ 2 := by
      gcongr
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (norm_sq_add_eps_sq_pos (by positivity) x) (by linarith)
  have hmct : ∫⁻ x, ⨆ k, F k x ∂μ = ⨆ k, ∫⁻ x, F k x ∂μ := lintegral_iSup hF_meas hF_mono
  have hbound : ⨆ k, ∫⁻ x, F k x ∂μ ≤
      ENNReal.ofReal ((2 / ((n : ℝ) - 2) *
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖) ^ 2) := by
    refine iSup_le fun k ↦ ?_
    have hε : 0 < (1 / ((k : ℝ) + 1)) := by positivity
    have hint := integrableOn_sq_div_norm_sq_add_eps φ hε
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (norm_sq_add_eps_sq_pos hε x).le)]
    apply ENNReal.ofReal_le_ofReal
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (φ x) ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
        ≤ (4 / ((n : ℝ) - 2) ^ 2) *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
          integral_eps_bound hn φ hε
      _ = (2 / ((n : ℝ) - 2) * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖) ^ 2 := by
          rw [← norm_gradient_ofTestFunction_sq φ]; field_simp; ring
  have hne0 : ∀ᵐ x ∂μ, x ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
        simp at h0⟩⟩
    have hzero : μ {0} = 0 :=
      le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0))
    rw [ae_iff]
    simp [hzero]
  have hae_eq :
      (fun x ↦ ‖(φ x / ‖x‖ : ℝ)‖ₑ ^ (2 : ℝ)) =ᵐ[μ] fun x ↦ ⨆ k, F k x := by
    filter_upwards [hne0] with x hx
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hlim_eps : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.pow 2
    have hlim_ratio :
        Tendsto (fun k : ℕ ↦ (φ x) ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
          atTop (𝓝 ((φ x) ^ 2 / (‖x‖ ^ 2 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hlim_eps) (by linarith)
    have hlim_enn : Tendsto (fun k ↦ F k x) atTop (𝓝 (ENNReal.ofReal ((φ x / ‖x‖) ^ 2))) := by
      have hsq : (φ x) ^ 2 / (‖x‖ ^ 2 + 0) = (φ x / ‖x‖) ^ 2 := by
        rw [add_zero, div_pow]
      rw [hsq] at hlim_ratio
      exact ENNReal.tendsto_ofReal hlim_ratio
    have hiSup_eq : ⨆ k, F k x = ENNReal.ofReal ((φ x / ‖x‖) ^ 2) :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun k₁ k₂ hk ↦ hF_mono hk x) hlim_enn
    rw [hiSup_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    norm_cast
    simp [sq_abs]
  rw [lintegral_congr_ae hae_eq, hmct]
  exact hbound

private lemma enorm_rpow_two_eq_ofReal (r : ℝ) :
    ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg r) (by norm_num)]
  congr 1
  norm_cast
  simp [sq_abs]

private lemma lintegral_enorm_value_div_norm_sq_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ∫⁻ x, ‖W1p.value (u : W1p volume Ω 2) x / ‖x‖‖ₑ ^ (2 : ℝ)
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal ((2 / ((n : ℝ) - 2) * ‖W1p.gradient (u : W1p volume Ω 2)‖) ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hmem_range : (u : W1p volume Ω 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]; exact u.2
  obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp hmem_range
  choose φ hφ using hv_mem
  have hval_tend : Tendsto (fun k ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (φ k)))
      atTop (𝓝 (W1p.value (u : W1p volume Ω 2))) := by
    have := (W1p.tendsto_iff_value_gradient.mp hv_tend).1
    simpa [hφ] using this
  have hgrad_tend : Tendsto (fun k ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (φ k)))
      atTop (𝓝 (W1p.gradient (u : W1p volume Ω 2))) := by
    have := (W1p.tendsto_iff_value_gradient.mp hv_tend).2
    simpa [hφ] using this
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  let ψ : ℕ → 𝓓(Ω, ℝ) := fun k ↦ φ (ns k)
  have hae_test : ∀ᵐ x ∂μ, ∀ k, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (ψ k)) x = ψ k x :=
    ae_all_iff.mpr fun k ↦ W1p.value_ofTestFunctionₗ_ae (ψ k)
  have hae_pt : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x)
        atTop (𝓝 (W1p.value (u : W1p volume Ω 2) x)) := by
    filter_upwards [hns_ae, hae_test] with x hx1 hx2
    have heq : (fun k ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) =
        fun k ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (φ (ns k))) x :=
      funext fun k ↦ (hx2 k).symm
    exact heq ▸ hx1
  have hliminf_ae :
      (fun x ↦ ‖W1p.value (u : W1p volume Ω 2) x / ‖x‖‖ₑ ^ (2 : ℝ)) =ᵐ[μ]
        fun x ↦ liminf (fun k ↦ ‖(ψ k x / ‖x‖ : ℝ)‖ₑ ^ (2 : ℝ)) atTop := by
    filter_upwards [hae_pt] with x hx
    have hcont : Continuous (fun t : ℝ ↦ ENNReal.ofReal ((t / ‖x‖) ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((continuous_id.div_const ‖x‖).pow 2)
    have htend : Tendsto (fun k ↦ ‖(ψ k x / ‖x‖ : ℝ)‖ₑ ^ (2 : ℝ))
        atTop (𝓝 (‖W1p.value (u : W1p volume Ω 2) x / ‖x‖‖ₑ ^ (2 : ℝ))) := by
      simp only [enorm_rpow_two_eq_ofReal]
      exact hcont.continuousAt.tendsto.comp hx
    exact htend.liminf_eq.symm
  have hmeas_k : ∀ k, Measurable (fun x ↦ ‖(ψ k x / ‖x‖ : ℝ)‖ₑ ^ (2 : ℝ)) := fun k ↦
    (((ψ k).continuous.measurable.div continuous_norm.measurable).eNorm).pow_const _
  have hfatou :
      ∫⁻ x, ‖W1p.value (u : W1p volume Ω 2) x / ‖x‖‖ₑ ^ (2 : ℝ) ∂μ ≤
        liminf (fun k ↦ ∫⁻ x, ‖(ψ k x / ‖x‖ : ℝ)‖ₑ ^ (2 : ℝ) ∂μ) atTop := by
    rw [lintegral_congr_ae hliminf_ae]
    exact lintegral_liminf_le hmeas_k
  have hgrad_norm_tend :
      Tendsto (fun k ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ k))‖)
        atTop (𝓝 ‖W1p.gradient (u : W1p volume Ω 2)‖) :=
    (hgrad_tend.comp hns_mono.tendsto_atTop).norm
  have hC_tend :
      Tendsto (fun k ↦
          ENNReal.ofReal ((2 / ((n : ℝ) - 2) *
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (ψ k))‖) ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((2 / ((n : ℝ) - 2) *
          ‖W1p.gradient (u : W1p volume Ω 2)‖) ^ 2))) :=
    ENNReal.tendsto_ofReal (((tendsto_const_nhds.mul hgrad_norm_tend)).pow 2)
  refine hfatou.trans ?_
  refine (liminf_le_liminf (.of_forall fun k ↦
    lintegral_enorm_testFunction_div_norm_sq_le hn (ψ k))).trans_eq ?_
  exact hC_tend.liminf_eq

private lemma eLpNorm_value_div_norm_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    eLpNorm (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (2 / ((n : ℝ) - 2) * ‖W1p.gradient (u : W1p volume Ω 2)‖) := by
  have haes : AEStronglyMeasurable (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω 2))).aemeasurable.div
      continuous_norm.measurable.aemeasurable).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haes]
  simp only [ENNReal.toReal_ofNat]
  have hpow := ENNReal.rpow_le_rpow (lintegral_enorm_value_div_norm_sq_le hn u)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hpow.trans_eq ?_
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hc : 0 ≤ 2 / ((n : ℝ) - 2) * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by positivity
  rw [ENNReal.ofReal_pow hc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- For every $u \in W^{1,2}_0(\Omega)$ in dimension $n \ge 3$, the function
$x \mapsto u(x) / \|x\|$ belongs to $L^2(\Omega)$ (Lemma 2.1). -/
theorem memLp_value_div_norm {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    MemLp (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (eLpNorm_value_div_norm_le hn u).trans_lt ENNReal.ofReal_lt_top

private lemma toLp_value_div_norm_add {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u v : W1p0 volume Ω 2) :
    (memLp_value_div_norm hn (u + v)).toLp
        (fun x ↦ W1p.value ((u + v : W1p0 volume Ω 2) : W1p volume Ω 2) x / ‖x‖) =
      (memLp_value_div_norm hn u).toLp
          (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖) +
        (memLp_value_div_norm hn v).toLp
          (fun x ↦ W1p.value (v : W1p volume Ω 2) x / ‖x‖) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let fu := fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖
  let fv := fun x ↦ W1p.value (v : W1p volume Ω 2) x / ‖x‖
  let fuv := fun x ↦ W1p.value ((u + v : W1p0 volume Ω 2) : W1p volume Ω 2) x / ‖x‖
  refine Lp.ext ?_
  have hL : ⇑((memLp_value_div_norm hn (u + v)).toLp fuv) =ᵐ[μ] fuv :=
    (memLp_value_div_norm hn (u + v)).coeFn_toLp
  have hadd : ⇑((memLp_value_div_norm hn u).toLp fu + (memLp_value_div_norm hn v).toLp fv) =ᵐ[μ]
      ⇑((memLp_value_div_norm hn u).toLp fu) + ⇑((memLp_value_div_norm hn v).toLp fv) :=
    Lp.coeFn_add _ _
  have hu := (memLp_value_div_norm hn u).coeFn_toLp
  have hv := (memLp_value_div_norm hn v).coeFn_toLp
  have hval := W1p.value_add_ae (u : W1p volume Ω 2) (v : W1p volume Ω 2)
  filter_upwards [hL, hadd, hu, hv, hval] with x hxL hxadd hxu hxv hxval
  rw [hxL, hxadd, Pi.add_apply, hxu, hxv]
  dsimp only [fuv, fu, fv]
  rw [Submodule.coe_add]
  simp only [Pi.add_apply] at hxval
  rw [hxval, add_div]

private lemma toLp_value_div_norm_smul {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (c : ℝ) (u : W1p0 volume Ω 2) :
    (memLp_value_div_norm hn (c • u)).toLp
        (fun x ↦ W1p.value ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2) x / ‖x‖) =
      c • (memLp_value_div_norm hn u).toLp
        (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let fu := fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖
  let fcu := fun x ↦ W1p.value ((c • u : W1p0 volume Ω 2) : W1p volume Ω 2) x / ‖x‖
  refine Lp.ext ?_
  have hL : ⇑((memLp_value_div_norm hn (c • u)).toLp fcu) =ᵐ[μ] fcu :=
    (memLp_value_div_norm hn (c • u)).coeFn_toLp
  have hsmul : ⇑(c • (memLp_value_div_norm hn u).toLp fu) =ᵐ[μ]
      c • ⇑((memLp_value_div_norm hn u).toLp fu) :=
    Lp.coeFn_smul c _
  have hu := (memLp_value_div_norm hn u).coeFn_toLp
  have hval := W1p.value_smul_ae c (u : W1p volume Ω 2)
  filter_upwards [hL, hsmul, hu, hval] with x hxL hxsmul hxu hxval
  rw [hxL, hxsmul, Pi.smul_apply, smul_eq_mul, hxu]
  dsimp only [fcu, fu]
  rw [Submodule.coe_smul]
  simp only [Pi.smul_apply, smul_eq_mul] at hxval
  rw [hxval, mul_div_assoc]

private lemma norm_toLp_value_div_norm_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ‖(memLp_value_div_norm hn u).toLp
        (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖)‖ ≤
      (2 / ((n : ℝ) - 2)) * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hc : 0 ≤ 2 / ((n : ℝ) - 2) * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by positivity
  rw [Lp.norm_toLp]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_value_div_norm_le hn u)
  simpa [ENNReal.toReal_ofReal hc] using hle

/-- The canonical continuous linear Hardy operator
$u \mapsto (x \mapsto u(x) / \|x\|)$ from $W^{1,2}_0(\Omega)$ to $L^2(\Omega)$ for $n \ge 3$. -/
def hardyL {n : ℕ} (hn : 3 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memLp_value_div_norm hn u).toLp
          (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖)
      map_add' := fun u v ↦ toLp_value_div_norm_add hn u v
      map_smul' := fun c u ↦ by
        simpa only [RingHom.id_apply] using toLp_value_div_norm_smul hn c u }
    (2 / ((n : ℝ) - 2))
    (fun u ↦ by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      refine (norm_toLp_value_div_norm_le hn u).trans ?_
      have hgrad : ‖W1p.gradient (u : W1p volume Ω 2)‖ ≤ ‖u‖ :=
        W1p.norm_gradient_le (u : W1p volume Ω 2)
      gcongr)

/-- Definitional unfolding of `hardyL`. -/
theorem hardyL_def {n : ℕ} (hn : 3 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p0 volume Ω 2) :
    hardyL hn Ω u =
      (memLp_value_div_norm hn u).toLp
        (fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖) := by
  rw [hardyL, LinearMap.mkContinuous_apply]; rfl

/-- Almost-everywhere characterization of the Hardy operator `hardyL`:
$(\mathrm{hardyL}(u))(x) = u(x) / \|x\|$ for a.e. $x \in \Omega$. -/
theorem hardyL_apply_ae {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    (hardyL hn Ω u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.value (u : W1p volume Ω 2) x / ‖x‖ := by
  rw [hardyL_def]
  exact (memLp_value_div_norm hn u).coeFn_toLp

/-- Hardy inequality in $L^2$ on $W^{1,2}_0(\Omega)$ (Lemma 2.1):
$\|u / |\cdot|\|_{L^2(\Omega)} \le \frac{2}{n-2} \|\nabla u\|_{L^2(\Omega)}$ for $n \ge 3$. -/
theorem norm_hardyL_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ‖hardyL hn Ω u‖ ≤ (2 / ((n : ℝ) - 2)) * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  rw [hardyL_def]
  exact norm_toLp_value_div_norm_le hn u

end Papers.arxiv_2506_04498
