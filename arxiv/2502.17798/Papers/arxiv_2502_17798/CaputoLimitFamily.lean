/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.Model

import Papers.arxiv_2502_17798.CaputoLimit
import PaperLib.Analysis.FractionalCalculus.CaputoExistence
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lyapunov Caputo Solution Families and `β → 1⁻` ODE Limit Construction

Generic Lyapunov-dissipative family existence and uniform `β → 1⁻` Picard–Lindelöf limit
theorems used to construct non-constant Caputo trajectories and non-vacuity witnesses for the
integer-order ODE limit in `arXiv:2502.17798`, proved on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

## Main results

- `exists_lyapunov_caputo_family`: for any `C²` vector field on `Fin n → ℝ` satisfying a local
  Lyapunov dissipativity condition in coordinates `A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Fin n → ℝ`,
  constructs a `β`-indexed family of non-constant global Caputo solutions for all `β ∈ (0, 1)`.
- `exists_nonconst_isCaputoGlobalSol_and_nhdsLT_one_limit_of_lyapunov`: strengthens the family
  existence to exhibit `T > 0` and a non-constant classical solution `X₁` with
  `TendstoUniformlyOn X X₁ (𝓝[<] 1) (Icc 0 T)` and nonzero derivative on `(0, T)`.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`):
  - Section 2 (`\eqref{eq:dML}`, `\eqref{eq:Caputo2}`, `β → 1` limit).
-/

public section

namespace Papers.arxiv_2502_17798

open Filter MeasureTheory Set
open scoped Topology

private lemma exists_lipschitzOnWith_closedBall_of_contDiff_one
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ (1 : WithTop ℕ∞) g) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K g (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun x _ ↦ hg.differentiable (by simp) x) (fun x hx ↦ ?_) (convex_closedBall 0 R)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  change ‖fderiv ℝ g x‖ ≤ max C 0
  exact (hC x hx).trans (le_max_left _ _)

private lemma continuousOn_lt_of_exit {φ : ℝ → ℝ} {T c : ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (h0 : φ 0 < c)
    (hno : ∀ t₁ ∈ Icc 0 T, 0 < t₁ → c ≤ φ t₁ → (∀ s ∈ Ioo 0 t₁, φ s < c) → False) :
    ∀ t ∈ Icc 0 T, φ t < c := by
  let S : Set ℝ := Icc 0 T ∩ φ ⁻¹' Ici c
  by_cases hS : S.Nonempty
  · exfalso
    have hS_closed : IsClosed S := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ := sInf S; have ht₁ := hS_closed.csInf_mem hS hS_bdd
    have ht₁_pos : 0 < t₁ := (ht₁.1.1.eq_or_lt).resolve_left fun h ↦ by
      have hmem0 : (0 : ℝ) ∈ S := h ▸ ht₁
      have hle : c ≤ φ 0 := hmem0.2
      linarith
    exact hno t₁ ht₁.1 ht₁_pos ht₁.2 fun s hs ↦ not_le.mp fun hle ↦
      absurd (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁.1.2⟩, hle⟩) (not_le_of_gt hs.2)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    exact fun t ht ↦ not_le.mp fun hle ↦ by have : t ∈ S := ⟨ht, hle⟩; simp [hS] at this

private lemma rpow_div_gamma_add_one_le {cG1 T t β : ℝ} (hcG1_pos : 0 < cG1)
    (hcG1 : ∀ x ∈ Icc (3 / 2 : ℝ) 2, cG1 ≤ Real.Gamma x) (hT : 0 < T) (hT1 : T ≤ 1)
    (hβ : β ∈ Ioo (1 / 2 : ℝ) 1) (ht0 : 0 < t) (htT : t ≤ T) :
    t ^ β / Real.Gamma (β + 1) ≤ T ^ (1 / 2 : ℝ) / cG1 :=
  (div_le_div_of_nonneg_right
    ((Real.rpow_le_rpow ht0.le htT (by linarith [hβ.1])).trans
      (Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith [hβ.1])))
    (Real.Gamma_pos_of_pos (by linarith [hβ.1])).le).trans
    (div_le_div_of_nonneg_left (by positivity) hcG1_pos
      (hcG1 (β + 1) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩))

/-- Given a `C²` vector field `f : (Fin n → ℝ) → (Fin n → ℝ)` satisfying a local Lyapunov
dissipativity condition around `xₑ` in coordinates `A`, constructs a family `X β` of non-constant
global Caputo solutions starting at `x₀` for all `β ∈ (0, 1)`. -/
theorem exists_lyapunov_caputo_family
    {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_cd : ContDiff ℝ (2 : WithTop ℕ∞) f)
    {xₑ x₀ : Fin n → ℝ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ))
    {r : ℝ} (hdiss : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r →
      inner ℝ z (A.symm (f (xₑ + A z))) ≤ 0)
    (hx₀_ball : ‖A.symm (x₀ - xₑ)‖ < r / 2) (hx₀_ne : f x₀ ≠ 0) :
    ∃ X : ℝ → ℝ → Fin n → ℝ, ∀ β ∈ Ioo (0 : ℝ) 1,
      ODE.IsCaputoGlobalSol β f (X β) ∧ X β 0 = x₀ ∧ (∃ t > 0, X β t ≠ X β 0) := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ A.symm (f (xₑ + A z))
  let z₀ : EuclideanSpace ℝ (Fin n) := A.symm (x₀ - xₑ)
  have hg_cd : ContDiff ℝ (2 : WithTop ℕ∞) g :=
    A.symm.contDiff.comp (hf_cd.comp (contDiff_const.add A.contDiff))
  have hg_c1 : ContDiff ℝ (1 : WithTop ℕ∞) g := hg_cd.of_le (by norm_cast)
  have hr_pos : 0 < r := by linarith [(norm_nonneg z₀).trans_lt hx₀_ball]
  have exists_sol : ∀ β : ℝ, 0 < β → β < 1 →
      ∃ Xβ : ℝ → Fin n → ℝ, ODE.IsCaputoGlobalSol β f Xβ ∧ Xβ 0 = x₀ := fun β hβ0 hβ1 ↦ by
    obtain ⟨yβ, hyβ, hyβ0⟩ := ODE.exists_isCaputoGlobalSol_of_apriori_bound hβ0 hβ1
      (fun z ↦ (hg_c1.differentiable (by simp) z).hasFDerivAt)
      (exists_lipschitzOnWith_closedBall_of_contDiff_one hg_c1)
      (exists_lipschitzOnWith_closedBall_of_contDiff_one
        (hg_cd.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_cast)))
      z₀ (fun _ ↦ r) (fun _ _ _ ↦ le_rfl) fun _ _ y hy hy0 t ht ↦ by
        have hy0' : ‖y 0‖ < r / 2 := by rw [hy0]; exact hx₀_ball
        refine (continuousOn_lt_of_exit hy.continuousOn.norm hy0'
          (fun t₁ ht₁ _ hge hball ↦ ?_) t ht).le.trans (half_lt_self hr_pos).le
        have hsq := (hy.restrict_Icc ht₁.1 ht₁.2).norm_sq_le_of_inner_nonpos hβ0 hβ1
          (fun s hs ↦ hdiss (y s) ((hball s hs).trans (half_lt_self hr_pos))) ⟨ht₁.1, le_rfl⟩
        linarith [hsq, (sq_lt_sq₀ (norm_nonneg (y 0)) (norm_nonneg (y t₁))).mpr (hy0'.trans_le hge)]
    refine ⟨fun t ↦ xₑ + A (yβ t), ?_, by simp [hyβ0, z₀]⟩
    rw [← ODE.isCaputoGlobalSol_sub_const_iff (xₑ := xₑ)]
    simp only [add_sub_cancel_left]
    have hconj := (ODE.isCaputoGlobalSol_conj_iff A (f := g) (z := fun t ↦ A (yβ t))).mpr
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hyβ)
    simpa only [g, ContinuousLinearEquiv.apply_symm_apply] using hconj
  let X : ℝ → ℝ → Fin n → ℝ := fun β ↦
    if h : 0 < β ∧ β < 1 then (exists_sol β h.1 h.2).choose else fun _ ↦ x₀
  refine ⟨X, fun β hβ ↦ ?_⟩
  have hprop : ODE.IsCaputoGlobalSol β f (X β) ∧ X β 0 = x₀ := by
    simp only [X, show 0 < β ∧ β < 1 from ⟨hβ.1, hβ.2⟩]
    exact (exists_sol β hβ.1 hβ.2).choose_spec
  refine ⟨hprop.1, hprop.2, ?_⟩
  by_contra hconst; push Not at hconst
  have h1 := hprop.1.eq_add_riemannLiouvilleIntegral hβ.1 hβ.2 zero_le_one
  have hcongr : riemannLiouvilleIntegral β 0 (fun s ↦ f (X β s)) 1 =
      riemannLiouvilleIntegral β 0 (fun _ ↦ f x₀) 1 :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by rw [hconst s hs.1, hprop.2]
  rw [hconst 1 zero_lt_one, hprop.2, hcongr, riemannLiouvilleIntegral_const hβ.1 zero_le_one] at h1
  have hmul0 : ((1 : ℝ) / Real.Gamma (β + 1)) • f x₀ = 0 := by
    have h1' : x₀ = x₀ + ((1 : ℝ) / Real.Gamma (β + 1)) • f x₀ := by simpa using h1
    exact (add_eq_left.mp h1'.symm)
  exact hx₀_ne ((smul_eq_zero.mp hmul0).resolve_left
    (div_ne_zero one_ne_zero (Real.Gamma_pos_of_pos (by linarith [hβ.1])).ne'))

/-- Extends `exists_lyapunov_caputo_family` with `T > 0` and a non-constant classical solution
`X₁` on `[0, T]` such that `X β → X₁` uniformly on `[0, T]` as `β → 1⁻` and `deriv X₁ t ≠ 0`
for all `t ∈ (0, T)`. -/
theorem exists_nonconst_isCaputoGlobalSol_and_nhdsLT_one_limit_of_lyapunov
    {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_cd : ContDiff ℝ (2 : WithTop ℕ∞) f)
    {xₑ x₀ : Fin n → ℝ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ))
    {r : ℝ} (hdiss : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r →
      inner ℝ z (A.symm (f (xₑ + A z))) ≤ 0)
    (hx₀_ball : ‖A.symm (x₀ - xₑ)‖ < r / 2) (hx₀_ne : f x₀ ≠ 0) :
    ∃ (T : ℝ) (X : ℝ → ℝ → Fin n → ℝ) (X₁ : ℝ → Fin n → ℝ), 0 < T ∧
      (∀ β ∈ Ioo (0 : ℝ) 1,
        ODE.IsCaputoGlobalSol β f (X β) ∧ X β 0 = x₀ ∧ (∃ t > 0, X β t ≠ X β 0)) ∧
      TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T) ∧
      X₁ T ≠ X₁ 0 ∧ (∀ t ∈ Ioo 0 T, deriv X₁ t ≠ 0) := by
  obtain ⟨X, hX⟩ := exists_lyapunov_caputo_family hf_cd A hdiss hx₀_ball hx₀_ne
  have hx₀_pos : 0 < ‖f x₀‖ := norm_pos_iff.mpr hx₀_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cd.continuous.continuousAt
    (‖f x₀‖ / 2) (half_pos hx₀_pos)
  let a : ℝ := δ / 2; have ha_pos : 0 < a := half_pos hδ_pos
  have ha_diff : ∀ u ∈ Metric.closedBall x₀ a, ‖f u - f x₀‖ ≤ ‖f x₀‖ / 2 := fun u hu ↦ by
    rw [← dist_eq_norm]
    exact (hδ ((Metric.mem_closedBall.mp hu).trans_lt (half_lt_self hδ_pos))).le
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall_of_contDiff_one
    (hf_cd.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)) (‖x₀‖ + a)
  have hf_lip : LipschitzOnWith K f (Metric.closedBall x₀ a) := hK.mono fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_closedBall, dist_eq_norm] at hu
    exact (by simpa using norm_add_le (u - x₀) x₀ : ‖u‖ ≤ ‖u - x₀‖ + ‖x₀‖).trans (by linarith)
  let M : ℝ := ‖f x₀‖ + (K : ℝ) * a + 1; have hM_pos : 0 < M := by positivity
  have hf_bd : ∀ u ∈ Metric.closedBall x₀ a, ‖f u‖ ≤ M := fun u hu ↦ by
    have h1 := (hf_lip.norm_sub_le hu (Metric.mem_closedBall_self ha_pos.le)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu)
        K.coe_nonneg)
    have h2 : ‖f u‖ ≤ ‖f u - f x₀‖ + ‖f x₀‖ := by simpa using norm_add_le (f u - f x₀) (f x₀)
    dsimp [M]; linarith
  obtain ⟨cG1, hcG1_pos, hcG1⟩ := exists_pos_le_gamma_Icc (a := (3 / 2 : ℝ)) (b := 2) (by norm_num)
  let T : ℝ := min 1 (min (a / M)
    (min ((cG1 * a / (2 * M)) ^ 2) ((cG1 / (2 * ((K : ℝ) + 1))) ^ 2)))
  have hT_pos : 0 < T := by positivity
  have hT_le1 : T ≤ 1 := min_le_left _ _
  have hMT : M * T ≤ a := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (min_le_left _ _)) hM_pos.le).trans_eq (mul_div_cancel₀ a hM_pos.ne')
  have hsqrt : ∀ {c : ℝ}, 0 ≤ c → T ≤ c ^ 2 → T ^ (1 / 2 : ℝ) ≤ c := fun hc hsq ↦ by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨hc, hsq⟩
  have hK_half : (K : ℝ) * (T ^ (1 / 2 : ℝ) / cG1) ≤ 1 / 2 := by
    have hT_le : T ^ (1 / 2 : ℝ) ≤ cG1 / (2 * ((K : ℝ) + 1)) :=
      hsqrt (by positivity)
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc (K : ℝ) * (T ^ (1 / 2 : ℝ) / cG1)
        ≤ (K : ℝ) * ((cG1 / (2 * ((K : ℝ) + 1))) / cG1) := by gcongr
      _ = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by field_simp [hcG1_pos.ne']
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  let t₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT_pos.le⟩⟩
  let aNN : NNReal := ⟨a, ha_pos.le⟩
  let MNN : NNReal := ⟨M, hM_pos.le⟩
  have hpl : IsPicardLindelof (fun _ ↦ f) t₀ x₀ aNN 0 MNN K :=
    IsPicardLindelof.of_time_independent hf_bd hf_lip (by
      show (MNN : ℝ) * max (T - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ (aNN : ℝ) - ((0 : NNReal) : ℝ)
      dsimp only [aNN, MNN, t₀]
      simp only [NNReal.coe_zero, sub_zero, max_eq_left hT_pos.le]
      exact hMT)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
  let X₁ : ℝ → Fin n → ℝ := α.compProj
  have hX₁_cont : Continuous X₁ := α.continuous_compProj
  have hX₁_0 : X₁ 0 = x₀ := by
    change α.compProj (t₀ : ℝ) = x₀; rw [ODE.FunSpace.compProj_val, α.apply_of_zero]
  have hX₁_ball : ∀ t ∈ Icc 0 T, X₁ t ∈ Metric.closedBall x₀ a := fun t _ ↦
    α.compProj_mem_closedBall hpl.mul_max_le
  have hX₁_int : ∀ t ∈ Icc 0 T, X₁ t = x₀ + ∫ s in (0 : ℝ)..t, f (X₁ s) := fun t ht ↦ by
    dsimp only [X₁]
    rw [ODE.FunSpace.compProj_of_mem ht]
    simpa [X₁, t₀] using
      (ODE.FunSpace.isFixedPt_next_iff hpl (Metric.mem_closedBall_self le_rfl)).mp hα ⟨t, ht⟩
  have hXβ_ball : ∀ β ∈ Ioo (1 / 2 : ℝ) 1, ∀ t ∈ Icc 0 T, X β t ∈ Metric.closedBall x₀ a := by
    have ha2 : M * (T ^ (1 / 2 : ℝ) / cG1) ≤ a / 2 := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hsqrt (by positivity)
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        hcG1_pos.le) hM_pos.le).trans_eq (by field_simp [hcG1_pos.ne', hM_pos.ne'])
    intro β hβ t ht; have hβ0 : 0 < β := by linarith [hβ.1]
    have hsol_loc := (hX β ⟨hβ0, hβ.2⟩).1.restrict_Icc hT_pos.le
    have hx0 := (hX β ⟨hβ0, hβ.2⟩).2.1
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (continuousOn_lt_of_exit (hsol_loc.continuousOn.sub continuousOn_const).norm
      (by simpa [hx0] using ha_pos) (fun t₁ ht₁ ht₁_pos ht₁_ge hball ↦ by
        have hvol := hsol_loc.eq_add_riemannLiouvilleIntegral hβ0 hβ.2 ht₁
        have hbd := norm_riemannLiouvilleIntegral_le hβ0 ht₁.1 (M := M) (f := fun s ↦ f (X β s))
          fun s hs ↦ hf_bd _ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hball s hs).le)
        rw [hx0] at hvol; rw [← sub_eq_iff_eq_add'.mpr hvol, sub_zero] at hbd
        have hdiv := mul_le_mul_of_nonneg_left
          (rpow_div_gamma_add_one_le hcG1_pos hcG1 hT_pos hT_le1 hβ ht₁_pos ht₁.2) hM_pos.le
        rw [← mul_div_assoc] at hdiv
        change a ≤ ‖X β t₁ - x₀‖ at ht₁_ge
        linarith) t ht).le
  let E_err : ℝ → ℝ := fun β ↦ M * ∫ u in Ioo 0 T, |u ^ (β - 1) / Real.Gamma β - 1|
  have hE_lim : Tendsto E_err (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [E_err] using (tendsto_integral_abs_rpow_sub_one_div_gamma_sub_one hT_pos.le).const_mul M
  have hmem : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem01 : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hfX₁_cont : ContinuousOn (fun s ↦ f (X₁ s)) (Icc 0 T) :=
    hf_cd.continuous.comp_continuousOn hX₁_cont.continuousOn
  have hlim : TendstoUniformlyOn X X₁ (𝓝[<] (1 : ℝ)) (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hmem, hE_lim.eventually (gt_mem_nhds (half_pos hε))] with β hβ hEβ
    have hβ0 : 0 < β := by linarith [hβ.1]
    have hsol_loc := (hX β ⟨hβ0, hβ.2⟩).1.restrict_Icc hT_pos.le
    have hx0 := (hX β ⟨hβ0, hβ.2⟩).2.1
    obtain ⟨tₘ, htₘ, htₘ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT_pos.le⟩⟩
      (hsol_loc.continuousOn.sub hX₁_cont.continuousOn).norm
    have hD_le : ‖X β tₘ - X₁ tₘ‖ ≤ 2 * E_err β := by
      rcases eq_or_lt_of_le htₘ.1 with h0eq | htₘ_pos
      · rw [← h0eq, hx0, hX₁_0, sub_self, norm_zero]
        dsimp only [E_err]
        exact mul_nonneg (by positivity)
          (mul_nonneg hM_pos.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _))
      · have hfXβ_cont : ContinuousOn (fun s ↦ f (X β s)) (Icc 0 T) :=
          hf_cd.continuous.comp_continuousOn hsol_loc.continuousOn
        have hdiff_eq : X β tₘ - X₁ tₘ =
            riemannLiouvilleIntegral β 0 (fun s ↦ f (X β s) - f (X₁ s)) tₘ +
            (riemannLiouvilleIntegral β 0 (fun s ↦ f (X₁ s)) tₘ -
              ∫ s in (0 : ℝ)..tₘ, f (X₁ s)) := by
          rw [show (fun s ↦ f (X β s) - f (X₁ s)) =
              (fun s ↦ f (X β s)) - fun s ↦ f (X₁ s) from rfl,
            riemannLiouvilleIntegral_sub
              (ContinuousOn.riemannLiouvilleIntegrable hβ0
                (hfXβ_cont.mono (Icc_subset_Icc_right htₘ.2)))
              (ContinuousOn.riemannLiouvilleIntegrable hβ0
                (hfX₁_cont.mono (Icc_subset_Icc_right htₘ.2))),
            hsol_loc.eq_add_riemannLiouvilleIntegral hβ0 hβ.2 htₘ, hX₁_int tₘ htₘ, hx0]
          abel
        have hbd := norm_riemannLiouvilleIntegral_le hβ0 htₘ_pos.le
          (M := (K : ℝ) * ‖X β tₘ - X₁ tₘ‖) (f := fun s ↦ f (X β s) - f (X₁ s)) fun s hs ↦ by
            have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htₘ.2⟩
            exact (hf_lip.norm_sub_le (hXβ_ball β hβ s hs_icc) (hX₁_ball s hs_icc)).trans
              (mul_le_mul_of_nonneg_left (htₘ_max hs_icc) K.coe_nonneg)
        have h1 : ‖riemannLiouvilleIntegral β 0 (fun s ↦ f (X β s) - f (X₁ s)) tₘ‖ ≤
            (1 / 2 : ℝ) * ‖X β tₘ - X₁ tₘ‖ := by
          rw [sub_zero] at hbd
          have hdiv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (rpow_div_gamma_add_one_le hcG1_pos hcG1 hT_pos hT_le1 hβ htₘ_pos htₘ.2)
            K.coe_nonneg) (norm_nonneg (X β tₘ - X₁ tₘ))
          have hmul := mul_le_mul_of_nonneg_left hK_half (norm_nonneg (X β tₘ - X₁ tₘ))
          linarith [hbd, hdiv, hmul, show (K : ℝ) * ‖X β tₘ - X₁ tₘ‖ * tₘ ^ β / Real.Gamma (β + 1) =
            ‖X β tₘ - X₁ tₘ‖ * ((K : ℝ) * (tₘ ^ β / Real.Gamma (β + 1))) by ring]
        have h2 := norm_rl_sub_interval_le hT_pos.le htₘ_pos htₘ.2 hβ hfX₁_cont
          fun s hs ↦ hf_bd _ (hX₁_ball s ⟨hs.1.le, hs.2.le.trans htₘ.2⟩)
        linarith [(congrArg norm hdiff_eq).le.trans (norm_add_le _ _)]
    intro t ht; rw [dist_comm, dist_eq_norm]
    exact (htₘ_max ht).trans_lt (hD_le.trans_lt (by linarith))
  have hrec := hasDerivAt_of_tendstoUniformlyOn_isCaputoLocalSol hf_cd.continuous hT_pos
    (hmem01.mono fun β hβ ↦ (hX β hβ).1.restrict_Icc hT_pos.le) hlim
  have hT_ne : X₁ T ≠ X₁ 0 := fun heq ↦ by
    have hi1 : IntervalIntegrable (fun s ↦ f (X₁ s)) volume 0 T :=
      hfX₁_cont.intervalIntegrable_of_Icc hT_pos.le
    have hsplit : X₁ T - X₁ 0 = T • f x₀ + ∫ s in (0 : ℝ)..T, (f (X₁ s) - f x₀) := by
      rw [sub_eq_iff_eq_add'.mpr (hrec.2.1 T ⟨hT_pos.le, le_rfl⟩),
        ← show (∫ _ in (0 : ℝ)..T, f x₀) = T • f x₀ by
          rw [intervalIntegral.integral_const, sub_zero],
        ← intervalIntegral.integral_add intervalIntegrable_const (hi1.sub intervalIntegrable_const)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by abel
    have hrem : ‖∫ s in (0 : ℝ)..T, (f (X₁ s) - f x₀)‖ ≤ (‖f x₀‖ / 2) * T := by
      simpa [sub_zero, abs_of_pos hT_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
          (C := ‖f x₀‖ / 2) (f := fun s ↦ f (X₁ s) - f x₀) fun s hs ↦ by
            rw [uIoc_of_le hT_pos.le] at hs; exact ha_diff (X₁ s) (hX₁_ball s ⟨hs.1.le, hs.2⟩)
    have hnorm0 : ‖T • f x₀‖ = ‖∫ s in (0 : ℝ)..T, (f (X₁ s) - f x₀)‖ := by
      have hneg : T • f x₀ = -(∫ s in (0 : ℝ)..T, (f (X₁ s) - f x₀)) :=
        eq_neg_of_add_eq_zero_left (by rw [← hsplit, sub_eq_zero.mpr heq])
      rw [hneg, norm_neg]
    rw [norm_smul, Real.norm_of_nonneg hT_pos.le] at hnorm0
    linarith [hnorm0, hrem, show (‖f x₀‖ / 2) * T =
      (T * ‖f x₀‖) / 2 by ring, mul_pos hT_pos hx₀_pos]
  exact ⟨T, X, X₁, hT_pos, hX, hlim, hT_ne, fun t ht hf0 ↦ by
    have h1 := ha_diff (X₁ t) (hX₁_ball t (Ioo_subset_Icc_self ht))
    rw [(hrec.2.2 t ht).2] at hf0; rw [hf0, zero_sub, norm_neg] at h1; linarith⟩

end Papers.arxiv_2502_17798
