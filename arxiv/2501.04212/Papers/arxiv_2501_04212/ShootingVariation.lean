module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.ShootingInverse

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Rescaled `R`-Variation Theorem (`η'(R) > 0`, `∂_R u(s, R) < 0`)

Formalizes the moving-boundary Leibniz differentiation identities, radial ODE barrier
comparison, and the unified rescaled `R`-variation theorem
`deriv_shootEta_pos_and_deriv_shootScaledProfile_neg` for `arXiv:2501.04212v1`
(Wu–Xu–Zhuang).

## Source correspondence

- `main.tex`, Sections 2 (`(2.8)`–`(2.9)`) and 4 (`(4.17)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Unified Rescaled `R`-Variation Theorem -/

private lemma hasDerivAt_fst_slice {F : ℝ × ℝ → ℝ} {U V : Set ℝ} {x₀ y : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hy : y ∈ V) (hF : ContDiffOn ℝ 1 F (U ×ˢ V)) :
    HasDerivAt (fun x ↦ F (x, y)) (deriv (fun x ↦ F (x, y)) x₀) x₀ :=
  (((hF.contDiffAt ((hU.prod hV).mem_nhds ⟨hx₀, hy⟩)).differentiableAt one_ne_zero
    ).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y x₀))
    ).hasDerivAt.differentiableAt.hasDerivAt

private lemma continuousOn_partial_fst {F : ℝ × ℝ → ℝ} {U V : Set ℝ} {x₀ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀ : x₀ ∈ U) (hF : ContDiffOn ℝ 1 F (U ×ˢ V)) :
    ContinuousOn (fun y ↦ deriv (fun x ↦ F (x, y)) x₀) V := by
  refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen (hU.prod hV) le_rfl).comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx₀, hy⟩)).congr fun y hy ↦ ?_
  have hd := (hF.contDiffAt ((hU.prod hV).mem_nhds (show (x₀, y) ∈ U ×ˢ V from ⟨hx₀, hy⟩))
    ).differentiableAt one_ne_zero
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp x₀
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y x₀))).hasDerivAt.deriv

private lemma hasDerivAt_integral_lower_c1 {G : ℝ → ℝ → ℝ} {r_fn : ℝ → ℝ} {x₀ a b δ r' : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hG : ContDiffOn ℝ 1 G.uncurry (Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (a - δ) (b + δ)))
    (hr_mem : ∀ᶠ x in 𝓝 x₀, r_fn x ∈ Icc (a - δ / 2) (b + δ / 2)) (hr : HasDerivAt r_fn r' x₀) :
    HasDerivAt (fun x ↦ ∫ t in (r_fn x)..b, G x t)
      (-(G x₀ (r_fn x₀) * r') + ∫ t in (r_fn x₀)..b, deriv (fun x ↦ G x t) x₀) x₀ := by
  have hsub : ∀ p ∈ Icc (a - δ / 2) (b + δ / 2) ×ˢ Icc (x₀ - δ / 2) (x₀ + δ / 2),
      (p.2, p.1) ∈ Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (a - δ) (b + δ) := fun p hp ↦
    ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩
  have hFt : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ G τ p.1) p.2)
      (Icc (a - δ / 2) (b + δ / 2) ×ˢ Icc (x₀ - δ / 2) (x₀ + δ / 2)) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) le_rfl).comp
        (continuousOn_snd.prodMk continuousOn_fst) hsub)).congr fun p hp ↦ ?_
    have hd := (hG.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hsub p hp))
      ).differentiableAt one_ne_zero
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp p.2
      ((hasFDerivAt_id p.2).prodMk (hasFDerivAt_const p.1 p.2))).hasDerivAt.deriv
  simpa [neg_mul] using intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
    (F := fun s x ↦ G x s) (Ft := fun s x ↦ deriv (fun τ ↦ G τ s) x) (b := b) (half_pos hδ)
    (hG.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) hsub) hFt
    (fun s hs τ hτ ↦ hasDerivAt_fst_slice isOpen_Ioo isOpen_Ioo
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ hG)
    ⟨by linarith, by linarith⟩ hr_mem hr

private lemma hasDerivAt_integral_fixed {G : ℝ → ℝ → ℝ} {x₀ a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hG : ContDiffOn ℝ 1 G.uncurry (Ioo (x₀ - δ) (x₀ + δ) ×ˢ Ioo (a - δ) (b + δ))) :
    HasDerivAt (fun x ↦ ∫ t in a..b, G x t) (∫ t in a..b, deriv (fun x ↦ G x t) x₀) x₀ := by
  simpa using hasDerivAt_integral_lower_c1 hab hδ hG
    (Filter.Eventually.of_forall fun _ ↦ ⟨by linarith, by linarith⟩) (hasDerivAt_const x₀ a)

private lemma hasDerivAt_integral_moving_left {G : ℝ → ℝ → ℝ} {ρ r δ : ℝ} (hρr : ρ ≤ r)
    (hδ : 0 < δ) (hG : ContDiffOn ℝ 1 G.uncurry (Ioo (ρ - δ) (ρ + δ) ×ˢ Ioo (ρ - δ) (r + δ))) :
    HasDerivAt (fun τ ↦ ∫ s in τ..r, G τ s)
      ((∫ s in ρ..r, deriv (fun τ ↦ G τ s) ρ) - G ρ ρ) ρ := by
  simpa [sub_eq_neg_add] using hasDerivAt_integral_lower_c1 hρr hδ hG
    (Filter.eventually_of_mem (Ioo_mem_nhds (a := ρ - δ / 2) (b := ρ + δ / 2) (by linarith)
      (by linarith)) fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans (by linarith)⟩) (hasDerivAt_id ρ)

private lemma hasDerivAt_prod_comp {F : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {x₀ y₀ γ' : ℝ}
    (hF : DifferentiableAt ℝ F (x₀, y₀)) (hγ0 : γ x₀ = y₀) (hγ : HasDerivAt γ γ' x₀) :
    HasDerivAt (fun t ↦ F (t, γ t))
      (deriv (fun t ↦ F (t, y₀)) x₀ + γ' * deriv (fun y ↦ F (x₀, y)) y₀) x₀ := by
  subst hγ0
  have hchain : HasDerivAt (fun t ↦ F (t, γ t)) (fderiv ℝ F (x₀, γ x₀) (1, γ')) x₀ := by
    simpa [Function.comp_def] using
      (hF.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk hγ.hasFDerivAt)).hasDerivAt
  have hp1 : deriv (fun t ↦ F (t, γ x₀)) x₀ = fderiv ℝ F (x₀, γ x₀) (1, 0) := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hF.hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (γ x₀) x₀))).hasDerivAt.deriv
  have hp2 : deriv (fun y ↦ F (x₀, y)) (γ x₀) = fderiv ℝ F (x₀, γ x₀) (0, 1) := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hF.hasFDerivAt.comp (γ x₀)
      ((hasFDerivAt_const x₀ (γ x₀)).prodMk (hasFDerivAt_id (γ x₀)))).hasDerivAt.deriv
  have hvec : ((1 : ℝ), γ') = ((1 : ℝ), (0 : ℝ)) + γ' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul, ← hp1, ← hp2] at hchain; exact hchain

private lemma hasDerivAt_shellFlowVec_snd {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (σHat : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (S : ℝ) :
    HasDerivAt (fun x ↦ (shellFlowVec f σ₀ σHat ρ S x).2)
      (fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S r).1 - (2 / r) * (shellFlowVec f σ₀ σHat ρ S r).2)
      r := by
  simpa [Function.comp_def, shellVec_def] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    (p := shellFlowVec f σ₀ σHat ρ S r)).comp_hasDerivAt r
    (hasDerivAt_shellFlowVec hf σHat hρ hr S)

private lemma shellFlowVec_integral_identities {f : ℝ → ℝ} {σ₀ σHat τ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hτ : 0 < τ) (hr : 0 < r) :
    (shellFlowVec f σ₀ σHat τ S r).1 = σHat + ∫ s in τ..r, (shellFlowVec f σ₀ σHat τ S s).2 ∧
    r ^ 2 * (shellFlowVec f σ₀ σHat τ S r).2 =
      τ ^ 2 * S + ∫ s in τ..r, s ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat τ S s).1 := by
  have hmin := lt_min hτ hr
  have hc2 : ContinuousOn (fun s ↦ (shellFlowVec f σ₀ σHat τ S s).2) (uIcc τ r) :=
    (continuousOn_shellFlowVec_Ioi hf σHat hτ S).snd.mono fun s hs ↦ hmin.trans_le hs.1
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦
    hasDerivAt_shellFlow hf σHat hτ (hmin.trans_le hs.1) S) hc2.intervalIntegrable
  have hc_g : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat τ S s).1)
      (uIcc τ r) := (continuousOn_pow 2).fun_mul ((contDiff_fExt hf).continuous.comp_continuousOn
    ((continuousOn_shellFlow_Ioi hf σHat hτ S).mono fun s hs ↦ hmin.trans_le hs.1))
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
    have hs0 := hmin.trans_le hs.1
    convert (hasDerivAt_pow 2 s).mul (hasDerivAt_shellFlowVec_snd hf σHat hτ hs0 S) using 1
    field_simp [hs0.ne']; ring) hc_g.intervalIntegrable
  have h_at1 := shellFlow_at_rho f σ₀ σHat hτ S
  simp only [Pi.mul_apply, shellFlowVec_snd_at_rho f σ₀ σHat hτ S] at hftc2
  simp only [shellFlow_def] at h_at1 hftc1; exact ⟨by linarith, by linarith⟩

private lemma forall_pos_of_ode_barrier {y y' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hy : ContinuousOn y (Icc a b)) (hda : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (h_start : ∃ ε > 0, ∀ t ∈ Ioc a (min b (a + ε)), 0 < y t)
    (h_step : ∀ t ∈ Ioo a b, (∀ s ∈ Ioo a t, 0 < y s) → 0 ≤ y' t) : ∀ t ∈ Ioc a b, 0 < y t := by
  obtain ⟨ε, hε, h_near⟩ := h_start; intro t ht; by_contra hle; push Not at hle
  set m := min b (a + ε / 2); have hm_gt : a < m := lt_min hab (by linarith)
  have hm_le : m ≤ min b (a + ε) := min_le_min le_rfl (by linarith)
  have hmt : m ≤ t := by
    by_contra hlt; push Not at hlt; linarith [h_near t ⟨ht.1, hlt.le.trans hm_le⟩]
  let S : Set ℝ := {s ∈ Icc m b | y s ≤ 0}
  have hS_closed : IsClosed S := (hy.mono (Icc_subset_Icc hm_gt.le le_rfl)
    ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨m, fun _ h ↦ h.1.1⟩
  set s₁ := sInf S; have hs₁_mem : s₁ ∈ S := hS_closed.csInf_mem ⟨t, ⟨hmt, ht.2⟩, hle⟩ hS_bdd
  have hs₁_gt : m < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun h0 ↦ by
    linarith [h_near m ⟨hm_gt, hm_le⟩, h0 ▸ hs₁_mem.2]
  have hmono : MonotoneOn y (Icc m s₁) := monotoneOn_of_deriv_nonneg (convex_Icc m s₁)
    (hy.mono (Icc_subset_Icc hm_gt.le hs₁_mem.1.2)) (fun x hx ↦ (hda x ⟨hm_gt.trans
      (interior_Icc (a := m) (b := s₁) ▸ hx).1, (interior_Icc (a := m) (b := s₁) ▸ hx
      ).2.trans_le hs₁_mem.1.2⟩).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hda x ⟨hm_gt.trans hx.1, hx.2.trans_le hs₁_mem.1.2⟩).deriv]
      refine h_step x ⟨hm_gt.trans hx.1, hx.2.trans_le hs₁_mem.1.2⟩ fun s hs ↦ ?_
      by_contra hs_le; push Not at hs_le; rcases le_or_gt m s with hms | hsm
      · exact absurd (csInf_le hS_bdd ⟨⟨hms, hs.2.le.trans (hx.2.le.trans hs₁_mem.1.2)⟩, hs_le⟩)
          (not_le.mpr (hs.2.trans hx.2))
      · linarith [h_near s ⟨hs.1, hsm.le.trans hm_le⟩]
  linarith [h_near m ⟨hm_gt, hm_le⟩, hmono (left_mem_Icc.mpr hs₁_gt.le)
    (right_mem_Icc.mpr hs₁_gt.le) hs₁_gt.le, hs₁_mem.2]

private lemma dist_lt_of_Icc_Ioc {x₀ x s m ε : ℝ} (hx0 : x₀ ≤ x) (hxs : x ≤ s)
    (hsm : s ≤ min m (x₀ + ε / 2)) (hε : 0 < ε) : dist x x₀ < ε := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx0)]; linarith [hsm.trans (min_le_right _ _)]

private lemma continuousWithinAt_nonneg_of_Ioo {z : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hc : ContinuousAt z t) (hpos : ∀ u ∈ Ioo a t, 0 < z u) : 0 ≤ z t :=
  ContinuousWithinAt.closure_le (by rw [closure_Ioo hat.ne]; exact right_mem_Icc.mpr hat.le)
    continuousWithinAt_const hc.continuousWithinAt fun u hu ↦ (hpos u hu).le

private lemma radial_ode_deriv_identity {f : ℝ → ℝ} {σ₀ : ℝ} {U1 U2 : ℝ × ℝ → ℝ} {R η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hδ2 : δ ≤ η / 2)
    (hU1_c1 : ContDiffOn ℝ 1 U1 (Ioo (R - δ) (R + δ) ×ˢ Ioi 0))
    (hU2_c1 : ContDiffOn ℝ 1 U2 (Ioo (R - δ) (R + δ) ×ˢ Ioi 0)) (hf : IsConsumptionRate f σ₀)
    (hU_ds : ∀ R' ∈ Ioo (R - δ) (R + δ), ∀ s > 0,
      HasDerivAt (fun t ↦ U1 (R', t)) (U2 (R', s)) s ∧
      HasDerivAt (fun t ↦ t ^ 2 * U2 (R', t)) (s ^ 2 * R' ^ 2 * fExt f σ₀ (U1 (R', s))) s) :
    let z : ℝ → ℝ := fun s ↦ deriv (fun R' ↦ U1 (R', s)) R
    let z' : ℝ → ℝ := fun s ↦ deriv (fun R' ↦ U2 (R', s)) R
    (∀ s ∈ Ioo η 1, HasDerivAt z (z' s) s) ∧
    (∀ s ∈ Icc η 1, s ^ 2 * z' s - η ^ 2 * z' η =
      ∫ x in η..s, (x ^ 2 * R ^ 2 * deriv (fExt f σ₀) (U1 (R, x)) * z x +
        x ^ 2 * (2 * R * fExt f σ₀ (U1 (R, x))))) := by
  intro z z'; have hopen : IsOpen (Ioo (R - δ) (R + δ)) := isOpen_Ioo
  have hRm : R ∈ Ioo (R - δ) (R + δ) := ⟨by linarith, by linarith⟩
  have hRnh : Ioo (R - δ) (R + δ) ∈ 𝓝 R := Ioo_mem_nhds (by linarith) (by linarith)
  have hz'_cont : ContinuousOn z' (Ioi 0) := continuousOn_partial_fst hopen isOpen_Ioi hRm hU2_c1
  have hsub : ∀ s, Ioo (η - δ) (s + δ) ⊆ Ioi 0 := fun _ _ h ↦ show 0 < _ by linarith [h.1, hδ2]
  have hz_da : ∀ s ∈ Ioo η 1, HasDerivAt z (z' s) s := fun s hs ↦ by
    have hint : ∀ t ∈ Icc η 1, z t = z η + ∫ x in η..t, z' x := fun t ht ↦ by
      have hfd := hasDerivAt_integral_fixed (G := fun R' x ↦ U2 (R', x)) ht.1 hδ
        (hU2_c1.mono (prod_mono Subset.rfl (hsub t)))
      have hEq : ∀ᶠ R' in 𝓝 R, U1 (R', t) - U1 (R', η) = ∫ x in η..t, U2 (R', x) :=
        Filter.eventually_of_mem hRnh fun R' hR' ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ (hU_ds R' hR' x (hη.trans_le (uIcc_of_le ht.1 ▸ hx).1)).1)
          ((hU2_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
            ⟨hR', hη.trans_le (uIcc_of_le ht.1 ▸ hx).1⟩).intervalIntegrable)).symm
      have hu := ((hasDerivAt_fst_slice hopen isOpen_Ioi hRm (hη.trans_le ht.1) hU1_c1).sub
        (hasDerivAt_fst_slice hopen isOpen_Ioi hRm hη hU1_c1)).unique
        (hfd.congr_of_eventuallyEq hEq); change z t - z η = ∫ x in η..t, z' x at hu; linarith
    exact ((intervalIntegral.integral_hasDerivAt_right (f := z') (a := η) ((hz'_cont.mono
      fun x (hx : x ∈ Icc η s) ↦ hη.trans_le hx.1).intervalIntegrable_of_Icc hs.1.le)
      (hz'_cont.stronglyMeasurableAtFilter isOpen_Ioi s (hη.trans hs.1))
      (hz'_cont.continuousAt (isOpen_Ioi.mem_nhds (hη.trans hs.1)))).const_add (z η)
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦
        show z t = z η + ∫ x in η..t, z' x from hint t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨hz_da, fun s hs ↦ ?_⟩
  let G : ℝ → ℝ → ℝ := fun R' x ↦ x ^ 2 * R' ^ 2 * fExt f σ₀ (U1 (R', x))
  have hG_c1 : ContDiffOn ℝ 1 G.uncurry (Ioo (R - δ) (R + δ) ×ˢ Ioo (η - δ) (s + δ)) :=
    ((contDiffOn_snd.pow 2).mul (contDiffOn_fst.pow 2)).mul
      ((contDiff_fExt hf).comp_contDiffOn (hU1_c1.mono (prod_mono Subset.rfl (hsub s))))
  have hEq : ∀ᶠ R' in 𝓝 R, s ^ 2 * U2 (R', s) - η ^ 2 * U2 (R', η) = ∫ x in η..s, G R' x :=
    Filter.eventually_of_mem hRnh fun R' hR' ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hU_ds R' hR' x (hη.trans_le (uIcc_of_le hs.1 ▸ hx).1)).2)
      ((hG_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
        let hx' := uIcc_of_le hs.1 ▸ hx
        show (R', x) ∈ Ioo (R - δ) (R + δ) ×ˢ Ioo (η - δ) (s + δ) from
          ⟨hR', ⟨by linarith [hx'.1], by linarith [hx'.2]⟩⟩).intervalIntegrable)).symm
  have hd_lhs := ((hasDerivAt_fst_slice hopen isOpen_Ioi hRm (hη.trans_le hs.1) hU2_c1).const_mul
    (s ^ 2)).sub ((hasDerivAt_fst_slice hopen isOpen_Ioi hRm hη hU2_c1).const_mul (η ^ 2))
  refine (hd_lhs.unique ((hasDerivAt_integral_fixed hs.1 hδ hG_c1).congr_of_eventuallyEq hEq)
    ).trans (intervalIntegral.integral_congr fun x hx ↦ ?_)
  have h1 := hasDerivAt_fst_slice hopen isOpen_Ioi hRm
    (hη.trans_le (uIcc_of_le hs.1 ▸ hx).1) hU1_c1
  have hprod_d : HasDerivAt (fun R' ↦ G R' x) (x ^ 2 * (2 * R) * fExt f σ₀ (U1 (R, x)) +
      x ^ 2 * R ^ 2 * (deriv (fExt f σ₀) (U1 (R, x)) * z x)) R :=
    (by simpa using (hasDerivAt_pow 2 R).const_mul (x ^ 2) :
      HasDerivAt (fun R' ↦ x ^ 2 * R' ^ 2) (x ^ 2 * (2 * R)) R).mul
      ((hasDerivAt_fExt hf _).differentiableAt.hasDerivAt.comp R h1)
  rw [hprod_d.deriv]; ring

private lemma hasDerivAt_scaled_shell {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ R' : ℝ} (S' : ℝ) {s : ℝ} (hρ : 0 < ρ) (hR' : 0 < R') (hs : 0 < s) :
    HasDerivAt (fun t ↦ (shellFlowVec f σ₀ σHat ρ S' (t * R')).1)
      (R' * (shellFlowVec f σ₀ σHat ρ S' (s * R')).2) s ∧
    HasDerivAt (fun t ↦ t ^ 2 * (R' * (shellFlowVec f σ₀ σHat ρ S' (t * R')).2))
      (s ^ 2 * R' ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S' (s * R')).1) s := by
  have hmul : HasDerivAt (fun t : ℝ ↦ t * R') R' s :=
    by simpa using (hasDerivAt_id s).mul_const R'
  have h1 : HasDerivAt (fun t ↦ (shellFlowVec f σ₀ σHat ρ S' (t * R')).1)
      (R' * (shellFlowVec f σ₀ σHat ρ S' (s * R')).2) s := by
    have hv := (hasDerivAt_shellFlow hf σHat hρ (mul_pos hs hR') S').comp s hmul
    change HasDerivAt (shellFlow f σ₀ σHat ρ S' ∘ fun t ↦ t * R') _ s; convert hv using 1; ring
  have h2 : HasDerivAt (fun t ↦ R' * (shellFlowVec f σ₀ σHat ρ S' (t * R')).2)
      (R' ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S' (s * R')).1 -
        (2 / s) * (R' * (shellFlowVec f σ₀ σHat ρ S' (s * R')).2)) s := by
    have hv := ((hasDerivAt_shellFlowVec_snd hf σHat hρ (mul_pos hs hR') S').comp s hmul
      ).const_mul R'
    change HasDerivAt (fun y ↦ R' * ((fun x ↦ (shellFlowVec f σ₀ σHat ρ S' x).2) ∘
      fun t ↦ t * R') y) _ s; convert hv using 1; field_simp [hs.ne', hR'.ne']
  refine ⟨h1, ?_⟩; convert ((hasDerivAt_pow 2 s).mul h2) using 1; field_simp [hs.ne']; ring

private lemma ball_lt_of_continuousAt {z : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt z a)
    (hz : z a < b) : ∃ ε > 0, ∀ t ∈ Icc a (a + ε), z t < b := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.continuousAt_iff.mp hc ((b - z a) / 2) (half_pos (sub_pos.mpr hz))
  refine ⟨ε / 2, half_pos hε, fun t ht ↦ ?_⟩
  have hdist : dist t a < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  linarith [(abs_lt.mp (Real.dist_eq (z t) (z a) ▸ hball hdist)).2]

private lemma deriv_shootRadius_comp_pos {f : ℝ → ℝ} {σ₀ σHat σBar ρ : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ τ > 0, 0 ≤ S_fn τ) (hS_c1 : ContDiffOn ℝ 1 S_fn (Ioi 0))
    (h_flux_le : ∀ τ > 0, deriv (fun t ↦ t ^ 2 * S_fn t) τ ≤ τ ^ 2 * f σHat) (hρ : 0 < ρ) :
    0 < deriv (fun τ ↦ shootRadius f σ₀ σHat σBar τ (S_fn τ)) ρ := by
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ shellFlowVec f σ₀ σHat p.1 (S_fn p.1) p.2
  have hV_c1 : ContDiffOn ℝ 1 V (Ioi 0 ×ˢ Ioi 0) := (contDiffOn_shellFlowVec hf).comp
    (contDiffOn_const.prodMk (contDiffOn_fst.prodMk ((hS_c1.comp contDiffOn_fst
      fun (_ : ℝ × ℝ) (h : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ h.1).prodMk contDiffOn_snd)))
    fun (_ : ℝ × ℝ) (hp : _ ∈ Ioi 0 ×ˢ Ioi 0) ↦ ⟨mem_univ _, hp.1, mem_univ _, hp.2⟩
  have hV1_c1 : ContDiffOn ℝ 1 (fun p ↦ (V p).1) (Ioi 0 ×ˢ Ioi 0) :=
    contDiff_fst.comp_contDiffOn hV_c1
  have hV2_c1 : ContDiffOn ℝ 1 (fun p ↦ (V p).2) (Ioi 0 ×ˢ Ioi 0) :=
    contDiff_snd.comp_contDiffOn hV_c1
  let w : ℝ → ℝ := fun r ↦ deriv (fun τ ↦ (V (τ, r)).1) ρ
  let q : ℝ → ℝ := fun r ↦ deriv (fun τ ↦ (V (τ, r)).2) ρ
  have hw_cont := continuousOn_partial_fst isOpen_Ioi isOpen_Ioi hρ hV1_c1
  have hq_cont := continuousOn_partial_fst isOpen_Ioi isOpen_Ioi hρ hV2_c1
  set δ := ρ / 2; have hδ : 0 < δ := half_pos hρ
  have hsub : ∀ b, Ioo (ρ - δ) (b + δ) ⊆ Ioi 0 := fun _ _ h ↦
    show 0 < _ from (sub_pos.mpr (half_lt_self hρ)).trans (h.1.trans_le' (by dsimp [δ]; linarith))
  have hnh : Ioo (ρ - δ) (ρ + δ) ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith) (by linarith)
  have hw_int : ∀ r ≥ ρ, w r = -S_fn ρ + ∫ s in ρ..r, q s := fun r hr ↦ by
    have h1 := (((hasDerivAt_integral_moving_left hr hδ (G := fun τ s ↦ (V (τ, s)).2)
      (hV2_c1.mono (Set.prod_mono (hsub ρ) (hsub r)))).const_add σHat).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnh fun τ hτ ↦
        (shellFlowVec_integral_identities hf (hsub ρ hτ) (hρ.trans_le hr)).1)).deriv
    have h2 : (V (ρ, ρ)).2 = S_fn ρ := shellFlowVec_snd_at_rho f σ₀ σHat hρ (S_fn ρ)
    change w r = (∫ s in ρ..r, q s) - (V (ρ, ρ)).2 at h1; linarith
  have hw_at_rho : w ρ = -S_fn ρ := by simpa using hw_int ρ le_rfl
  have hq_int : ∀ r ≥ ρ, r ^ 2 * q r = (deriv (fun t ↦ t ^ 2 * S_fn t) ρ - ρ ^ 2 * f σHat) +
      ∫ s in ρ..r, s ^ 2 * deriv (fExt f σ₀) (V (ρ, s)).1 * w s := fun r hr ↦ by
    let G : ℝ → ℝ → ℝ := fun τ s ↦ s ^ 2 * fExt f σ₀ (V (τ, s)).1
    have hd_int := hasDerivAt_integral_moving_left hr hδ (G := G) ((contDiffOn_snd.pow 2).mul
      ((contDiff_fExt hf).comp_contDiffOn (hV1_c1.mono (Set.prod_mono (hsub ρ) (hsub r)))))
    have hS_at : HasDerivAt (fun t ↦ t ^ 2 * S_fn t) (deriv (fun t ↦ t ^ 2 * S_fn t) ρ) ρ :=
      ((contDiffAt_id.pow 2).mul (hS_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ))).differentiableAt
        one_ne_zero |>.hasDerivAt
    have heq := ((hasDerivAt_fst_slice isOpen_Ioi isOpen_Ioi hρ (hρ.trans_le hr) hV2_c1
      ).const_mul (r ^ 2)).unique ((hS_at.add hd_int).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnh fun τ hτ ↦
        (shellFlowVec_integral_identities hf (hsub ρ hτ) (hρ.trans_le hr)).2))
    have hGρρ : G ρ ρ = ρ ^ 2 * f σHat := by
      dsimp [G, V]; rw [← shellFlow_def, shellFlow_at_rho f σ₀ σHat hρ, fExt_eq_of_ge h0Hat.le]
    have hint_eq : ∫ s in ρ..r, deriv (fun τ ↦ G τ s) ρ =
        ∫ s in ρ..r, s ^ 2 * deriv (fExt f σ₀) (V (ρ, s)).1 * w s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hG_d : HasDerivAt (fun τ ↦ G τ s)
            (s ^ 2 * (deriv (fExt f σ₀) (V (ρ, s)).1 * w s)) ρ :=
          ((hasDerivAt_fExt hf _).differentiableAt.hasDerivAt.comp ρ (hasDerivAt_fst_slice
            isOpen_Ioi isOpen_Ioi hρ (hρ.trans_le (uIcc_of_le hr ▸ hs).1) hV1_c1)).const_mul _
        rw [hG_d.deriv]; ring
    rw [hGρρ, hint_eq] at heq; linarith
  have hw_neg : ∀ r > ρ, w r < 0 := fun r hr ↦ by
    have h_start : ∃ ε > 0, ∀ s ∈ Ioc ρ (min r (ρ + ε)), 0 < (-w) s := by
      rcases eq_or_lt_of_le (hS_nn ρ hρ) with hS0 | hS_pos
      · have hd_zero : deriv (fun t ↦ t ^ 2 * S_fn t) ρ = 0 := by
          have hmin : IsLocalMin S_fn ρ :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun τ hτ ↦ hS0 ▸ hS_nn τ hτ
          have h1 := ((hasDerivAt_pow 2 ρ).mul (((hS_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ)
            ).differentiableAt one_ne_zero).hasDerivAt)).deriv
          change deriv ((fun x ↦ x ^ 2) * S_fn) ρ = 0; rw [h1, ← hS0, hmin.deriv_eq_zero]; ring
        have hq_rho : q ρ < 0 := by
          have h1 := hq_int ρ le_rfl; rw [intervalIntegral.integral_same, add_zero, hd_zero] at h1
          nlinarith [sq_pos_of_pos hρ, hf.pos h0Hat]
        obtain ⟨ε, hε, hball⟩ := ball_lt_of_continuousAt
          (hq_cont.continuousAt (isOpen_Ioi.mem_nhds hρ)) hq_rho
        refine ⟨ε, hε, fun s hs ↦ ?_⟩
        have hq_neg : ∀ t ∈ Icc ρ s, q t < 0 :=
          fun t ht ↦ hball t ⟨ht.1, ht.2.trans (hs.2.trans (min_le_right _ _))⟩
        have hpos := intervalIntegral.integral_pos hs.1
          ((hq_cont.mono fun t (ht : t ∈ Icc ρ s) ↦ hρ.trans_le ht.1).fun_neg)
          (fun t ht ↦ neg_nonneg.mpr (hq_neg t ⟨ht.1.le, ht.2⟩).le) ⟨(ρ + s) / 2,
            ⟨by linarith [hs.1], by linarith [hs.1]⟩,
            neg_pos.mpr (hq_neg _ ⟨by linarith [hs.1], by linarith [hs.1]⟩)⟩
        rw [intervalIntegral.integral_neg] at hpos; rw [Pi.neg_apply, hw_int s hs.1.le]
        linarith [hS_nn ρ hρ]
      · obtain ⟨ε, hε, hball⟩ := ball_lt_of_continuousAt
          (hw_cont.continuousAt (isOpen_Ioi.mem_nhds hρ)) (show w ρ < 0 by linarith [hw_at_rho])
        exact ⟨ε, hε, fun s hs ↦ neg_pos.mpr (hball s ⟨hs.1.le, hs.2.trans (min_le_right _ _)⟩)⟩
    have h_da : ∀ t ∈ Ioo ρ r, HasDerivAt (-w) (-q t) t := fun t ht ↦
      (((intervalIntegral.integral_hasDerivAt_right ((hq_cont.mono fun x (hx : x ∈ Icc ρ t) ↦
        hρ.trans_le hx.1).intervalIntegrable_of_Icc ht.1.le) (hq_cont.stronglyMeasurableAtFilter
        isOpen_Ioi t (hρ.trans ht.1)) (hq_cont.continuousAt (isOpen_Ioi.mem_nhds (hρ.trans ht.1)))
        ).const_add (-S_fn ρ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht.1)
          fun s hs ↦ hw_int s hs.le)).neg
    have h_step : ∀ t ∈ Ioo ρ r, (∀ s ∈ Ioo ρ t, 0 < (-w) s) → 0 ≤ -q t := fun t ht hpos ↦ by
      have hcont_i : ContinuousOn (fun s ↦ s ^ 2 * deriv (fExt f σ₀) (V (ρ, s)).1 * w s)
          (Icc ρ t) := ((continuousOn_pow 2).fun_mul (((contDiff_fExt hf).continuous_deriv le_rfl
        ).comp_continuousOn ((continuousOn_shellFlow_Ioi hf σHat hρ (S_fn ρ)).mono
          fun s (hs : s ∈ Icc ρ t) ↦ hρ.trans_le hs.1))).fun_mul
        (hw_cont.mono fun s (hs : s ∈ Icc ρ t) ↦ hρ.trans_le hs.1)
      have hint_nonpos : ∫ s in ρ..t, s ^ 2 * deriv (fExt f σ₀) (V (ρ, s)).1 * w s ≤ 0 :=
        (intervalIntegral.integral_mono_on ht.1.le (hcont_i.intervalIntegrable_of_Icc ht.1.le)
          intervalIntegrable_const fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (sq_nonneg s) (deriv_fExt_nonneg hf _)) (by
              rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
              · rw [hw_at_rho]; linarith [hS_nn ρ hρ]
              · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
                · exact neg_nonneg.mp (continuousWithinAt_nonneg_of_Ioo (z := fun x ↦ -w x) ht.1
                    (hw_cont.continuousAt (isOpen_Ioi.mem_nhds (hρ.trans ht.1))).fun_neg hpos)
                · exact neg_nonneg.mp (hpos s ⟨hs_gt, hs_lt⟩).le)).trans_eq (by simp)
      have : t ^ 2 * q t ≤ 0 := by linarith [hq_int t ht.1.le, h_flux_le ρ hρ]
      exact neg_nonneg.mpr (by nlinarith [sq_pos_of_pos (hρ.trans ht.1)])
    exact neg_pos.mp (forall_pos_of_ode_barrier hr
      (hw_cont.mono (fun s (hs : s ∈ Icc ρ r) ↦ hρ.trans_le hs.1)).neg h_da h_start h_step r
      ⟨hr, le_rfl⟩)
  set R₀ := shootRadius f σ₀ σHat σBar ρ (S_fn ρ)
  have hR₀ := shootRadius_gt_rho hf h0Hat hHatBar hρ.le (hS_nn ρ hρ)
  have hzero := (hasDerivAt_prod_comp ((hV1_c1.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
    (show (ρ, R₀) ∈ _ from ⟨hρ, hρ.trans hR₀⟩))).differentiableAt one_ne_zero) rfl
    (((contDiffOn_shootRadius_comp hf h0Hat hHatBar hS_nn hS_c1).contDiffAt
      (isOpen_Ioi.mem_nhds hρ)).differentiableAt one_ne_zero).hasDerivAt).unique
    ((hasDerivAt_const ρ σBar).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioi.mem_nhds hρ) fun τ hτ ↦ by
        dsimp [V]; rw [← shellFlow_def, ← shellIVP_of_pos f σ₀ σHat hτ (S_fn τ),
          shellIVP_shootRadius hf h0Hat hHatBar hτ.le (hS_nn τ hτ)]))
  have hpart2 : deriv (fun r ↦ (V (ρ, r)).1) R₀ = deriv (shellIVP f σ₀ σHat ρ (S_fn ρ)) R₀ := by
    congr 1; ext r; dsimp [V]; rw [← shellFlow_def, shellIVP_of_pos f σ₀ σHat hρ]
  rw [hpart2] at hzero
  nlinarith [deriv_shellIVP_pos hf h0Hat hρ.le (hS_nn ρ hρ) hR₀, hw_neg R₀ hR₀]

private lemma no_nonneg_left_of_radial_ode {z z' coeff forc : ℝ → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hz_cont : ContinuousOn z (Icc η 1))
    (ha_cont : ContinuousOn coeff (Icc η 1)) (hb_cont : ContinuousOn forc (Icc η 1))
    (ha_nn : ∀ x ∈ Icc η 1, 0 ≤ coeff x) (hb_pos : ∀ x ∈ Icc η 1, 0 < forc x)
    (hz_da : ∀ s ∈ Ioo η 1, HasDerivAt z (z' s) s) (hz_one : z 1 = 0)
    (hsq_int : ∀ s ∈ Icc η 1, s ^ 2 * z' s - η ^ 2 * z' η = ∫ x in η..s, (coeff x * z x + forc x))
    {a : ℝ} (ha : a ∈ Ico η 1) (hza : 0 ≤ z a) (hz'a : 0 ≤ z' a) : False := by
  let g : ℝ → ℝ := fun x ↦ coeff x * z x + forc x
  have hg_cont : ContinuousOn g (Icc η 1) := (ha_cont.fun_mul hz_cont).fun_add hb_cont
  have hz'_eq_a : ∀ s ∈ Icc a 1, s ^ 2 * z' s = a ^ 2 * z' a + ∫ x in a..s, g x := fun s hs ↦ by
    have h1 := hsq_int s ⟨ha.1.trans hs.1, hs.2⟩; have h2 := hsq_int a ⟨ha.1, ha.2.le⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg_cont.mono (Icc_subset_Icc_right ha.2.le)).intervalIntegrable_of_Icc ha.1)
      ((hg_cont.mono (Icc_subset_Icc ha.1 hs.2)).intervalIntegrable_of_Icc hs.1)
    dsimp [g] at hadd ⊢; linarith
  have ha0 := hη0.trans_le ha.1
  have hga_pos : 0 < g a := by
    dsimp [g]; linarith [mul_nonneg (ha_nn a ⟨ha.1, ha.2.le⟩) hza, hb_pos a ⟨ha.1, ha.2.le⟩]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont a ⟨ha.1, ha.2.le⟩)
    (g a / 2) (half_pos hga_pos)
  have h_start : ∃ ε > 0, ∀ s ∈ Ioc a (min 1 (a + ε)), 0 < z s := by
    refine ⟨δ / 2, half_pos hδ, fun s hs ↦ ?_⟩
    have hz'_pos : ∀ t ∈ Ioc a s, 0 < z' t := fun t ht ↦ by
      have hint := intervalIntegral.integral_mono_on (μ := volume) ht.1.le
        intervalIntegrable_const ((hg_cont.mono (Icc_subset_Icc ha.1
          (ht.2.trans (hs.2.trans (min_le_left _ _))))).intervalIntegrable_of_Icc ht.1.le)
        fun x hx ↦ (show g a / 2 ≤ g x by linarith [(abs_lt.mp (Real.dist_eq (g x) (g a) ▸
          hball ⟨ha.1.trans hx.1, hx.2.trans (ht.2.trans (hs.2.trans (min_le_left _ _)))⟩
            (dist_lt_of_Icc_Ioc hx.1 (hx.2.trans ht.2) hs.2 hδ))).1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have hsq := hz'_eq_a t ⟨ht.1.le, ht.2.trans (hs.2.trans (min_le_left _ _))⟩
      have : 0 < (t - a) * (g a / 2) := mul_pos (sub_pos.mpr ht.1) (half_pos hga_pos)
      have : 0 ≤ a ^ 2 * z' a := mul_nonneg (sq_nonneg a) hz'a
      nlinarith [sq_pos_of_pos (ha0.trans ht.1)]
    have hmono : StrictMonoOn z (Icc a s) := strictMonoOn_of_deriv_pos (convex_Icc a s)
      (hz_cont.mono (Icc_subset_Icc ha.1 (hs.2.trans (min_le_left _ _)))) fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hz_da t ⟨ha.1.trans_lt ht.1, ht.2.trans_le (hs.2.trans (min_le_left _ _))⟩).deriv]
        exact hz'_pos t ⟨ht.1, ht.2.le⟩
    exact lt_of_le_of_lt hza (hmono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1)
  have h_step : ∀ t ∈ Ioo a 1, (∀ s ∈ Ioo a t, 0 < z s) → 0 ≤ z' t := fun t ht hpos ↦ by
    have hint := intervalIntegral.integral_nonneg (μ := volume) ht.1.le fun x hx ↦ by
      have hzx : 0 ≤ z x := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
        · exact hza
        · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact continuousWithinAt_nonneg_of_Ioo ht.1
              (hz_cont.continuousAt (Icc_mem_nhds (ha.1.trans_lt ht.1) ht.2)) hpos
          · exact (hpos x ⟨hx_gt, hx_lt⟩).le
      have hxI : x ∈ Icc η 1 := ⟨ha.1.trans hx.1, hx.2.trans ht.2.le⟩
      exact le_of_lt (show 0 < coeff x * z x + forc x by
        linarith [mul_nonneg (ha_nn x hxI) hzx, hb_pos x hxI])
    have hsq := hz'_eq_a t ⟨ht.1.le, ht.2.le⟩
    have : 0 ≤ a ^ 2 * z' a := mul_nonneg (sq_nonneg a) hz'a
    change 0 ≤ ∫ x in a..t, coeff x * z x + forc x at hint
    nlinarith [sq_pos_of_pos (ha0.trans ht.1)]
  linarith [forall_pos_of_ode_barrier ha.2 (hz_cont.mono (Icc_subset_Icc ha.1 le_rfl))
    (fun s hs ↦ hz_da s ⟨ha.1.trans_lt hs.1, hs.2⟩) h_start h_step 1 ⟨ha.2, le_rfl⟩]

/-- Unified rescaled `R`-variation theorem (`(2.8)`–`(2.9)` and `(4.17)`): for any nonnegative
`C¹` flux curve `S_fn` with `S_fn'(ρ) ≥ 0` and `(d/dρ)(ρ² S_fn(ρ)) ≤ ρ² f(σ̂)` on `(0, +∞)`,
`R(ρ)` is strictly increasing on `[0, +∞)`, `ρ(R)`, `η(R)`, and `u(s, R)` are `C¹`, `η'(R) > 0`,
and `∂_R u(s, R) < 0` on `(η(R), 1)`. -/
theorem deriv_shootEta_pos_and_deriv_shootScaledProfile_neg {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    {S_fn : ℝ → ℝ} (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ ≥ 0, 0 ≤ S_fn ρ) (hS_cont : ContinuousOn S_fn (Ici 0))
    (hS_c1 : ContDiffOn ℝ 1 S_fn (Ioi 0)) (hS_deriv_nn : ∀ ρ > 0, 0 ≤ deriv S_fn ρ)
    (h_flux_le : ∀ ρ > 0, deriv (fun τ ↦ τ ^ 2 * S_fn τ) ρ ≤ ρ ^ 2 * f σHat) :
    let Rc := criticalRadius f σ₀ σHat σBar
    StrictMonoOn (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ici 0) ∧
    ContDiffOn ℝ 1 (shootCoreRadius f σ₀ σHat σBar S_fn) (Ioi Rc) ∧
    ContDiffOn ℝ 1 (shootEta f σ₀ σHat σBar S_fn) (Ioi Rc) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ shootScaledProfile f σ₀ σHat σBar S_fn p.1 p.2)
      (Ioi Rc ×ˢ Ioi 0) ∧
    (∀ R > Rc, HasDerivAt (shootEta f σ₀ σHat σBar S_fn)
        (deriv (shootEta f σ₀ σHat σBar S_fn) R) R ∧ 0 < deriv (shootEta f σ₀ σHat σBar S_fn) R) ∧
    StrictMonoOn (shootEta f σ₀ σHat σBar S_fn) (Ici Rc) ∧
    (∀ R > Rc, ∀ s ∈ Ioo (shootEta f σ₀ σHat σBar S_fn R) 1,
      deriv (fun R' ↦ shootScaledProfile f σ₀ σHat σBar S_fn R' s) R < 0) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  set ΦR : ℝ → ℝ := fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)
  set ρ_fn := shootCoreRadius f σ₀ σHat σBar S_fn; set η_fn := shootEta f σ₀ σHat σBar S_fn
  set u_fn := shootScaledProfile f σ₀ σHat σBar S_fn
  have hS_nn' : ∀ ρ > 0, 0 ≤ S_fn ρ := fun ρ hρ ↦ hS_nn ρ hρ.le
  have hΦR_c1 := contDiffOn_shootRadius_comp hf h0Hat hHatBar hS_nn' hS_c1
  have hΦR_dpos : ∀ ρ > 0, 0 < deriv ΦR ρ :=
    fun ρ hρ ↦ deriv_shootRadius_comp_pos hf h0Hat hHatBar hS_nn' hS_c1 h_flux_le hρ
  have hΦR_mono : StrictMonoOn ΦR (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_shootRadius_Ici hf h0Hat hHatBar hS_nn hS_cont) fun ρ hρ ↦ by
      rw [interior_Ici] at hρ; exact hΦR_dpos ρ hρ
  have hρ_pos_of : ∀ {R}, Rc < R → 0 < ρ_fn R :=
    fun hR ↦ shootCoreRadius_pos_of_gt hf h0Hat hHatBar hS_nn hS_cont hΦR_mono hR
  have hR_pos_of : ∀ {R}, Rc < R → 0 < R :=
    fun hR ↦ (criticalRadius_pos hf h0Hat hHatBar).trans hR
  have hρ_cont := continuousOn_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hΦR_mono
  have hρ_da : ∀ R > Rc, HasDerivAt ρ_fn (deriv ΦR (ρ_fn R))⁻¹ R := fun R hR ↦
    (((hΦR_c1.contDiffAt (isOpen_Ioi.mem_nhds (hρ_pos_of hR))).differentiableAt one_ne_zero
      ).hasDerivAt).of_local_left_inverse (hρ_cont.continuousAt (Ici_mem_nhds hR))
      (hΦR_dpos _ (hρ_pos_of hR)).ne' (Filter.eventually_of_mem (Ioi_mem_nhds hR) fun R' hR' ↦
        (shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hΦR_mono (le_of_lt hR')).2)
  have hρ_c1 : ContDiffOn ℝ 1 ρ_fn (Ioi Rc) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun R hR ↦ (hρ_da R hR).differentiableAt.differentiableWithinAt, ?_⟩
    have h_cont_dΦ : ContinuousOn (deriv ΦR) (Ioi 0) :=
      ((hΦR_c1.derivWithin isOpen_Ioi.uniqueDiffOn (m := 0) le_rfl).continuousOn).congr
        fun ρ hρ ↦ (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hρ)).symm
    exact ((h_cont_dΦ.comp (hρ_cont.mono Ioi_subset_Ici_self) fun _ hR ↦ hρ_pos_of hR).inv₀
      fun _ hR ↦ (hΦR_dpos _ (hρ_pos_of hR)).ne').congr fun R hR ↦ by
      rw [derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hR), (hρ_da R hR).deriv]; rfl
  have hη_c1 : ContDiffOn ℝ 1 η_fn (Ioi Rc) :=
    (hρ_c1.div contDiffOn_id fun _ hR ↦ (hR_pos_of hR).ne').congr fun R _ ↦
      shootEta_def _ _ _ _ _ R
  have hvec_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      shellFlowVec f σ₀ σHat (ρ_fn p.1) (S_fn (ρ_fn p.1)) (p.2 * p.1)) (Ioi Rc ×ˢ Ioi 0) :=
    (contDiffOn_shellFlowVec hf).comp (contDiffOn_const.prodMk
      ((hρ_c1.comp contDiffOn_fst fun (_ : ℝ × ℝ) (h : _ ∈ Ioi Rc ×ˢ Ioi 0) ↦ h.1).prodMk
        ((hS_c1.comp (hρ_c1.comp contDiffOn_fst fun (_ : ℝ × ℝ) (h : _ ∈ Ioi Rc ×ˢ Ioi 0) ↦ h.1)
          fun (p : ℝ × ℝ) (hp : p ∈ Ioi Rc ×ˢ Ioi 0) ↦ hρ_pos_of hp.1).prodMk
          (contDiffOn_snd.mul contDiffOn_fst))))
      fun (p : ℝ × ℝ) (hp : p ∈ Ioi Rc ×ˢ Ioi 0) ↦
        ⟨mem_univ _, hρ_pos_of hp.1, mem_univ _, mul_pos hp.2 (hR_pos_of hp.1)⟩
  have hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u_fn p.1 p.2) (Ioi Rc ×ˢ Ioi 0) :=
    (contDiff_fst.comp_contDiffOn hvec_c1).congr fun p hp ↦ by
      dsimp [u_fn]; rw [shootScaledProfile_def, shellIVP_of_pos f σ₀ σHat (hρ_pos_of hp.1),
        shellFlow_def]
  have hmain : ∀ R > Rc, 0 < deriv η_fn R ∧
      ∀ s ∈ Ioo (η_fn R) 1, deriv (fun R' ↦ u_fn R' s) R < 0 := fun R hR ↦ by
    have hR_pos := hR_pos_of hR; set ρ := ρ_fn R; have hρ := hρ_pos_of hR; set η := η_fn R
    have hη_mem := shootEta_mem_Ioo hf h0Hat hHatBar hS_nn hS_cont hΦR_mono hR
    have hηR : η * R = ρ := by
      change shootEta f σ₀ σHat σBar S_fn R * R = ρ
      rw [shootEta_def]; exact div_mul_cancel₀ ρ hR_pos.ne'
    let U1 : ℝ × ℝ → ℝ :=
      fun p ↦ (shellFlowVec f σ₀ σHat (ρ_fn p.1) (S_fn (ρ_fn p.1)) (p.2 * p.1)).1
    let U2 : ℝ × ℝ → ℝ :=
      fun p ↦ p.1 * (shellFlowVec f σ₀ σHat (ρ_fn p.1) (S_fn (ρ_fn p.1)) (p.2 * p.1)).2
    have hU1_c1 : ContDiffOn ℝ 1 U1 (Ioi Rc ×ˢ Ioi 0) := contDiff_fst.comp_contDiffOn hvec_c1
    have hU2_c1 : ContDiffOn ℝ 1 U2 (Ioi Rc ×ˢ Ioi 0) :=
      contDiffOn_fst.mul (contDiff_snd.comp_contDiffOn hvec_c1)
    have hopen_U : IsOpen (Ioi Rc ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    let z : ℝ → ℝ := fun s ↦ deriv (fun R' ↦ U1 (R', s)) R
    let z' : ℝ → ℝ := fun s ↦ deriv (fun R' ↦ U2 (R', s)) R; set ξ := deriv η_fn R
    have hz_eq : ∀ s > 0, z s = deriv (fun R' ↦ u_fn R' s) R := fun s _ ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR)
        fun R' hR' ↦ by
          dsimp [U1, u_fn]
          rw [shootScaledProfile_def, shellIVP_of_pos f σ₀ σHat (hρ_pos_of hR'), shellFlow_def])
    have hz_cont := continuousOn_partial_fst isOpen_Ioi isOpen_Ioi hR hU1_c1
    have hz_one : z 1 = 0 := by
      have hEq : ∀ᶠ R' in 𝓝 R, U1 (R', 1) = σBar :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR) fun R' hR' ↦ by
          obtain ⟨hρ0', hReq'⟩ :=
            shootRadius_shootCoreRadius hf h0Hat hHatBar hS_nn hS_cont hΦR_mono hR'.le
          dsimp [U1]; rw [one_mul, ← shellFlow_def, ← shellIVP_of_pos f σ₀ σHat (hρ_pos_of hR')]
          have hv := shellIVP_shootRadius hf h0Hat hHatBar hρ0' (hS_nn _ hρ0'); rwa [hReq'] at hv
      simpa [z] using ((hasDerivAt_const R σBar).congr_of_eventuallyEq hEq).deriv
    have hη_da : HasDerivAt η_fn ξ R :=
      ((hη_c1.contDiffAt (isOpen_Ioi.mem_nhds hR)).differentiableAt one_ne_zero).hasDerivAt
    have hz_eta : z η = -R * S_fn ρ * ξ := by
      have hEq : ∀ᶠ R' in 𝓝 R, U1 (R', η_fn R') = σHat :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR) fun R' hR' ↦ by
          dsimp [U1, η_fn]; rw [shootEta_def, div_mul_cancel₀ _ (hR_pos_of hR').ne',
            ← shellFlow_def, shellFlow_at_rho f σ₀ σHat (hρ_pos_of hR')]
      have hzero := (hasDerivAt_prod_comp ((hU1_c1.contDiffAt (hopen_U.mem_nhds
        (show (R, η) ∈ _ from ⟨hR, hη_mem.1⟩))).differentiableAt one_ne_zero) rfl hη_da).unique
        ((hasDerivAt_const R σHat).congr_of_eventuallyEq hEq)
      have hs_d : deriv (fun y ↦ U1 (R, y)) η = R * S_fn ρ := by
        rw [(hasDerivAt_scaled_shell hf σHat (S_fn ρ) hρ hR_pos hη_mem.1).1.deriv, hηR,
          shellFlowVec_snd_at_rho f σ₀ σHat hρ]
      dsimp [z] at hzero ⊢; rw [hs_d] at hzero; linarith
    have hz'_eta : z' η = S_fn ρ + ρ * deriv S_fn ρ +
        (deriv (fun t ↦ t ^ 2 * S_fn t) ρ - ρ ^ 2 * f σHat) / η ^ 2 * ξ := by
      have hEq : ∀ᶠ R' in 𝓝 R, U2 (R', η_fn R') = R' * S_fn (η_fn R' * R') :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR) fun R' hR' ↦ by
          dsimp [U2, η_fn]; rw [shootEta_def, div_mul_cancel₀ _ (hR_pos_of hR').ne',
            shellFlowVec_snd_at_rho f σ₀ σHat (hρ_pos_of hR')]
      have hS_da :=
        ((hS_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ)).differentiableAt one_ne_zero).hasDerivAt
      have hrhs_da : HasDerivAt (fun R' ↦ R' * S_fn (η_fn R' * R'))
          (S_fn ρ + R * (deriv S_fn ρ * (ξ * R + η))) R := by
        have hprod : HasDerivAt (fun R' ↦ η_fn R' * R') (ξ * R + η) R := by
          have h0 := hη_da.mul (hasDerivAt_id R)
          change HasDerivAt (fun R' ↦ η_fn R' * R') (ξ * R + η * 1) R at h0
          simpa only [mul_one] using h0
        have hm2 := (hasDerivAt_id R).mul
          (HasDerivAt.comp (h₂ := S_fn) (h := fun R' ↦ η_fn R' * R') R (by rwa [hηR]) hprod)
        change HasDerivAt (fun R' ↦ R' * S_fn (η_fn R' * R'))
          (1 * S_fn (η_fn R * R) + R * (deriv S_fn ρ * (ξ * R + η))) R at hm2
        rwa [one_mul, show η_fn R * R = ρ from hηR] at hm2
      have heq_d := (hasDerivAt_prod_comp ((hU2_c1.contDiffAt (hopen_U.mem_nhds
        (show (R, η) ∈ _ from ⟨hR, hη_mem.1⟩))).differentiableAt one_ne_zero) rfl hη_da).unique
        (hrhs_da.congr_of_eventuallyEq (hEq.mono fun _ h ↦ h))
      have hs_d : deriv (fun y ↦ U2 (R, y)) η = R ^ 2 * f σHat - 2 / η * (R * S_fn ρ) := by
        have hηR_pos : 0 < η * R := hηR.symm ▸ hρ
        have hv := ((hasDerivAt_shellFlowVec_snd hf σHat hρ hηR_pos (S_fn ρ)).comp
          η (by simpa using (hasDerivAt_id η).mul_const R)).const_mul R
        have h4 : HasDerivAt (fun y ↦ U2 (R, y)) (R ^ 2 * f σHat - 2 / η * (R * S_fn ρ)) η := by
          change HasDerivAt (fun y ↦ R * ((fun x ↦ (shellFlowVec f σ₀ σHat ρ (S_fn ρ) x).2) ∘
            fun t ↦ t * R) y) _ η
          convert hv using 1
          rw [hηR, ← shellFlow_def, shellFlow_at_rho f σ₀ σHat hρ,
            shellFlowVec_snd_at_rho f σ₀ σHat hρ, fExt_eq_of_ge h0Hat.le, ← hηR]
          field_simp [hη_mem.1.ne', hR_pos.ne']
        exact h4.deriv
      have hflux_d :
          deriv (fun t ↦ t ^ 2 * S_fn t) ρ = 2 * ρ * S_fn ρ + ρ ^ 2 * deriv S_fn ρ := by
        have h1 := ((hasDerivAt_pow 2 ρ).mul hS_da).deriv
        change deriv ((fun x ↦ x ^ 2) * S_fn) ρ = _; rw [h1]; ring
      have hsol : z' η = S_fn ρ + R * (deriv S_fn ρ * (ξ * R + η)) -
          ξ * (R ^ 2 * f σHat - 2 / η * (R * S_fn ρ)) := by
        dsimp [z']; rw [hs_d] at heq_d; exact eq_sub_iff_add_eq.mpr heq_d
      have hη0 : η ≠ 0 := hη_mem.1.ne'; have hρ_eq : ρ = η * R := hηR.symm
      rw [hsol, hflux_d, hρ_eq]; field_simp [hη0]; ring
    set δ := min ((R - Rc) / 2) (η / 2)
    have hδ := lt_min (half_pos (sub_pos.mpr hR)) (half_pos hη_mem.1)
    have h_Rsub : Ioo (R - δ) (R + δ) ⊆ Ioi Rc := fun _ h ↦
      show Rc < _ by linarith [h.1, min_le_left ((R - Rc) / 2) (η / 2)]
    obtain ⟨hz_hasDeriv, hz'_sq_int⟩ := radial_ode_deriv_identity hη_mem.1 hδ
      (min_le_right _ _) (hU1_c1.mono (prod_mono h_Rsub Subset.rfl))
      (hU2_c1.mono (prod_mono h_Rsub Subset.rfl)) hf fun R' hR' s hs ↦
        hasDerivAt_scaled_shell hf σHat (S_fn (ρ_fn R')) (hρ_pos_of (h_Rsub hR'))
          (hR_pos_of (h_Rsub hR')) hs
    have hU1_cont : ContinuousOn (fun x ↦ U1 (R, x)) (Icc η 1) :=
      hU1_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨hR, hη_mem.1.trans_le hx.1⟩
    have h_no := fun {a : ℝ} (ha : a ∈ Ico η 1) (hza : 0 ≤ z a) (hz'a : 0 ≤ z' a) ↦
      no_nonneg_left_of_radial_ode hη_mem.1
        (hz_cont.mono fun x (hx : x ∈ Icc η 1) ↦ hη_mem.1.trans_le hx.1)
        (((continuousOn_pow 2).fun_mul continuousOn_const).fun_mul
          (((contDiff_fExt hf).continuous_deriv le_rfl).comp_continuousOn hU1_cont))
        ((continuousOn_pow 2).fun_mul (continuousOn_const.fun_mul
          ((contDiff_fExt hf).continuous.comp_continuousOn hU1_cont)))
        (fun x _ ↦ mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg R)) (deriv_fExt_nonneg hf _))
        (fun x hx ↦ by
          have hge : σHat ≤ U1 (R, x) := by
            dsimp [U1]; rw [← shellFlow_def, ← shellIVP_of_pos f σ₀ σHat hρ]
            exact shellIVP_ge_sigmaHat hf h0Hat.le hρ.le (hS_nn ρ hρ.le) (x * R)
              (show ρ ≤ x * R by rw [← hηR]; exact mul_le_mul_of_nonneg_right hx.1 hR_pos.le)
          change 0 < x ^ 2 * (2 * R * fExt f σ₀ (U1 (R, x)))
          rw [fExt_eq_of_ge (h0Hat.le.trans hge)]
          exact mul_pos (sq_pos_of_pos (hη_mem.1.trans_le hx.1))
            (mul_pos (by positivity) (hf.pos (h0Hat.trans_le hge))))
        hz_hasDeriv hz_one hz'_sq_int ha hza hz'a
    have hRS0 : 0 ≤ R * S_fn ρ := mul_nonneg hR_pos.le (hS_nn ρ hρ.le)
    have hξ_pos : 0 < ξ := by
      by_contra hle; push Not at hle
      have hz'_eta_nn : 0 ≤ z' η := by
        rw [hz'_eta]; have h1 := hS_nn ρ hρ.le; have h2 := mul_nonneg hρ.le (hS_deriv_nn ρ hρ)
        have h3 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h_flux_le ρ hρ)) (sq_nonneg η)
        nlinarith
      exact h_no ⟨le_rfl, hη_mem.2⟩ (by rw [hz_eta]; nlinarith) hz'_eta_nn
    refine ⟨hξ_pos, fun s hs ↦ ?_⟩; rw [← hz_eq s (hη_mem.1.trans hs.1)]
    by_contra hnn; push Not at hnn
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hη_mem.2.le)
      (hz_cont.mono fun x (hx : x ∈ Icc η 1) ↦ hη_mem.1.trans_le hx.1)
    dsimp [z, z'] at hz_hasDeriv
    rcases eq_or_lt_of_le (hnn.trans (ht₀_max ⟨hs.1.le, hs.2.le⟩)) with hzt0 | hzt_pos
    · exact h_no ⟨hs.1.le, hs.2⟩ hnn (by dsimp [z']; rw [← (hz_hasDeriv s hs).deriv]; exact
        (IsMaxOn.isLocalMax (fun x hx ↦ (ht₀_max hx).trans (by linarith [hzt0, hnn]))
          (Icc_mem_nhds hs.1 hs.2)).deriv_eq_zero.ge)
    · have ht₀_gt : η < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by
        linarith [h0 ▸ show z η ≤ 0 by rw [hz_eta]; nlinarith]
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h1 ↦ by linarith [h1 ▸ hz_one]
      exact h_no ⟨ht₀_gt.le, ht₀_lt⟩ hzt_pos.le (by
        dsimp [z']; rw [← (hz_hasDeriv t₀ ⟨ht₀_gt, ht₀_lt⟩).deriv]
        exact (ht₀_max.isLocalMax (Icc_mem_nhds ht₀_gt ht₀_lt)).deriv_eq_zero.ge)
  have hη_mono : StrictMonoOn η_fn (Ici Rc) := strictMonoOn_of_deriv_pos (convex_Ici Rc)
    ((hρ_cont.div continuousOn_id fun R hR ↦ ((criticalRadius_pos hf h0Hat hHatBar).trans_le hR
      ).ne').congr fun R _ ↦ shootEta_def _ _ _ _ _ R) fun R hR ↦ by
        rw [interior_Ici] at hR; exact (hmain R hR).1
  exact ⟨hΦR_mono, hρ_c1, hη_c1, hu_c1, fun R hR ↦
    ⟨((hη_c1.contDiffAt (isOpen_Ioi.mem_nhds hR)).differentiableAt one_ne_zero).hasDerivAt,
      (hmain R hR).1⟩, hη_mono, fun R hR s hs ↦ (hmain R hR).2 s hs⟩

end Papers.arxiv_2501_04212
