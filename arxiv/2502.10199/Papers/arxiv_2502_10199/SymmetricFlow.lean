module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2502_10199.DiscreteHug
public import Papers.arxiv_2502_10199.ConsistencyConvergence
public import Papers.arxiv_2502_10199.HugODE
public import Papers.arxiv_2502_10199.ProjectorDeriv
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Even-Order Symmetry and Stepsize Derivatives of the Two-Step Hug Map

Formalization of the third-order Taylor remainder bound, the even-order symmetry theorem for
time-reversible flows (`[geom, Section II.3]`, `§5.6` line 914), `C^k` regularity of the single-
and two-step Hug maps `\Psi_\delta` and `\widehat{\Psi}_{2\delta} = \Psi_\delta \circ \Psi_\delta`,
and the first stepsize derivative
`\partial_\delta \widehat{\Psi}_{2\delta}|_{\delta=0} = 2 V_{\mathrm{Hug}}`
from Andrieu and Sanz-Serna ("On the unconventional Hug integrator", `arXiv:2502.10199`).

## Main declarations

- `norm_sub_taylor3_le`: third-order Taylor remainder bound from a Lipschitz second derivative.
- `symmetric_flow_sndDeriv_eq`: even-order identity `∂_δ² Φ(0, z) = V'(z)[V(z)]` for any `C³`
  symmetric time-reversible flow `Φ(-δ, Φ(δ, z)) = z`.
- `hasDerivAt_hugStep_zero` & `hasFDerivAt_hugStep_zero_state`: stepsize and state derivatives of
  `\Psi_\delta` at `\delta = 0`.
- `isOpen_and_contDiffOn_hugStep` & `isOpen_and_contDiffOn_hugTwoStep`: `C^k` smoothness of
  `\Psi_\delta` and `\widehat{\Psi}_{2\delta}` on the full-row-rank midpoint domains.
- `hasDerivAt_hugTwoStep_zero`: `\partial_\delta \widehat{\Psi}_{2\delta}(0, y, w) =
  (2 T(y) w, 2 V_v(y, w))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section SymmetricMethodTaylor

/-- Third-order Taylor remainder bound on `[a, b]` (`a ≤ b`):
`‖g(b) - g(a) - (b - a) • g'(a) - ((b - a)² / 2) • g''(a)‖ ≤ (M₃ / 6) * (b - a) ^ 3`. -/
theorem norm_sub_taylor3_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' g'' : ℝ → E} {a b M₃ : ℝ} (hab : a ≤ b) (hM₃ : 0 ≤ M₃)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg''_cont : ContinuousOn g'' (Set.Icc a b))
    (hg''_lip : ∀ t ∈ Set.Icc a b, ‖g'' t - g'' a‖ ≤ M₃ * (t - a)) :
    ‖g b - g a - (b - a) • g' a - ((b - a) ^ 2 / 2) • g'' a‖ ≤ (M₃ / 6) * (b - a) ^ 3 := by
  have hrem2 : ∀ s ∈ Set.Icc a b,
      ‖g' s - g' a - (s - a) • g'' a‖ ≤ (M₃ / 2) * (s - a) ^ 2 := by
    intro s hs
    exact norm_sub_sub_deriv_le_of_deriv_lipschitz hs.1 hM₃
      (fun t ht ↦ hg' t ⟨ht.1, ht.2.trans hs.2⟩)
      (hg''_cont.mono fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩)
      (fun t ht ↦ hg''_lip t ⟨ht.1, ht.2.trans hs.2⟩)
  have hint_g' : IntervalIntegrable g' volume a b :=
    ((HasDerivAt.continuousOn hg').mono (Set.uIcc_of_le hab).subset).intervalIntegrable
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ g' a) volume a b := intervalIntegrable_const
  have hint_lin : IntervalIntegrable (fun s : ℝ ↦ (s - a) • g'' a) volume a b :=
    ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable a b
  have hftc1 : g b - g a - (b - a) • g' a = ∫ s in a..b, (g' s - g' a) := by
    rw [intervalIntegral.integral_sub hint_g' hint_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hg s (Set.uIcc_of_le hab ▸ hs)) hint_g',
      intervalIntegral.integral_const]
  have hftc2 : ((b - a) ^ 2 / 2) • g'' a = ∫ s in a..b, (s - a) • g'' a := by
    have hd : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ ((t - a) ^ 2 / 2) • g'' a) ((s - a) • g'' a) s := by
      intro s _
      refine ((((hasDerivAt_id s).sub_const a).pow 2).div_const 2 |>.smul_const
        (g'' a)).congr_deriv ?_
      congr 1
      simp only [id_eq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lin]
    simp
  have hftc : g b - g a - (b - a) • g' a - ((b - a) ^ 2 / 2) • g'' a =
      ∫ s in a..b, (g' s - g' a - (s - a) • g'' a) := by
    rw [hftc1, hftc2, ← intervalIntegral.integral_sub (hint_g'.sub hint_const) hint_lin]
  rw [hftc]
  have hint_b : IntervalIntegrable (fun s : ℝ ↦ (M₃ / 2) * (s - a) ^ 2) volume a b :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable a b
  have hle := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun s hs ↦ by
      have hs' : s ∈ Set.Ioc a b := Set.uIoc_of_le hab ▸ hs
      exact hrem2 s ⟨hs'.1.le, hs'.2⟩) hint_b
  refine hle.trans ?_
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (M₃ / 6) * (t - a) ^ 3) ((M₃ / 2) * (s - a) ^ 2) s := by
    intro s _
    refine ((((hasDerivAt_id s).sub_const a).pow 3).const_mul (M₃ / 6)).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_b]
  ring_nf
  exact le_rfl

/-- **Even-order symmetry theorem (`[geom, Section II.3]`, `§5.6` line 914)**:
if `Φ : ℝ → E → E` is `C³` on `(-δ₁, δ₁) ×ˢ U` (`U` open), satisfies `Φ 0 z = z` for all `z ∈ U`,
and satisfies the time-reversibility symmetry `Φ (-δ) (Φ δ z) = z` for all `|δ| < δ₁` and `z ∈ U`,
then its first and second `δ`-derivatives at `0` satisfy
`∂_δ² Φ(0, z) = (D_z V)(z)[V(z)]` where `V(z) = ∂_δ Φ(0, z)`. -/
theorem symmetric_flow_sndDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → E} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {U : Set E} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 3 (Function.uncurry Φ) (Set.Ioo (-δ₁) δ₁ ×ˢ U))
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z)
    (hΦ_symm : ∀ δ ∈ Set.Ioo (-δ₁) δ₁, ∀ z ∈ U, Φ (-δ) (Φ δ z) = z)
    {z : E} (hz : z ∈ U) :
    let V : E → E := fun w ↦ fderiv ℝ (fun s ↦ Φ s w) 0 1
    fderiv ℝ (fun δ ↦ fderiv ℝ (fun s ↦ Φ s z) δ 1) 0 1 = fderiv ℝ V z (V z) := by
  intro V
  let H : ℝ × E → E := Function.uncurry Φ
  have hopen_prod : IsOpen (Set.Ioo (-δ₁) δ₁ ×ˢ U) := isOpen_Ioo.prod hU
  have h0z : (0, z) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U := ⟨⟨by linarith, hδ₁⟩, hz⟩
  have hH_at : ContDiffAt ℝ 3 H (0, z) := hΦ.contDiffAt (hopen_prod.mem_nhds h0z)
  let H₁ : ℝ × E → E := fun p ↦ fderiv ℝ H p (1, 0)
  let H₂ : ℝ × E → (E →L[ℝ] E) := fun p ↦
    (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hH₁_at : ContDiffAt ℝ 2 H₁ (0, z) :=
    (hH_at.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hH₂_at : ContDiffAt ℝ 2 H₂ (0, z) :=
    (hH_at.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const
  have hH₁_eq : ∀ p ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U,
      H₁ p = fderiv ℝ (fun s ↦ Φ s p.2) p.1 1 := by
    intro p hp
    have hdiff : DifferentiableAt ℝ H p :=
      (hΦ.differentiableOn (by norm_num) p hp).differentiableAt (hopen_prod.mem_nhds hp)
    have hcomp : HasDerivAt (fun s : ℝ ↦ H (s, p.2)) (fderiv ℝ H p (1, 0)) p.1 := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : E)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact hdiff.hasFDerivAt.comp_hasDerivAt p.1 hline
    simpa [H, H₁, Function.uncurry] using hcomp.deriv.symm
  have hH₂_eq : ∀ p ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U,
      H₂ p = fderiv ℝ (Φ p.1) p.2 := by
    intro p hp
    have hdiff : DifferentiableAt ℝ H p :=
      (hΦ.differentiableOn (by norm_num) p hp).differentiableAt (hopen_prod.mem_nhds hp)
    have hcomp : HasFDerivAt (fun w : E ↦ H (p.1, w))
        ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := by
      have hline : HasFDerivAt (fun w : E ↦ (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      exact hdiff.hasFDerivAt.comp p.2 hline
    simpa [H, H₂, Function.uncurry] using hcomp.fderiv.symm
  have hH₁_zero : ∀ w ∈ U, H₁ (0, w) = V w := fun w hw ↦
    hH₁_eq (0, w) ⟨⟨by linarith, hδ₁⟩, hw⟩
  have hH₂_zero : ∀ w ∈ U, H₂ (0, w) = ContinuousLinearMap.id ℝ E := by
    intro w hw
    rw [hH₂_eq (0, w) ⟨⟨by linarith, hδ₁⟩, hw⟩]
    have hcongr : Φ 0 =ᶠ[𝓝 w] id :=
      Filter.Eventually.mono (hU.mem_nhds hw) fun u hu ↦ hΦ_zero u hu
    rw [hcongr.fderiv_eq, fderiv_id]
  have hline_cont : Continuous (fun δ : ℝ ↦ (δ, z)) :=
    continuous_id.prodMk continuous_const
  have hcont_flow : ContinuousAt (fun δ : ℝ ↦ Φ δ z) 0 :=
    ContinuousAt.comp (g := H) (f := fun δ : ℝ ↦ (δ, z)) (x := (0 : ℝ))
      hH_at.continuousAt hline_cont.continuousAt
  have hmem_nhds : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ Set.Ioo (-δ₁) δ₁ ∧ Φ δ z ∈ U := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds ⟨by linarith, hδ₁⟩) ?_
    have h0_eq : Φ 0 z = z := hΦ_zero z hz
    exact hcont_flow.eventually_mem (by rw [h0_eq]; exact hU.mem_nhds hz)
  let ψ : ℝ → E := fun δ ↦ H (-δ, H (δ, z))
  have hψ_const : ψ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ z := by
    refine hmem_nhds.mono fun δ hδ ↦ ?_
    exact hΦ_symm δ hδ.1 z hz
  have hψ_deriv_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      HasDerivAt ψ (-H₁ (-δ, H (δ, z)) + H₂ (-δ, H (δ, z)) (H₁ (δ, z))) δ := by
    have hmem2 : ∀ᶠ δ in 𝓝 (0 : ℝ),
        (-δ, H (δ, z)) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U ∧ (δ, z) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U := by
      refine hmem_nhds.mono fun δ hδ ↦ ?_
      refine ⟨⟨⟨by linarith [hδ.1.2], by linarith [hδ.1.1]⟩, hδ.2⟩, ⟨hδ.1, hz⟩⟩
    refine hmem2.mono fun δ hδ ↦ ?_
    have hd1 : DifferentiableAt ℝ H (δ, z) :=
      (hΦ.differentiableOn (by norm_num) (δ, z) hδ.2).differentiableAt (hopen_prod.mem_nhds hδ.2)
    have hd2 : DifferentiableAt ℝ H (-δ, H (δ, z)) :=
      (hΦ.differentiableOn (by norm_num) (-δ, H (δ, z)) hδ.1).differentiableAt
        (hopen_prod.mem_nhds hδ.1)
    have hinner : HasDerivAt (fun s : ℝ ↦ H (s, z)) (H₁ (δ, z)) δ := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) δ :=
        (hasDerivAt_id δ).prodMk (hasDerivAt_const δ z)
      exact hd1.hasFDerivAt.comp_hasDerivAt δ hline
    have hpair : HasDerivAt (fun s : ℝ ↦ (-s, H (s, z))) ((-1 : ℝ), H₁ (δ, z)) δ :=
      (hasDerivAt_id δ).neg.prodMk hinner
    have houter := hd2.hasFDerivAt.comp_hasDerivAt δ hpair
    refine houter.congr_deriv ?_
    have hdecomp : ((-1 : ℝ), H₁ (δ, z)) =
        (-1 : ℝ) • ((1 : ℝ), (0 : E)) + ContinuousLinearMap.inr ℝ ℝ E (H₁ (δ, z)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, neg_one_smul]
    rfl
  have h0_pair : ((-0 : ℝ), H (0, z)) = (0, z) := Prod.ext neg_zero (hΦ_zero z hz)
  have hinner0 : HasDerivAt (fun s : ℝ ↦ H (s, z)) (V z) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
    have h0d : DifferentiableAt ℝ H (0, z) := hH_at.differentiableAt (by norm_num)
    have hc := h0d.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    exact hc.congr_deriv (hH₁_zero z hz)
  have hpair0 : HasDerivAt (fun s : ℝ ↦ (-s, H (s, z))) ((-1 : ℝ), V z) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.prodMk hinner0
  have h1_deriv : HasDerivAt (fun δ : ℝ ↦ H₁ (-δ, H (δ, z)))
      (-fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1 + fderiv ℝ V z (V z)) 0 := by
    have hdH₁ : DifferentiableAt ℝ H₁ (0, z) := hH₁_at.differentiableAt (by norm_num)
    have hdH₁' : DifferentiableAt ℝ H₁ ((-0 : ℝ), H (0, z)) := by rw [h0_pair]; exact hdH₁
    have hcomp := hdH₁'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair0
    rw [h0_pair] at hcomp
    refine hcomp.congr_deriv ?_
    have hdecomp : ((-1 : ℝ), V z) =
        (-1 : ℝ) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), V z) := by
      ext <;> simp
    have h_s : fderiv ℝ H₁ (0, z) ((1 : ℝ), (0 : E)) = fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1 := by
      have hl : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
      exact (hdH₁.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
    have h_w : fderiv ℝ H₁ (0, z) ((0 : ℝ), V z) = fderiv ℝ V z (V z) := by
      have hw_congr : (fun w : E ↦ H₁ (0, w)) =ᶠ[𝓝 z] V :=
        Filter.Eventually.mono (hU.mem_nhds hz) fun w hw ↦ hH₁_zero w hw
      have hl : HasFDerivAt (fun w : E ↦ (0, w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
        (hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)
      have hfw : fderiv ℝ (fun w : E ↦ H₁ (0, w)) z =
          (fderiv ℝ H₁ (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
        (hdH₁.hasFDerivAt.comp z hl).fderiv
      rw [hw_congr.fderiv_eq] at hfw
      exact (DFunLike.congr_fun hfw (V z)).symm
    rw [hdecomp, map_add, map_smul, neg_one_smul, h_s, h_w]
  have h2_deriv_op : HasDerivAt (fun δ : ℝ ↦ H₂ (-δ, H (δ, z)))
      (-fderiv ℝ (fun s ↦ H₂ (s, z)) 0 1) 0 := by
    have hdH₂ : DifferentiableAt ℝ H₂ (0, z) := hH₂_at.differentiableAt (by norm_num)
    have hdH₂' : DifferentiableAt ℝ H₂ ((-0 : ℝ), H (0, z)) := by rw [h0_pair]; exact hdH₂
    have hcomp := hdH₂'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair0
    rw [h0_pair] at hcomp
    refine hcomp.congr_deriv ?_
    have hdecomp : ((-1 : ℝ), V z) =
        (-1 : ℝ) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), V z) := by
      ext <;> simp
    have h_s : fderiv ℝ H₂ (0, z) ((1 : ℝ), (0 : E)) = fderiv ℝ (fun s ↦ H₂ (s, z)) 0 1 := by
      have hl : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
      exact (hdH₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
    have h_w : fderiv ℝ H₂ (0, z) ((0 : ℝ), V z) = 0 := by
      have hw_congr : (fun w : E ↦ H₂ (0, w)) =ᶠ[𝓝 z] fun _ ↦ ContinuousLinearMap.id ℝ E :=
        Filter.Eventually.mono (hU.mem_nhds hz) fun w hw ↦ hH₂_zero w hw
      have hl : HasFDerivAt (fun w : E ↦ (0, w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
        (hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)
      have hfw : fderiv ℝ (fun w : E ↦ H₂ (0, w)) z =
          (fderiv ℝ H₂ (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
        (hdH₂.hasFDerivAt.comp z hl).fderiv
      rw [hw_congr.fderiv_eq, fderiv_const_apply] at hfw
      exact (DFunLike.congr_fun hfw (V z)).symm
    rw [hdecomp, map_add, map_smul, neg_one_smul, h_s, h_w, add_zero]
  have h1_self_deriv : HasDerivAt (fun δ : ℝ ↦ H₁ (δ, z))
      (fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1) 0 := by
    have hdH₁ : DifferentiableAt ℝ H₁ (0, z) := hH₁_at.differentiableAt (by norm_num)
    have hl : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
    have hc := hdH₁.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    exact hc.congr_deriv hc.deriv.symm
  have h2_apply_deriv := h2_deriv_op.clm_apply h1_self_deriv
  have htotal_deriv := h1_deriv.neg.add h2_apply_deriv
  have hderiv_zero : HasDerivAt (fun δ : ℝ ↦
      -H₁ (-δ, H (δ, z)) + H₂ (-δ, H (δ, z)) (H₁ (δ, z))) 0 0 := by
    have hψ_d2 : HasDerivAt (deriv ψ) 0 0 := by
      have hcongr : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 :=
        hψ_const.deriv.mono fun δ hδ ↦ by simp [hδ]
      exact (hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq hcongr
    refine hψ_d2.congr_of_eventuallyEq ?_
    exact hψ_deriv_ev.mono fun δ hδ ↦ hδ.deriv.symm
  have heq_zero := htotal_deriv.unique hderiv_zero
  have hschwarz : fderiv ℝ (fun s ↦ H₂ (s, z)) 0 1 (V z) = fderiv ℝ V z (V z) := by
    have hsymm := (hH_at.isSymmSndFDerivAt (by norm_num)).eq ((1 : ℝ), (0 : E)) ((0 : ℝ), V z)
    have hL : fderiv ℝ (fun s ↦ H₂ (s, z)) 0 1 (V z) =
        fderiv ℝ (fderiv ℝ H) (0, z) ((1 : ℝ), (0 : E)) ((0 : ℝ), V z) := by
      have hdH' : DifferentiableAt ℝ (fderiv ℝ H) (0, z) :=
        (hH_at.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
      have hl : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
      have hcomp : HasDerivAt (fun s : ℝ ↦ H₂ (s, z))
          ((fderiv ℝ (fderiv ℝ H) (0, z) ((1 : ℝ), (0 : E))).comp (ContinuousLinearMap.inr ℝ ℝ E))
          0 :=
        ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
          (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hdH'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
      have hd : fderiv ℝ (fun s ↦ H₂ (s, z)) 0 1 =
          (fderiv ℝ (fderiv ℝ H) (0, z) ((1 : ℝ), (0 : E))).comp
            (ContinuousLinearMap.inr ℝ ℝ E) := by
        simpa using hcomp.deriv
      rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hR : fderiv ℝ V z (V z) =
        fderiv ℝ (fderiv ℝ H) (0, z) ((0 : ℝ), V z) ((1 : ℝ), (0 : E)) := by
      have hdH' : DifferentiableAt ℝ (fderiv ℝ H) (0, z) :=
        (hH_at.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
      have hw_congr : V =ᶠ[𝓝 z] fun w ↦ fderiv ℝ H (0, w) ((1 : ℝ), (0 : E)) :=
        Filter.Eventually.mono (hU.mem_nhds hz) fun w hw ↦ (hH₁_zero w hw).symm
      have hl : HasFDerivAt (fun w : E ↦ (0, w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
        (hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)
      have hcomp := (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp z
        (hdH'.hasFDerivAt.comp z hl)
      have hfderiv_eq : fderiv ℝ V z =
          (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
            ((fderiv ℝ (fderiv ℝ H) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
        rw [hw_congr.fderiv_eq]
        exact hcomp.fderiv
      rw [hfderiv_eq]
      rfl
    rw [hL, hR, hsymm]
  have hH₂_0z : H₂ (0, z) = ContinuousLinearMap.id ℝ E := hH₂_zero z hz
  have hH₁_0z : H₁ (0, z) = V z := hH₁_zero z hz
  rw [h0_pair, hH₂_0z, hH₁_0z, ContinuousLinearMap.id_apply, neg_apply, hschwarz] at heq_zero
  have hcongr_inner : (fun s ↦ H₁ (s, z)) =ᶠ[𝓝 (0 : ℝ)] (fun δ ↦ fderiv ℝ (fun s ↦ Φ s z) δ 1) := by
    refine Filter.Eventually.mono
      ((isOpen_Ioo (a := -δ₁) (b := δ₁)).mem_nhds ⟨by linarith, hδ₁⟩) fun δ hδ ↦ ?_
    exact hH₁_eq (δ, z) ⟨hδ, hz⟩
  rw [← hcongr_inner.fderiv_eq]
  have hsub : fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1 - fderiv ℝ V z (V z) = 0 := by
    have h2' : (2 : ℝ) • (fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1 - fderiv ℝ V z (V z)) = 0 := by
      calc (2 : ℝ) • (fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1 - fderiv ℝ V z (V z))
          = -(-fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1 + fderiv ℝ V z (V z)) +
              (-fderiv ℝ V z (V z) + fderiv ℝ (fun s ↦ H₁ (s, z)) 0 1) := by module
        _ = 0 := heq_zero
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) (by simpa using h2')
  exact sub_eq_zero.mp hsub

end SymmetricMethodTaylor

section HugTwoStepDerivatives

variable {m n : ℕ}

private theorem hugStep_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y w : EuclideanSpace ℝ (Fin n)) :
    hugStep f 0 (y, w) = (y, hugReflect f y w) := by
  simp [hugStep_def, hugMidpoint_def]

private theorem norm_tangentProj_apply_le
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    ‖tangentProj f x w‖ ≤ ‖w‖ := by
  have hpyth : ‖w‖ ^ 2 = ‖tangentProj f x w‖ ^ 2 + ‖normalProj f x w‖ ^ 2 := by
    have hw : w = tangentProj f x w + normalProj f x w :=
      (tangentProj_apply_add_normalProj_apply f x w).symm
    conv_lhs => rw [hw]
    rw [norm_add_sq_real, normalProj_mul_tangentProj_inner]
    ring
  have hsq : ‖tangentProj f x w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖normalProj f x w‖]
  nlinarith [norm_nonneg (tangentProj f x w), norm_nonneg w]

private theorem norm_hugStep_snd
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (s : ℝ) (y w : EuclideanSpace ℝ (Fin n)) :
    ‖(hugStep f s (y, w)).2‖ = ‖w‖ := by
  rw [hugStep_def]
  exact norm_hugReflect f (hugMidpoint s y w) w

/-- First `δ`-derivative of `hugStep f δ (y, w)` at `δ = 0` (`§3.3` / `§5.6`). -/
theorem hasDerivAt_hugStep_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hy : HasFullRowRankAt f y)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun δ : ℝ ↦ hugStep f δ (y, w))
      (tangentProj f y w, -fderiv ℝ (normalProj f) y w w) 0 := by
  have hopen : IsOpen {x | HasFullRowRankAt f x} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hN_diff : DifferentiableAt ℝ (normalProj f) y :=
    ((contDiffOn_normalProj (k := 1) hf).differentiableOn one_ne_zero y hy).differentiableAt
      (hopen.mem_nhds hy)
  have hmid : HasDerivAt (fun δ : ℝ ↦ hugMidpoint δ y w) ((1 / 2 : ℝ) • w) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ y + (δ / 2) • w) ((1 / 2 : ℝ) • w) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const w).const_add y
    simpa [hugMidpoint_def] using h1
  have h0 : hugMidpoint 0 y w = y := by simp [hugMidpoint_def]
  have hN_comp : HasDerivAt (fun δ : ℝ ↦ normalProj f (hugMidpoint δ y w) w)
      ((1 / 2 : ℝ) • (fderiv ℝ (normalProj f) y w w)) 0 := by
    have hdiff0 : DifferentiableAt ℝ (normalProj f) (hugMidpoint 0 y w) := by
      rw [h0]
      exact hN_diff
    have hN_at : HasDerivAt (fun δ : ℝ ↦ normalProj f (hugMidpoint δ y w))
        (fderiv ℝ (normalProj f) y ((1 / 2 : ℝ) • w)) 0 := by
      have hc : HasDerivAt ((normalProj f) ∘ fun δ : ℝ ↦ hugMidpoint δ y w)
          (fderiv ℝ (normalProj f) (hugMidpoint 0 y w) ((1 / 2 : ℝ) • w)) 0 :=
        hdiff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmid
      exact hc.congr_deriv (by rw [h0])
    have hc := hN_at.clm_apply (hasDerivAt_const (0 : ℝ) w)
    refine hc.congr_deriv ?_
    simp only [map_smul, smul_apply, map_zero, add_zero]
  have hfst : HasDerivAt (fun δ : ℝ ↦ (hugStep f δ (y, w)).1) (tangentProj f y w) 0 := by
    have hfun : (fun δ : ℝ ↦ (hugStep f δ (y, w)).1) =
        fun δ ↦ y + δ • w - δ • normalProj f (hugMidpoint δ y w) w := by
      funext δ
      simp only [hugStep_def, hugMidpoint_def, hugReflect_def, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_sub, smul_smul]
      have h1 : (δ / 2) • w + (δ / 2) • w = δ • w := by
        rw [← add_smul]
        congr 1
        ring
      have h2 : (δ / 2 * 2) • normalProj f (y + (δ / 2) • w) w =
          δ • normalProj f (y + (δ / 2) • w) w := by
        congr 1
        ring
      calc y + (δ / 2) • w + ((δ / 2) • w - (δ / 2 * 2) • normalProj f (y + (δ / 2) • w) w)
          = (y + ((δ / 2) • w + (δ / 2) • w)) -
              (δ / 2 * 2) • normalProj f (y + (δ / 2) • w) w := by
            rw [sub_eq_add_neg, sub_eq_add_neg, ← add_assoc, add_assoc y]
        _ = y + δ • w - δ • normalProj f (y + (δ / 2) • w) w := by
            rw [h1, h2]
    rw [hfun]
    have hm := (hasDerivAt_id (0 : ℝ)).smul hN_comp
    have hsub : HasDerivAt (fun δ : ℝ ↦ y + δ • w - δ • normalProj f (hugMidpoint δ y w) w)
        ((0 : EuclideanSpace ℝ (Fin n)) + (1 : ℝ) • w -
          (id (0 : ℝ) • ((1 / 2 : ℝ) • (fderiv ℝ (normalProj f) y w w)) +
            (1 : ℝ) • normalProj f (hugMidpoint 0 y w) w)) 0 :=
      ((hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const w)).sub hm
    refine hsub.congr_deriv ?_
    rw [h0]
    simp only [id_eq, zero_add, one_smul, zero_smul, tangentProj_def, sub_apply,
      ContinuousLinearMap.id_apply]
  have hsnd : HasDerivAt (fun δ : ℝ ↦ (hugStep f δ (y, w)).2)
      (-fderiv ℝ (normalProj f) y w w) 0 := by
    have hfun : (fun δ : ℝ ↦ (hugStep f δ (y, w)).2) =
        fun δ ↦ w - (2 : ℝ) • normalProj f (hugMidpoint δ y w) w := by
      funext δ
      simp only [hugStep_def, hugReflect_def, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply]
    rw [hfun]
    have hs := (hasDerivAt_const (0 : ℝ) w).sub (hN_comp.const_smul (2 : ℝ))
    refine hs.congr_deriv ?_
    simp only [zero_sub, smul_smul]
    norm_num
  exact hfst.prodMk hsnd

/-- Total derivative of `hugStep f 0` at `(y, w)` is
`(dx, dv) ↦ (dx, hugReflect f y dv - 2 • fderiv ℝ (normalProj f) y dx w)`. -/
theorem hasFDerivAt_hugStep_zero_state
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hy : HasFullRowRankAt f y)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hugStep f 0)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).prod
        (((hugReflect f y).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) -
          ((2 : ℝ) • (((fderiv ℝ (normalProj f) y).flip w).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))))))
      (y, w) := by
  have heq : hugStep f 0 = fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, p.2 - (2 : ℝ) • normalProj f p.1 p.2) := by
    ext p : 1
    rw [hugStep_zero, hugReflect_def]
    rfl
  rw [heq]
  have hopen : IsOpen {x | HasFullRowRankAt f x} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hN_diff : DifferentiableAt ℝ (normalProj f) y :=
    ((contDiffOn_normalProj (k := 1) hf).differentiableOn one_ne_zero y hy).differentiableAt
      (hopen.mem_nhds hy)
  have hN_p :=
    (hN_diff.hasFDerivAt.comp (y, w)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).hasFDerivAt).clm_apply
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).hasFDerivAt
  have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).hasFDerivAt.sub (hN_p.const_smul (2 : ℝ))
  refine ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).hasFDerivAt.prodMk hsnd).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ Prod.ext rfl ?_
  change p.2 - (2 : ℝ) • (normalProj f y p.2 + fderiv ℝ (normalProj f) y p.1 w) =
    hugReflect f y p.2 - (2 : ℝ) • fderiv ℝ (normalProj f) y p.1 w
  rw [hugReflect_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  module

/-- Openness and `C^k` regularity of `(δ, z) ↦ hugStep f δ z` on the domain where the midpoint
has full row rank. -/
theorem isOpen_and_contDiffOn_hugStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ (k + 1) f) :
    let E := EuclideanSpace ℝ (Fin n)
    let W₁ := {p : ℝ × (E × E) | HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2)}
    IsOpen W₁ ∧ ContDiffOn ℝ k (fun p : ℝ × (E × E) ↦ hugStep f p.1 p.2) W₁ := by
  intro E W₁
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (le_add_of_nonneg_of_le bot_le le_rfl))
  have hmid_eq : (fun p : ℝ × (E × E) ↦ hugMidpoint p.1 p.2.1 p.2.2) =
      fun p ↦ p.2.1 + (p.1 / 2) • p.2.2 :=
    funext fun p ↦ hugMidpoint_def p.1 p.2.1 p.2.2
  have hmid_c : ContDiff ℝ k (fun p : ℝ × (E × E) ↦ hugMidpoint p.1 p.2.1 p.2.2) := by
    rw [hmid_eq]
    exact (contDiff_fst.comp contDiff_snd).add
      ((contDiff_fst.div_const 2).smul (contDiff_snd.comp contDiff_snd))
  have hW₁_open : IsOpen W₁ := hopen.preimage hmid_c.continuous
  refine ⟨hW₁_open, ?_⟩
  have hugStep_pt : ∀ (δ : ℝ) (y w : E),
      hugStep f δ (y, w) =
        (y + δ • w - δ • normalProj f (hugMidpoint δ y w) w,
         w - (2 : ℝ) • normalProj f (hugMidpoint δ y w) w) := by
    intro δ y w
    refine Prod.ext ?_ ?_
    · simp only [hugStep_def, hugMidpoint_def, hugReflect_def, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_sub, smul_smul]
      have h1 : (δ / 2) • w + (δ / 2) • w = δ • w := by
        rw [← add_smul]
        congr 1
        ring
      have h2 : (δ / 2 * 2) • normalProj f (y + (δ / 2) • w) w =
          δ • normalProj f (y + (δ / 2) • w) w := by
        congr 1
        ring
      calc y + (δ / 2) • w + ((δ / 2) • w - (δ / 2 * 2) • normalProj f (y + (δ / 2) • w) w)
          = (y + ((δ / 2) • w + (δ / 2) • w)) -
              (δ / 2 * 2) • normalProj f (y + (δ / 2) • w) w := by
            rw [sub_eq_add_neg, sub_eq_add_neg, ← add_assoc, add_assoc y]
        _ = y + δ • w - δ • normalProj f (y + (δ / 2) • w) w := by
            rw [h1, h2]
    · simp only [hugStep_def, hugReflect_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hS1_eq : (fun p : ℝ × (E × E) ↦ hugStep f p.1 p.2) =
      fun p ↦ (p.2.1 + p.1 • p.2.2 - p.1 • normalProj f (hugMidpoint p.1 p.2.1 p.2.2) p.2.2,
               p.2.2 - (2 : ℝ) • normalProj f (hugMidpoint p.1 p.2.1 p.2.2) p.2.2) :=
    funext fun p ↦ hugStep_pt p.1 p.2.1 p.2.2
  rw [hS1_eq]
  have hN_c : ContDiffOn ℝ k (normalProj f) {y | HasFullRowRankAt f y} :=
    contDiffOn_normalProj hf
  have hN_comp : ContDiffOn ℝ k
      (fun p : ℝ × (E × E) ↦ normalProj f (hugMidpoint p.1 p.2.1 p.2.2)) W₁ :=
    hN_c.comp hmid_c.contDiffOn fun _ hp ↦ hp
  have hfst : ContDiffOn ℝ k
      (fun p : ℝ × (E × E) ↦
        p.2.1 + p.1 • p.2.2 - p.1 • normalProj f (hugMidpoint p.1 p.2.1 p.2.2) p.2.2) W₁ :=
    ((contDiff_fst.comp contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul (contDiff_snd.comp contDiff_snd).contDiffOn)).sub
      (contDiff_fst.contDiffOn.smul (hN_comp.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn))
  have hsnd : ContDiffOn ℝ k
      (fun p : ℝ × (E × E) ↦
        p.2.2 - (2 : ℝ) • normalProj f (hugMidpoint p.1 p.2.1 p.2.2) p.2.2) W₁ :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.sub
      ((contDiffOn_const (c := (2 : ℝ))).smul
        (hN_comp.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn))
  exact hfst.prodMk hsnd

/-- Openness and `C^k` regularity of `(δ, z) ↦ hugTwoStep f δ z` on the domain where both
intermediate midpoints have full row rank. -/
theorem isOpen_and_contDiffOn_hugTwoStep
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ (k + 1) f) :
    let E := EuclideanSpace ℝ (Fin n)
    let W₂ := {p : ℝ × (E × E) |
      HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2) ∧
      HasFullRowRankAt f (hugMidpoint p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2)}
    IsOpen W₂ ∧ ContDiffOn ℝ k (fun p : ℝ × (E × E) ↦ hugTwoStep f p.1 p.2) W₂ := by
  intro E W₂
  obtain ⟨hW₁_open, hS1_c⟩ := isOpen_and_contDiffOn_hugStep hf
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (le_add_of_nonneg_of_le bot_le le_rfl))
  have hmid2_eq : (fun p : ℝ × (E × E) ↦
      hugMidpoint p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2) =
      fun p ↦ (hugStep f p.1 p.2).1 + (p.1 / 2) • (hugStep f p.1 p.2).2 :=
    funext fun p ↦ hugMidpoint_def p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2
  have hmid2_cont : ContinuousOn
      (fun p : ℝ × (E × E) ↦ hugMidpoint p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2)
      {p : ℝ × (E × E) | HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2)} := by
    have hS1_cont := hS1_c.continuousOn
    rw [hmid2_eq]
    exact hS1_cont.fst.add ((continuousOn_fst.div_const 2).smul hS1_cont.snd)
  have hW₂_open : IsOpen W₂ := by
    have hsub : W₂ = {p ∈ {p : ℝ × (E × E) | HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2)} |
        hugMidpoint p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2 ∈
          {y | HasFullRowRankAt f y}} := rfl
    rw [hsub]
    exact hmid2_cont.isOpen_inter_preimage hW₁_open hopen
  refine ⟨hW₂_open, ?_⟩
  have hmap : ContDiffOn ℝ k
      (fun p : ℝ × (E × E) ↦ (p.1, hugStep f p.1 p.2)) W₂ :=
    contDiff_fst.contDiffOn.prodMk (hS1_c.mono fun _ hp ↦ hp.1)
  exact hS1_c.comp hmap fun _ hp ↦ hp.2

/-- First `δ`-derivative of the two-step method `hugTwoStep f δ (y, w)` at `δ = 0` is
`(2 • tangentProj f y w, 2 • hugODEVelRHS f y w)` (`§5.6`, line 913). -/
theorem hasDerivAt_hugTwoStep_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {y : EuclideanSpace ℝ (Fin n)} (hy : HasFullRowRankAt f y)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun δ : ℝ ↦ hugTwoStep f δ (y, w))
      ((2 : ℝ) • tangentProj f y w, (2 : ℝ) • hugODEVelRHS f y w) 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S1 : ℝ × (E × E) → E × E := fun p ↦ hugStep f p.1 p.2
  obtain ⟨hW₁_open, hS1_c1_on⟩ := isOpen_and_contDiffOn_hugStep (k := 1) hf
  have h0yw_mem : (0, (y, w)) ∈
      {p : ℝ × (E × E) | HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2)} := by
    have hmid0 : hugMidpoint (0 : ℝ) y w = y := by simp [hugMidpoint_def]
    change HasFullRowRankAt f (hugMidpoint (0 : ℝ) y w)
    rw [hmid0]
    exact hy
  have hS1_c1 : ContDiffAt ℝ 1 S1 (0, (y, w)) :=
    hS1_c1_on.contDiffAt (hW₁_open.mem_nhds h0yw_mem)
  have hS1_diff : DifferentiableAt ℝ S1 (0, (y, w)) := hS1_c1.differentiableAt (by norm_num)
  have hS1_0 : S1 (0, (y, w)) = (y, hugReflect f y w) := hugStep_zero f y w
  have h0yw'_mem : (0, (y, hugReflect f y w)) ∈
      {p : ℝ × (E × E) | HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2)} := by
    have hmid0 : hugMidpoint (0 : ℝ) y (hugReflect f y w) = y := by simp [hugMidpoint_def]
    change HasFullRowRankAt f (hugMidpoint (0 : ℝ) y (hugReflect f y w))
    rw [hmid0]
    exact hy
  have hS1_c1' : ContDiffAt ℝ 1 S1 (0, (y, hugReflect f y w)) :=
    hS1_c1_on.contDiffAt (hW₁_open.mem_nhds h0yw'_mem)
  have hS1_diff' : DifferentiableAt ℝ S1 (0, (y, hugReflect f y w)) :=
    hS1_c1'.differentiableAt (by norm_num)
  have hinner : HasDerivAt (fun δ : ℝ ↦ (δ, S1 (δ, (y, w))))
      ((1 : ℝ), (tangentProj f y w, -fderiv ℝ (normalProj f) y w w)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_hugStep_zero hf hy w)
  have hS1_diff_at0 : DifferentiableAt ℝ S1 (0, S1 (0, (y, w))) := by
    convert hS1_diff' using 1
    exact Prod.ext rfl hS1_0
  have houter := hS1_diff_at0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinner
  refine houter.congr_deriv ?_
  have h0_eq : ((0 : ℝ), S1 (0, (y, w))) = ((0 : ℝ), (y, hugReflect f y w)) := by
    simp [S1, hS1_0]
  rw [h0_eq]
  let dx₁ := tangentProj f y w
  let dv₁ := -fderiv ℝ (normalProj f) y w w
  let w₁ := hugReflect f y w
  have hdecomp : ((1 : ℝ), (dx₁, dv₁)) =
      ((1 : ℝ), ((0 : E), (0 : E))) + ((0 : ℝ), (dx₁, dv₁)) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hd_t : fderiv ℝ S1 (0, (y, w₁)) ((1 : ℝ), ((0 : E), (0 : E))) =
      (tangentProj f y w₁, -fderiv ℝ (normalProj f) y w₁ w₁) := by
    have hl : HasDerivAt (fun δ : ℝ ↦ (δ, (y, w₁))) ((1 : ℝ), ((0 : E), (0 : E))) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (y, w₁))
    have hc : HasDerivAt (S1 ∘ fun δ : ℝ ↦ (δ, (y, w₁)))
        (fderiv ℝ S1 (0, (y, w₁)) ((1 : ℝ), ((0 : E), (0 : E)))) 0 :=
      hS1_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    exact hc.unique (hasDerivAt_hugStep_zero hf hy w₁)
  have hd_z : fderiv ℝ S1 (0, (y, w₁)) ((0 : ℝ), (dx₁, dv₁)) =
      (dx₁, hugReflect f y dv₁ - (2 : ℝ) • fderiv ℝ (normalProj f) y dx₁ w₁) := by
    have hl : HasFDerivAt (fun p : E × E ↦ ((0 : ℝ), p))
        (ContinuousLinearMap.inr ℝ ℝ (E × E)) (y, w₁) :=
      (hasFDerivAt_const (0 : ℝ) (y, w₁)).prodMk (hasFDerivAt_id (y, w₁))
    have hc := (hS1_diff'.hasFDerivAt.comp (y, w₁) hl).unique
      (hasFDerivAt_hugStep_zero_state hf hy w₁)
    exact DFunLike.congr_fun hc (dx₁, dv₁)
  rw [hdecomp, map_add, hd_t, hd_z]
  refine Prod.ext ?_ ?_
  · dsimp only [dx₁, w₁]
    rw [hugReflect_eq_tangentProj_sub_normalProj, sub_apply, map_sub,
      tangentProj_apply_tangentProj, tangentProj_apply_normalProj, sub_zero]
    exact (two_smul ℝ (tangentProj f y w)).symm
  · dsimp only [dx₁, dv₁, w₁]
    let vpar := tangentProj f y w
    let vperp := normalProj f y w
    have hw_split : w = vpar + vperp := (tangentProj_apply_add_normalProj_apply f y w).symm
    have hw1_split : hugReflect f y w = vpar - vperp := by
      rw [hugReflect_eq_tangentProj_sub_normalProj, sub_apply]
    have hDN := (hasFDerivAt_normalProj hf hy).fderiv
    have hDN_eval : ∀ u z, fderiv ℝ (normalProj f) y u z =
        normalProjDerivPerp f y u z + normalProjDerivPar f y u z := by
      intro u z
      rw [hDN, normalProjDeriv_apply, add_apply]
    have hperp_vperp : ∀ u, normalProjDerivPerp f y u vperp = 0 := fun u ↦
      normalProjDerivPerp_apply_normalProj f y u w
    have hpar_vpar : ∀ u, normalProjDerivPar f y u vpar = 0 := fun u ↦
      normalProjDerivPar_apply_tangentProj hy u w
    have hDN_w : fderiv ℝ (normalProj f) y w w =
        normalProjDerivPerp f y w vpar + normalProjDerivPar f y w vperp := by
      rw [hDN_eval w w]
      conv_lhs => arg 1; arg 2; rw [hw_split]
      conv_lhs => arg 2; arg 2; rw [hw_split]
      simp only [map_add, hperp_vperp, hpar_vpar, add_zero, zero_add]
    have hR_DN_w : hugReflect f y (-fderiv ℝ (normalProj f) y w w) =
        normalProjDerivPerp f y w vpar - normalProjDerivPar f y w vperp := by
      rw [hDN_w, map_neg, map_add, hugReflect_def, sub_apply, ContinuousLinearMap.id_apply,
        sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_apply,
        normalProj_apply_normalProjDerivPerp hy, normalProj_apply_normalProjDerivPar]
      module
    have hDN_w1 : fderiv ℝ (normalProj f) y (hugReflect f y w) (hugReflect f y w) =
        normalProjDerivPerp f y (vpar - vperp) vpar -
          normalProjDerivPar f y (vpar - vperp) vperp := by
      rw [hw1_split, hDN_eval (vpar - vperp) (vpar - vperp)]
      simp only [map_sub, hperp_vperp, hpar_vpar, sub_zero, zero_sub]
      module
    have hDN_vpar_w1 : fderiv ℝ (normalProj f) y vpar (hugReflect f y w) =
        normalProjDerivPerp f y vpar vpar - normalProjDerivPar f y vpar vperp := by
      rw [hw1_split, hDN_eval vpar (vpar - vperp)]
      simp only [map_sub, hperp_vperp, hpar_vpar, sub_zero, zero_sub]
      module
    rw [hR_DN_w, hDN_w1, hDN_vpar_w1, hugODEVelRHS_eq_components hy w]
    change -(normalProjDerivPerp f y (vpar - vperp) vpar -
          normalProjDerivPar f y (vpar - vperp) vperp) +
        (normalProjDerivPerp f y w vpar - normalProjDerivPar f y w vperp -
          (2 : ℝ) • (normalProjDerivPerp f y vpar vpar - normalProjDerivPar f y vpar vperp)) =
      (2 : ℝ) • (normalProjDerivPar f y (vpar - vperp) vperp -
        normalProjDerivPerp f y (vpar - vperp) vpar)
    have hw_sub : w = (vpar - vperp) + (2 : ℝ) • vperp := by
      rw [hw_split]
      module
    have hvpar_eq : vpar = (vpar - vperp) + vperp := by module
    have hperp_w : normalProjDerivPerp f y w vpar =
        normalProjDerivPerp f y (vpar - vperp) vpar +
          (2 : ℝ) • normalProjDerivPerp f y vperp vpar := by
      rw [congrArg (fun u ↦ normalProjDerivPerp f y u vpar) hw_sub]
      simp only [normalProjDerivPerp_apply, map_add, map_smul, add_apply, smul_apply]
    have hpar_w : normalProjDerivPar f y w vperp =
        normalProjDerivPar f y (vpar - vperp) vperp +
          (2 : ℝ) • normalProjDerivPar f y vperp vperp := by
      rw [congrArg (fun u ↦ normalProjDerivPar f y u vperp) hw_sub]
      simp only [normalProjDerivPar_def, normalProjDerivPerp_def, map_add, map_smul,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, add_apply, smul_apply]
    have hperp_vp : normalProjDerivPerp f y vpar vpar =
        normalProjDerivPerp f y (vpar - vperp) vpar + normalProjDerivPerp f y vperp vpar := by
      rw [congrArg (fun u ↦ normalProjDerivPerp f y u vpar) hvpar_eq]
      simp only [normalProjDerivPerp_apply, map_add, add_apply]
    have hpar_vp : normalProjDerivPar f y vpar vperp =
        normalProjDerivPar f y (vpar - vperp) vperp + normalProjDerivPar f y vperp vperp := by
      rw [congrArg (fun u ↦ normalProjDerivPar f y u vperp) hvpar_eq]
      simp only [normalProjDerivPar_def, normalProjDerivPerp_def, map_add,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, add_apply]
    rw [hperp_w, hpar_w, hperp_vp, hpar_vp]
    module

end HugTwoStepDerivatives

end Papers.arxiv_2502_10199
