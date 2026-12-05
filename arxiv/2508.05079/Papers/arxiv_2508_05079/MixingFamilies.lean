module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabrina Mulinacci, Massimo Ricci, "Kaminsky
   Type Functional Equations and Bivariate Residual Lifetimes Distributions", arXiv:2508.05079,
   https://arxiv.org/abs/2508.05079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import «Papers».arxiv_2508_05079.MulinacciFamilies

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# MGF Mixing Constructions on Mulinacci Weak-LMP Survival Families

This module formalizes Section 3.3.1 (`\label{mixing_sec}`, lines 339–377) of Mulinacci and
Ricci (2025), *Kaminsky Type Functional Equations and Bivariate Residual Lifetimes Distributions*
(`arXiv:2508.05079`), building on the four-parameter Mulinacci family in `MulinacciFamilies.lean`:

* **Composition criterion on `mulinacciBase`**: `isStrictBivariateSurvival_comp_mulinacciBase` and
  `satisfiesGenWeakMO_of_comp_mulinacciBase`, proving that composing `mulinacciBase γ α₁ α₂` with
  any continuous, positive, strictly decreasing, convex `φ : [1, ∞) → (0, 1]` satisfying `φ 1 = 1`
  and `φ u → 0` yields a strict bivariate survival function satisfying `SatisfiesGenWeakMO`.
* **MGF mixing construction (`\label{mix_laplace}`)**: `mixedSurvival`, its identities in terms
  of `ProbabilityTheory.mgf`, its weak bivariate residual survival function, the general MGF
  time-distortion formula, `isStrictBivariateSurvival_mixedSurvival`, and
  `satisfiesGenWeakMO_mixedSurvival`.
* **Example 3.1 (`\label{ex_mix}`, items 1–4)**: closed-form MGFs `M_Z`, generators `h`, time
  distortions `d_t`, joint survival functions `F`, residual survival functions `F_t`,
  `IsStrictBivariateSurvival`, and `SatisfiesGenWeakMO` for Gamma `(a, 1)`, Stable `a ∈ (0, 1]`,
  Sibuya `a ∈ (0, 1]`, and Logarithmic series `a > 0` (`θ = e^{-a} - 1 ∈ (-1, 0)`) mixing
  distributions.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Composition Criterion for `mulinacciBase` -/

private lemma mulinacciBase_strictMono_left {γ α₁ α₂ y : ℝ} (hγ : 0 < γ) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) : StrictMono (fun x ↦ mulinacciBase γ α₁ α₂ x y) := by
  intro x₁ x₂ hx
  dsimp only
  rw [mulinacciBase_def, mulinacciBase_def]
  have h1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx hγ)) hα₂
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_right y hx.le) hγ.le))
    (show 0 ≤ 1 - α₁ - α₂ by linarith)
  linarith

private lemma mulinacciBase_strictMono_right {γ α₁ α₂ x : ℝ} (hγ : 0 < γ) (hα₁ : 0 < α₁)
    (hα₁₂ : α₁ + α₂ ≤ 1) : StrictMono (fun y ↦ mulinacciBase γ α₁ α₂ x y) := by
  intro y₁ y₂ hy
  dsimp only
  rw [mulinacciBase_def, mulinacciBase_def]
  have h1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy hγ)) hα₁
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_left x hy.le) hγ.le))
    (show 0 ≤ 1 - α₁ - α₂ by linarith)
  linarith

private lemma mulinacciBase_submodular {γ α₁ α₂ x₁ x₂ y₁ y₂ : ℝ} (hγ : 0 ≤ γ)
    (hα₁₂ : α₁ + α₂ ≤ 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    mulinacciBase γ α₁ α₂ x₂ y₂ + mulinacciBase γ α₁ α₂ x₁ y₁ ≤
      mulinacciBase γ α₁ α₂ x₂ y₁ + mulinacciBase γ α₁ α₂ x₁ y₂ := by
  have hmax : Real.exp (γ * max x₂ y₂) + Real.exp (γ * max x₁ y₁) ≤
      Real.exp (γ * max x₂ y₁) + Real.exp (γ * max x₁ y₂) := by
    by_cases hyx : y₂ ≤ x₂
    · rw [max_eq_left hyx, max_eq_left (hy.trans hyx)]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_left x₁ hy) hγ)]
    · have hxy : x₂ ≤ y₂ := (not_le.mp hyx).le
      rw [max_eq_right hxy, max_eq_right (hx.trans hxy)]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le_max_right y₁ hx) hγ)]
  have hscaled := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 1 - α₁ - α₂ by linarith)
  rw [mulinacciBase_def, mulinacciBase_def, mulinacciBase_def, mulinacciBase_def]; linarith

private lemma convexOn_sum_supermod {S : Set ℝ} {h : ℝ → ℝ} (hconv : ConvexOn ℝ S h)
    {a b c : ℝ} (ha : a ∈ S) (hw : b + c - a ∈ S) (hab : a ≤ b) (hac : a ≤ c) :
    h b + h c ≤ h a + h (b + c - a) := by
  set w := b + c - a
  rcases eq_or_lt_of_le (show a ≤ w by dsimp only [w]; linarith) with h_eq | h_lt
  · have hb_eq : b = a := by dsimp only [w] at h_eq; linarith
    have hc_eq : c = a := by dsimp only [w] at h_eq; linarith
    rw [hb_eq, hc_eq, ← h_eq]
  · have hden : 0 < w - a := sub_pos.mpr h_lt
    let t : ℝ := (b - a) / (w - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by dsimp only [w]; linarith)
    have h1 := hconv.2 ha hw (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have h2 := hconv.2 ha hw ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h1 h2
    rw [show (1 - t) * a + t * w = b by dsimp only [t]; field_simp [hden.ne']; ring] at h1
    rw [show t * a + (1 - t) * w = c by
      dsimp only [t]; field_simp [hden.ne']; dsimp only [w]; ring] at h2
    linarith

private lemma antitoneOn_mul_of_nonneg {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : AntitoneOn f s) (hg : AntitoneOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    AntitoneOn (fun x ↦ f x * g x) s :=
  fun x hx y hy hxy ↦ mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

private lemma antitoneOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : AntitoneOn f s) (hc : 0 ≤ c) : AntitoneOn (fun x ↦ c * f x) s :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hf hx hy hxy) hc

private lemma antitoneOn_rpow_of_mono {s : Set ℝ} {g : ℝ → ℝ} {p : ℝ}
    (hg_pos : ∀ u ∈ s, 0 < g u) (hg_mono : MonotoneOn g s) (hp : p ≤ 0) :
    AntitoneOn (fun u ↦ g u ^ p) s := fun u₁ hu₁ u₂ hu₂ hle ↦ by
  dsimp only
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · simp
  · rcases eq_or_lt_of_le (hg_mono hu₁ hu₂ hle) with heq | hlt
    · rw [heq]
    · exact (Real.rpow_lt_rpow_of_neg (hg_pos u₁ hu₁) hlt hp_lt).le

private lemma antitoneOn_rpow_Ioi_one {p : ℝ} (hp : p ≤ 0) :
    AntitoneOn (fun u : ℝ ↦ u ^ p) (Set.Ioi 1) :=
  antitoneOn_rpow_of_mono (s := Set.Ioi 1) (g := fun u ↦ u)
    (fun _ hu ↦ by linarith [Set.mem_Ioi.mp hu]) (fun _ _ _ _ h ↦ h) hp

private lemma hasDerivAt_rpow_const_id {u p : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u := by
  simpa only [id_eq, one_mul] using (hasDerivAt_id u).rpow_const (p := p) (Or.inl hu)

private lemma convexOn_Ici_one_of_neg_deriv_antitone {φ dφ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ici 1))
    (hderiv : ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivAt φ (dφ u) u)
    (hanti : AntitoneOn (fun u ↦ -dφ u) (Set.Ioi 1)) :
    ConvexOn ℝ (Set.Ici 1) φ := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 1) hcont ?_ ?_
  · rw [interior_Ici]
    exact fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u₁ hu₁ u₂ hu₂ hle
    rw [(hderiv u₁ hu₁).deriv, (hderiv u₂ hu₂).deriv]
    linarith [hanti hu₁ hu₂ hle]

private lemma convexOn_rpow_neg_Ici_one {p : ℝ} (hp : 0 < p) :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (fun u : ℝ ↦ u ^ (-p)) := by
  refine convexOn_Ici_one_of_neg_deriv_antitone (dφ := fun u ↦ (-p) * u ^ (-p - 1))
    (fun u hu ↦ (Real.continuousAt_rpow_const u (-p)
      (Or.inl (by linarith [Set.mem_Ici.mp hu]))).continuousWithinAt)
    (fun u hu ↦ hasDerivAt_rpow_const_id (by linarith [Set.mem_Ioi.mp hu])) ?_
  simpa only [neg_mul, neg_neg] using
    antitoneOn_const_mul (antitoneOn_rpow_Ioi_one (p := -p - 1) (by linarith)) hp.le

/-- Composing `mulinacciBase γ α₁ α₂` with any continuous, positive, strictly decreasing, convex
function `φ : [1, ∞) → (0, 1]` satisfying `φ 1 = 1` and `φ u → 0` as `u → ∞` yields a strict
bivariate survival function (`IsStrictBivariateSurvival`). -/
theorem isStrictBivariateSurvival_comp_mulinacciBase {γ α₁ α₂ : ℝ} (hγ : 0 < γ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ici 1))
    (h1 : φ 1 = 1) (hpos : ∀ u ≥ 1, 0 < φ u) (hanti : StrictAntiOn φ (Set.Ici 1))
    (hlim : Tendsto φ atTop (𝓝 0)) (hconv : ConvexOn ℝ (Set.Ici 1) φ) :
    IsStrictBivariateSurvival (fun x y ↦ φ (mulinacciBase γ α₁ α₂ x y)) where
  continuousOn := by
    have hcont_base : Continuous (fun p : ℝ × ℝ ↦ mulinacciBase γ α₁ α₂ p.1 p.2) := by
      simp_rw [mulinacciBase_def]
      exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).add
        (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)))).add
        (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.max continuous_snd))))
    exact hcont.comp hcont_base.continuousOn fun p hp ↦
      one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hp.1 hp.2
  zero_zero := by simp only [mulinacciBase_diag, mul_zero, Real.exp_zero, h1]
  pos x y hx hy := hpos _ (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy)
  strictAnti_left y hy x₁ hx₁ x₂ hx₂ hlt :=
    hanti (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx₁ hy)
      (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx₂ hy)
      (mulinacciBase_strictMono_left hγ hα₂ hα₁₂ hlt)
  strictAnti_right x hx y₁ hy₁ y₂ hy₂ hlt :=
    hanti (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy₁)
      (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy₂)
      (mulinacciBase_strictMono_right hγ hα₁ hα₁₂ hlt)
  tendsto_left y _ := hlim.comp <| tendsto_atTop_mono (fun x ↦ by
    rw [mulinacciBase_def]
    simp only [Function.comp_def, id_eq]
    have := mul_nonneg hα₁.le (Real.exp_pos (γ * y)).le
    have := mul_nonneg (show 0 ≤ 1 - α₁ - α₂ by linarith) (Real.exp_pos (γ * max x y)).le
    linarith) (Tendsto.const_mul_atTop hα₂
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hγ tendsto_id)))
  tendsto_right x _ := hlim.comp <| tendsto_atTop_mono (fun y ↦ by
    rw [mulinacciBase_def]
    simp only [Function.comp_def, id_eq]
    have := mul_nonneg hα₂.le (Real.exp_pos (γ * x)).le
    have := mul_nonneg (show 0 ≤ 1 - α₁ - α₂ by linarith) (Real.exp_pos (γ * max x y)).le
    linarith) (Tendsto.const_mul_atTop hα₁
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hγ tendsto_id)))
  rectVol_nonneg x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy := by
    let B := mulinacciBase γ α₁ α₂
    set u₁₁ := B x₁ y₁; set u₂₁ := B x₂ y₁; set u₁₂ := B x₁ y₂; set u₂₂ := B x₂ y₂
    set w := u₂₁ + u₁₂ - u₁₁
    have hu₁₁_ge : 1 ≤ u₁₁ := one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx₁ hy₁
    have hu₂₂_ge : 1 ≤ u₂₂ :=
      one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ (hx₁.trans hx) (hy₁.trans hy)
    have hu₂₂_le_w : u₂₂ ≤ w := by
      have := mulinacciBase_submodular hγ.le hα₁₂ hx hy
      dsimp only [w, u₁₁, u₂₁, u₁₂, u₂₂, B]; linarith
    have hw_ge : 1 ≤ w := hu₂₂_ge.trans hu₂₂_le_w
    have hφ_anti : φ w ≤ φ u₂₂ := hanti.antitoneOn hu₂₂_ge hw_ge hu₂₂_le_w
    have hsum_conv := convexOn_sum_supermod hconv (Set.mem_Ici.mpr hu₁₁_ge) (Set.mem_Ici.mpr hw_ge)
      ((mulinacciBase_strictMono_left hγ hα₂ hα₁₂).monotone hx)
      ((mulinacciBase_strictMono_right hγ hα₁ hα₁₂).monotone hy)
    change 0 ≤ φ u₂₂ - φ u₂₁ - φ u₁₂ + φ u₁₁
    linarith

/-- Any strict bivariate survival function of the form `(x, y) ↦ φ (mulinacciBase γ α₁ α₂ x y)`
satisfies the generalized weak Marshall–Olkin equation (`SatisfiesGenWeakMO`) for some family of
time distortions `d`. -/
theorem satisfiesGenWeakMO_of_comp_mulinacciBase {γ α₁ α₂ : ℝ} (hγ : 0 < γ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) {φ : ℝ → ℝ}
    (hF : IsStrictBivariateSurvival (fun x y ↦ φ (mulinacciBase γ α₁ α₂ x y))) :
    ∃ d, SatisfiesGenWeakMO (fun x y ↦ φ (mulinacciBase γ α₁ α₂ x y)) d := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ φ (mulinacciBase γ α₁ α₂ x y)
  let H : ℝ → ℝ := fun t ↦ F t t
  have hH : IsStrictPositiveSurvival H := hF.diag_survival
  let h : unitInterval ≃o unitInterval := survivalOrderIso H hH
  refine (satisfiesGenWeakMO_iff hF).mpr ⟨h, ?_⟩
  rw [satisfiesWeakPseudo_iff]
  intro x y t hx hy ht
  have hb_ge : 1 ≤ mulinacciBase γ α₁ α₂ x y := one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy
  have hb_pos : 0 < mulinacciBase γ α₁ α₂ x y := lt_of_lt_of_le zero_lt_one hb_ge
  let s : ℝ := (1 / γ) * Real.log (mulinacciBase γ α₁ α₂ x y)
  have hs : 0 ≤ s := mul_nonneg (one_div_nonneg.mpr hγ.le) (Real.log_nonneg hb_ge)
  have hexp_s : Real.exp (γ * s) = mulinacciBase γ α₁ α₂ x y := by
    rw [show γ * s = Real.log (mulinacciBase γ α₁ α₂ x y) by dsimp only [s]; field_simp [hγ.ne'],
      Real.exp_log hb_pos]
  have hHs : H s = F x y := by dsimp only [H, F]; rw [mulinacciBase_diag, hexp_s]
  have hHst : H (s + t) = F (x + t) (y + t) := by
    dsimp only [H, F]
    rw [mulinacciBase_diag, mulinacciBase_add_diag, ← hexp_s, ← Real.exp_add, mul_add]
  ext
  rw [coe_projUnit_of_mem (hF.pos (add_nonneg hx ht) (add_nonneg hy ht)).le
      (hF.le_one_of_nonneg (add_nonneg hx ht) (add_nonneg hy ht))]
  change F (x + t) (y + t) = (unitPseudoProd h (projUnit (F x y)) (projUnit (H t)) : ℝ)
  rw [← hHst, strictPositiveSurvival_pseudoUniv hH hs ht, hHs]

/-! ### 2. MGF Mixing Construction (`\label{mix_laplace}`, lines 339–353) -/

/-- Mixed bivariate survival distribution
`\bar F(x, y) = \mathbb{E}[\bar G_{\alpha,\gamma,\alpha_1,\alpha_2}^Z(x, y)]`
with respect to a mixing measure `ν` on `ℝ` (`\label{mix_laplace}`, line 346). -/
def mixedSurvival (ν : Measure ℝ) (α γ α₁ α₂ x y : ℝ) : ℝ :=
  ∫ z, mulinacciWeakLmp α γ α₁ α₂ x y ^ z ∂ν

/-- Definitional unfolding of `mixedSurvival`. -/
theorem mixedSurvival_def (ν : Measure ℝ) (α γ α₁ α₂ x y : ℝ) :
    mixedSurvival ν α γ α₁ α₂ x y = ∫ z, mulinacciWeakLmp α γ α₁ α₂ x y ^ z ∂ν := (rfl)

/-- MGF representation `\bar F(x, y) = M_Z(\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y))`
(`\label{mix_laplace}`, line 347). -/
theorem mixedSurvival_eq_mgf (ν : Measure ℝ) {α γ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (x y : ℝ) :
    mixedSurvival ν α γ α₁ α₂ x y = mgf id ν (Real.log (mulinacciWeakLmp α γ α₁ α₂ x y)) := by
  have hpos := mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y
  rw [mixedSurvival_def, mgf]
  exact integral_congr_ae (.of_forall fun z ↦ Real.rpow_def_of_pos hpos z)

/-- Log-scaling identity `\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y) =
(\gamma / \alpha) \ln \bar G_{\gamma,\gamma,\alpha_1,\alpha_2}(x, y)` (line 347). -/
theorem log_mulinacciWeakLmp_eq {α γ α₁ α₂ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (x y : ℝ) :
    Real.log (mulinacciWeakLmp α γ α₁ α₂ x y) =
      (γ / α) * Real.log (mulinacciWeakLmp γ γ α₁ α₂ x y) := by
  have hb := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y
  rw [mulinacciWeakLmp_def, mulinacciWeakLmp_def, ← mulinacciBase_def,
    Real.log_rpow hb, Real.log_rpow hb]
  field_simp [hα, hγ]

/-- Generator MGF representation
`\bar F(x, y) = M_Z((\gamma / \alpha) \ln \bar G_{\gamma,\gamma,\alpha_1,\alpha_2}(x, y))`
(`\label{mix_laplace}`, line 347). -/
theorem mixedSurvival_eq_mgf_diag (ν : Measure ℝ) {α γ α₁ α₂ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (x y : ℝ) :
    mixedSurvival ν α γ α₁ α₂ x y =
      mgf id ν ((γ / α) * Real.log (mulinacciWeakLmp γ γ α₁ α₂ x y)) := by
  rw [mixedSurvival_eq_mgf ν hα₁ hα₂ hα₁₂, log_mulinacciWeakLmp_eq hα hγ hα₁ hα₂ hα₁₂]

/-- Weak bivariate residual survival function `\bar F_t(x, y)` of `mixedSurvival` via
`M_Z(\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y) - (\gamma / \alpha) t)` (line 350). -/
theorem weakBivariateResidualSurvival_mixedSurvival_eq_mgf_log (ν : Measure ℝ) {α γ α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (t x y : ℝ) :
    weakBivariateResidualSurvival (mixedSurvival ν α γ α₁ α₂) t x y =
      mgf id ν (Real.log (mulinacciWeakLmp α γ α₁ α₂ x y) - (γ / α) * t) /
        mgf id ν (-(γ / α) * t) := by
  rw [weakBivariateResidualSurvival_def,
    mixedSurvival_eq_mgf ν hα₁ hα₂ hα₁₂ (x + t) (y + t),
    mixedSurvival_eq_mgf ν hα₁ hα₂ hα₁₂ t t,
    mulinacciWeakLmp_add_diag hα₁ hα₂ hα₁₂ x y t, mulinacciWeakLmp_diag,
    Real.log_mul (mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  congr 2 <;> ring

/-- General MGF time-distortion identity (`main.tex` line 350):
`\bar F_t(x, y) = M_Z(M_Z^{-1}(\bar F(x, y)) - (\gamma / \alpha) t) / M_Z(-(\gamma / \alpha) t)`
for any left inverse `mgfInv` of `mgf id ν` on `(-∞, 0]`. -/
theorem weakBivariateResidualSurvival_mixedSurvival_eq_distortion (ν : Measure ℝ)
    {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) {mgfInv : ℝ → ℝ}
    (hinv : ∀ ⦃u : ℝ⦄, u ≤ 0 → mgfInv (mgf id ν u) = u)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    weakBivariateResidualSurvival (mixedSurvival ν α γ α₁ α₂) t x y =
      mgf id ν (mgfInv (mixedSurvival ν α γ α₁ α₂ x y) - (γ / α) * t) /
        mgf id ν (-(γ / α) * t) := by
  have hlog_le : Real.log (mulinacciWeakLmp α γ α₁ α₂ x y) ≤ 0 :=
    Real.log_nonpos (mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y).le
      (mulinacciWeakLmp_le_one hα hγ hα₁ hα₂ hα₁₂ hx hy)
  rw [weakBivariateResidualSurvival_mixedSurvival_eq_mgf_log ν hα₁ hα₂ hα₁₂ t x y,
    mixedSurvival_eq_mgf ν hα₁ hα₂ hα₁₂ x y, hinv hlog_le]

/-- Closed-form weak bivariate residual survival function `\bar F_t(x, y)` of `mixedSurvival`
in terms of `M_Z` and the logarithmic base (line 352). -/
theorem weakBivariateResidualSurvival_mixedSurvival (ν : Measure ℝ) {α γ α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (t x y : ℝ) :
    weakBivariateResidualSurvival (mixedSurvival ν α γ α₁ α₂) t x y =
      mgf id ν (-(1 / α) * Real.log (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y)) - (γ / α) * t) /
        mgf id ν (-(γ / α) * t) := by
  rw [weakBivariateResidualSurvival_mixedSurvival_eq_mgf_log ν hα₁ hα₂ hα₁₂ t x y,
    mulinacciWeakLmp_def, ← mulinacciBase_def]
  rw [Real.log_rpow (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y)]; congr 2; ring

private lemma mixedSurvival_eq_comp_mulinacciBase (ν : Measure ℝ) {α γ α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    mixedSurvival ν α γ α₁ α₂ =
      fun x y ↦ ∫ z, mulinacciBase γ α₁ α₂ x y ^ (-z / α) ∂ν := by
  ext x y
  rw [mixedSurvival_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  rw [mulinacciWeakLmp_def, ← mulinacciBase_def,
    ← Real.rpow_mul (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y).le]
  congr 1; ring

/-- For any probability measure `ν` supported on `(0, ∞)` (`ν (Set.Iic 0) = 0`), the MGF-mixed
bivariate survival function `mixedSurvival ν α γ α₁ α₂` is a strict bivariate survival function. -/
theorem isStrictBivariateSurvival_mixedSurvival (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (mixedSurvival ν α γ α₁ α₂) := by
  rw [mixedSurvival_eq_comp_mulinacciBase ν hα₁ hα₂ hα₁₂]
  let φ : ℝ → ℝ := fun u ↦ ∫ z, u ^ (-z / α) ∂ν
  have hz_pos : ∀ᵐ z ∂ν, 0 < z := ae_iff.mpr (by simpa only [not_lt, ← Set.Iic_def] using hν0)
  have hmeas : ∀ u ∈ Set.Ici (1 : ℝ), AEStronglyMeasurable (fun z : ℝ ↦ u ^ (-z / α)) ν :=
    fun u hu ↦ (continuous_const.rpow (continuous_neg.div_const α) fun _ ↦
      Or.inl (by linarith [Set.mem_Ici.mp hu])).aestronglyMeasurable
  have hbound : ∀ u ∈ Set.Ici (1 : ℝ), ∀ᵐ z ∂ν, ‖u ^ (-z / α)‖ ≤ (1 : ℝ) := fun u hu ↦ by
    filter_upwards [hz_pos] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ici.mp hu]) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le)
  have hint : ∀ u ∈ Set.Ici (1 : ℝ), Integrable (fun z : ℝ ↦ u ^ (-z / α)) ν := fun u hu ↦
    (integrable_const (1 : ℝ)).mono' (hmeas u hu) (hbound u hu)
  have hcont : ContinuousOn φ (Set.Ici 1) :=
    continuousOn_of_dominated hmeas hbound (integrable_const (1 : ℝ)) <|
      Filter.Eventually.of_forall fun z u hu ↦
        (Real.continuousAt_rpow_const u (-z / α)
          (Or.inl (by linarith [Set.mem_Ici.mp hu]))).continuousWithinAt
  have h1 : φ 1 = 1 := by
    simp only [φ, Real.one_rpow, integral_const, smul_eq_mul, mul_one, measureReal_def,
      measure_univ, ENNReal.toReal_one]
  have hpos : ∀ u ≥ 1, 0 < φ u := fun u hu ↦ by
    refine (integral_pos_iff_support_of_nonneg (fun z ↦ Real.rpow_nonneg (by linarith) _)
      (hint u hu)).mpr ?_
    have hsupp : Function.support (fun z : ℝ ↦ u ^ (-z / α)) = Set.univ := by
      ext z; simp [(Real.rpow_pos_of_pos (by linarith : 0 < u) _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hanti : StrictAntiOn φ (Set.Ici 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    have hu₁_pos : 0 < u₁ := by linarith [Set.mem_Ici.mp hu₁]
    rw [← sub_pos, show φ u₁ - φ u₂ = ∫ z, (u₁ ^ (-z / α) - u₂ ^ (-z / α)) ∂ν from
      (integral_sub (hint u₁ hu₁) (hint u₂ hu₂)).symm]
    refine (integral_pos_iff_support_of_nonneg_ae ?_ ((hint u₁ hu₁).sub (hint u₂ hu₂))).mpr ?_
    · filter_upwards [hz_pos] with z hz
      exact sub_nonneg.mpr (Real.rpow_lt_rpow_of_neg hu₁_pos hlt
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) hα)).le
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun z : ℝ ↦ u₁ ^ (-z / α) - u₂ ^ (-z / α)) :=
        fun z hz ↦ sub_ne_zero.mpr (Real.rpow_lt_rpow_of_neg hu₁_pos hlt
          (div_neg_of_neg_of_pos (neg_lt_zero.mpr (Set.mem_Ioi.mp hz)) hα)).ne'
      have hμ_pos : 0 < ν (Set.Ioi (0 : ℝ)) := by
        rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top ν _), hν0,
          measure_univ, tsub_zero]; exact zero_lt_one
      exact lt_of_lt_of_le hμ_pos (measure_mono hsub)
  have hlim : Tendsto φ atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ν by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; exact hmeas u hu)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; exact hbound u hu)
      (integrable_const (1 : ℝ)) ?_
    filter_upwards [hz_pos] with z hz
    simpa only [neg_div] using tendsto_rpow_neg_atTop (div_pos hz hα)
  have hconv : ConvexOn ℝ (Set.Ici 1) φ := by
    refine ⟨convex_Ici 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    set u₃ := a * u₁ + b * u₂
    have hu₃ : u₃ ∈ Set.Ici (1 : ℝ) := convex_Ici 1 hu₁ hu₂ ha hb hab
    have hpt : ∀ᵐ z ∂ν, u₃ ^ (-z / α) ≤ a * u₁ ^ (-z / α) + b * u₂ ^ (-z / α) := by
      filter_upwards [hz_pos] with z hz
      have h := (convexOn_rpow_neg_Ici_one (div_pos hz hα)).2 hu₁ hu₂ ha hb hab
      simpa only [smul_eq_mul, neg_div] using h
    calc φ (a • u₁ + b • u₂)
        = ∫ z, u₃ ^ (-z / α) ∂ν := by simp only [φ, smul_eq_mul, u₃]
      _ ≤ ∫ z, (a * u₁ ^ (-z / α) + b * u₂ ^ (-z / α)) ∂ν :=
        integral_mono_ae (hint u₃ hu₃)
          (((hint u₁ hu₁).const_mul a).add ((hint u₂ hu₂).const_mul b)) hpt
      _ = a • φ u₁ + b • φ u₂ := by
        rw [integral_add ((hint u₁ hu₁).const_mul a) ((hint u₂ hu₂).const_mul b),
          integral_const_mul, integral_const_mul]
        simp only [φ, smul_eq_mul]
  exact isStrictBivariateSurvival_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂ hcont h1 hpos hanti hlim hconv

/-- For any probability measure `ν` supported on `(0, ∞)`, `mixedSurvival ν α γ α₁ α₂` satisfies
the generalized weak Marshall–Olkin equation (`SatisfiesGenWeakMO`). -/
theorem satisfiesGenWeakMO_mixedSurvival (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    ∃ d, SatisfiesGenWeakMO (mixedSurvival ν α γ α₁ α₂) d := by
  have hF := isStrictBivariateSurvival_mixedSurvival ν hν0 hα hγ hα₁ hα₂ hα₁₂
  rw [mixedSurvival_eq_comp_mulinacciBase ν hα₁ hα₂ hα₁₂] at hF ⊢
  exact satisfiesGenWeakMO_of_comp_mulinacciBase (φ := fun u ↦ ∫ z, u ^ (-z / α) ∂ν)
    hγ hα₁ hα₂ hα₁₂ hF

/-! ### 3. Example 3.1 (`\label{ex_mix}`, Items 1–4, lines 355–377) -/

/-! #### Item 1: Gamma mixing distribution `(a, 1)` (`a > 0`) -/

/-- MGF `M_Z(u) = (1 - u)^{-a}` of a Gamma`(a, 1)` variable (Example 3.1, item 1). -/
def gammaMixMgf (a u : ℝ) : ℝ := (1 - u) ^ (-a)

/-- Generator `h(z) = (1 - (\gamma / \alpha) \ln z)^{-a}` for Gamma`(a, 1)` mixing (item 1). -/
def gammaMixGen (a α γ z : ℝ) : ℝ := (1 - (γ / α) * Real.log z) ^ (-a)

/-- Time distortion `d_t(z)` for Gamma`(a, 1)` mixing (item 1, line 357). -/
def gammaMixDistortion (a α γ t z : ℝ) : ℝ :=
  (((γ / α) * t + z ^ (-1 / a)) / (1 + (γ / α) * t)) ^ (-a)

/-- Joint survival `\bar F(x, y) = M_Z(\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y))`
for Gamma`(a, 1)` mixing (item 1). -/
def gammaMixSurvival (a α γ α₁ α₂ x y : ℝ) : ℝ :=
  gammaMixMgf a (Real.log (mulinacciWeakLmp α γ α₁ α₂ x y))

/-- Closed-form residual survival `\bar F_t(x, y)` for Gamma`(a, 1)` mixing (line 358). -/
def gammaMixResidualSurvival (a α γ α₁ α₂ t x y : ℝ) : ℝ :=
  (1 + (1 / (α + γ * t)) * Real.log (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
    (1 - α₁ - α₂) * Real.exp (γ * max x y))) ^ (-a)

/-- Closed-form expression for `gammaMixSurvival` and equivalence with `gammaMixGen` (item 1). -/
theorem gammaMixSurvival_eq_closed {a α γ α₁ α₂ x y : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    gammaMixSurvival a α γ α₁ α₂ x y =
      gammaMixGen a α γ (mulinacciWeakLmp γ γ α₁ α₂ x y) ∧
    gammaMixSurvival a α γ α₁ α₂ x y =
      (1 + (1 / α) * Real.log (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y))) ^ (-a) := by
  have hb := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y
  refine ⟨?_, ?_⟩
  · rw [gammaMixSurvival, gammaMixMgf, gammaMixGen,
      log_mulinacciWeakLmp_eq hα.ne' hγ.ne' hα₁ hα₂ hα₁₂]
  · rw [gammaMixSurvival, gammaMixMgf, mulinacciWeakLmp_def, ← mulinacciBase_def, Real.log_rpow hb]
    congr 1; ring

/-- Example 3.1, item 1 (line 358): `weakBivariateResidualSurvival` of `gammaMixSurvival`
equals `gammaMixDistortion` applied to `gammaMixSurvival` and `gammaMixResidualSurvival`. -/
theorem gammaMix_residual_eq {a α γ α₁ α₂ t x y : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival (gammaMixSurvival a α γ α₁ α₂) t x y =
      gammaMixDistortion a α γ t (gammaMixSurvival a α γ α₁ α₂ x y) ∧
    weakBivariateResidualSurvival (gammaMixSurvival a α γ α₁ α₂) t x y =
      gammaMixResidualSurvival a α γ α₁ α₂ t x y := by
  have hclosed := (gammaMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂ (x := x) (y := y)).2
  have hL_nn : 0 ≤ Real.log (mulinacciBase γ α₁ α₂ x y) :=
    Real.log_nonneg (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy)
  have hBxy_pos : 0 < 1 + (1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y) := by
    have := mul_nonneg (one_div_nonneg.mpr hα.le) hL_nn; linarith
  have hBt_pos : 0 < 1 + (γ / α) * t := by
    have := mul_nonneg (div_nonneg hγ.le hα.le) ht; linarith
  have hαγt_pos : 0 < α + γ * t := by
    have := mul_nonneg hγ.le ht; linarith
  have hres : weakBivariateResidualSurvival (gammaMixSurvival a α γ α₁ α₂) t x y =
      gammaMixResidualSurvival a α γ α₁ α₂ t x y := by
    rw [weakBivariateResidualSurvival_def,
      (gammaMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂ (x := x + t) (y := y + t)).2,
      (gammaMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂ (x := t) (y := t)).2]
    dsimp only [gammaMixResidualSurvival]
    rw [← mulinacciBase_def, ← mulinacciBase_def, ← mulinacciBase_def,
      log_mulinacciBase_add_diag hα₁ hα₂ hα₁₂, log_mulinacciBase_diag,
      show 1 + (1 / α) * (Real.log (mulinacciBase γ α₁ α₂ x y) + γ * t) =
        (1 + (γ / α) * t) * (1 + (1 / (α + γ * t)) * Real.log (mulinacciBase γ α₁ α₂ x y)) by
          field_simp [hα.ne', hαγt_pos.ne']; ring,
      show 1 + (1 / α) * (γ * t) = 1 + (γ / α) * t by ring,
      Real.mul_rpow hBt_pos.le (by
        have := mul_nonneg (one_div_nonneg.mpr hαγt_pos.le) hL_nn; linarith),
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hBt_pos _).ne']
  refine ⟨?_, hres⟩
  rw [hres, hclosed]
  dsimp only [gammaMixDistortion, gammaMixResidualSurvival]
  rw [← mulinacciBase_def, ← Real.rpow_mul hBxy_pos.le,
    show (-a) * (-1 / a) = 1 by field_simp [ha.ne'], Real.rpow_one]
  congr 1; field_simp [hα.ne', hBt_pos.ne', hαγt_pos.ne']; ring

private lemma gammaMixSurvival_eq_comp_mulinacciBase {a α γ α₁ α₂ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    gammaMixSurvival a α γ α₁ α₂ =
      fun x y ↦ (1 + (1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y)) ^ (-a) := by
  ext x y
  rw [(gammaMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂).2, ← mulinacciBase_def]

/-- `gammaMixSurvival a α γ α₁ α₂` is a strict bivariate survival function for `a, α, γ > 0`
and `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1`. -/
theorem isStrictBivariateSurvival_gammaMixSurvival {a α γ α₁ α₂ : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (gammaMixSurvival a α γ α₁ α₂) := by
  rw [gammaMixSurvival_eq_comp_mulinacciBase hα hγ hα₁ hα₂ hα₁₂]
  let g : ℝ → ℝ := fun u ↦ 1 + (1 / α) * Real.log u
  let φ : ℝ → ℝ := fun u ↦ g u ^ (-a)
  have hg_ge : ∀ u ∈ Set.Ici (1 : ℝ), 1 ≤ g u := fun u hu ↦ by
    have := mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (Set.mem_Ici.mp hu))
    dsimp only [g]; linarith
  have hg_mono : StrictMonoOn g (Set.Ici 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    dsimp only [g]
    linarith [mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith [Set.mem_Ici.mp hu₁]) hlt)
      (one_div_pos.mpr hα)]
  have hcont : ContinuousOn φ (Set.Ici 1) := fun u hu ↦ by
    have hg_cont : ContinuousAt g u :=
      continuousAt_const.add (continuousAt_const.mul
        (Real.continuousAt_log (by linarith [Set.mem_Ici.mp hu])))
    exact (hg_cont.rpow_const (Or.inl (by linarith [hg_ge u hu]))).continuousWithinAt
  have hconv : ConvexOn ℝ (Set.Ici 1) φ := by
    refine convexOn_Ici_one_of_neg_deriv_antitone
      (dφ := fun u ↦ -(a / α) * (g u ^ (-a - 1) * u⁻¹)) hcont (fun u hu ↦ ?_) ?_
    · have hdg : HasDerivAt g ((1 / α) * u⁻¹) u :=
        ((Real.hasDerivAt_log (by linarith [Set.mem_Ioi.mp hu])).const_mul (1 / α)).const_add 1
      convert hdg.rpow_const (p := -a) (Or.inl (by linarith [hg_ge u (Set.mem_Ioi.mp hu).le]))
        using 1; ring
    · have h1' := antitoneOn_rpow_of_mono (p := -a - 1)
        (fun u hu ↦ by linarith [hg_ge u (Set.mem_Ioi.mp hu).le])
        (hg_mono.monotoneOn.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).le) (by linarith)
      have h2' : AntitoneOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi 1) :=
        fun u₁ hu₁ _ _ hle ↦ inv_anti₀ (by linarith [Set.mem_Ioi.mp hu₁]) hle
      have hprod := antitoneOn_mul_of_nonneg h1' h2'
        (fun u hu ↦ Real.rpow_nonneg (by linarith [hg_ge u (Set.mem_Ioi.mp hu).le]) _)
        (fun u hu ↦ inv_nonneg.mpr (by linarith [Set.mem_Ioi.mp hu]))
      simpa only [neg_mul, neg_neg] using antitoneOn_const_mul hprod (div_pos ha hα).le
  exact isStrictBivariateSurvival_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂ hcont (by simp [φ, g])
    (fun u hu ↦ Real.rpow_pos_of_pos (by linarith [hg_ge u hu]) _)
    (fun u₁ hu₁ u₂ hu₂ hlt ↦ Real.rpow_lt_rpow_of_neg (by linarith [hg_ge u₁ hu₁])
      (hg_mono hu₁ hu₂ hlt) (neg_lt_zero.mpr ha))
    ((tendsto_rpow_neg_atTop ha).comp (tendsto_const_nhds.add_atTop
      (Tendsto.const_mul_atTop (one_div_pos.mpr hα) Real.tendsto_log_atTop))) hconv

/-- `gammaMixSurvival a α γ α₁ α₂` satisfies `SatisfiesGenWeakMO`. -/
theorem satisfiesGenWeakMO_gammaMixSurvival {a α γ α₁ α₂ : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    ∃ d, SatisfiesGenWeakMO (gammaMixSurvival a α γ α₁ α₂) d := by
  have hF := isStrictBivariateSurvival_gammaMixSurvival ha hα hγ hα₁ hα₂ hα₁₂
  rw [gammaMixSurvival_eq_comp_mulinacciBase hα hγ hα₁ hα₂ hα₁₂] at hF ⊢
  exact satisfiesGenWeakMO_of_comp_mulinacciBase
    (φ := fun u ↦ (1 + (1 / α) * Real.log u) ^ (-a)) hγ hα₁ hα₂ hα₁₂ hF

/-- The Gamma measure `gammaMeasure a r` assigns zero mass to `(-∞, 0]`. -/
theorem gammaMeasure_Iic_zero (a r : ℝ) : gammaMeasure a r (Set.Iic 0) = 0 := by
  have hae := ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure a r)
  simpa only [not_lt, ← Set.Iic_def] using hae

/-- For `Z ~ Gamma(a, 1)` (`a > 0`), `mixedSurvival (gammaMeasure a 1)` coincides with
`gammaMixSurvival` on `[0, ∞)²` (Example 3.1, item 1). -/
theorem mixedSurvival_gammaMeasure_eq_gammaMixSurvival {a α γ α₁ α₂ x y : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hγ : 0 ≤ γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mixedSurvival (gammaMeasure a 1) α γ α₁ α₂ x y = gammaMixSurvival a α γ α₁ α₂ x y := by
  have hlog_lt : Real.log (mulinacciWeakLmp α γ α₁ α₂ x y) < 1 := lt_of_le_of_lt
    (Real.log_nonpos (mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y).le
      (mulinacciWeakLmp_le_one hα hγ hα₁ hα₂ hα₁₂ hx hy)) zero_lt_one
  rw [mixedSurvival_eq_mgf (gammaMeasure a 1) hα₁ hα₂ hα₁₂ x y,
    TauCeti.Probability.mgf_id_gammaMeasure ha one_pos hlog_lt, div_one,
    gammaMixSurvival, gammaMixMgf]

/-- On `(-∞, 0]`, `z ↦ 1 - z ^ (-1 / a)` is a left inverse of the Gamma`(a, 1)` moment
generating function `mgf id (gammaMeasure a 1)`. -/
theorem gammaMeasure_mgf_left_inv {a u : ℝ} (ha : 0 < a) (hu : u ≤ 0) :
    1 - (mgf id (gammaMeasure a 1) u) ^ (-1 / a) = u := by
  rw [TauCeti.Probability.mgf_id_gammaMeasure ha one_pos (lt_of_le_of_lt hu zero_lt_one),
    div_one, ← Real.rpow_mul (by linarith),
    show (-a) * (-1 / a) = 1 by field_simp [ha.ne'], Real.rpow_one, sub_sub_cancel]

/-- Concrete non-vacuity witness instantiating `isStrictBivariateSurvival_mixedSurvival`,
`satisfiesGenWeakMO_mixedSurvival`, and `weakBivariateResidualSurvival_mixedSurvival_eq_distortion`
on `ν = gammaMeasure 1 1` with `α = 1`, `γ = 1`, `α₁ = 1 / 3`, `α₂ = 1 / 3`, and
`mgfInv z = 1 - z ^ (-1 / 1)`. -/
theorem mixedSurvival_gammaMeasure_witness :
    IsProbabilityMeasure (gammaMeasure 1 1) ∧
    gammaMeasure 1 1 (Set.Iic 0) = 0 ∧
    (∀ ⦃u : ℝ⦄, u ≤ 0 → 1 - (mgf id (gammaMeasure 1 1) u) ^ (-1 / (1 : ℝ)) = u) ∧
    IsStrictBivariateSurvival (mixedSurvival (gammaMeasure 1 1) 1 1 (1 / 3) (1 / 3)) ∧
    (∃ d, SatisfiesGenWeakMO (mixedSurvival (gammaMeasure 1 1) 1 1 (1 / 3) (1 / 3)) d) ∧
    (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → ∀ t : ℝ,
      weakBivariateResidualSurvival (mixedSurvival (gammaMeasure 1 1) 1 1 (1 / 3) (1 / 3)) t x y =
        mgf id (gammaMeasure 1 1)
          ((1 - mixedSurvival (gammaMeasure 1 1) 1 1 (1 / 3) (1 / 3) x y ^ (-1 / (1 : ℝ))) -
            (1 / 1) * t) /
          mgf id (gammaMeasure 1 1) (-(1 / 1) * t)) := by
  have hprob : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hν0 : gammaMeasure 1 1 (Set.Iic 0) = 0 := gammaMeasure_Iic_zero 1 1
  have hinv : ∀ ⦃u : ℝ⦄, u ≤ 0 →
      1 - (mgf id (gammaMeasure 1 1) u) ^ (-1 / (1 : ℝ)) = u :=
    fun u hu ↦ gammaMeasure_mgf_left_inv one_pos hu
  refine ⟨hprob, hν0, hinv,
    isStrictBivariateSurvival_mixedSurvival (gammaMeasure 1 1) hν0
      one_pos one_pos (by norm_num) (by norm_num) (by norm_num),
    satisfiesGenWeakMO_mixedSurvival (gammaMeasure 1 1) hν0
      one_pos one_pos (by norm_num) (by norm_num) (by norm_num),
    fun x y hx hy t ↦
      weakBivariateResidualSurvival_mixedSurvival_eq_distortion (gammaMeasure 1 1)
        one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)
        (mgfInv := fun z ↦ 1 - z ^ (-1 / (1 : ℝ))) hinv hx hy t⟩

/-! #### Item 2: Positive Stable mixing distribution (`a ∈ (0, 1]`) -/

/-- MGF `M_Z(u) = \exp(-|u|^a)` of a positive `a`-stable variable (Example 3.1, item 2). -/
def stableMixMgf (a u : ℝ) : ℝ := Real.exp (-|u| ^ a)

/-- Generator `h(z) = \exp(-((\gamma / \alpha) \ln(1 / z))^a)` for Stable`(a)` mixing (item 2). -/
def stableMixGen (a α γ z : ℝ) : ℝ := Real.exp (-((γ / α) * Real.log (1 / z)) ^ a)

/-- Time distortion `d_t(z)` for Stable`(a)` mixing (item 2, line 360). -/
def stableMixDistortion (a α γ t z : ℝ) : ℝ :=
  Real.exp (-((γ / α) * t + (-Real.log z) ^ (1 / a)) ^ a) / Real.exp (-((γ / α) * t) ^ a)

/-- Joint survival `\bar F(x, y) = M_Z(\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y))`
for Stable`(a)` mixing (item 2). -/
def stableMixSurvival (a α γ α₁ α₂ x y : ℝ) : ℝ :=
  stableMixMgf a (Real.log (mulinacciWeakLmp α γ α₁ α₂ x y))

/-- Closed-form residual survival `\bar F_t(x, y)` for Stable`(a)` mixing (line 361). -/
def stableMixResidualSurvival (a α γ α₁ α₂ t x y : ℝ) : ℝ :=
  Real.exp (-((γ / α) * t + (1 / α) * Real.log (α₂ * Real.exp (γ * x) +
    α₁ * Real.exp (γ * y) + (1 - α₁ - α₂) * Real.exp (γ * max x y))) ^ a +
    (γ / α) ^ a * t ^ a)

/-- Closed-form expression for `stableMixSurvival` and equivalence with `stableMixGen` (item 2). -/
theorem stableMixSurvival_eq_closed {a α γ α₁ α₂ x y : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stableMixSurvival a α γ α₁ α₂ x y =
      stableMixGen a α γ (mulinacciWeakLmp γ γ α₁ α₂ x y) ∧
    stableMixSurvival a α γ α₁ α₂ x y =
      Real.exp (-((1 / α) * Real.log (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y))) ^ a) := by
  have hb := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y
  have hL_nn : 0 ≤ Real.log (mulinacciBase γ α₁ α₂ x y) :=
    Real.log_nonneg (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy)
  have h2 : stableMixSurvival a α γ α₁ α₂ x y =
      Real.exp (-((1 / α) * Real.log (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y))) ^ a) := by
    rw [stableMixSurvival, stableMixMgf, mulinacciWeakLmp_def, ← mulinacciBase_def,
      Real.log_rpow hb,
      show (-1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y) =
        -((1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hα.le) hL_nn)]
  refine ⟨?_, h2⟩
  rw [h2, stableMixGen, mulinacciWeakLmp_def, ← mulinacciBase_def,
    show 1 / (mulinacciBase γ α₁ α₂ x y ^ (-1 / γ)) =
      (mulinacciBase γ α₁ α₂ x y ^ (-1 / γ))⁻¹ from one_div _, Real.log_inv, Real.log_rpow hb]
  congr 3; field_simp [hα.ne', hγ.ne']

/-- Example 3.1, item 2 (line 361): `weakBivariateResidualSurvival` of `stableMixSurvival`
equals `stableMixDistortion` applied to `stableMixSurvival` and `stableMixResidualSurvival`. -/
theorem stableMix_residual_eq {a α γ α₁ α₂ t x y : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival (stableMixSurvival a α γ α₁ α₂) t x y =
      stableMixDistortion a α γ t (stableMixSurvival a α γ α₁ α₂ x y) ∧
    weakBivariateResidualSurvival (stableMixSurvival a α γ α₁ α₂) t x y =
      stableMixResidualSurvival a α γ α₁ α₂ t x y := by
  have hclosed := (stableMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂ hx hy).2
  have hterm_nn : 0 ≤ (1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y) :=
    mul_nonneg (one_div_nonneg.mpr hα.le)
      (Real.log_nonneg (one_le_mulinacciBase hγ.le hα₁ hα₂ hα₁₂ hx hy))
  have hres : weakBivariateResidualSurvival (stableMixSurvival a α γ α₁ α₂) t x y =
      stableMixResidualSurvival a α γ α₁ α₂ t x y := by
    rw [weakBivariateResidualSurvival_def,
      (stableMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂
        (add_nonneg hx ht) (add_nonneg hy ht)).2,
      (stableMixSurvival_eq_closed (a := a) hα hγ hα₁ hα₂ hα₁₂ ht ht).2]
    dsimp only [stableMixResidualSurvival]
    rw [← mulinacciBase_def, ← mulinacciBase_def, ← mulinacciBase_def,
      log_mulinacciBase_add_diag hα₁ hα₂ hα₁₂, log_mulinacciBase_diag, ← Real.exp_sub,
      show (1 / α) * (Real.log (mulinacciBase γ α₁ α₂ x y) + γ * t) =
        (γ / α) * t + (1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y) by ring,
      show (1 / α) * (γ * t) = (γ / α) * t by ring,
      Real.mul_rpow (div_nonneg hγ.le hα.le) ht]
    congr 1; ring
  refine ⟨?_, hres⟩
  rw [hres, hclosed]
  dsimp only [stableMixDistortion, stableMixResidualSurvival]
  rw [← mulinacciBase_def, Real.log_exp, neg_neg, show (1 : ℝ) / a = a⁻¹ from one_div a,
    Real.rpow_rpow_inv hterm_nn ha.ne', ← Real.exp_sub,
    Real.mul_rpow (div_nonneg hγ.le hα.le) ht]
  congr 1; ring

private lemma stableMixSurvival_eq_comp_mulinacciBase {a α γ α₁ α₂ : ℝ} (hα : 0 < α)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    stableMixSurvival a α γ α₁ α₂ =
      fun x y ↦ Real.exp (-((1 / α) * |Real.log (mulinacciBase γ α₁ α₂ x y)|) ^ a) := by
  ext x y
  rw [stableMixSurvival, stableMixMgf, mulinacciWeakLmp_def, ← mulinacciBase_def,
    Real.log_rpow (mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y),
    show (-1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y) =
      -((1 / α) * Real.log (mulinacciBase γ α₁ α₂ x y)) by ring,
    abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hα)]

/-- `stableMixSurvival a α γ α₁ α₂` is a strict bivariate survival function for `a ∈ (0, 1]`,
`α, γ > 0`, and `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1`. -/
theorem isStrictBivariateSurvival_stableMixSurvival {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (stableMixSurvival a α γ α₁ α₂) := by
  rw [stableMixSurvival_eq_comp_mulinacciBase hα hα₁ hα₂ hα₁₂]
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-((1 / α) * |Real.log u|) ^ a)
  let g : ℝ → ℝ := fun u ↦ (1 / α) * Real.log u
  have hφ_eq : ∀ u ∈ Set.Ici (1 : ℝ), φ u = Real.exp (-(g u ^ a)) := fun u hu ↦ by
    simp only [φ, g, abs_of_nonneg (Real.log_nonneg (Set.mem_Ici.mp hu))]
  have hg_pos : ∀ u ∈ Set.Ioi (1 : ℝ), 0 < g u := fun u hu ↦
    mul_pos (one_div_pos.mpr hα) (Real.log_pos (Set.mem_Ioi.mp hu))
  have hg_mono : StrictMonoOn g (Set.Ici 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith [Set.mem_Ici.mp hu₁]) hlt)
      (one_div_pos.mpr hα)
  have hcont : ContinuousOn φ (Set.Ici 1) := fun u hu ↦
    (Real.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul (continuous_abs.continuousAt.comp
        (Real.continuousAt_log (by linarith [Set.mem_Ici.mp hu])))).rpow_const
        (Or.inr ha0.le)).neg)).continuousWithinAt
  have hanti : StrictAntiOn φ (Set.Ici 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    rw [hφ_eq u₁ hu₁, hφ_eq u₂ hu₂]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow
      (mul_nonneg (one_div_nonneg.mpr hα.le) (Real.log_nonneg (Set.mem_Ici.mp hu₁)))
      (hg_mono hu₁ hu₂ hlt) ha0))
  have hlim : Tendsto φ atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop ha0).comp
      (Tendsto.const_mul_atTop (one_div_pos.mpr hα) Real.tendsto_log_atTop)))).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; exact (hφ_eq u hu).symm)
  have hconv : ConvexOn ℝ (Set.Ici 1) φ := by
    refine convexOn_Ici_one_of_neg_deriv_antitone
      (dφ := fun u ↦ -(a / α) * (φ u * (g u ^ (a - 1) * u⁻¹))) hcont (fun u hu ↦ ?_) ?_
    · have hdg : HasDerivAt g ((1 / α) * u⁻¹) u :=
        (Real.hasDerivAt_log (by linarith [Set.mem_Ioi.mp hu])).const_mul (1 / α)
      have hpow : HasDerivAt (fun v ↦ g v ^ a) (a * g u ^ (a - 1) * ((1 / α) * u⁻¹)) u := by
        convert hdg.rpow_const (p := a) (Or.inl (hg_pos u hu).ne') using 1; ring
      have hev : φ =ᶠ[𝓝 u] fun v ↦ Real.exp (-(g v ^ a)) := by
        filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hu)] with v hv; exact hφ_eq v hv.le
      convert hpow.neg.exp.congr_of_eventuallyEq hev using 1
      rw [hφ_eq u (Set.mem_Ioi.mp hu).le]; simp only [Pi.neg_apply]; ring
    · have h1' : AntitoneOn φ (Set.Ioi 1) :=
        hanti.antitoneOn.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).le
      have h2' := antitoneOn_rpow_of_mono (p := a - 1) hg_pos
        (hg_mono.monotoneOn.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).le) (by linarith)
      have h3' : AntitoneOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi 1) :=
        fun u₁ hu₁ _ _ hle ↦ inv_anti₀ (by linarith [Set.mem_Ioi.mp hu₁]) hle
      have h23 := antitoneOn_mul_of_nonneg h2' h3'
        (fun u hu ↦ Real.rpow_nonneg (hg_pos u hu).le _)
        (fun u hu ↦ inv_nonneg.mpr (by linarith [Set.mem_Ioi.mp hu]))
      have h123 := antitoneOn_mul_of_nonneg h1' h23 (fun _ _ ↦ (Real.exp_pos _).le)
        (fun u hu ↦ mul_nonneg (Real.rpow_nonneg (hg_pos u hu).le _)
          (inv_nonneg.mpr (by linarith [Set.mem_Ioi.mp hu])))
      simpa only [neg_mul, neg_neg] using antitoneOn_const_mul h123 (div_pos ha0 hα).le
  exact isStrictBivariateSurvival_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂ hcont
    (by simp [φ, Real.zero_rpow ha0.ne']) (fun _ _ ↦ Real.exp_pos _) hanti hlim hconv

/-- `stableMixSurvival a α γ α₁ α₂` satisfies `SatisfiesGenWeakMO`. -/
theorem satisfiesGenWeakMO_stableMixSurvival {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    ∃ d, SatisfiesGenWeakMO (stableMixSurvival a α γ α₁ α₂) d := by
  have hF := isStrictBivariateSurvival_stableMixSurvival ha0 ha1 hα hγ hα₁ hα₂ hα₁₂
  rw [stableMixSurvival_eq_comp_mulinacciBase hα hα₁ hα₂ hα₁₂] at hF ⊢
  exact satisfiesGenWeakMO_of_comp_mulinacciBase
    (φ := fun u ↦ Real.exp (-((1 / α) * |Real.log u|) ^ a)) hγ hα₁ hα₂ hα₁₂ hF

/-! #### Item 3: Sibuya mixing distribution (`a ∈ (0, 1]`) -/

/-- MGF `M_Z(u) = 1 - (1 - e^u)^a` of a Sibuya`(a)` variable (Example 3.1, item 3). -/
def sibuyaMixMgf (a u : ℝ) : ℝ := 1 - (1 - Real.exp u) ^ a

/-- Generator `h(z) = 1 - (1 - z^{\gamma / \alpha})^a` for Sibuya`(a)` mixing (item 3). -/
def sibuyaMixGen (a α γ z : ℝ) : ℝ := 1 - (1 - z ^ (γ / α)) ^ a

/-- Time distortion `d_t(z)` for Sibuya`(a)` mixing (item 3, line 366). -/
def sibuyaMixDistortion (a α γ t z : ℝ) : ℝ :=
  (1 - (1 - Real.exp (-(γ / α) * t) + Real.exp (-(γ / α) * t) * (1 - z) ^ (1 / a)) ^ a) /
    (1 - (1 - Real.exp (-(γ / α) * t)) ^ a)

/-- Joint survival `\bar F(x, y) = M_Z(\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y))`
for Sibuya`(a)` mixing (item 3). -/
def sibuyaMixSurvival (a α γ α₁ α₂ x y : ℝ) : ℝ :=
  sibuyaMixMgf a (Real.log (mulinacciWeakLmp α γ α₁ α₂ x y))

/-- Closed-form residual survival `\bar F_t(x, y)` for Sibuya`(a)` mixing (line 367). -/
def sibuyaMixResidualSurvival (a α γ α₁ α₂ t x y : ℝ) : ℝ :=
  (1 - (1 - Real.exp (-(γ / α) * t) * (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
    (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)) ^ a) /
    (1 - (1 - Real.exp (-(γ / α) * t)) ^ a)

/-- Closed-form expression for `sibuyaMixSurvival` and equivalence with `sibuyaMixGen` (item 3). -/
theorem sibuyaMixSurvival_eq_closed {a α γ α₁ α₂ x y : ℝ} (hγ : γ ≠ 0)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    sibuyaMixSurvival a α γ α₁ α₂ x y =
      sibuyaMixGen a α γ (mulinacciWeakLmp γ γ α₁ α₂ x y) ∧
    sibuyaMixSurvival a α γ α₁ α₂ x y =
      1 - (1 - (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)) ^ a := by
  have hb := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y
  have hpos := mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y
  have h2 : sibuyaMixSurvival a α γ α₁ α₂ x y =
      1 - (1 - (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)) ^ a := by
    rw [sibuyaMixSurvival, sibuyaMixMgf, Real.exp_log hpos, mulinacciWeakLmp_def]
  refine ⟨?_, h2⟩
  rw [h2, sibuyaMixGen, mulinacciWeakLmp_def, ← mulinacciBase_def, ← Real.rpow_mul hb.le]
  congr 3; field_simp [hγ]

/-- Example 3.1, item 3 (line 367): `weakBivariateResidualSurvival` of `sibuyaMixSurvival`
equals `sibuyaMixDistortion` applied to `sibuyaMixSurvival` and `sibuyaMixResidualSurvival`. -/
theorem sibuyaMix_residual_eq {a α γ α₁ α₂ t x y : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival (sibuyaMixSurvival a α γ α₁ α₂) t x y =
      sibuyaMixDistortion a α γ t (sibuyaMixSurvival a α γ α₁ α₂ x y) ∧
    weakBivariateResidualSurvival (sibuyaMixSurvival a α γ α₁ α₂) t x y =
      sibuyaMixResidualSurvival a α γ α₁ α₂ t x y := by
  have hclosed :=
    (sibuyaMixSurvival_eq_closed (a := a) (α := α) hγ.ne' hα₁ hα₂ hα₁₂ (x := x) (y := y)).2
  have hg_le := mulinacciWeakLmp_le_one hα hγ.le hα₁ hα₂ hα₁₂ hx hy
  have hres : weakBivariateResidualSurvival (sibuyaMixSurvival a α γ α₁ α₂) t x y =
      sibuyaMixResidualSurvival a α γ α₁ α₂ t x y := by
    rw [weakBivariateResidualSurvival_def,
      (sibuyaMixSurvival_eq_closed (a := a) (α := α) hγ.ne' hα₁ hα₂ hα₁₂
        (x := x + t) (y := y + t)).2,
      (sibuyaMixSurvival_eq_closed (a := a) (α := α) hγ.ne' hα₁ hα₂ hα₁₂ (x := t) (y := t)).2]
    dsimp only [sibuyaMixResidualSurvival]
    rw [← mulinacciWeakLmp_def, ← mulinacciWeakLmp_def, ← mulinacciWeakLmp_def,
      mulinacciWeakLmp_add_diag hα₁ hα₂ hα₁₂, mulinacciWeakLmp_diag,
      show -(γ * t / α) = -(γ / α) * t by ring, mul_comm (mulinacciWeakLmp α γ α₁ α₂ x y)]
  refine ⟨?_, hres⟩
  rw [hres, hclosed]
  dsimp only [sibuyaMixDistortion, sibuyaMixResidualSurvival]
  rw [← mulinacciWeakLmp_def, sub_sub_cancel, one_div,
    Real.rpow_rpow_inv (sub_nonneg.mpr hg_le) ha.ne']
  congr 3; ring

private lemma sibuyaMixSurvival_eq_comp_mulinacciBase {a α γ α₁ α₂ : ℝ} (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    sibuyaMixSurvival a α γ α₁ α₂ =
      fun x y ↦ 1 - (1 - mulinacciBase γ α₁ α₂ x y ^ (-1 / α)) ^ a := by
  ext x y
  rw [(sibuyaMixSurvival_eq_closed (a := a) (α := α) hγ.ne' hα₁ hα₂ hα₁₂).2, ← mulinacciBase_def]

/-- `sibuyaMixSurvival a α γ α₁ α₂` is a strict bivariate survival function for `a ∈ (0, 1]`,
`α, γ > 0`, and `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1`. -/
theorem isStrictBivariateSurvival_sibuyaMixSurvival {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (sibuyaMixSurvival a α γ α₁ α₂) := by
  rw [sibuyaMixSurvival_eq_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂]
  let g : ℝ → ℝ := fun u ↦ 1 - u ^ (-1 / α)
  let φ : ℝ → ℝ := fun u ↦ 1 - g u ^ a
  have hneg_inv : -1 / α < 0 := div_neg_of_neg_of_pos (by norm_num) hα
  have hg_nn : ∀ u ∈ Set.Ici (1 : ℝ), 0 ≤ g u := fun u hu ↦
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hu hneg_inv.le)
  have hg_pos : ∀ u ∈ Set.Ioi (1 : ℝ), 0 < g u := fun u hu ↦ by
    have hlt := Real.rpow_lt_rpow_of_neg zero_lt_one (Set.mem_Ioi.mp hu) hneg_inv
    rw [Real.one_rpow] at hlt; dsimp only [g]; linarith
  have hg_mono : StrictMonoOn g (Set.Ici 1) := fun u₁ hu₁ _ _ hlt ↦ by
    dsimp only [g]
    linarith [Real.rpow_lt_rpow_of_neg (by linarith [Set.mem_Ici.mp hu₁]) hlt hneg_inv]
  have hcont : ContinuousOn φ (Set.Ici 1) := fun u hu ↦
    (continuousAt_const.sub ((continuousAt_const.sub (Real.continuousAt_rpow_const u (-1 / α)
      (Or.inl (by linarith [Set.mem_Ici.mp hu])))).rpow_const
      (Or.inr ha0.le))).continuousWithinAt
  have hlim : Tendsto φ atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (-1 / α)) atTop (𝓝 0) := by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hα)
    have hg_lim : Tendsto g atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have hga : Tendsto (fun u ↦ g u ^ a) atTop (𝓝 1) := by
      simpa only [Real.one_rpow, Function.comp_def] using
        (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp hg_lim
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hga
  have hconv : ConvexOn ℝ (Set.Ici 1) φ := by
    refine convexOn_Ici_one_of_neg_deriv_antitone
      (dφ := fun u ↦ -(a / α) * (g u ^ (a - 1) * u ^ (-1 / α - 1))) hcont (fun u hu ↦ ?_) ?_
    · have hr := hasDerivAt_rpow_const_id (u := u) (p := -1 / α) (by linarith [Set.mem_Ioi.mp hu])
      have hdg : HasDerivAt g ((1 / α) * u ^ (-1 / α - 1)) u := by
        simpa only [g, sub_eq_add_neg, neg_mul, neg_div, neg_neg, Pi.neg_apply] using
          hr.neg.const_add 1
      have hga := hdg.rpow_const (p := a) (Or.inl (hg_pos u hu).ne')
      have hdφ : HasDerivAt φ (-((1 / α) * u ^ (-1 / α - 1) * a * g u ^ (a - 1))) u := by
        simpa only [φ, sub_eq_add_neg, Pi.neg_apply] using hga.neg.const_add 1
      convert hdφ using 1; ring
    · have h1' := antitoneOn_rpow_of_mono (p := a - 1) hg_pos
        (hg_mono.monotoneOn.mono fun _ hu ↦ (Set.mem_Ioi.mp hu).le) (by linarith)
      have h2' := antitoneOn_rpow_Ioi_one (p := -1 / α - 1) (by linarith)
      have hprod := antitoneOn_mul_of_nonneg h1' h2'
        (fun u hu ↦ Real.rpow_nonneg (hg_pos u hu).le _)
        (fun u hu ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
      simpa only [neg_mul, neg_neg] using antitoneOn_const_mul hprod (div_pos ha0 hα).le
  exact isStrictBivariateSurvival_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂ hcont
    (by simp [φ, g, Real.zero_rpow ha0.ne'])
    (fun u hu ↦ by
      have hlt : g u ^ a < 1 ^ a := Real.rpow_lt_rpow (hg_nn u hu)
        (by dsimp only [g]; linarith [Real.rpow_pos_of_pos (by linarith : 0 < u) (-1 / α)]) ha0
      rw [Real.one_rpow] at hlt; dsimp only [φ]; linarith)
    (fun u₁ hu₁ u₂ hu₂ hlt ↦ by
      dsimp only [φ]; linarith [Real.rpow_lt_rpow (hg_nn u₁ hu₁) (hg_mono hu₁ hu₂ hlt) ha0])
    hlim hconv

/-- `sibuyaMixSurvival a α γ α₁ α₂` satisfies `SatisfiesGenWeakMO`. -/
theorem satisfiesGenWeakMO_sibuyaMixSurvival {a α γ α₁ α₂ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    ∃ d, SatisfiesGenWeakMO (sibuyaMixSurvival a α γ α₁ α₂) d := by
  have hF := isStrictBivariateSurvival_sibuyaMixSurvival ha0 ha1 hα hγ hα₁ hα₂ hα₁₂
  rw [sibuyaMixSurvival_eq_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂] at hF ⊢
  exact satisfiesGenWeakMO_of_comp_mulinacciBase
    (φ := fun u ↦ 1 - (1 - u ^ (-1 / α)) ^ a) hγ hα₁ hα₂ hα₁₂ hF

/-! #### Item 4: Logarithmic series mixing distribution (`a > 0`, `θ = e^{-a} - 1 ∈ (-1, 0)`) -/

/-- MGF `M_Z(u) = \ln(1 + \theta e^u) / \ln(\theta + 1)` of a logarithmic series variable with
`\theta = e^{-a} - 1 \in (-1, 0)` (Example 3.1, item 4, line 372). -/
def logSeriesMixMgf (θ u : ℝ) : ℝ := Real.log (1 + θ * Real.exp u) / Real.log (θ + 1)

/-- Equivalence of the `a > 0` MGF formula `-(1 / a) \ln(1 + (e^{-a} - 1) e^u)` with
`logSeriesMixMgf (e^{-a} - 1) u` (Example 3.1, item 4, line 371). -/
theorem logSeriesMixMgf_eq_of_exp {a : ℝ} (ha : 0 < a) (u : ℝ) :
    logSeriesMixMgf (Real.exp (-a) - 1) u =
      -(1 / a) * Real.log (1 + (Real.exp (-a) - 1) * Real.exp u) := by
  rw [logSeriesMixMgf, sub_add_cancel, Real.log_exp]; field_simp [ha.ne']

/-- Generator `h(z) = \ln(1 + \theta z^{\gamma / \alpha}) / \ln(\theta + 1)` for logarithmic series
mixing (item 4, line 372). -/
def logSeriesMixGen (θ α γ z : ℝ) : ℝ := Real.log (1 + θ * z ^ (γ / α)) / Real.log (θ + 1)

/-- Time distortion `d_t(z)` for logarithmic series mixing (item 4, line 372). -/
def logSeriesMixDistortion (θ α γ t z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-(γ / α) * t) * ((θ + 1) ^ z - 1)) /
    Real.log (1 + θ * Real.exp (-(γ / α) * t))

/-- Joint survival `\bar F(x, y) = M_Z(\ln \bar G_{\alpha,\gamma,\alpha_1,\alpha_2}(x, y))`
for logarithmic series mixing (item 4). -/
def logSeriesMixSurvival (θ α γ α₁ α₂ x y : ℝ) : ℝ :=
  logSeriesMixMgf θ (Real.log (mulinacciWeakLmp α γ α₁ α₂ x y))

/-- Closed-form residual survival `\bar F_t(x, y)` for logarithmic series mixing (line 373). -/
def logSeriesMixResidualSurvival (θ α γ α₁ α₂ t x y : ℝ) : ℝ :=
  Real.log (1 + θ * Real.exp (-(γ / α) * t) * (α₂ * Real.exp (γ * x) +
    α₁ * Real.exp (γ * y) + (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)) /
    Real.log (1 + θ * Real.exp (-(γ / α) * t))

/-- Closed-form expression for `logSeriesMixSurvival` and equivalence with `logSeriesMixGen`
(item 4). -/
theorem logSeriesMixSurvival_eq_closed {θ α γ α₁ α₂ x y : ℝ} (hγ : γ ≠ 0)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    logSeriesMixSurvival θ α γ α₁ α₂ x y =
      logSeriesMixGen θ α γ (mulinacciWeakLmp γ γ α₁ α₂ x y) ∧
    logSeriesMixSurvival θ α γ α₁ α₂ x y =
      Real.log (1 + θ * (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)) / Real.log (θ + 1) := by
  have hb := mulinacciBase_pos γ hα₁ hα₂ hα₁₂ x y
  have hpos := mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y
  have h2 : logSeriesMixSurvival θ α γ α₁ α₂ x y =
      Real.log (1 + θ * (α₂ * Real.exp (γ * x) + α₁ * Real.exp (γ * y) +
        (1 - α₁ - α₂) * Real.exp (γ * max x y)) ^ (-1 / α)) / Real.log (θ + 1) := by
    rw [logSeriesMixSurvival, logSeriesMixMgf, Real.exp_log hpos, mulinacciWeakLmp_def]
  refine ⟨?_, h2⟩
  rw [h2, logSeriesMixGen, mulinacciWeakLmp_def, ← mulinacciBase_def, ← Real.rpow_mul hb.le]
  congr 4; field_simp [hγ]

/-- Example 3.1, item 4 (line 373): `weakBivariateResidualSurvival` of `logSeriesMixSurvival`
equals `logSeriesMixDistortion` on `logSeriesMixSurvival` and `logSeriesMixResidualSurvival`. -/
theorem logSeriesMix_residual_eq {θ α γ α₁ α₂ t x y : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weakBivariateResidualSurvival (logSeriesMixSurvival θ α γ α₁ α₂) t x y =
      logSeriesMixDistortion θ α γ t (logSeriesMixSurvival θ α γ α₁ α₂ x y) ∧
    weakBivariateResidualSurvival (logSeriesMixSurvival θ α γ α₁ α₂) t x y =
      logSeriesMixResidualSurvival θ α γ α₁ α₂ t x y := by
  have hclosed :=
    (logSeriesMixSurvival_eq_closed (θ := θ) (α := α) hγ.ne' hα₁ hα₂ hα₁₂ (x := x) (y := y)).2
  have hg_pos := mulinacciWeakLmp_pos α γ hα₁ hα₂ hα₁₂ x y
  have hg_le := mulinacciWeakLmp_le_one hα hγ.le hα₁ hα₂ hα₁₂ hx hy
  have hθp1_pos : 0 < θ + 1 := by linarith
  have hlog_θp1_ne : Real.log (θ + 1) ≠ 0 := (Real.log_neg hθp1_pos (by linarith)).ne
  have h1θg_pos : 0 < 1 + θ * mulinacciWeakLmp α γ α₁ α₂ x y := by nlinarith
  have hres : weakBivariateResidualSurvival (logSeriesMixSurvival θ α γ α₁ α₂) t x y =
      logSeriesMixResidualSurvival θ α γ α₁ α₂ t x y := by
    rw [weakBivariateResidualSurvival_def,
      (logSeriesMixSurvival_eq_closed (θ := θ) (α := α) hγ.ne' hα₁ hα₂ hα₁₂
        (x := x + t) (y := y + t)).2,
      (logSeriesMixSurvival_eq_closed (θ := θ) (α := α) hγ.ne' hα₁ hα₂ hα₁₂ (x := t) (y := t)).2,
      div_div_div_cancel_right₀ hlog_θp1_ne]
    dsimp only [logSeriesMixResidualSurvival]
    rw [← mulinacciWeakLmp_def, ← mulinacciWeakLmp_def, ← mulinacciWeakLmp_def,
      mulinacciWeakLmp_add_diag hα₁ hα₂ hα₁₂, mulinacciWeakLmp_diag,
      show -(γ * t / α) = -(γ / α) * t by ring]
    congr 2; ring
  refine ⟨?_, hres⟩
  rw [hres, hclosed]
  dsimp only [logSeriesMixDistortion, logSeriesMixResidualSurvival]
  rw [← mulinacciWeakLmp_def, Real.rpow_def_of_pos hθp1_pos, mul_div_cancel₀ _ hlog_θp1_ne,
    Real.exp_log h1θg_pos]
  congr 2; ring

private lemma logSeriesMixSurvival_eq_comp_mulinacciBase {θ α γ α₁ α₂ : ℝ} (hγ : 0 < γ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    logSeriesMixSurvival θ α γ α₁ α₂ =
      fun x y ↦ Real.log (1 + θ * mulinacciBase γ α₁ α₂ x y ^ (-1 / α)) / Real.log (θ + 1) := by
  ext x y
  rw [(logSeriesMixSurvival_eq_closed (θ := θ) (α := α) hγ.ne' hα₁ hα₂ hα₁₂).2,
    ← mulinacciBase_def]

/-- `logSeriesMixSurvival θ α γ α₁ α₂` is a strict bivariate survival function for `θ ∈ (-1, 0)`,
`α, γ > 0`, and `α₁, α₂ > 0` with `α₁ + α₂ ≤ 1`. -/
theorem isStrictBivariateSurvival_logSeriesMixSurvival {θ α γ α₁ α₂ : ℝ} (hθ0 : -1 < θ)
    (hθ1 : θ < 0) (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα₁₂ : α₁ + α₂ ≤ 1) :
    IsStrictBivariateSurvival (logSeriesMixSurvival θ α γ α₁ α₂) := by
  rw [logSeriesMixSurvival_eq_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂]
  let g : ℝ → ℝ := fun u ↦ 1 + θ * u ^ (-1 / α)
  let φ : ℝ → ℝ := fun u ↦ Real.log (g u) / Real.log (θ + 1)
  have hneg_inv : -1 / α < 0 := div_neg_of_neg_of_pos (by norm_num) hα
  have hlog_neg : Real.log (θ + 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hg_pos : ∀ u ∈ Set.Ici (1 : ℝ), 0 < g u := fun u hu ↦ by
    have := Real.rpow_le_one_of_one_le_of_nonpos hu hneg_inv.le
    dsimp only [g]; nlinarith
  have hg_mono : StrictMonoOn g (Set.Ici 1) := fun u₁ hu₁ _ _ hlt ↦ by
    have := Real.rpow_lt_rpow_of_neg (by linarith [Set.mem_Ici.mp hu₁]) hlt hneg_inv
    dsimp only [g]; nlinarith
  have hcont : ContinuousOn φ (Set.Ici 1) := fun u hu ↦
    (((Real.continuousAt_log (hg_pos u hu).ne').comp (continuousAt_const.add
      (continuousAt_const.mul (Real.continuousAt_rpow_const u (-1 / α)
        (Or.inl (by linarith [Set.mem_Ici.mp hu])))))).div_const _).continuousWithinAt
  have hlim : Tendsto φ atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (-1 / α)) atTop (𝓝 0) := by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (one_div_pos.mpr hα)
    have hg_lim : Tendsto g atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hpow.const_mul θ)
    have hlog_lim : Tendsto (fun u ↦ Real.log (g u)) atTop (𝓝 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hg_lim
    simpa only [zero_div] using hlog_lim.div_const (Real.log (θ + 1))
  have hconv : ConvexOn ℝ (Set.Ici 1) φ := by
    refine convexOn_Ici_one_of_neg_deriv_antitone
      (dφ := fun u ↦ -((-θ) / (α * (-Real.log (θ + 1)))) * ((g u)⁻¹ * u ^ (-1 / α - 1)))
      hcont (fun u hu ↦ ?_) ?_
    · have hgu_pos : 0 < g u := hg_pos u (Set.mem_Ioi.mp hu).le
      have hdg : HasDerivAt g (θ * ((-1 / α) * u ^ (-1 / α - 1))) u :=
        ((hasDerivAt_rpow_const_id (by linarith [Set.mem_Ioi.mp hu])).const_mul θ).const_add 1
      convert (hdg.log hgu_pos.ne').div_const (Real.log (θ + 1)) using 1
      field_simp [hα.ne', hlog_neg.ne, hgu_pos.ne']
    · have hc_pos : 0 < (-θ) / (α * (-Real.log (θ + 1))) :=
        div_pos (neg_pos.mpr hθ1) (mul_pos hα (neg_pos.mpr hlog_neg))
      have h1' : AntitoneOn (fun u ↦ (g u)⁻¹) (Set.Ioi 1) := fun u₁ hu₁ _ hu₂ hle ↦
        inv_anti₀ (hg_pos u₁ (Set.mem_Ioi.mp hu₁).le)
          (hg_mono.monotoneOn (Set.mem_Ioi.mp hu₁).le (Set.mem_Ioi.mp hu₂).le hle)
      have h2' := antitoneOn_rpow_Ioi_one (p := -1 / α - 1) (by linarith)
      have hprod := antitoneOn_mul_of_nonneg h1' h2'
        (fun u hu ↦ inv_nonneg.mpr (hg_pos u (Set.mem_Ioi.mp hu).le).le)
        (fun u hu ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
      simpa only [neg_mul, neg_neg] using antitoneOn_const_mul hprod hc_pos.le
  exact isStrictBivariateSurvival_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂ hcont
    (by simp only [φ, g, Real.one_rpow, mul_one, add_comm (1 : ℝ) θ, div_self hlog_neg.ne])
    (fun u hu ↦ div_pos_of_neg_of_neg (Real.log_neg (hg_pos u hu)
      (by have := Real.rpow_pos_of_pos (by linarith : 0 < u) (-1 / α); dsimp only [g]; nlinarith))
      hlog_neg)
    (fun u₁ hu₁ u₂ hu₂ hlt ↦ by
      dsimp only [φ]; rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right
        (Real.log_lt_log (hg_pos u₁ hu₁) (hg_mono hu₁ hu₂ hlt)) (inv_lt_zero.mpr hlog_neg))
    hlim hconv

/-- `logSeriesMixSurvival θ α γ α₁ α₂` satisfies `SatisfiesGenWeakMO`. -/
theorem satisfiesGenWeakMO_logSeriesMixSurvival {θ α γ α₁ α₂ : ℝ} (hθ0 : -1 < θ) (hθ1 : θ < 0)
    (hα : 0 < α) (hγ : 0 < γ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ ≤ 1) :
    ∃ d, SatisfiesGenWeakMO (logSeriesMixSurvival θ α γ α₁ α₂) d := by
  have hF := isStrictBivariateSurvival_logSeriesMixSurvival hθ0 hθ1 hα hγ hα₁ hα₂ hα₁₂
  rw [logSeriesMixSurvival_eq_comp_mulinacciBase hγ hα₁ hα₂ hα₁₂] at hF ⊢
  exact satisfiesGenWeakMO_of_comp_mulinacciBase
    (φ := fun u ↦ Real.log (1 + θ * u ^ (-1 / α)) / Real.log (θ + 1)) hγ hα₁ hα₂ hα₁₂ hF

end Papers.arxiv_2508_05079
