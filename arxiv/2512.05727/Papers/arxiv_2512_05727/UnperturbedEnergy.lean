module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_05727.System

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Unperturbed Energy, Origin Uniqueness, and Analytic Trajectories in `quadrantU`

Formalization of the unperturbed (`d = 0`) energy decay, origin uniqueness, instantaneous entry
into `quadrantC`, and closed-form parabolic trajectories on `quadrantU` from Ruderman and Efimov
(`arXiv:2512.05727v1`, Section 3.1, Remark 4, and the unperturbed energy function in Section 4).

## Main declarations

- `Papers.«arxiv-2512.05727».unperturbedEnergy`,
  `Papers.«arxiv-2512.05727».antitoneOn_unperturbedEnergy_of_isModifiedQCSol`,
  `Papers.«arxiv-2512.05727».eq_zero_of_isModifiedQCSol_zero_origin`,
  `Papers.«arxiv-2512.05727».instantaneous_exit_from_x1_axis`: Lyapunov-like energy decay, origin
  uniqueness, and instantaneous exit from `x₂ = 0` (`x₁ ≠ 0`) into `quadrantC`.
- `Papers.«arxiv-2512.05727».quadrantISol`, `Papers.«arxiv-2512.05727».quadrantIIISol`,
  `Papers.«arxiv-2512.05727».transientTimeU`,
  `Papers.«arxiv-2512.05727».isNonautDiffInclusionSolOn_quadrantISol`,
  `Papers.«arxiv-2512.05727».eqOn_quadrantISol_of_mem_quadrantI`,
  `Papers.«arxiv-2512.05727».sol_quadrantU_reaches_x1_axis`: analytic parabolic trajectories,
  Filippov verification (including `x₂`-axis), uniqueness, and reaching time on `quadrantU`.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{sec:4}` (line 286): `unperturbedEnergy`,
    `antitoneOn_unperturbedEnergy_of_isModifiedQCSol`.
  - `\label{sec:3:sub:1}`, `\label{eq:3:3}`, `\label{eq:3:4}`, `\label{eq:3:6}`:
    `quadrantISol`, `quadrantIIISol`, `transientTimeU`,
    `isNonautDiffInclusionSolOn_quadrantISol`, `eqOn_quadrantISol_of_mem_quadrantI`,
    `sol_quadrantU_reaches_x1_axis`.
  - `\label{rem:4}`, `\label{eq:3:7}`: `eq_zero_of_isModifiedQCSol_zero_origin`,
    `instantaneous_exit_from_x1_axis`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

/-! ## 1. Unperturbed Energy and Origin Uniqueness -/

section EnergyAndOrigin

private lemma neg_snd_mul_dampingTerm_nonpos (x : ℝ × ℝ) : -x.2 * dampingTerm x ≤ 0 := by
  by_cases hx : x ∈ quadrantC
  · rw [dampingTerm_eq_of_mem_quadrantC hx]
    have hnn : 0 ≤ x.2 * (|x.2| * |x.1|⁻¹ * x.2) := by
      rw [show x.2 * (|x.2| * |x.1|⁻¹ * x.2) = |x.2| * |x.1|⁻¹ * x.2 ^ 2 by ring]; positivity
    linarith
  · rw [dampingTerm_eq_zero_of_mem_quadrantU (compl_quadrantC ▸ hx)]; simp

private lemma isACOn_of_acInt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) : ODE.IsAbsolutelyContinuousOn f a b := by
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨deriv f, hf.intervalIntegrable_deriv, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  linarith [(hf.mono hsub).integral_deriv_eq_sub]

private lemma acInt_clm (L : ℝ × ℝ →L[ℝ] ℝ) {x : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ L (x t)) a b := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx
  have hvL : IntervalIntegrable (fun s ↦ L (v s)) volume a b :=
    ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩
  refine (((LipschitzWith.const (L (x a))).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hvL.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; have h0 := congrArg L (hrep t ht); rw [map_add] at h0
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  dsimp only [Pi.add_apply]; rw [L.intervalIntegral_comp_comm (hv.mono_set hsub), ← h0]

private lemma acInt_const_mul (c : ℝ) {u : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ c * u t) a b :=
  ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).mul hu

private lemma eq_const_of_ac_ae_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv f t = 0) :
    ∀ t ∈ Set.Icc a b, f t = f a := fun t ht ↦ by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hftc := (hf.mono hsub).integral_deriv_eq_sub
  have hint0 : ∫ s in a..t, deriv f s = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := t)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv
    filter_upwards [hderiv] with s hs hm
    rw [uIoc_of_le ht.1] at hm; exact hs ⟨hm.1.le, hm.2.trans ht.2⟩
  linarith

private lemma deriv_eq_zero_of_abs_deriv_zero {f : ℝ → ℝ} {t v : ℝ} (hf0 : f t = 0)
    (hf : HasDerivAt f v t) (habs : HasDerivAt (fun s ↦ |f s|) 0 t) : v = 0 := by
  have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add h0,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hh : 0 < _) ↦
        ne_of_gt (lt_add_of_pos_right t hh)⟩
  have hfs : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (t + h) - f t)) (𝓝[>] 0) (𝓝 v) :=
    ((hasDerivAt_iff_tendsto_slope.mp hf).comp hshift).congr
      fun _ ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]
  have has : Tendsto (fun h : ℝ ↦ h⁻¹ * (|f (t + h)| - |f t|)) (𝓝[>] 0) (𝓝 0) :=
    ((hasDerivAt_iff_tendsto_slope.mp habs).comp hshift).congr
      fun _ ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]
  have hev : (fun h : ℝ ↦ |h⁻¹ * (f (t + h) - f t)|) =ᶠ[𝓝[>] 0]
      fun h : ℝ ↦ h⁻¹ * (|f (t + h)| - |f t|) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hf0, sub_zero, abs_zero, sub_zero, abs_mul, abs_inv, abs_of_pos hh]
  exact abs_eq_zero.mp
    (tendsto_nhds_unique ((continuous_abs.continuousAt.tendsto.comp hfs).congr' hev) has)

private lemma ae_mem_Ioo_of_Icc (a b : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ∈ Set.Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ha, hb] with t hta htb hm; exact ⟨hm.1.lt_of_ne' hta, hm.2.lt_of_ne htb⟩

private lemma solOn_neg {γ a b : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) a b x) :
    ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) a b (-x) := by
  obtain ⟨v, hv, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp hx
  refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨-v, hv.neg, fun t ht ↦ ?_, hae.mono fun t ht ↦ ?_⟩
  · simp only [Pi.neg_apply, intervalIntegral.integral_neg]; rw [hrep t ht]; ring_nf
  · simpa only [neg_zero, Pi.neg_apply] using neg_mem_modifiedQCInclusion_neg ht

private lemma tendsto_nhdsLT_of_contOn {x : ℝ → ℝ × ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hc : ContinuousOn x (Set.Ici 0)) : Tendsto x (𝓝[<] t₀) (𝓝 (x t₀)) := by
  have hm : Set.Ici (0 : ℝ) ∈ 𝓝[<] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Ioi 0, Ioi_mem_nhds ht₀, fun _ hu ↦ le_of_lt hu.1⟩
  exact (hc t₀ (mem_Ici.mpr ht₀.le)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hm))

private lemma Ico_mem_nhdsLT_pos {t₀ : ℝ} (ht₀ : 0 < t₀) : Set.Ico 0 t₀ ∈ 𝓝[<] t₀ := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Ioi 0, Ioi_mem_nhds ht₀, fun _ hu ↦ ⟨hu.1.le, hu.2⟩⟩

/-- Unperturbed energy-like Lyapunov function $E(x) = \gamma |x_1| + \frac{1}{2} x_2^2$. -/
noncomputable def unperturbedEnergy (γ : ℝ) (x : ℝ × ℝ) : ℝ := γ * |x.1| + x.2 ^ 2 / 2

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».unperturbedEnergy`. -/
theorem unperturbedEnergy_def (γ : ℝ) (x : ℝ × ℝ) :
    unperturbedEnergy γ x = γ * |x.1| + x.2 ^ 2 / 2 := rfl

/-- `unperturbedEnergy γ` vanishes at the origin. -/
@[simp]
theorem unperturbedEnergy_zero (γ : ℝ) : unperturbedEnergy γ 0 = 0 := by
  simp [unperturbedEnergy_def]

/-- Even symmetry of `unperturbedEnergy γ`. -/
@[simp, grind =]
theorem unperturbedEnergy_neg (γ : ℝ) (x : ℝ × ℝ) :
    unperturbedEnergy γ (-x) = unperturbedEnergy γ x := by
  simp [unperturbedEnergy_def, Prod.fst_neg, Prod.snd_neg]

/-- `unperturbedEnergy γ` is nonnegative whenever `0 ≤ γ`. -/
theorem unperturbedEnergy_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ × ℝ) : 0 ≤ unperturbedEnergy γ x := by
  rw [unperturbedEnergy_def]; positivity

/-- For `0 < γ`, `unperturbedEnergy γ x = 0` holds if and only if `x = 0`. -/
theorem unperturbedEnergy_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) {x : ℝ × ℝ} :
    unperturbedEnergy γ x = 0 ↔ x = 0 := by
  rw [unperturbedEnergy_def]; refine ⟨fun h0 ↦ ?_, by rintro rfl; simp⟩
  have h1 : 0 ≤ γ * |x.1| := mul_nonneg hγ.le (abs_nonneg x.1)
  have h2 : 0 ≤ x.2 ^ 2 / 2 := by positivity
  exact Prod.ext (abs_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hγ.ne'))
    (sq_eq_zero_iff.mp (by linarith))

/-- `unperturbedEnergy γ` is continuous on `ℝ × ℝ`. -/
theorem continuous_unperturbedEnergy (γ : ℝ) : Continuous (unperturbedEnergy γ) := by
  rw [show unperturbedEnergy γ = fun x : ℝ × ℝ ↦ γ * |x.1| + x.2 ^ 2 / 2 from
    funext fun x ↦ unperturbedEnergy_def γ x]
  exact (continuous_const.mul (continuous_abs.comp continuous_fst)).add
    ((continuous_snd.pow 2).div_const 2)

/-- On `[a, b]` (`a ≤ b`), `unperturbedEnergy γ (x b) ≤ unperturbedEnergy γ (x a)` along any
unperturbed `modifiedQCInclusion γ 0` solution (`0 ≤ γ`). -/
theorem unperturbedEnergy_le_of_isNonautDiffInclusionSolOn {γ a b : ℝ} (hγ : 0 ≤ γ) (hab : a ≤ b)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) a b x) :
    unperturbedEnergy γ (x b) ≤ unperturbedEnergy γ (x a) := by
  let f₁ : ℝ → ℝ := fun t ↦ (x t).1; let f₂ : ℝ → ℝ := fun t ↦ (x t).2
  let g : ℝ → ℝ := fun t ↦ |f₁ t|; let E : ℝ → ℝ := fun t ↦ unperturbedEnergy γ (x t)
  have habs_lip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub y z
  have hg_ac := habs_lip.comp_absolutelyContinuousOnInterval
    (acInt_clm (ContinuousLinearMap.fst ℝ ℝ ℝ) hab hx.isAbsolutelyContinuousOn)
  have hf₂_ac := acInt_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) hab hx.isAbsolutelyContinuousOn
  have hE_ac : AbsolutelyContinuousOnInterval E a b := by
    rw [show E = fun t ↦ γ * g t + (1 / 2 : ℝ) * (f₂ t * f₂ t) by
      ext t; simp only [E, unperturbedEnergy_def, g, f₁, f₂]; ring]
    exact (acInt_const_mul γ hg_ac).add (acInt_const_mul (1 / 2) (hf₂_ac.mul hf₂_ac))
  have hae_g : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ g t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hg_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hm
    exact ht (by rwa [uIcc_of_le hab])
  have hae_E : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv E t ≤ 0 := by
    filter_upwards [hx.ae_hasDerivAt_mem hab, hae_g] with t ⟨hxt, hmem⟩ hgd
    have hf₁t : HasDerivAt f₁ (deriv x t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt
    have hf₂t : HasDerivAt f₂ (deriv x t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt
    obtain ⟨h1, s, hs, h2⟩ := mem_modifiedQCInclusion_iff.mp hmem
    have hf₁d : HasDerivAt f₁ (f₂ t) t := hf₁t.congr_deriv h1
    have hEd : HasDerivAt E (γ * deriv g t + f₂ t * (deriv x t).2) t :=
      (((hgd.hasDerivAt.const_mul γ).fun_add ((hf₂t.pow 2).div_const 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (unperturbedEnergy_def γ (x u)).symm)).congr_deriv
        (by simp [f₂]; ring)
    rw [hEd.deriv]; rcases lt_trichotomy (f₁ t) 0 with hlt | heq | hgt
    · rw [ODE.setValuedSgn_of_neg hlt, Set.mem_singleton_iff] at hs
      have hgn : HasDerivAt g (-(f₂ t)) t := hf₁d.neg.congr_of_eventuallyEq
        (by filter_upwards [hf₁d.continuousAt.eventually_lt continuousAt_const hlt] with u hu
            exact abs_of_neg hu)
      rw [hgn.deriv, h2, hs, Pi.zero_apply, add_zero,
        show γ * -(f₂ t) + f₂ t * (-γ * -1 - dampingTerm (x t)) = -f₂ t * dampingTerm (x t) by ring]
      exact neg_snd_mul_dampingTerm_nonpos (x t)
    · have hmin : IsLocalMin g t := Eventually.of_forall fun u ↦ by
        simp only [g, heq, abs_zero]; exact abs_nonneg (f₁ u)
      have hdg0 : deriv g t = 0 := hmin.deriv_eq_zero
      rw [hdg0, deriv_eq_zero_of_abs_deriv_zero heq hf₁d (hdg0 ▸ hgd.hasDerivAt)]
      ring_nf; exact le_rfl
    · rw [ODE.setValuedSgn_of_pos hgt, Set.mem_singleton_iff] at hs
      have hgp : HasDerivAt g (f₂ t) t := hf₁d.congr_of_eventuallyEq
        (by filter_upwards [continuousAt_const.eventually_lt hf₁d.continuousAt hgt] with u hu
            exact abs_of_pos hu)
      rw [hgp.deriv, h2, hs, Pi.zero_apply, add_zero,
        show γ * f₂ t + f₂ t * (-γ * 1 - dampingTerm (x t)) = -f₂ t * dampingTerm (x t) by ring]
      exact neg_snd_mul_dampingTerm_nonpos (x t)
  have _ := hγ
  exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab (isACOn_of_acInt hab hE_ac)
    hae_E

/-- For `0 ≤ γ`, `unperturbedEnergy γ (x t)` is antitone on `[0, ∞)` along every global
unperturbed Filippov solution `IsModifiedQCSol γ 0 x`. -/
theorem antitoneOn_unperturbedEnergy_of_isModifiedQCSol {γ : ℝ} (hγ : 0 ≤ γ) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ 0 x) : AntitoneOn (fun t ↦ unperturbedEnergy γ (x t)) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (mem_Ici.mp hb) with rfl | hb_pos
  · rw [le_antisymm hab (mem_Ici.mp ha)]
  · exact unperturbedEnergy_le_of_isNonautDiffInclusionSolOn hγ hab
      (((isModifiedQCSol_iff.mp hx).2 b hb_pos).mono (mem_Ici.mp ha) hab le_rfl)

/-- Origin uniqueness (`\label{rem:4}`): for `0 < γ`, any unperturbed global solution starting at
the origin remains identically zero for all `t ≥ 0`. -/
theorem eq_zero_of_isModifiedQCSol_zero_origin {γ : ℝ} (hγ : 0 < γ) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ 0 x) (hx0 : x 0 = 0) : ∀ t ≥ 0, x t = 0 := fun t ht ↦ by
  have hle : unperturbedEnergy γ (x t) ≤ unperturbedEnergy γ (x 0) :=
    antitoneOn_unperturbedEnergy_of_isModifiedQCSol hγ.le hx (mem_Ici.mpr le_rfl) ht ht
  rw [hx0, unperturbedEnergy_zero] at hle
  exact (unperturbedEnergy_eq_zero_iff hγ).mp
    (le_antisymm hle (unperturbedEnergy_nonneg hγ.le (x t)))

/-- Instantaneous exit from the punctured `x₁`-axis (`\label{rem:4}`): for `0 < γ`, any
unperturbed solution starting at `(x₁(0), 0)` with `x₁(0) ≠ 0` immediately enters `quadrantC`
on some open interval `(0, T)` (`T > 0`). -/
theorem instantaneous_exit_from_x1_axis {γ : ℝ} (hγ : 0 < γ) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ 0 x) (hx1 : (x 0).1 ≠ 0) (hx2 : (x 0).2 = 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, x t ∈ quadrantC := by
  suffices hpos : ∀ {y : ℝ → ℝ × ℝ}, IsModifiedQCSol γ 0 y → 0 < (y 0).1 → (y 0).2 = 0 →
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, y t ∈ quadrantC by
    rcases lt_or_gt_of_ne hx1 with hneg | hgt
    · obtain ⟨T, hT, hC⟩ := hpos (by simpa only [neg_zero] using hx.neg)
        (by simpa [Prod.fst_neg] using neg_pos.mpr hneg) (by simp [Prod.snd_neg, hx2])
      exact ⟨T, hT, fun t ht ↦ neg_mem_quadrantC_iff.mp (hC t ht)⟩
    · exact hpos hx hgt hx2
  intro y hy hy1 hy2
  have hc0 : ContinuousWithinAt y (Set.Ici 0) 0 := hy.continuousOn 0 (mem_Ici.mpr le_rfl)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((continuous_fst.continuousAt.comp_continuousWithinAt hc0).eventually
      (isOpen_Ioi.mem_nhds hy1)).and
    (((continuous_snd.pow 2).sub (continuous_const.mul continuous_fst)).continuousAt
      |>.comp_continuousWithinAt hc0 |>.eventually (isOpen_Iio.mem_nhds
        (by rw [hy2]; nlinarith : (y 0).2 ^ 2 - (γ / 2) * (y 0).1 < 0))))
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
  have hbd : ∀ u ∈ Set.Icc 0 t, 0 < (y u).1 ∧ (y u).2 ^ 2 < (γ / 2) * (y u).1 := fun u hu ↦ by
    have h := hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
                       exact hu.2.trans_lt (ht.2.trans (half_lt_self hδ)), hu.1⟩
    exact ⟨h.1, sub_neg.mp h.2⟩
  let g : ℝ → ℝ := fun u ↦ (y u).2 + (γ / 2) * u
  have hg_ac := isACOn_of_acInt ht.1.le
    ((acInt_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) ht.1.le (hy.isAbsolutelyContinuousOn ht.1.le)).add
      (acInt_const_mul (γ / 2) (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)))
  have hg_np : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 t)), deriv g u ≤ 0 := by
    filter_upwards [hy.ae_hasDerivAt_mem ht.1.le, ae_restrict_mem measurableSet_Icc]
      with u ⟨hdu, hmem⟩ hum
    have hbu := hbd u hum
    rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := 0) (t := u) hbu.1.ne',
      Set.mem_singleton_iff] at hmem
    have hdu2 : HasDerivAt (fun s ↦ (y s).2) (controlLaw γ (y u)) u :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdu).congr_deriv
        (by rw [hmem]; simp)
    have hlin : HasDerivAt (fun s ↦ (γ / 2) * s) (γ / 2) u :=
      ((hasDerivAt_id u).const_mul (γ / 2)).congr_deriv (mul_one _)
    rw [(hdu2.fun_add hlin).deriv]
    by_cases hyu2 : 0 ≤ (y u).2
    · rw [controlLaw_eq_of_mem_quadrantU (mem_quadrantU_iff.mpr (mul_nonneg hbu.1.le hyu2)),
        ODE.scalarSgn_of_pos hbu.1]; linarith
    · rw [controlLaw_eq_iv hbu.1 (not_le.mp hyu2)]; linarith [(div_lt_iff₀ hbu.1).mpr hbu.2]
  have hgt : (y t).2 + (γ / 2) * t ≤ (y 0).2 + (γ / 2) * 0 :=
    ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1.le hg_ac hg_np
  have hy2_neg : (y t).2 < 0 := by rw [hy2] at hgt; nlinarith [ht.1]
  exact mem_quadrantC_iff.mpr (mul_neg_of_pos_of_neg (hbd t (right_mem_Icc.mpr ht.1.le)).1 hy2_neg)

end EnergyAndOrigin

/-! ## 2. Analytic Solution in `quadrantU` (`\label{sec:3:sub:1}`) -/

section QuadrantUAnalytic

/-- Analytic parabolic trajectory in closed quadrant I (`\label{eq:3:3}`, `\label{eq:3:4}`). -/
noncomputable def quadrantISol (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (x₀.1 + x₀.2 * t - γ * t ^ 2 / 2, x₀.2 - γ * t)

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».quadrantISol`. -/
theorem quadrantISol_def (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    quadrantISol γ x₀ t = (x₀.1 + x₀.2 * t - γ * t ^ 2 / 2, x₀.2 - γ * t) := rfl

/-- Initial value of `quadrantISol` at `t = 0`. -/
@[simp]
theorem quadrantISol_zero (γ : ℝ) (x₀ : ℝ × ℝ) : quadrantISol γ x₀ 0 = x₀ := by
  simp [quadrantISol_def]

/-- Analytic parabolic trajectory in closed quadrant III (origin reflection of `quadrantISol`). -/
noncomputable def quadrantIIISol (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := -quadrantISol γ (-x₀) t

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».quadrantIIISol`. -/
theorem quadrantIIISol_def (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    quadrantIIISol γ x₀ t = -quadrantISol γ (-x₀) t := rfl

/-- Explicit coordinate formula for `quadrantIIISol`. -/
theorem quadrantIIISol_eq (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    quadrantIIISol γ x₀ t = (x₀.1 + x₀.2 * t + γ * t ^ 2 / 2, x₀.2 + γ * t) := by
  simp only [quadrantIIISol_def, quadrantISol_def, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg]
  ext <;> ring

/-- Initial value of `quadrantIIISol` at `t = 0`. -/
@[simp]
theorem quadrantIIISol_zero (γ : ℝ) (x₀ : ℝ × ℝ) : quadrantIIISol γ x₀ 0 = x₀ := by
  simp [quadrantIIISol_def]

/-- Transient time `T_{U_±} = |x₀.2| / γ` to reach `x₂ = 0` inside `quadrantU` (`\label{eq:3:6}`).
-/
noncomputable def transientTimeU (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ := |x₀.2| / γ

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».transientTimeU`. -/
theorem transientTimeU_def (γ : ℝ) (x₀ : ℝ × ℝ) : transientTimeU γ x₀ = |x₀.2| / γ := rfl

/-- Origin-reflection invariance of `transientTimeU`. -/
@[simp, grind =]
theorem transientTimeU_neg (γ : ℝ) (x₀ : ℝ × ℝ) : transientTimeU γ (-x₀) = transientTimeU γ x₀ := by
  simp [transientTimeU_def, Prod.snd_neg]

/-- Nonnegativity of `transientTimeU` when `0 ≤ γ`. -/
theorem transientTimeU_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x₀ : ℝ × ℝ) : 0 ≤ transientTimeU γ x₀ :=
  div_nonneg (abs_nonneg x₀.2) hγ

/-- Formula for `transientTimeU` in quadrant I (`0 ≤ x₀.2`). -/
theorem transientTimeU_eq_of_snd_nonneg {γ : ℝ} {x₀ : ℝ × ℝ} (hx2 : 0 ≤ x₀.2) :
    transientTimeU γ x₀ = x₀.2 / γ := by rw [transientTimeU_def, abs_of_nonneg hx2]

/-- Formula for `transientTimeU` in quadrant III (`x₀.2 ≤ 0`). -/
theorem transientTimeU_eq_of_snd_nonpos {γ : ℝ} {x₀ : ℝ × ℝ} (hx2 : x₀.2 ≤ 0) :
    transientTimeU γ x₀ = -x₀.2 / γ := by rw [transientTimeU_def, abs_of_nonpos hx2]

/-- Derivative of `quadrantISol γ x₀` at every `t : ℝ`. -/
theorem hasDerivAt_quadrantISol (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (quadrantISol γ x₀) ((quadrantISol γ x₀ t).2, -γ) t := by
  rw [show quadrantISol γ x₀ = fun s ↦ (x₀.1 + x₀.2 * s - γ * s ^ 2 / 2, x₀.2 - γ * s) from
    funext fun s ↦ quadrantISol_def γ x₀ s]
  have ha : HasDerivAt (fun s ↦ x₀.1 + x₀.2 * s) x₀.2 t :=
    ((hasDerivAt_const t x₀.1).fun_add ((hasDerivAt_id t).const_mul x₀.2)).congr_deriv (by simp)
  have hb : HasDerivAt (fun s ↦ γ * s ^ 2 / 2) (γ * t) t :=
    (((hasDerivAt_pow 2 t).const_mul γ).div_const 2).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun s ↦ x₀.2 - γ * s) (-γ) t :=
    ((hasDerivAt_const t x₀.2).fun_sub ((hasDerivAt_id t).const_mul γ)).congr_deriv (by simp)
  exact (ha.fun_sub hb).prodMk h2

/-- Continuity of `quadrantISol γ x₀`. -/
theorem continuous_quadrantISol (γ : ℝ) (x₀ : ℝ × ℝ) : Continuous (quadrantISol γ x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_quadrantISol γ x₀ t).continuousAt

/-- Derivative of `quadrantIIISol γ x₀` at every `t : ℝ`. -/
theorem hasDerivAt_quadrantIIISol (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (quadrantIIISol γ x₀) ((quadrantIIISol γ x₀ t).2, γ) t := by
  rw [show quadrantIIISol γ x₀ = fun s ↦ -quadrantISol γ (-x₀) s from
    funext fun s ↦ quadrantIIISol_def γ x₀ s]
  exact ((hasDerivAt_quadrantISol γ (-x₀) t).fun_neg).congr_deriv (by ext <;> simp)

/-- Continuity of `quadrantIIISol γ x₀`. -/
theorem continuous_quadrantIIISol (γ : ℝ) (x₀ : ℝ × ℝ) : Continuous (quadrantIIISol γ x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_quadrantIIISol γ x₀ t).continuousAt

/-- Along `[0, x₀.2 / γ]` (`0 < γ`, `0 ≤ x₀.1`, `0 ≤ x₀.2`), `quadrantISol γ x₀ t` remains in
closed quadrant I (`0 ≤ x₁ ∧ 0 ≤ x₂`) and hence in `quadrantU`. -/
theorem quadrantISol_mem_quadrantU_on_Icc {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2) {t : ℝ} (ht : t ∈ Set.Icc 0 (x₀.2 / γ)) :
    0 ≤ (quadrantISol γ x₀ t).1 ∧ 0 ≤ (quadrantISol γ x₀ t).2 ∧
      quadrantISol γ x₀ t ∈ quadrantU := by
  rw [quadrantISol_def]
  have hsnd : 0 ≤ x₀.2 - γ * t := sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hγ).mp ht.2)
  have hfst : 0 ≤ x₀.1 + x₀.2 * t - γ * t ^ 2 / 2 := by
    rw [show x₀.1 + x₀.2 * t - γ * t ^ 2 / 2 = x₀.1 + t * (x₀.2 - γ * t / 2) by ring]
    exact add_nonneg hx1 (mul_nonneg ht.1 (by linarith [mul_nonneg hγ.le ht.1]))
  exact ⟨hfst, hsnd, mem_quadrantU_iff.mpr (mul_nonneg hfst hsnd)⟩

/-- For `0 < γ`, `0 ≤ x₀.1`, and `0 < x₀.2`, `(quadrantISol γ x₀ t).1 > 0` on `(0, x₀.2 / γ]`. -/
theorem quadrantISol_fst_pos_on_Ioc {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hx1 : 0 ≤ x₀.1) (hx2 : 0 < x₀.2) {t : ℝ} (ht : t ∈ Set.Ioc 0 (x₀.2 / γ)) :
    0 < (quadrantISol γ x₀ t).1 := by
  rw [quadrantISol_def]
  have hle : γ * t ≤ x₀.2 := by rw [mul_comm]; exact (le_div_iff₀ hγ).mp ht.2
  rw [show x₀.1 + x₀.2 * t - γ * t ^ 2 / 2 = x₀.1 + t * (x₀.2 - γ * t / 2) by ring]
  linarith [mul_pos ht.1 (by linarith [mul_pos hγ ht.1] : 0 < x₀.2 - γ * t / 2)]

/-- Endpoint evaluation of `quadrantISol` at `T_{U_+} = x₀.2 / γ`. -/
theorem quadrantISol_at_transientTime {γ : ℝ} (hγ : 0 < γ) (x₀ : ℝ × ℝ) :
    (quadrantISol γ x₀ (x₀.2 / γ)).2 = 0 ∧
      (quadrantISol γ x₀ (x₀.2 / γ)).1 = x₀.1 + x₀.2 ^ 2 / (2 * γ) := by
  rw [quadrantISol_def]; constructor <;> · field_simp [hγ.ne']; ring

/-- Finite-horizon Filippov inclusion verification for `quadrantISol` on `[0, x₀.2 / γ]`. -/
theorem isNonautDiffInclusionSolOn_quadrantISol {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hx1 : 0 ≤ x₀.1) (hx2 : 0 ≤ x₀.2) :
    ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 (x₀.2 / γ)
      (quadrantISol γ x₀) := by
  rcases eq_or_lt_of_le hx2 with h0 | hx2_pos
  · rw [← h0, zero_div, ODE.isNonautDiffInclusionSolOn_iff]
    exact ⟨0, intervalIntegrable_const, fun t ht ↦ by simp [le_antisymm ht.2 ht.1], by simp⟩
  · have hT : 0 < x₀.2 / γ := div_pos hx2_pos hγ
    refine isNonautDiffInclusionSolOn_modifiedQC_of_hasDerivAt_off_countable hT
      (continuous_quadrantISol γ x₀).continuousOn Set.countable_empty (fun t ht ↦ ?_) ?_
    · have hpos1 := quadrantISol_fst_pos_on_Ioc hγ hx1 hx2_pos ⟨ht.1.1, ht.1.2.le⟩
      have hU := (quadrantISol_mem_quadrantU_on_Icc hγ hx1 hx2 ⟨ht.1.1.le, ht.1.2.le⟩).2.2
      rw [controlLaw_eq_of_mem_quadrantU hU, ODE.scalarSgn_of_pos hpos1, mul_one, Pi.zero_apply,
        add_zero]; exact hasDerivAt_quadrantISol γ x₀ t
    · have hc : Continuous (fun t ↦ ((quadrantISol γ x₀ t).2, -γ)) :=
        (continuous_snd.comp (continuous_quadrantISol γ x₀)).prodMk continuous_const
      refine (hc.intervalIntegrable 0 (x₀.2 / γ)).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with t ht; rw [uIoc_of_le hT.le] at ht
      have hpos1 := quadrantISol_fst_pos_on_Ioc hγ hx1 hx2_pos ht
      have hU := (quadrantISol_mem_quadrantU_on_Icc hγ hx1 hx2 ⟨ht.1.le, ht.2⟩).2.2
      simp only [Pi.zero_apply, add_zero]
      rw [controlLaw_eq_of_mem_quadrantU hU, ODE.scalarSgn_of_pos hpos1, mul_one]

private lemma snd_eq_zero_of_fst_min {x : ℝ → ℝ × ℝ} {T t : ℝ} (htoo : t ∈ Set.Ioo 0 T)
    (hx1_nn : ∀ u ∈ Set.Icc 0 T, 0 ≤ (x u).1) (hx1_0 : (x t).1 = 0)
    (hf1d : HasDerivAt (fun s ↦ (x s).1) (x t).2 t) : (x t).2 = 0 := by
  have hmin : IsLocalMin (fun s ↦ (x s).1) t := by
    filter_upwards [Ioo_mem_nhds htoo.1 htoo.2] with u hu
    change (x t).1 ≤ (x u).1; rw [hx1_0]; exact hx1_nn u (Set.Ioo_subset_Icc_self hu)
  exact hmin.hasDerivAt_eq_zero hf1d

/-- Uniqueness in closed quadrant I: for `0 < γ` and `0 ≤ T`, any unperturbed solution `x` on
`[0, T]` with `x 0 ≠ 0` remaining in `{z | 0 ≤ z.1 ∧ 0 ≤ z.2}` agrees with `quadrantISol γ (x 0)`
on `[0, T]` and satisfies `T ≤ (x 0).2 / γ`. -/
theorem eqOn_quadrantISol_of_mem_quadrantI {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 T x)
    (hx0 : x 0 ≠ 0) (hxI : ∀ t ∈ Set.Icc 0 T, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2) :
    Set.EqOn x (quadrantISol γ (x 0)) (Set.Icc 0 T) ∧ T ≤ (x 0).2 / γ := by
  have hx_ac := hx.isAbsolutelyContinuousOn
  have hE_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ * (x t).1 + (x t).2 ^ 2 / 2) 0 T := by
    rw [show (fun t ↦ γ * (x t).1 + (x t).2 ^ 2 / 2) =
      fun t ↦ γ * (x t).1 + (1 / 2 : ℝ) * ((x t).2 * (x t).2) by ext t; ring]
    exact (acInt_const_mul γ (acInt_clm (ContinuousLinearMap.fst ℝ ℝ ℝ) hT hx_ac)).add
      (acInt_const_mul (1 / 2) ((acInt_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) hT hx_ac).mul
        (acInt_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) hT hx_ac)))
  have hae_E : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      deriv (fun s ↦ γ * (x s).1 + (x s).2 ^ 2 / 2) t = 0 := by
    filter_upwards [hx.ae_hasDerivAt_mem hT, ae_mem_Ioo_of_Icc 0 T,
      ae_restrict_mem measurableSet_Icc] with t ⟨hdt, hmem⟩ htoo hm
    have hf1 : HasDerivAt (fun s ↦ (x s).1) (deriv x t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt
    have hf2 : HasDerivAt (fun s ↦ (x s).2) (deriv x t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt
    obtain ⟨h1, s, hs, h2⟩ := mem_modifiedQCInclusion_iff.mp hmem
    have hf1d : HasDerivAt (fun s ↦ (x s).1) (x t).2 t := hf1.congr_deriv h1
    have hEd : HasDerivAt (fun s ↦ γ * (x s).1 + (x s).2 ^ 2 / 2)
        (γ * (x t).2 + (x t).2 * (deriv x t).2) t :=
      ((hf1d.const_mul γ).fun_add ((hf2.pow 2).div_const 2)).congr_deriv (by ring)
    rw [hEd.deriv]; rcases (hxI t hm).1.eq_or_lt with hx1_0 | hx1_p
    · rw [snd_eq_zero_of_fst_min htoo (fun u hu ↦ (hxI u hu).1) hx1_0.symm hf1d]; ring
    · rw [ODE.setValuedSgn_of_pos hx1_p, Set.mem_singleton_iff] at hs
      have hU : x t ∈ quadrantU := mem_quadrantU_iff.mpr (mul_nonneg hx1_p.le (hxI t hm).2)
      rw [h2, hs, dampingTerm_eq_zero_of_mem_quadrantU hU, Pi.zero_apply]; ring
  have hE_const := eq_const_of_ac_ae_deriv_zero hT hE_ac hae_E
  have hE0_pos : 0 < γ * (x 0).1 + (x 0).2 ^ 2 / 2 := by
    have hEq : unperturbedEnergy γ (x 0) = γ * (x 0).1 + (x 0).2 ^ 2 / 2 := by
      rw [unperturbedEnergy_def, abs_of_nonneg (hxI 0 (left_mem_Icc.mpr hT)).1]
    exact hEq ▸ lt_of_le_of_ne (unperturbedEnergy_nonneg hγ.le (x 0))
      (fun h0 ↦ hx0 ((unperturbedEnergy_eq_zero_iff hγ).mp h0.symm))
  have hx_ne0 : ∀ t ∈ Set.Icc 0 T, x t ≠ 0 := fun t ht hxt ↦ by
    have hEt := hE_const t ht; rw [hxt, Prod.fst_zero, Prod.snd_zero] at hEt; linarith
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
  have hv_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t = ((x t).2, -γ) := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep, hx.ae_hasDerivAt_mem hT,
      ae_mem_Ioo_of_Icc 0 T, ae_restrict_mem measurableSet_Icc] with t hvt ⟨hdt, hmem⟩ htoo hm
    have hf1 : HasDerivAt (fun s ↦ (x s).1) (deriv x t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdt
    obtain ⟨h1, s, hs, h2⟩ := mem_modifiedQCInclusion_iff.mp hmem
    have hx1_p : 0 < (x t).1 := (hxI t hm).1.eq_or_lt.elim (fun hx1_0 ↦ absurd (Prod.ext hx1_0.symm
      (snd_eq_zero_of_fst_min htoo (fun u hu ↦ (hxI u hu).1) hx1_0.symm (hf1.congr_deriv h1)))
      (hx_ne0 t hm)) id
    rw [ODE.setValuedSgn_of_pos hx1_p, Set.mem_singleton_iff] at hs
    have hU : x t ∈ quadrantU := mem_quadrantU_iff.mpr (mul_nonneg hx1_p.le (hxI t hm).2)
    rw [hvt.unique hdt]; ext <;>
      [exact h1; (rw [h2, hs, dampingTerm_eq_zero_of_mem_quadrantU hU, Pi.zero_apply]; ring)]
  let p₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let p₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx2_eq : ∀ t ∈ Set.Icc 0 T, (x t).2 = (x 0).2 - γ * t := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hc : ∫ s in (0 : ℝ)..t, p₂ (v s) = ∫ _ in (0 : ℝ)..t, (-γ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hv_ae
      filter_upwards [hv_ae] with s hs hm; rw [uIoc_of_le ht.1] at hm
      change (v s).2 = -γ; rw [hs ⟨hm.1.le, hm.2.trans ht.2⟩]
    have h0 := congrArg p₂ (hrep t ht)
    rw [map_add, ← p₂.intervalIntegral_comp_comm (hv.mono_set hsub), hc,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h0
    change (x t).2 = (x 0).2 + t * -γ at h0; linarith
  have hx1_eq : ∀ t ∈ Set.Icc 0 T, (x t).1 = (x 0).1 + (x 0).2 * t - γ * t ^ 2 / 2 := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hc : ∫ s in (0 : ℝ)..t, p₁ (v s) = ∫ s in (0 : ℝ)..t, ((x 0).2 - γ * s) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hv_ae
      filter_upwards [hv_ae] with s hs hm
      rw [uIoc_of_le ht.1] at hm; have hsm : s ∈ Set.Icc 0 T := ⟨hm.1.le, hm.2.trans ht.2⟩
      change (v s).1 = (x 0).2 - γ * s; rw [hs hsm, hx2_eq s hsm]
    have hftc : ∫ s in (0 : ℝ)..t, ((x 0).2 - γ * s) = (x 0).2 * t - γ * t ^ 2 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ (quadrantISol γ (x 0) s).1) (f' := fun s ↦ (x 0).2 - γ * s)
        (fun s _ ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_quadrantISol γ (x 0) s)).congr_deriv (by simp [quadrantISol_def]))
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
      simp only [quadrantISol_def, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
        add_zero] at h; linarith
    have h0 := congrArg p₁ (hrep t ht)
    rw [map_add, ← p₁.intervalIntegral_comp_comm (hv.mono_set hsub), hc, hftc] at h0
    change (x t).1 = (x 0).1 + ((x 0).2 * t - γ * t ^ 2 / 2) at h0; linarith
  have heq : Set.EqOn x (quadrantISol γ (x 0)) (Set.Icc 0 T) := fun t ht ↦
    Prod.ext (by rw [hx1_eq t ht, quadrantISol_def]) (by rw [hx2_eq t ht, quadrantISol_def])
  refine ⟨heq, (le_div_iff₀ hγ).mpr ?_⟩
  have hT2 := (hxI T (right_mem_Icc.mpr hT)).2
  rw [heq (right_mem_Icc.mpr hT), quadrantISol_def] at hT2; linarith

/-- Along `[0, -x₀.2 / γ]` (`0 < γ`, `x₀.1 ≤ 0`, `x₀.2 ≤ 0`), `quadrantIIISol γ x₀ t` remains in
closed quadrant III (`x₁ ≤ 0 ∧ x₂ ≤ 0`) and hence in `quadrantU`. -/
theorem quadrantIIISol_mem_quadrantU_on_Icc {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hx1 : x₀.1 ≤ 0) (hx2 : x₀.2 ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 (-x₀.2 / γ)) :
    (quadrantIIISol γ x₀ t).1 ≤ 0 ∧ (quadrantIIISol γ x₀ t).2 ≤ 0 ∧
      quadrantIIISol γ x₀ t ∈ quadrantU := by
  have hn := quadrantISol_mem_quadrantU_on_Icc hγ (x₀ := -x₀) (neg_nonneg.mpr hx1)
    (neg_nonneg.mpr hx2) ht
  exact ⟨by simpa [quadrantIIISol_def, Prod.fst_neg] using neg_nonpos.mpr hn.1,
    by simpa [quadrantIIISol_def, Prod.snd_neg] using neg_nonpos.mpr hn.2.1,
    by simpa [quadrantIIISol_def, neg_mem_quadrantU_iff] using hn.2.2⟩

/-- Endpoint evaluation of `quadrantIIISol` at `T_{U_-} = -x₀.2 / γ`. -/
theorem quadrantIIISol_at_transientTime {γ : ℝ} (hγ : 0 < γ) (x₀ : ℝ × ℝ) :
    (quadrantIIISol γ x₀ (-x₀.2 / γ)).2 = 0 ∧
      (quadrantIIISol γ x₀ (-x₀.2 / γ)).1 = x₀.1 - x₀.2 ^ 2 / (2 * γ) := by
  have hn := quadrantISol_at_transientTime hγ (-x₀)
  simp only [Prod.fst_neg, Prod.snd_neg, neg_sq] at hn
  refine ⟨by simp [quadrantIIISol_def, Prod.snd_neg, hn.1], ?_⟩
  simp only [quadrantIIISol_def, Prod.fst_neg]; linarith [hn.2]

/-- Finite-horizon Filippov inclusion verification for `quadrantIIISol` on `[0, -x₀.2 / γ]`. -/
theorem isNonautDiffInclusionSolOn_quadrantIIISol {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hx1 : x₀.1 ≤ 0) (hx2 : x₀.2 ≤ 0) :
    ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 (-x₀.2 / γ)
      (quadrantIIISol γ x₀) := by
  have hs := isNonautDiffInclusionSolOn_quadrantISol hγ (x₀ := -x₀) (neg_nonneg.mpr hx1)
    (neg_nonneg.mpr hx2)
  simpa [Prod.snd_neg, quadrantIIISol_def] using solOn_neg hs

/-- Uniqueness in closed quadrant III on `[0, T]`. -/
theorem eqOn_quadrantIIISol_of_mem_quadrantIII {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 T x)
    (hx0 : x 0 ≠ 0) (hxIII : ∀ t ∈ Set.Icc 0 T, (x t).1 ≤ 0 ∧ (x t).2 ≤ 0) :
    Set.EqOn x (quadrantIIISol γ (x 0)) (Set.Icc 0 T) ∧ T ≤ -(x 0).2 / γ := by
  have hn := eqOn_quadrantISol_of_mem_quadrantI hγ hT (solOn_neg hx)
    (by simpa using neg_ne_zero.mpr hx0)
    (fun t ht ↦ ⟨neg_nonneg.mpr (hxIII t ht).1, neg_nonneg.mpr (hxIII t ht).2⟩)
  refine ⟨fun t ht ↦ ?_, by simpa [Prod.snd_neg] using hn.2⟩
  have hte := hn.1 ht; simp only [Pi.neg_apply] at hte; rw [quadrantIIISol_def, ← hte, neg_neg]

private lemma eqOn_quadrantISol_of_isModifiedQCSol {γ : ℝ} (hγ : 0 < γ) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ 0 x) (hx1 : 0 ≤ (x 0).1) (hx2 : 0 ≤ (x 0).2) :
    Set.EqOn x (quadrantISol γ (x 0)) (Set.Icc 0 ((x 0).2 / γ)) := by
  rcases eq_or_lt_of_le hx2 with h0 | hx2_pos
  · intro t ht; rw [← h0, zero_div, Set.Icc_self, Set.mem_singleton_iff] at ht
    rw [ht, quadrantISol_zero]
  · let T := (x 0).2 / γ; have hT : 0 < T := div_pos hx2_pos hγ
    have hx0_ne : x 0 ≠ 0 := fun h ↦ by rw [h, Prod.snd_zero] at hx2_pos; exact lt_irrefl 0 hx2_pos
    let S : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, 0 ≤ (x s).1 ∧ 0 ≤ (x s).2}
    have h0m : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hT.le, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1]; exact ⟨hx1, hx2⟩⟩
    have hbdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩; let t₀ := sSup S
    have ht₀_ge : 0 ≤ t₀ := le_csSup hbdd h0m
    have ht₀_le : t₀ ≤ T := csSup_le ⟨0, h0m⟩ fun _ ht ↦ ht.1.2
    have ht₀_sub : ∀ s ∈ Set.Ico 0 t₀, 0 ≤ (x s).1 ∧ 0 ≤ (x s).2 := fun s hs ↦ by
      obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hbdd ⟨0, h0m⟩).mp hs.2; exact htS.2 s ⟨hs.1, hst.le⟩
    have ht₀_at : 0 ≤ (x t₀).1 ∧ 0 ≤ (x t₀).2 := by
      rcases ht₀_ge.eq_or_lt with h0 | hp
      · rw [← h0]; exact ⟨hx1, hx2⟩
      · have htd := tendsto_nhdsLT_of_contOn hp hx.continuousOn
        have hev := eventually_of_mem (Ico_mem_nhdsLT_pos hp) ht₀_sub
        exact ⟨ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp htd)
            (hev.mono fun _ h ↦ h.1),
          ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp htd) (hev.mono fun _ h ↦ h.2)⟩
    have ht₀_mem : t₀ ∈ S := ⟨⟨ht₀_ge, ht₀_le⟩, fun s hs ↦
      hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht₀_at) (fun hlt ↦ ht₀_sub s ⟨hs.1, hlt⟩)⟩
    have ht₀_eq : t₀ = T := by
      by_contra hne; have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le hne
      have hx_eq_t₀ : Set.EqOn x (quadrantISol γ (x 0)) (Set.Icc 0 t₀) := by
        rcases ht₀_ge.eq_or_lt with h0 | hp
        · intro s hs; rw [le_antisymm (hs.2.trans_eq h0.symm) hs.1, quadrantISol_zero]
        · exact (eqOn_quadrantISol_of_mem_quadrantI hγ ht₀_ge
            ((isModifiedQCSol_iff.mp hx).2 t₀ hp) hx0_ne ht₀_mem.2).1
      have hxt₀_p : 0 < (x t₀).2 := by
        rw [hx_eq_t₀ (right_mem_Icc.mpr ht₀_ge), quadrantISol_def]
        have : γ * t₀ < (x 0).2 := by rw [mul_comm]; exact (lt_div_iff₀ hγ).mp ht₀_lt
        linarith
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((continuous_snd.continuousAt.comp_continuousWithinAt
          (hx.continuousOn t₀ (mem_Ici.mpr ht₀_ge))).eventually (isOpen_Ioi.mem_nhds hxt₀_p))
      let δ' := min (δ / 2) (T - t₀); have hδ' : 0 < δ' := lt_min (half_pos hδ) (sub_pos.mpr ht₀_lt)
      have hpseg : ∀ u ∈ Set.Icc t₀ (t₀ + δ'), 0 < (x u).2 := fun u hu ↦
        hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
                 exact (sub_le_iff_le_add'.mpr hu.2).trans_lt
                   ((min_le_left _ _).trans_lt (half_lt_self hδ)),
          mem_Ici.mpr (ht₀_ge.trans hu.1)⟩
      have hfst_ac := isACOn_of_acInt (by linarith : t₀ ≤ t₀ + δ')
        (acInt_clm (ContinuousLinearMap.fst ℝ ℝ ℝ) (by linarith : t₀ ≤ t₀ + δ')
          (((isModifiedQCSol_iff.mp hx).2 (t₀ + δ') (by linarith)).mono ht₀_ge
            (by linarith) le_rfl).isAbsolutelyContinuousOn)
      have hfst_mono : ∀ s ∈ Set.Icc t₀ (t₀ + δ'), (x t₀).1 ≤ (x s).1 := fun s hs ↦ by
        obtain ⟨w, hw, hwr⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hfst_ac
        have hsub_ac : ODE.IsAbsolutelyContinuousOn (fun u ↦ -(x u).1) t₀ s := by
          refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨-w,
            (hw.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le (by linarith)]
                             exact Icc_subset_Icc_right hs.2)).neg, fun r hr ↦ ?_⟩
          have hr' := hwr r ⟨hr.1, hr.2.trans hs.2⟩
          change (x r).1 = (x t₀).1 + ∫ s in t₀..r, w s at hr'
          simp only [Pi.neg_apply, intervalIntegral.integral_neg]; linarith
        have hae_np : ∀ᵐ u ∂(volume.restrict (Set.Icc t₀ s)), deriv (fun r ↦ -(x r).1) u ≤ 0 := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Set.Icc_subset_Icc ht₀_ge hs.2) (hx.ae_hasDerivAt_mem (by linarith : 0 ≤ t₀ + δ')),
            ae_restrict_mem measurableSet_Icc] with u ⟨hdu, hm⟩ hum
          obtain ⟨h1, _, _⟩ := mem_modifiedQCInclusion_iff.mp hm
          have hd1 : HasDerivAt (fun r ↦ -(x r).1) (-(x u).2) u :=
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdu).congr_deriv
              h1).fun_neg
          rw [hd1.deriv]; linarith [hpseg u ⟨hum.1, hum.2.trans hs.2⟩]
        have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hs.1 hsub_ac hae_np
        change -(x s).1 ≤ -(x t₀).1 at hle; linarith
      have ht₁_mem : t₀ + δ' ∈ S := ⟨⟨by linarith, by linarith [min_le_right (δ / 2) (T - t₀)]⟩,
        fun s hs ↦ (le_or_gt s t₀).elim (fun hle ↦ ht₀_mem.2 s ⟨hs.1, hle⟩) fun hgt ↦
          ⟨(ht₀_mem.2 t₀ ⟨ht₀_ge, le_rfl⟩).1.trans (hfst_mono s ⟨hgt.le, hs.2⟩),
            (hpseg s ⟨hgt.le, hs.2⟩).le⟩⟩
      linarith [le_csSup hbdd ht₁_mem]
    rw [ht₀_eq] at ht₀_mem
    exact (eqOn_quadrantISol_of_mem_quadrantI hγ hT.le ((isModifiedQCSol_iff.mp hx).2 T hT)
      hx0_ne ht₀_mem.2).1

/-- Unified reaching-time theorem on `quadrantU` (`\label{sec:3:sub:1}`, `\label{eq:3:6}`). -/
theorem sol_quadrantU_reaches_x1_axis {γ : ℝ} (hγ : 0 < γ) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ 0 x) (hxU : x 0 ∈ quadrantU) :
    let T := transientTimeU γ (x 0)
    0 ≤ T ∧ (x T).2 = 0 ∧ |(x T).1| = |(x 0).1| + (x 0).2 ^ 2 / (2 * γ) ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ quadrantU ∧ |controlLaw γ (x t)| ≤ γ) ∧
      (0 ≤ (x 0).1 ∧ 0 ≤ (x 0).2 → Set.EqOn x (quadrantISol γ (x 0)) (Set.Icc 0 T)) ∧
      ((x 0).1 ≤ 0 ∧ (x 0).2 ≤ 0 → Set.EqOn x (quadrantIIISol γ (x 0)) (Set.Icc 0 T)) := by
  intro T; have hT_nn := transientTimeU_nonneg hγ.le (x 0)
  rcases mem_quadrantU_iff_quadrants.mp hxU with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have hT_eq := transientTimeU_eq_of_snd_nonneg (γ := γ) hx2
    have heq : Set.EqOn x (quadrantISol γ (x 0)) (Set.Icc 0 T) := by
      dsimp only [T]; rw [hT_eq]; exact eqOn_quadrantISol_of_isModifiedQCSol hγ hx hx1 hx2
    have hTe := quadrantISol_at_transientTime hγ (x 0); rw [← hT_eq] at hTe
    have hT1 : 0 ≤ (x T).1 := by rw [heq (right_mem_Icc.mpr hT_nn), hTe.2]; positivity
    refine ⟨hT_nn, by rw [heq (right_mem_Icc.mpr hT_nn), hTe.1],
      by rw [abs_of_nonneg hT1, abs_of_nonneg hx1, heq (right_mem_Icc.mpr hT_nn), hTe.2],
      fun t ht ↦ ?_, fun _ ↦ heq, fun ⟨h1n, h2n⟩ ↦ ?_⟩
    · have hU := (quadrantISol_mem_quadrantU_on_Icc hγ hx1 hx2 (by rwa [← hT_eq])).2.2
      rw [← heq ht] at hU; exact ⟨hU, abs_controlLaw_le_on_U hγ.le hU⟩
    · have h0 : x 0 = 0 := Prod.ext (le_antisymm h1n hx1) (le_antisymm h2n hx2)
      intro t ht; have hT0 : T = 0 := by simp [T, transientTimeU_def, h0]
      rw [hT0, Set.Icc_self, Set.mem_singleton_iff] at ht; subst ht; simp [h0]
  · have hT_eq := transientTimeU_eq_of_snd_nonpos (γ := γ) hx2
    have heqn : Set.EqOn (-x) (quadrantISol γ (-x 0)) (Set.Icc 0 T) := by
      have h := eqOn_quadrantISol_of_isModifiedQCSol hγ (by simpa only [neg_zero] using hx.neg)
        (neg_nonneg.mpr hx1) (neg_nonneg.mpr hx2)
      simpa only [Pi.neg_apply, Prod.snd_neg, ← hT_eq] using h
    have heq : Set.EqOn x (quadrantIIISol γ (x 0)) (Set.Icc 0 T) := fun t ht ↦ by
      have h := heqn ht; simp only [Pi.neg_apply] at h; rw [quadrantIIISol_def, ← h, neg_neg]
    have hTe := quadrantIIISol_at_transientTime hγ (x 0); rw [← hT_eq] at hTe
    have hT1 : (x T).1 ≤ 0 := by
      rw [heq (right_mem_Icc.mpr hT_nn), hTe.2]
      linarith [show 0 ≤ (x 0).2 ^ 2 / (2 * γ) by positivity]
    refine ⟨hT_nn, by rw [heq (right_mem_Icc.mpr hT_nn), hTe.1], ?_,
      fun t ht ↦ ?_, fun ⟨h1p, h2p⟩ ↦ ?_, fun _ ↦ heq⟩
    · rw [abs_of_nonpos hT1, abs_of_nonpos hx1, heq (right_mem_Icc.mpr hT_nn), hTe.2]; ring
    · have hU := (quadrantIIISol_mem_quadrantU_on_Icc hγ hx1 hx2 (by rwa [← hT_eq])).2.2
      rw [← heq ht] at hU; exact ⟨hU, abs_controlLaw_le_on_U hγ.le hU⟩
    · have h0 : x 0 = 0 := Prod.ext (le_antisymm hx1 h1p) (le_antisymm hx2 h2p)
      intro t ht; have hT0 : T = 0 := by simp [T, transientTimeU_def, h0]
      rw [hT0, Set.Icc_self, Set.mem_singleton_iff] at ht; subst ht; simp [h0]

end QuadrantUAnalytic

end Papers.arxiv_2512_05727
