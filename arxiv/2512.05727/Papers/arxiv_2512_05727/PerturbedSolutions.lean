module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_05727.SwitchedLyapunov

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Perturbed Equilibrium Uniqueness, `V_old`, and Finite-Time Exit from `U`

Formalization of the first half of the perturbed analysis (`‖d‖_∞ ≤ D`) from Ruderman and
Efimov (`arXiv:2512.05727v1`, Section 4 and Section 4.1):

1. **Equilibrium uniqueness and energy failure under disturbances** (`\label{sec:4}`, lines
   277–288): for `0 ≤ D < γ` and `IsBoundedMeasurableDisturbance D d`, the origin is the unique
   constant equilibrium of `modifiedQCInclusion γ d`, whereas `unperturbedEnergy γ` need not be
   nonincreasing when `d ≠ 0` (`perturbed_energy_not_nonincreasing_witness`).
2. **Previous Lyapunov function `V_old` and gain threshold `\gamma_{old}`** (`\label{eq:gamma_old}`,
   `\label{eq:V_old}`, lines 289–312): positive definiteness of `lyapunovVOld` for
   `ε ∈ (0, 2 / 3)` and failure of monotonicity on `quadrantU` (`lyapunovVOld_not_antitone_on_U`).
3. **Solution-based exit from `quadrantU`** (`\label{sec:4}`, lines 338–367):
   - Instantaneous exit from the punctured `x₁`-axis into `quadrantC` and instantaneous entry from
     the punctured `x₂`-axis into `interior quadrantU` under `0 ≤ D < γ`.
   - Time-domain velocity estimates `|x₂(0)| - (γ + D) t ≤ |x₂(t)| ≤ |x₂(0)| - (γ - D) t` on
     `quadrantU` and exit-time bounds `|x₂(0)| / (γ + D) ≤ T_U ≤ |x₂(0)| / (γ - D)`
     (`perturbed_quadrantU_snd_bounds`, `perturbed_exits_quadrantU_finite_time`).

## Main declarations

- `Papers.«arxiv-2512.05727».isModifiedQCSol_zero_of_disturbance`,
  `Papers.«arxiv-2512.05727».eq_zero_of_isModifiedQCSol_const`,
  `Papers.«arxiv-2512.05727».perturbed_energy_not_nonincreasing_witness`.
- `Papers.«arxiv-2512.05727».gammaOldThreshold`, `Papers.«arxiv-2512.05727».lyapunovVOld`,
  `Papers.«arxiv-2512.05727».lyapunovVOld_eq_quadForm`,
  `Papers.«arxiv-2512.05727».lyapunovVOld_pos_of_ne_zero`,
  `Papers.«arxiv-2512.05727».lyapunovVOld_not_antitone_on_U`.
- `Papers.«arxiv-2512.05727».perturbed_instantaneous_exit_from_x1_axis`,
  `Papers.«arxiv-2512.05727».perturbed_instantaneous_entry_from_x2_axis`,
  `Papers.«arxiv-2512.05727».perturbed_quadrantU_snd_bounds`,
  `Papers.«arxiv-2512.05727».perturbed_exits_quadrantU_finite_time`.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{sec:4}` (lines 277–288): `isModifiedQCSol_zero_of_disturbance`,
    `eq_zero_of_isModifiedQCSol_const`, `perturbed_energy_not_nonincreasing_witness`.
  - `\label{eq:gamma_old}`, `\label{eq:V_old}` (lines 289–312): `gammaOldThreshold`,
    `lyapunovVOld`, `lyapunovVOld_eq_quadForm`, `lyapunovVOld_pos_of_ne_zero`,
    `lyapunovVOld_not_antitone_on_U`.
  - `\label{sec:4}` (Section 4.1, lines 338–367): `perturbed_instantaneous_exit_from_x1_axis`,
    `perturbed_instantaneous_entry_from_x2_axis`, `perturbed_quadrantU_snd_bounds`,
    `perturbed_exits_quadrantU_finite_time`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

/-! ## 1. Perturbed Equilibrium Uniqueness and Energy Non-Monotonicity -/

section PerturbedEquilibrium

lemma isACOn_of_acInt_p {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) : ODE.IsAbsolutelyContinuousOn f a b := by
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨deriv f, hf.intervalIntegrable_deriv, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  linarith [(hf.mono hsub).integral_deriv_eq_sub]

lemma ac_intervalIntegrable_deriv_p {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ODE.IsAbsolutelyContinuousOn f a b) : IntervalIntegrable (deriv f) volume a b := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hf
  refine hv.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep)] with t ht htm
  exact (ht (Ioc_subset_Icc_self htm)).deriv.symm

lemma ac_integral_deriv_eq_sub_p {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ODE.IsAbsolutelyContinuousOn f a b) : ∫ s in a..b, deriv f s = f b - f a := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hf
  have hcongr : ∫ s in a..b, deriv f s = ∫ s in a..b, v s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep)] with t ht htm
    exact (ht (Ioc_subset_Icc_self htm)).deriv
  linarith [hcongr, hrep b (right_mem_Icc.mpr hab)]

lemma ac_trans_p {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf₁ : ODE.IsAbsolutelyContinuousOn f a c) (hf₂ : ODE.IsAbsolutelyContinuousOn f c b) :
    ODE.IsAbsolutelyContinuousOn f a b := by
  obtain ⟨v₁, hv₁, hrep₁⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hf₁
  obtain ⟨v₂, hv₂, hrep₂⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hf₂
  let v : ℝ → ℝ := fun s ↦ if s ≤ c then v₁ s else v₂ s
  have hv_ac : IntervalIntegrable v volume a c :=
    hv₁.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
      Eventually.of_forall fun u hu ↦ by rw [uIoc_of_le hac] at hu; exact (ite_eq_left hu.2).symm
  have hv_cb : IntervalIntegrable v volume c b :=
    hv₂.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
      Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hcb] at hu; exact (ite_eq_right (not_le_of_gt hu.1)).symm
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_ac.trans hv_cb, fun t ht ↦ ?_⟩
  rcases le_or_gt t c with htc | hct
  · have hsub : uIcc a t ⊆ uIcc a c := by
      rw [uIcc_of_le ht.1, uIcc_of_le hac]; exact Icc_subset_Icc_right htc
    have hcongr : ∫ s in a..t, v s = ∫ s in a..t, v₁ s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      exact Eventually.of_forall fun s hs ↦ ite_eq_left (hs.2.trans htc)
    rw [hcongr]; exact hrep₁ t ⟨ht.1, htc⟩
  · have hsub : uIcc c t ⊆ uIcc c b := by
      rw [uIcc_of_le hct.le, uIcc_of_le hcb]; exact Icc_subset_Icc_right ht.2
    have hcongr1 : ∫ s in a..c, v s = ∫ s in a..c, v₁ s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hac]
      exact Eventually.of_forall fun s hs ↦ ite_eq_left hs.2
    have hcongr : ∫ s in c..t, v s = ∫ s in c..t, v₂ s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hct.le]
      exact Eventually.of_forall fun s hs ↦ ite_eq_right (not_le_of_gt hs.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hv_ac (hv_cb.mono_set hsub)
    have h1 := hrep₁ c (right_mem_Icc.mpr hac)
    have h2 := hrep₂ t ⟨hct.le, ht.2⟩
    linarith

lemma acInt_clm_p (L : ℝ × ℝ →L[ℝ] ℝ) {x : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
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

lemma acInt_const_mul_p (c : ℝ) {u : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ c * u t) a b :=
  ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).mul hu

lemma acInt_sqrt_of_pos_p {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hpos : ∀ t ∈ Set.Icc a b, 0 < f t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (f t)) a b := by
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    (hf.continuousOn'.mono (by rw [uIcc_of_le hab]))
  have hc_pos : 0 < f c := hpos c hc_mem
  have hsqc_pos : 0 < 2 * Real.sqrt (f c) := by positivity
  let K : NNReal := ⟨(2 * Real.sqrt (f c))⁻¹, by positivity⟩
  have hlip : LipschitzOnWith K Real.sqrt (Set.Ici (f c)) := by
    refine LipschitzOnWith.of_dist_le_mul fun a' ha' b' hb' ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsum_ge : 2 * Real.sqrt (f c) ≤ Real.sqrt a' + Real.sqrt b' := by
      have h1 := Real.sqrt_le_sqrt ha'
      have h2 := Real.sqrt_le_sqrt hb'
      linarith
    have hdiff_eq : (Real.sqrt a' - Real.sqrt b') * (Real.sqrt a' + Real.sqrt b') = a' - b' := by
      calc (Real.sqrt a' - Real.sqrt b') * (Real.sqrt a' + Real.sqrt b')
          = Real.sqrt a' ^ 2 - Real.sqrt b' ^ 2 := by ring
        _ = a' - b' := by
              rw [Real.sq_sqrt (hc_pos.le.trans ha'), Real.sq_sqrt (hc_pos.le.trans hb')]
    have hsum_pos : 0 < Real.sqrt a' + Real.sqrt b' := by linarith
    have habs_eq : |Real.sqrt a' - Real.sqrt b'| = |a' - b'| / (Real.sqrt a' + Real.sqrt b') := by
      rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hdiff_eq]
    rw [habs_eq, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hsqc_pos hsum_ge) (abs_nonneg _)
  exact hlip.comp_absolutelyContinuousOnInterval
    (fun s hs ↦ by rw [uIcc_of_le hab] at hs; exact hc_min hs) hf

lemma deriv_nonneg_fn_at_zero_le_zero {f : ℝ → ℝ} (hf_nn : ∀ s ≥ 0, 0 ≤ f s)
    {t : ℝ} (ht : 0 < t) (hft : f t = 0) : deriv f t ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ f t
  · have hmin : IsLocalMin f t :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        rw [hft]; exact hf_nn s hs.le
    rw [hmin.deriv_eq_zero]
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- The origin `t ↦ (0, 0)` is a global Filippov solution of `modifiedQCInclusion γ d` for every
disturbance bounded a.e. by `D ≤ γ`. -/
theorem isModifiedQCSol_zero_of_disturbance {γ D : ℝ} (hD : D ≤ γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) :
    IsModifiedQCSol γ d 0 := by
  refine isModifiedQCSol_zero ?_
  have hd_ae := (isBoundedMeasurableDisturbance_iff.mp hd).2
  rw [ae_restrict_iff' measurableSet_Ici] at hd_ae ⊢
  filter_upwards [hd_ae] with t htd ht0
  exact (htd ht0).trans hD

/-- **Equilibrium uniqueness under perturbation** (`\label{sec:4}`, lines 277–281): for `0 ≤ D < γ`
and `IsBoundedMeasurableDisturbance D d`, the only constant trajectory `fun _ ↦ x₀` solving
`modifiedQCInclusion γ d` is `x₀ = 0`. -/
theorem eq_zero_of_isModifiedQCSol_const {γ D : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x₀ : ℝ × ℝ}
    (hx : IsModifiedQCSol γ d (fun _ ↦ x₀)) : x₀ = 0 := by
  have hae := hx.ae_hasDerivAt_mem zero_le_one
  have haed := hd.ae_abs_le_Icc (T := 1)
  have _hne : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 1)) h0
    simp at h1⟩
  obtain ⟨t, ⟨_, hmem⟩, hdt_le⟩ := (hae.and haed).exists
  have h0 : deriv (fun _ : ℝ ↦ x₀) t = (0, 0) := (hasDerivAt_const t x₀).deriv
  rw [h0] at hmem
  obtain ⟨h1, s, hs, h2⟩ := mem_modifiedQCInclusion_iff.mp hmem
  have hx2 : x₀.2 = 0 := h1.symm
  have hx1 : x₀.1 = 0 := by
    by_contra hx1_ne
    have hs_eq : s = ODE.scalarSgn x₀.1 := by
      rcases lt_or_gt_of_ne hx1_ne with hn | hp
      · rw [ODE.setValuedSgn_of_neg hn, Set.mem_singleton_iff] at hs
        rw [ODE.scalarSgn_of_neg hn]; exact hs
      · rw [ODE.setValuedSgn_of_pos hp, Set.mem_singleton_iff] at hs
        rw [ODE.scalarSgn_of_pos hp]; exact hs
    have hdamp : dampingTerm x₀ = 0 :=
      dampingTerm_eq_zero_of_mem_quadrantU (by rw [mem_quadrantU_iff, hx2, mul_zero])
    rw [hs_eq, hdamp, sub_zero] at h2
    have habs_s : |ODE.scalarSgn x₀.1| = 1 := by
      rcases lt_or_gt_of_ne hx1_ne with hn | hp
      · rw [ODE.scalarSgn_of_neg hn, abs_neg, abs_one]
      · rw [ODE.scalarSgn_of_pos hp, abs_one]
    have hdt_eq : d t = γ * ODE.scalarSgn x₀.1 := by linarith
    have habs_d : |d t| = γ := by
      rw [hdt_eq, abs_mul, habs_s, mul_one, abs_of_pos ((hd.nonneg).trans_lt hγ)]
    linarith
  exact Prod.ext hx1 hx2

/-- **Non-sign-definiteness of unperturbed energy under disturbances** (`\label{sec:4}`, lines
283–288): for `D = 1`, `γ = 2` (`0 < D < γ`), and constant disturbance `d ≡ 1`, the trajectory
`x(t) = (1 + t - t^2 / 2, 1 - t)` solves `modifiedQCInclusion 2 d` on `[0, 1]` and satisfies
`unperturbedEnergy 2 (x 0) = 5 / 2 < 3 = unperturbedEnergy 2 (x 1)`. -/
theorem perturbed_energy_not_nonincreasing_witness :
    let D : ℝ := 1
    let γ : ℝ := 2
    let d : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ × ℝ := fun t ↦ (1 + t - t ^ 2 / 2, 1 - t)
    0 < D ∧ D < γ ∧ IsBoundedMeasurableDisturbance D d ∧
      ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ d) 0 1 x ∧
      unperturbedEnergy γ (x 0) < unperturbedEnergy γ (x 1) := by
  intro D γ d x
  have hd : IsBoundedMeasurableDisturbance D d := by
    rw [isBoundedMeasurableDisturbance_iff]
    exact ⟨measurable_const.aestronglyMeasurable,
      Eventually.of_forall fun _ ↦ by norm_num [D, d]⟩
  have hsol : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ d) 0 1 x := by
    refine isNonautDiffInclusionSolOn_modifiedQC_of_hasDerivAt_off_countable zero_lt_one
      (by dsimp only [x]; fun_prop) Set.countable_empty (fun t ht ↦ ?_) ?_
    · have hU : x t ∈ quadrantU := by
        rw [mem_quadrantU_iff]; dsimp only [x]
        have h1 : 0 < 1 + t - t ^ 2 / 2 := by nlinarith [ht.1.1, ht.1.2]
        have h2 : 0 ≤ 1 - t := by linarith [ht.1.2]
        exact mul_nonneg h1.le h2
      have hx1 : 0 < (x t).1 := by dsimp only [x]; nlinarith [ht.1.1, ht.1.2]
      rw [controlLaw_eq_of_mem_quadrantU hU, ODE.scalarSgn_of_pos hx1]
      have hd1 : HasDerivAt (fun s ↦ 1 + s - s ^ 2 / 2) (1 - t) t := by
        have ha : HasDerivAt (fun s ↦ 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).congr_deriv (by simp)
        have hb : HasDerivAt (fun s ↦ s ^ 2 / 2) t t :=
          (((hasDerivAt_id t).pow 2).div_const 2).congr_deriv (by norm_num)
        exact (ha.fun_sub hb).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by simp)
      have hprod := hd1.prodMk hd2
      have hvals : ((1 - t, -1) : ℝ × ℝ) = (1 - t, -2 * 1 + 1) := by ext <;> norm_num
      rw [← hvals]
      exact hprod
    · have hc : ContinuousOn (fun t ↦ ((x t).2, controlLaw γ (x t) + d t)) (Set.Icc 0 1) :=
        (continuous_snd.comp_continuousOn (by dsimp only [x]; fun_prop)).prodMk
          (((continuous_const (y := (-2 : ℝ))).add
            (continuous_const (y := (1 : ℝ)))).continuousOn.congr fun t ht ↦ ?_)
      · exact hc.intervalIntegrable_of_Icc zero_le_one
      · have hU : x t ∈ quadrantU := by
          rw [mem_quadrantU_iff]; dsimp only [x]
          have h1 : 0 < 1 + t - t ^ 2 / 2 := by nlinarith [ht.1, ht.2]
          have h2 : 0 ≤ 1 - t := by linarith [ht.2]
          exact mul_nonneg h1.le h2
        have hx1 : 0 < (x t).1 := by dsimp only [x]; nlinarith [ht.1, ht.2]
        rw [controlLaw_eq_of_mem_quadrantU hU, ODE.scalarSgn_of_pos hx1]
        dsimp only [γ, d]; norm_num
  have hE0 : unperturbedEnergy γ (x 0) = 5 / 2 := by
    rw [unperturbedEnergy_def]; dsimp only [γ, x]; norm_num
  have hE1 : unperturbedEnergy γ (x 1) = 3 := by
    rw [unperturbedEnergy_def]; dsimp only [γ, x]; norm_num
  refine ⟨by norm_num [D], by norm_num [D, γ], hd, hsol, by linarith⟩

end PerturbedEquilibrium

/-! ## 2. Previous Lyapunov Function `V_old` and Threshold `\gamma_{old}` -/

section PreviousLyapunov

/-- Gain threshold `\gamma_{old}(D) = D^{3/2} + D + 1/2` from `\label{eq:gamma_old}` (line 293). -/
noncomputable def gammaOldThreshold (D : ℝ) : ℝ := D ^ (3 / 2 : ℝ) + D + 1 / 2

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».gammaOldThreshold`. -/
theorem gammaOldThreshold_def (D : ℝ) :
    gammaOldThreshold D = D ^ (3 / 2 : ℝ) + D + 1 / 2 := rfl

/-- `gammaOldThreshold D ≥ 1 / 2` whenever `0 ≤ D`. -/
theorem half_le_gammaOldThreshold {D : ℝ} (hD : 0 ≤ D) : 1 / 2 ≤ gammaOldThreshold D := by
  rw [gammaOldThreshold_def]
  have h1 : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
  linarith

/-- Previous Lyapunov function candidate `V_{old}(x)` from `\label{eq:V_old}` (line 297). -/
noncomputable def lyapunovVOld (γ ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  γ * |x.1| + ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».lyapunovVOld`. -/
theorem lyapunovVOld_def (γ ε : ℝ) (x : ℝ × ℝ) :
    lyapunovVOld γ ε x =
      γ * |x.1| + ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2 := rfl

/-- `lyapunovVOld γ ε` vanishes at the origin. -/
@[simp]
theorem lyapunovVOld_zero (γ ε : ℝ) : lyapunovVOld γ ε 0 = 0 := by
  simp [lyapunovVOld_def]

/-- Exact quadratic-form identity `\frac{1}{2} \xi^\top \begin{bmatrix} 2\gamma & \varepsilon \\
\varepsilon & 1 \end{bmatrix} \xi` for `lyapunovVOld γ ε`. -/
theorem lyapunovVOld_eq_quadForm (γ ε : ℝ) (x : ℝ × ℝ) :
    lyapunovVOld γ ε x =
      (1 / 2 : ℝ) * (xiVec x).1 * (2 * γ * (xiVec x).1 + ε * (xiVec x).2) +
        (1 / 2 : ℝ) * (xiVec x).2 * (ε * (xiVec x).1 + 1 * (xiVec x).2) := by
  have hsq : (xiVec x).1 ^ 2 = |x.1| := by
    rw [xiVec_def, mul_pow, Real.sq_sqrt (abs_nonneg x.1)]
    rcases lt_trichotomy x.1 0 with hn | h0 | hp
    · rw [ODE.scalarSgn_of_neg hn]; ring
    · simp [h0]
    · rw [ODE.scalarSgn_of_pos hp]; ring
  rw [lyapunovVOld_def, xiVec_def]
  rw [xiVec_def] at hsq
  calc γ * |x.1| + ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2
      = γ * (Real.sqrt |x.1| * ODE.scalarSgn x.1) ^ 2 +
          ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2 := by rw [hsq]
    _ = (1 / 2 : ℝ) * (Real.sqrt |x.1| * ODE.scalarSgn x.1) *
          (2 * γ * (Real.sqrt |x.1| * ODE.scalarSgn x.1) + ε * x.2) +
          (1 / 2 : ℝ) * x.2 * (ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) + 1 * x.2) := by ring

/-- Positive definiteness of `lyapunovVOld γ ε` (`\label{eq:V_old}`, line 306): for `1 / 2 < γ`
(in particular for `gammaOldThreshold D < γ` with `0 ≤ D`) and `ε ∈ Set.Ioo 0 (2 / 3)`,
`0 < lyapunovVOld γ ε x` for every `x ≠ 0`. -/
theorem lyapunovVOld_pos_of_ne_zero {γ ε : ℝ} (hγ : 1 / 2 < γ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (2 / 3)) {x : ℝ × ℝ} (hx : x ≠ 0) :
    0 < lyapunovVOld γ ε x := by
  rw [lyapunovVOld_def]
  have habs_s : |ODE.scalarSgn x.1| ≤ 1 := ODE.abs_scalarSgn_le_one x.1
  have hcross : |ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2| ≤
      ε * (Real.sqrt |x.1| * |x.2|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε.1, abs_of_nonneg (Real.sqrt_nonneg |x.1|)]
    have hmul : ε * (Real.sqrt |x.1| * |ODE.scalarSgn x.1|) * |x.2| =
        (ε * Real.sqrt |x.1| * |x.2|) * |ODE.scalarSgn x.1| := by ring
    rw [hmul]
    calc (ε * Real.sqrt |x.1| * |x.2|) * |ODE.scalarSgn x.1|
        ≤ (ε * Real.sqrt |x.1| * |x.2|) * 1 :=
          mul_le_mul_of_nonneg_left habs_s
            (mul_nonneg (mul_nonneg hε.1.le (Real.sqrt_nonneg _)) (abs_nonneg _))
      _ = ε * (Real.sqrt |x.1| * |x.2|) := by ring
  have hamgm : ε * (Real.sqrt |x.1| * |x.2|) ≤ (ε / 2) * |x.1| + (ε / 2) * x.2 ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt |x.1| - |x.2|) ^ 2 := sq_nonneg _
    have hsq1 : Real.sqrt |x.1| ^ 2 = |x.1| := Real.sq_sqrt (abs_nonneg x.1)
    nlinarith [hε.1, sq_abs x.2]
  have hlow : (γ - ε / 2) * |x.1| + ((1 - ε) / 2) * x.2 ^ 2 ≤
      γ * |x.1| + ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2 + x.2 ^ 2 / 2 := by
    linarith [neg_abs_le (ε * (Real.sqrt |x.1| * ODE.scalarSgn x.1) * x.2)]
  have hc1 : 0 < γ - ε / 2 := by linarith [hγ, hε.2]
  have hc2 : 0 < (1 - ε) / 2 := by linarith [hε.2]
  have hpos_sum : 0 < (γ - ε / 2) * |x.1| + ((1 - ε) / 2) * x.2 ^ 2 := by
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := fun h2 ↦ hx (Prod.ext hx1 h2)
      have : 0 < x.2 ^ 2 := sq_pos_of_ne_zero hx2
      rw [hx1, abs_zero, mul_zero, zero_add]
      exact mul_pos hc2 this
    · have : 0 < |x.1| := abs_pos.mpr hx1
      nlinarith [sq_nonneg x.2]
  linarith

/-- Failure of monotonicity of `lyapunovVOld` on `quadrantU` (`\label{sec:4}`, lines 308–311):
for `γ = 2`, `ε = 1 / 2 ∈ (0, 2 / 3)`, and `d = 0`, along `quadrantISol 2 (1 / 16, 1)` (which
remains in `quadrantU` on `[0, 1 / 2]`), `lyapunovVOld 2 (1 / 2)` strictly increases from `t = 0`
to `t = 1 / 8`. -/
theorem lyapunovVOld_not_antitone_on_U :
    let γ : ℝ := 2
    let ε : ℝ := 1 / 2
    let x₀ : ℝ × ℝ := (1 / 16, 1)
    ε ∈ Set.Ioo (0 : ℝ) (2 / 3) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 8), quadrantISol γ x₀ t ∈ quadrantU) ∧
      lyapunovVOld γ ε (quadrantISol γ x₀ 0) < lyapunovVOld γ ε (quadrantISol γ x₀ (1 / 8)) := by
  intro γ ε x₀
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8), quadrantISol γ x₀ t ∈ quadrantU := fun t ht ↦
    (quadrantISol_mem_quadrantU_on_Icc (γ := 2) zero_lt_two (by norm_num [x₀]) (by norm_num [x₀])
      ⟨ht.1, ht.2.trans (by norm_num [x₀])⟩).2.2
  have hv0 : lyapunovVOld γ ε (quadrantISol γ x₀ 0) = 3 / 4 := by
    rw [quadrantISol_zero, lyapunovVOld_def]
    have hs : Real.sqrt |(1 / 16 : ℝ)| = 1 / 4 := by
      rw [abs_of_pos (by norm_num), show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    dsimp only [γ, ε, x₀]
    rw [hs, ODE.scalarSgn_of_pos (by norm_num)]
    norm_num
  have hv1 : lyapunovVOld γ ε (quadrantISol γ x₀ (1 / 8)) =
      5 / 8 + (3 / 64 : ℝ) * Real.sqrt 11 := by
    rw [quadrantISol_def, lyapunovVOld_def]
    dsimp only [γ, ε, x₀]
    have h1 : (1 / 16 : ℝ) + 1 * (1 / 8) - 2 * (1 / 8) ^ 2 / 2 = 11 / 64 := by norm_num
    have h2 : (1 : ℝ) - 2 * (1 / 8) = 3 / 4 := by norm_num
    rw [h1, h2, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 64), ODE.scalarSgn_of_pos (by norm_num),
      mul_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 11),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hsqrt11 : (33 / 10 : ℝ) < Real.sqrt 11 := by
    rw [show (33 / 10 : ℝ) = Real.sqrt ((33 / 10 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num [ε], hmem, ?_⟩
  linarith

end PreviousLyapunov

/-! ## 3. Solution-Based Approach: Axis Crossing and Finite-Time Exit from `U` -/

section SolutionBasedExit

/-- **Instantaneous exit from the punctured `x₁`-axis under bounded disturbance**
(`\label{sec:4}`, lines 348–351): for `0 ≤ D < γ`, `IsBoundedMeasurableDisturbance D d`, and
`IsModifiedQCSol γ d x` with `(x 0).1 ≠ 0` and `(x 0).2 = 0`, `x t ∈ quadrantC` for all
`t ∈ Set.Ioo 0 T` for some `T > 0`. -/
theorem perturbed_instantaneous_exit_from_x1_axis {γ D : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) (hx1 : (x 0).1 ≠ 0) (hx2 : (x 0).2 = 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, x t ∈ quadrantC := by
  have hD_nn : 0 ≤ D := hd.nonneg
  have hgap : 0 < γ - D := sub_pos.mpr hγ
  suffices hpos : ∀ {d' : ℝ → ℝ} {y : ℝ → ℝ × ℝ}, IsBoundedMeasurableDisturbance D d' →
      IsModifiedQCSol γ d' y → 0 < (y 0).1 → (y 0).2 = 0 →
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, y t ∈ quadrantC by
    rcases lt_or_gt_of_ne hx1 with hneg | hgt
    · obtain ⟨T, hT, hC⟩ := hpos hd.neg hx.neg
        (by simpa [Prod.fst_neg] using neg_pos.mpr hneg) (by simp [Prod.snd_neg, hx2])
      exact ⟨T, hT, fun t ht ↦ neg_mem_quadrantC_iff.mp (hC t ht)⟩
    · exact hpos hd hx hgt hx2
  intro d' y hd' hy hy1 hy2
  have hc0 : ContinuousWithinAt y (Set.Ici 0) 0 := hy.continuousOn 0 (mem_Ici.mpr le_rfl)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((continuous_fst.continuousAt.comp_continuousWithinAt hc0).eventually
      (isOpen_Ioi.mem_nhds hy1)).and
    (((continuous_snd.pow 2).sub (continuous_const.mul continuous_fst)).continuousAt
      |>.comp_continuousWithinAt hc0 |>.eventually (isOpen_Iio.mem_nhds
        (by rw [hy2]; nlinarith : (y 0).2 ^ 2 - ((γ - D) / 2) * (y 0).1 < 0))))
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
  have hbd : ∀ u ∈ Set.Icc 0 t, 0 < (y u).1 ∧ (y u).2 ^ 2 < ((γ - D) / 2) * (y u).1 := fun u hu ↦ by
    have h := hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
                       exact hu.2.trans_lt (ht.2.trans (half_lt_self hδ)), hu.1⟩
    exact ⟨h.1, sub_neg.mp h.2⟩
  let g : ℝ → ℝ := fun u ↦ (y u).2 + ((γ - D) / 2) * u
  have hg_ac := isACOn_of_acInt_p ht.1.le
    ((acInt_clm_p (ContinuousLinearMap.snd ℝ ℝ ℝ) ht.1.le (hy.isAbsolutelyContinuousOn ht.1.le)).add
      (acInt_const_mul_p ((γ - D) / 2)
        (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)))
  have hg_np : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 t)), deriv g u ≤ 0 := by
    filter_upwards [hy.ae_hasDerivAt_mem ht.1.le, hd'.ae_abs_le_Icc (T := t),
      ae_restrict_mem measurableSet_Icc] with u ⟨hdu, hmem⟩ hdu_le hum
    have hbu := hbd u hum
    rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d') (t := u) hbu.1.ne',
      Set.mem_singleton_iff] at hmem
    have hdu2 : HasDerivAt (fun s ↦ (y s).2) (controlLaw γ (y u) + d' u) u :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdu).congr_deriv
        (by rw [hmem]; simp)
    have hlin : HasDerivAt (fun s ↦ ((γ - D) / 2) * s) ((γ - D) / 2) u :=
      ((hasDerivAt_id u).const_mul ((γ - D) / 2)).congr_deriv (mul_one _)
    rw [(hdu2.fun_add hlin).deriv]
    have hd_upper : d' u ≤ D := (le_abs_self _).trans hdu_le
    by_cases hyu2 : 0 ≤ (y u).2
    · rw [controlLaw_eq_of_mem_quadrantU (mem_quadrantU_iff.mpr (mul_nonneg hbu.1.le hyu2)),
        ODE.scalarSgn_of_pos hbu.1]; linarith
    · rw [controlLaw_eq_iv hbu.1 (not_le.mp hyu2)]; linarith [(div_lt_iff₀ hbu.1).mpr hbu.2]
  have hgt : (y t).2 + ((γ - D) / 2) * t ≤ (y 0).2 + ((γ - D) / 2) * 0 :=
    ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1.le hg_ac hg_np
  have hy2_neg : (y t).2 < 0 := by rw [hy2] at hgt; nlinarith [ht.1]
  exact mem_quadrantC_iff.mpr (mul_neg_of_pos_of_neg (hbd t (right_mem_Icc.mpr ht.1.le)).1 hy2_neg)

/-- **Instantaneous entry into `interior quadrantU` from the punctured `x₂`-axis**
(`\label{sec:4}`, lines 348–351): for `IsBoundedMeasurableDisturbance D d` and
`IsModifiedQCSol γ d x` with `(x 0).1 = 0` and `(x 0).2 ≠ 0`, `0 < (x t).1 * (x t).2` (hence
`x t ∈ interior quadrantU`) for all `t ∈ Set.Ioo 0 T` for some `T > 0`. -/
theorem perturbed_instantaneous_entry_from_x2_axis {γ D : ℝ} {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) (hx1 : (x 0).1 = 0) (hx2 : (x 0).2 ≠ 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, 0 < (x t).1 * (x t).2 := by
  suffices hpos : ∀ {d' : ℝ → ℝ} {y : ℝ → ℝ × ℝ}, IsBoundedMeasurableDisturbance D d' →
      IsModifiedQCSol γ d' y → (y 0).1 = 0 → 0 < (y 0).2 →
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, 0 < (y t).1 * (y t).2 by
    rcases lt_or_gt_of_ne hx2 with hneg | hgt
    · obtain ⟨T, hT, hU⟩ := hpos hd.neg hx.neg (by simp [Prod.fst_neg, hx1])
        (by simpa [Prod.snd_neg] using neg_pos.mpr hneg)
      exact ⟨T, hT, fun t ht ↦ by simpa [Prod.fst_neg, Prod.snd_neg] using hU t ht⟩
    · exact hpos hd hx hx1 hgt
  intro _ y _ hy hy1 hy2
  have hc0 : ContinuousWithinAt y (Set.Ici 0) 0 := hy.continuousOn 0 (mem_Ici.mpr le_rfl)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((continuous_snd.continuousAt.comp_continuousWithinAt hc0).eventually
      (isOpen_Ioi.mem_nhds (show (y 0).2 / 2 < (y 0).2 by linarith)))
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
  have hy2_ge : ∀ u ∈ Set.Icc 0 t, (y 0).2 / 2 < (y u).2 := fun u hu ↦
    hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
             exact hu.2.trans_lt (ht.2.trans (half_lt_self hδ)), hu.1⟩
  let g : ℝ → ℝ := fun u ↦ -(y u).1 + ((y 0).2 / 2) * u
  have hg_ac := isACOn_of_acInt_p ht.1.le
    (((acInt_clm_p (ContinuousLinearMap.fst ℝ ℝ ℝ) ht.1.le
      (hy.isAbsolutelyContinuousOn ht.1.le)).neg).add
      (acInt_const_mul_p ((y 0).2 / 2)
        (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)))
  have hg_np : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 t)), deriv g u ≤ 0 := by
    filter_upwards [hy.ae_hasDerivAt_mem ht.1.le, ae_restrict_mem measurableSet_Icc]
      with u ⟨hdu, hmem⟩ hum
    obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
    have hdu1 : HasDerivAt (fun s ↦ -(y s).1) (-(y u).2) u :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hdu).congr_deriv h1).fun_neg
    have hlin : HasDerivAt (fun s ↦ ((y 0).2 / 2) * s) ((y 0).2 / 2) u :=
      ((hasDerivAt_id u).const_mul ((y 0).2 / 2)).congr_deriv (mul_one _)
    rw [(hdu1.fun_add hlin).deriv]
    linarith [hy2_ge u hum]
  have hgt : -(y t).1 + ((y 0).2 / 2) * t ≤ -(y 0).1 + ((y 0).2 / 2) * 0 :=
    ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1.le hg_ac hg_np
  have hy1_pos : 0 < (y t).1 := by rw [hy1] at hgt; nlinarith [ht.1]
  exact mul_pos hy1_pos ((half_pos hy2).trans (hy2_ge t (right_mem_Icc.mpr ht.1.le)))

private lemma perturbed_quadrantI_snd_bounds {γ D T : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) (hx0 : x 0 ≠ 0) (hT : 0 ≤ T)
    (hxI : ∀ t ∈ Set.Icc 0 T, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2) :
    (∀ t ∈ Set.Icc 0 T, (x 0).2 - (γ + D) * t ≤ (x t).2 ∧ (x t).2 ≤ (x 0).2 - (γ - D) * t) ∧
      T ≤ (x 0).2 / (γ - D) := by
  have hD_nn : 0 ≤ D := hd.nonneg
  have hgap : 0 < γ - D := sub_pos.mpr hγ
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨fun t ht ↦ ?_, div_nonneg (hxI 0 (by simp)).2 hgap.le⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht; subst ht; simp
  · have hx_ac := ((isModifiedQCSol_iff.mp hx).2 T hT_pos).isAbsolutelyContinuousOn
    obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
    let p₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let p₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hae_v1 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), (v s).1 = (x s).2 := by
      filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_pos.le hv hrep,
        hx.ae_hasDerivAt_mem hT_pos.le] with s hvs ⟨hds, hmem⟩
      obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
      exact (congrArg Prod.fst (hvs.unique hds)).trans h1
    have hx1_pos : ∀ t ∈ Set.Ioc 0 T, 0 < (x t).1 := by
      intro t ht
      have ht_cc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
      refine lt_of_le_of_ne (hxI t ht_cc).1 (Ne.symm fun hxt1 ↦ ?_)
      have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1.le, uIcc_of_le hT_pos.le]; exact Set.Icc_subset_Icc_right ht.2
      have hv_t := hv.mono_set hsub_u
      have hc_t := p₁.intervalIntegral_comp_comm hv_t
      have ha := congrArg Prod.fst (hrep t ht_cc)
      rw [Prod.fst_add] at ha
      change (x t).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..t, v s) at ha
      rw [← hc_t] at ha
      have hint_eq : ∫ s in 0..t, p₁ (v s) = ∫ s in 0..t, (x s).2 := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hae_v1
        filter_upwards [hae_v1] with s hs hm
        rw [uIoc_of_le ht.1.le] at hm
        exact hs ⟨hm.1.le, hm.2.trans ht.2⟩
      rw [hint_eq, hxt1] at ha
      have hcont2 : ContinuousOn (fun s ↦ (x s).2) (Set.Icc 0 t) :=
        (continuous_snd.comp_continuousOn hx.continuousOn).mono Set.Icc_subset_Ici_self
      have hint_nn : 0 ≤ ∫ s in 0..t, (x s).2 :=
        intervalIntegral.integral_nonneg ht.1.le fun s hs ↦ (hxI s ⟨hs.1, hs.2.trans ht.2⟩).2
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.mpr hT_pos.le
      have hx0_1 : (x 0).1 = 0 := by linarith [(hxI 0 h0_mem).1]
      have hx0_2 : (x 0).2 = 0 := by
        by_contra h2
        have h2p : 0 < (x 0).2 := lt_of_le_of_ne (hxI 0 h0_mem).2 (Ne.symm h2)
        have hpos_int : 0 < ∫ s in 0..t, (x s).2 :=
          intervalIntegral.integral_pos (f := fun s ↦ (x s).2) ht.1 hcont2
            (fun s hs ↦ (hxI s ⟨hs.1.le, hs.2.trans ht.2⟩).2)
            ⟨0, left_mem_Icc.mpr ht.1.le, h2p⟩
        linarith
      exact hx0 (Prod.ext hx0_1 hx0_2)
    have hae_v2 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        -(γ + D) ≤ (v s).2 ∧ (v s).2 ≤ -(γ - D) := by
      have hne0 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), s ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_pos.le hv hrep,
        hx.ae_hasDerivAt_mem hT_pos.le, hd.ae_abs_le_Icc (T := T),
        ae_restrict_mem measurableSet_Icc, hne0] with s hvs ⟨hds, hmem⟩ hds_le hsm hs0
      have hs1 : 0 < (x s).1 := hx1_pos s ⟨lt_of_le_of_ne hsm.1 (Ne.symm hs0), hsm.2⟩
      have hU : x s ∈ quadrantU :=
        mem_quadrantU_iff.mpr (mul_nonneg (hxI s hsm).1 (hxI s hsm).2)
      rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := s) hs1.ne',
        Set.mem_singleton_iff] at hmem
      have hv2 : (v s).2 = controlLaw γ (x s) + d s :=
        (congrArg Prod.snd (hvs.unique hds)).trans (by rw [hmem])
      rw [hv2, controlLaw_eq_of_mem_quadrantU hU, ODE.scalarSgn_of_pos hs1]
      have hd_b := abs_le.mp hds_le
      exact ⟨by linarith, by linarith⟩
    have hbnd : ∀ t ∈ Set.Icc 0 T,
        (x 0).2 - (γ + D) * t ≤ (x t).2 ∧ (x t).2 ≤ (x 0).2 - (γ - D) * t := by
      intro t ht
      have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT_pos.le]; exact Set.Icc_subset_Icc_right ht.2
      have hv_t := hv.mono_set hsub_u
      have hc_t := p₂.intervalIntegral_comp_comm hv_t
      have ha := congrArg Prod.snd (hrep t ht)
      rw [Prod.snd_add] at ha
      change (x t).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t, v s) at ha
      rw [← hc_t] at ha
      have h_ii : IntervalIntegrable (fun s ↦ p₂ (v s)) volume 0 t :=
        ⟨p₂.integrable_comp hv_t.1, p₂.integrable_comp hv_t.2⟩
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
          -(γ + D) ≤ (v s).2 ∧ (v s).2 ≤ -(γ - D) :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae_v2
      have hlow : ∫ _ in 0..t, -(γ + D) ≤ ∫ s in 0..t, p₂ (v s) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const h_ii ?_
        filter_upwards [hae_sub] with s hs
        exact hs.1
      have hhigh : ∫ s in 0..t, p₂ (v s) ≤ ∫ _ in 0..t, -(γ - D) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1 h_ii intervalIntegrable_const ?_
        filter_upwards [hae_sub] with s hs
        exact hs.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlow hhigh
      exact ⟨by linarith, by linarith⟩
    refine ⟨hbnd, ?_⟩
    have hT_le := (hbnd T (right_mem_Icc.mpr hT_pos.le)).2
    have hT2_nn := (hxI T (right_mem_Icc.mpr hT_pos.le)).2
    exact (le_div_iff₀ hgap).mpr (by linarith)

/-- **Velocity estimates on `quadrantU` under bounded disturbances** (`\label{sec:4}`, lines
358–367): for `0 ≤ D < γ`, `IsBoundedMeasurableDisturbance D d`, `IsModifiedQCSol γ d x` with
`x 0 ≠ 0`, and `x t ∈ quadrantU` for all `t ∈ Set.Icc 0 T` (`0 ≤ T`),
`|(x 0).2| - (γ + D) * t ≤ |(x t).2| ≤ |(x 0).2| - (γ - D) * t` for all `t ∈ Set.Icc 0 T`, and
`T ≤ |(x 0).2| / (γ - D)`. Moreover, if `(x T).2 = 0`, then `|(x 0).2| / (γ + D) ≤ T`. -/
theorem perturbed_quadrantU_snd_bounds {γ D T : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) (hx0 : x 0 ≠ 0) (hT : 0 ≤ T)
    (hxU : ∀ t ∈ Set.Icc 0 T, x t ∈ quadrantU) :
    (∀ t ∈ Set.Icc 0 T,
        |(x 0).2| - (γ + D) * t ≤ |(x t).2| ∧ |(x t).2| ≤ |(x 0).2| - (γ - D) * t) ∧
      T ≤ |(x 0).2| / (γ - D) ∧
      ((x T).2 = 0 → |(x 0).2| / (γ + D) ≤ T) := by
  have hD_nn : 0 ≤ D := hd.nonneg
  have hstaysI : ∀ {y : ℝ → ℝ × ℝ} {d' : ℝ → ℝ}, IsBoundedMeasurableDisturbance D d' →
      IsModifiedQCSol γ d' y → y 0 ≠ 0 → 0 ≤ (y 0).1 → 0 ≤ (y 0).2 →
      (∀ t ∈ Set.Icc 0 T, y t ∈ quadrantU) →
      ∀ t ∈ Set.Icc 0 T, 0 ≤ (y t).1 ∧ 0 ≤ (y t).2 := by
    intro y d' hd' hy hy0 hy01 hy02 hyU t ht
    by_contra hnot
    have hprod_nn : 0 ≤ (y t).1 * (y t).2 := mem_quadrantU_iff.mp (hyU t ht)
    have hle0 : (y t).1 ≤ 0 ∧ (y t).2 ≤ 0 := by
      rcases lt_or_ge (y t).1 0 with h1 | h1
      · exact ⟨h1.le, nonpos_of_mul_nonneg_right hprod_nn h1⟩
      · have h2 : (y t).2 < 0 := by
          by_contra h2; push Not at h2
          exact hnot ⟨h1, h2⟩
        exact ⟨nonpos_of_mul_nonneg_left hprod_nn h2, h2.le⟩
    have hsum0 : 0 < (y 0).1 + (y 0).2 := by
      rcases eq_or_lt_of_le hy01 with h10 | h1p
      · have h2p : 0 < (y 0).2 :=
          lt_of_le_of_ne hy02 (Ne.symm fun h20 ↦ hy0 (Prod.ext h10.symm h20))
        linarith
      · linarith
    have hsumt : (y t).1 + (y t).2 ≤ 0 := by linarith [hle0.1, hle0.2]
    have hcont : ContinuousOn (fun r ↦ -((y r).1 + (y r).2)) (Set.Icc 0 t) :=
      (((continuous_fst.comp_continuousOn hy.continuousOn).add
        (continuous_snd.comp_continuousOn hy.continuousOn)).mono
          Set.Icc_subset_Ici_self).fun_neg
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ -((y r).1 + (y r).2)) ht.1 hcont
      ⟨neg_nonpos.mpr hsum0.le, neg_nonneg.mpr hsumt⟩
    have hsumr : (y r).1 + (y r).2 = 0 := neg_eq_zero.mp hr0
    have hprodr : 0 ≤ (y r).1 * (y r).2 :=
      mem_quadrantU_iff.mp (hyU r ⟨hr.1, hr.2.trans ht.2⟩)
    have hyr1 : (y r).1 = 0 := by nlinarith
    have hyr2 : (y r).2 = 0 := by linarith
    have hyr0 : y r = 0 := Prod.ext hyr1 hyr2
    have hyt0 : y t = 0 := by
      by_contra hyt_ne
      let S₀ : Set ℝ := {s ∈ Set.Icc r t | y s = 0}
      have hS₀_ne : S₀.Nonempty := ⟨r, left_mem_Icc.mpr hr.2, hyr0⟩
      have hS₀_bdd : BddAbove S₀ := ⟨t, fun _ hs ↦ hs.1.2⟩
      have hS₀_closed : IsClosed S₀ :=
        ((hy.continuousOn.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr hr.1))).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_singleton)
      let r₁ : ℝ := sSup S₀
      have hr₁S : r₁ ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
      have hr₁_lt : r₁ < t := lt_of_le_of_ne hr₁S.1.2 fun h ↦ hyt_ne (h ▸ hr₁S.2)
      have hne_after : ∀ s ∈ Set.Ioc r₁ t, y s ≠ 0 := by
        intro s hs hys0
        have hsS : s ∈ S₀ := ⟨⟨hr₁S.1.1.trans hs.1.le, hs.2⟩, hys0⟩
        linarith [le_csSup hS₀_bdd hsS, hs.1]
      have h_snd_le : ∀ u ∈ Set.Ioo r₁ t, ∀ s ∈ Set.Icc u t,
          |(y s).2| ≤ |(y u).2| - (γ - D) * (s - u) := by
        intro u hu s hs
        have hu_pos : 0 ≤ u := hr.1.trans (hr₁S.1.1.trans hu.1.le)
        have hyu_ne : y u ≠ 0 := hne_after u ⟨hu.1, hu.2.le⟩
        have hyu_U : y u ∈ quadrantU :=
          hyU u ⟨hu_pos, (hu.2.le).trans ht.2⟩
        have h_no_zero : ∀ w ∈ Set.Icc u t, y w ≠ 0 := fun w hw ↦
          hne_after w ⟨hu.1.trans_le hw.1, hw.2⟩
        have hsum_u_ne : (y u).1 + (y u).2 ≠ 0 := fun h0 ↦ by
          have hpu := mem_quadrantU_iff.mp hyu_U
          have hsq1 : (y u).1 ^ 2 ≤ 0 := by
            have := show (y u).1 ^ 2 = (y u).1 * ((y u).1 + (y u).2) - (y u).1 * (y u).2 by ring
            rw [h0, mul_zero, zero_sub] at this
            linarith
          have hu1 : (y u).1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _))
          rw [hu1, zero_add] at h0
          exact hyu_ne (Prod.ext hu1 h0)
        rcases lt_or_gt_of_ne hsum_u_ne with hsum_u | hsum_u
        · have hneg_all : ∀ w ∈ Set.Icc u t, 0 ≤ ((-y) w).1 ∧ 0 ≤ ((-y) w).2 := by
            intro w hw
            have hyw_U : y w ∈ quadrantU := hyU w ⟨hu_pos.trans hw.1, hw.2.trans ht.2⟩
            have hyw_ne : y w ≠ 0 := h_no_zero w hw
            have hsum_w : (y w).1 + (y w).2 < 0 := by
              by_contra hge; push Not at hge
              have hcont' : ContinuousOn (fun q ↦ (y q).1 + (y q).2) (Set.Icc u w) :=
                ((continuous_fst.comp_continuousOn hy.continuousOn).add
                  (continuous_snd.comp_continuousOn hy.continuousOn)).mono
                    (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu_pos))
              obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc
                (f := fun q ↦ (y q).1 + (y q).2) hw.1 hcont' ⟨hsum_u.le, hge⟩
              have hsumq : (y q).1 + (y q).2 = 0 := hq0
              have hyq_U := hyU q ⟨hu_pos.trans hq.1, (hq.2.trans hw.2).trans ht.2⟩
              have hprodq : 0 ≤ (y q).1 * (y q).2 := mem_quadrantU_iff.mp hyq_U
              have hsq1 : (y q).1 ^ 2 ≤ 0 := by
                have := show (y q).1 ^ 2 = (y q).1 * ((y q).1 + (y q).2) - (y q).1 * (y q).2 by ring
                rw [hsumq, mul_zero, zero_sub] at this
                linarith
              have hq1 : (y q).1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _))
              rw [hq1, zero_add] at hsumq
              exact h_no_zero q ⟨hq.1, hq.2.trans hw.2⟩ (Prod.ext hq1 hsumq)
            have hprodw : 0 ≤ (y w).1 * (y w).2 := mem_quadrantU_iff.mp hyw_U
            simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, Left.nonneg_neg_iff]
            rcases lt_or_ge (y w).1 0 with hw1 | hw1
            · exact ⟨hw1.le, nonpos_of_mul_nonneg_right hprodw hw1⟩
            · have hw2 : (y w).2 < 0 := by linarith
              exact ⟨nonpos_of_mul_nonneg_left hprodw hw2, hw2.le⟩
          have hsub_u : ∀ τ ∈ Set.Icc 0 (t - u),
              0 ≤ ((-y) (τ + u)).1 ∧ 0 ≤ ((-y) (τ + u)).2 := fun τ hτ ↦
            hneg_all (τ + u) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hb := (perturbed_quadrantI_snd_bounds hγ (hd'.neg.shift hu_pos)
            (hy.neg.shift hu_pos) (by simpa [IsModifiedQCSol.shift] using hyu_ne)
            (sub_nonneg.mpr hu.2.le) hsub_u).1
            (s - u) ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 u⟩
          have hb2 := hb.2
          simp only [Pi.neg_apply, Prod.snd_neg, zero_add, sub_add_cancel] at hb2
          rw [abs_of_nonpos (neg_nonneg.mp (hneg_all s hs).2),
            abs_of_nonpos (neg_nonneg.mp (hneg_all u (left_mem_Icc.mpr hu.2.le)).2)]
          linarith
        · have hpos_all : ∀ w ∈ Set.Icc u t, 0 ≤ (y w).1 ∧ 0 ≤ (y w).2 := by
            intro w hw
            have hyw_U : y w ∈ quadrantU := hyU w ⟨hu_pos.trans hw.1, hw.2.trans ht.2⟩
            have hyw_ne : y w ≠ 0 := h_no_zero w hw
            have hsum_w : 0 < (y w).1 + (y w).2 := by
              by_contra hle; push Not at hle
              have hcont' : ContinuousOn (fun q ↦ -((y q).1 + (y q).2)) (Set.Icc u w) :=
                (((continuous_fst.comp_continuousOn hy.continuousOn).add
                  (continuous_snd.comp_continuousOn hy.continuousOn)).mono
                    (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu_pos))).fun_neg
              obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc
                (f := fun q ↦ -((y q).1 + (y q).2)) hw.1 hcont'
                  ⟨neg_nonpos.mpr hsum_u.le, neg_nonneg.mpr hle⟩
              have hsumq : (y q).1 + (y q).2 = 0 := neg_eq_zero.mp hq0
              have hyq_U := hyU q ⟨hu_pos.trans hq.1, (hq.2.trans hw.2).trans ht.2⟩
              have hprodq : 0 ≤ (y q).1 * (y q).2 := mem_quadrantU_iff.mp hyq_U
              have hsq1 : (y q).1 ^ 2 ≤ 0 := by
                have := show (y q).1 ^ 2 = (y q).1 * ((y q).1 + (y q).2) - (y q).1 * (y q).2 by ring
                rw [hsumq, mul_zero, zero_sub] at this
                linarith
              have hq1 : (y q).1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _))
              rw [hq1, zero_add] at hsumq
              exact h_no_zero q ⟨hq.1, hq.2.trans hw.2⟩ (Prod.ext hq1 hsumq)
            have hprodw : 0 ≤ (y w).1 * (y w).2 := mem_quadrantU_iff.mp hyw_U
            rcases lt_or_ge (y w).1 0 with hw1 | hw1
            · exfalso
              have hw2 := nonpos_of_mul_nonneg_right hprodw hw1
              linarith
            · have hw2 : 0 ≤ (y w).2 := by
                by_contra h2; push Not at h2
                have hw1' := nonpos_of_mul_nonneg_left hprodw h2
                linarith
              exact ⟨hw1, hw2⟩
          have hsub_u : ∀ τ ∈ Set.Icc 0 (t - u),
              0 ≤ (y (τ + u)).1 ∧ 0 ≤ (y (τ + u)).2 := fun τ hτ ↦
            hpos_all (τ + u) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hb := (perturbed_quadrantI_snd_bounds hγ (hd'.shift hu_pos) (hy.shift hu_pos)
            (by simpa [IsModifiedQCSol.shift] using hyu_ne) (sub_nonneg.mpr hu.2.le) hsub_u).1
            (s - u) ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 u⟩
          have hb2 := hb.2
          simp only [zero_add, sub_add_cancel] at hb2
          rw [abs_of_nonneg (hpos_all s hs).2,
            abs_of_nonneg (hpos_all u (left_mem_Icc.mpr hu.2.le)).2]
          exact hb2
      have h_snd_zero : ∀ s ∈ Set.Icc r₁ t, (y s).2 = 0 := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rw [hr₁S.2]; rfl
        · have hcont2 : ContinuousWithinAt (fun u ↦ |(y u).2| - (γ - D) * (s - u))
              (Set.Ioi r₁) r₁ := by
            have hc1 : ContinuousWithinAt (fun u ↦ |(y u).2|) (Set.Ici 0) r₁ :=
              continuous_abs.continuousAt.comp_continuousWithinAt
                ((continuous_snd.continuousAt.comp_continuousWithinAt
                  (hy.continuousOn r₁ (mem_Ici.mpr (hr.1.trans hr₁S.1.1)))))
            have hc2 : ContinuousAt (fun u ↦ (γ - D) * (s - u)) r₁ := by fun_prop
            exact (hc1.mono_left (nhdsWithin_mono r₁ fun _ hu ↦
              (hr.1.trans hr₁S.1.1).trans (le_of_lt hu))).sub hc2.continuousWithinAt
          have hev : ∀ᶠ u in 𝓝[>] r₁, |(y s).2| ≤ |(y u).2| - (γ - D) * (s - u) := by
            filter_upwards [Ioo_mem_nhdsGT hgt] with u hu
            exact h_snd_le u ⟨hu.1, hu.2.trans_le hs.2⟩ s ⟨hu.2.le, hs.2⟩
          have hlim : |(y s).2| ≤ 0 - (γ - D) * (s - r₁) := by
            have h := ge_of_tendsto hcont2 hev
            dsimp only at h
            rwa [hr₁S.2, Prod.snd_zero, abs_zero] at h
          have hgap : 0 < γ - D := sub_pos.mpr hγ
          have hpos_rhs : 0 < (γ - D) * (s - r₁) := mul_pos hgap (sub_pos.mpr hgt)
          have hle0 : |(y s).2| ≤ 0 := by linarith
          exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
      have ht_ge : r₁ ≤ t := hr₁S.1.2
      have hr₁0 : 0 ≤ r₁ := hr.1.trans hr₁S.1.1
      have h_fst_zero : (y t).1 = 0 := by
        have hx_ac := ((isModifiedQCSol_iff.mp hy).2 (t + 1) (by linarith)).isAbsolutelyContinuousOn
        obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
        let p₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
        have hae_v1 : ∀ᵐ q ∂(volume.restrict (Set.Icc 0 (t + 1))), (v q).1 = (y q).2 := by
          filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (by linarith) hv hrep,
            hy.ae_hasDerivAt_mem (by linarith)] with q hvq ⟨hdq, hmem⟩
          obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
          exact (congrArg Prod.fst (hvq.unique hdq)).trans h1
        have ha := congrArg Prod.fst (hrep t ⟨hr₁0.trans ht_ge, by linarith⟩)
        have hb := congrArg Prod.fst (hrep r₁ ⟨hr₁0, by linarith⟩)
        rw [Prod.fst_add] at ha hb
        change (y t).1 = (y 0).1 + p₁ (∫ q in (0 : ℝ)..t, v q) at ha
        change (y r₁).1 = (y 0).1 + p₁ (∫ q in (0 : ℝ)..r₁, v q) at hb
        have hv_t : IntervalIntegrable v volume 0 t := hv.mono_set (by
          rw [uIcc_of_le (hr₁0.trans ht_ge), uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_right (by linarith))
        have hv_r₁ : IntervalIntegrable v volume 0 r₁ := hv.mono_set (by
          rw [uIcc_of_le hr₁0, uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_right (by linarith))
        have hv_sub : IntervalIntegrable v volume r₁ t := hv.mono_set (by
          rw [uIcc_of_le ht_ge, uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc hr₁0 (by linarith))
        rw [← p₁.intervalIntegral_comp_comm hv_t] at ha
        rw [← p₁.intervalIntegral_comp_comm hv_r₁] at hb
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (⟨p₁.integrable_comp hv_r₁.1, p₁.integrable_comp hv_r₁.2⟩ :
            IntervalIntegrable (fun q ↦ p₁ (v q)) volume 0 r₁)
          (⟨p₁.integrable_comp hv_sub.1, p₁.integrable_comp hv_sub.2⟩ :
            IntervalIntegrable (fun q ↦ p₁ (v q)) volume r₁ t)
        have hint0 : ∫ q in r₁..t, p₁ (v q) = 0 := by
          rw [← intervalIntegral.integral_zero (a := r₁) (b := t) (μ := volume)]
          refine intervalIntegral.integral_congr_ae ?_
          rw [ae_restrict_iff' measurableSet_Icc] at hae_v1
          filter_upwards [hae_v1] with q hq hm
          rw [uIoc_of_le ht_ge] at hm
          change (v q).1 = 0
          rw [hq ⟨hr₁0.trans hm.1.le, hm.2.trans (by linarith)⟩, h_snd_zero q ⟨hm.1.le, hm.2⟩]
        rw [hr₁S.2, Prod.fst_zero] at hb
        linarith
      exact hyt_ne (Prod.ext h_fst_zero (h_snd_zero t (right_mem_Icc.mpr hr₁S.1.2)))
    exact hnot (by rw [hyt0]; simp)
  have hprod0 : 0 ≤ (x 0).1 * (x 0).2 := mem_quadrantU_iff.mp (hxU 0 (left_mem_Icc.mpr hT))
  by_cases hI0 : 0 ≤ (x 0).1 ∧ 0 ≤ (x 0).2
  · have hxI := hstaysI hd hx hx0 hI0.1 hI0.2 hxU
    obtain ⟨hbnd, hT_le⟩ := perturbed_quadrantI_snd_bounds hγ hd hx hx0 hT hxI
    have habs0 : |(x 0).2| = (x 0).2 := abs_of_nonneg hI0.2
    refine ⟨fun t ht ↦ ?_, by rwa [habs0], fun hT2 ↦ ?_⟩
    · rw [habs0, abs_of_nonneg (hxI t ht).2]; exact hbnd t ht
    · have hlow := (hbnd T (right_mem_Icc.mpr hT)).1
      rw [hT2] at hlow
      rw [habs0]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  · have hIII0 : (x 0).1 ≤ 0 ∧ (x 0).2 ≤ 0 := by
      rcases lt_or_ge (x 0).1 0 with h1 | h1
      · exact ⟨h1.le, nonpos_of_mul_nonneg_right hprod0 h1⟩
      · have h2 : (x 0).2 < 0 := by
          by_contra h2; push Not at h2; exact hI0 ⟨h1, h2⟩
        exact ⟨nonpos_of_mul_nonneg_left hprod0 h2, h2.le⟩
    have hxneg0 : (-x) 0 ≠ 0 := by simp [hx0]
    have hnegI0 : 0 ≤ ((-x) 0).1 ∧ 0 ≤ ((-x) 0).2 := by
      simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, Left.nonneg_neg_iff]; exact hIII0
    have hnegU : ∀ t ∈ Set.Icc 0 T, (-x) t ∈ quadrantU := fun t ht ↦ by
      rw [mem_quadrantU_iff, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
      exact mem_quadrantU_iff.mp (hxU t ht)
    have hnegI := hstaysI hd.neg hx.neg hxneg0 hnegI0.1 hnegI0.2 hnegU
    obtain ⟨hbnd, hT_le⟩ := perturbed_quadrantI_snd_bounds hγ hd.neg hx.neg hxneg0 hT hnegI
    have habs0 : |(x 0).2| = -(x 0).2 := abs_of_nonpos hIII0.2
    have hT_le' : T ≤ |(x 0).2| / (γ - D) := by simpa [habs0] using hT_le
    refine ⟨fun t ht ↦ ?_, hT_le', fun hT2 ↦ ?_⟩
    · have ht2_neg : (x t).2 ≤ 0 := neg_nonneg.mp (hnegI t ht).2
      rw [habs0, abs_of_nonpos ht2_neg]
      simpa using hbnd t ht
    · have hlow := (hbnd T (right_mem_Icc.mpr hT)).1
      simp only [Pi.neg_apply, Prod.snd_neg, hT2, neg_zero] at hlow
      rw [habs0]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- **Finite-time hitting of the `x₁`-axis and exit from `quadrantU` into `quadrantC ∪ {0}`**
(`\label{sec:4}`, lines 338–367): for `0 ≤ D < γ`, `IsBoundedMeasurableDisturbance D d`, and
`IsModifiedQCSol γ d x` with `x 0 ∈ quadrantU \ {0}`, there exists a hitting time `T_U ≥ 0`
satisfying `|(x 0).2| / (γ + D) ≤ T_U ≤ |(x 0).2| / (γ - D)` such that `x t ∈ quadrantU` for all
`t ∈ Set.Icc 0 T_U`, `(x T_U).2 = 0`, and either `x T_U = 0` or `x t ∈ quadrantC` for all
`t ∈ Set.Ioo T_U (T_U + δ)` for some `δ > 0`. In particular, for every `ε > 0` there exists
`T ∈ [0, |(x 0).2| / (γ - D) + ε)` with `x T ∈ quadrantC ∪ {0}`. -/
theorem perturbed_exits_quadrantU_finite_time {γ D : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) (hx0 : x 0 ∈ quadrantU \ {0}) :
    (∃ T_U ≥ 0, |(x 0).2| / (γ + D) ≤ T_U ∧ T_U ≤ |(x 0).2| / (γ - D) ∧
        (∀ t ∈ Set.Icc 0 T_U, x t ∈ quadrantU) ∧ (x T_U).2 = 0 ∧
        (x T_U = 0 ∨ ∃ δ > 0, ∀ t ∈ Set.Ioo T_U (T_U + δ), x t ∈ quadrantC)) ∧
      (∀ ε > 0, ∃ T ≥ 0, T < |(x 0).2| / (γ - D) + ε ∧ x T ∈ quadrantC ∪ {0}) := by
  have hD_nn : 0 ≤ D := hd.nonneg
  have hgap : 0 < γ - D := sub_pos.mpr hγ
  let S : Set ℝ := {t ≥ 0 | ∀ s ∈ Set.Icc 0 t, x s ∈ quadrantU}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, fun s hs ↦ by
    rw [Set.Icc_self, Set.mem_singleton_iff] at hs; subst hs; exact hx0.1⟩
  have hS_bdd : BddAbove S := ⟨|(x 0).2| / (γ - D), fun t ht ↦
    (perturbed_quadrantU_snd_bounds hγ hd hx hx0.2 ht.1 ht.2).2.1⟩
  let T_U : ℝ := sSup S
  have hTU_nn : 0 ≤ T_U := le_csSup hS_bdd ⟨le_rfl, fun s hs ↦ by
    rw [Set.Icc_self, Set.mem_singleton_iff] at hs; subst hs; exact hx0.1⟩
  have hTU_le : T_U ≤ |(x 0).2| / (γ - D) := csSup_le hS_ne fun t ht ↦
    (perturbed_quadrantU_snd_bounds hγ hd hx hx0.2 ht.1 ht.2).2.1
  have hTU_mem_U : ∀ t ∈ Set.Icc 0 T_U, x t ∈ quadrantU := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · by_cases hTU0 : T_U = 0
      · rw [hTU0]; exact hx0.1
      · have hTU_pos : 0 < T_U := lt_of_le_of_ne hTU_nn (Ne.symm hTU0)
        have hcont : ContinuousWithinAt (fun s ↦ (x s).1 * (x s).2) (Set.Ico 0 T_U) T_U :=
          ((continuous_fst.mul continuous_snd).continuousAt.comp_continuousWithinAt
            (hx.continuousOn T_U (mem_Ici.mpr hTU_nn))).mono Set.Ico_subset_Ici_self
        have hev : ∀ᶠ s in 𝓝[Set.Ico 0 T_U] T_U, 0 ≤ (x s).1 * (x s).2 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          obtain ⟨t', ht'S, hst'⟩ := exists_lt_of_lt_csSup hS_ne hs.2
          exact mem_quadrantU_iff.mp (ht'S.2 s ⟨hs.1, hst'.le⟩)
        have hneBot : (𝓝[Set.Ico 0 T_U] T_U).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico hTU_pos.ne]; exact right_mem_Icc.mpr hTU_pos.le)
        exact mem_quadrantU_iff.mpr (ge_of_tendsto hcont hev)
    · obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact ht'S.2 t ⟨ht.1, htt'.le⟩
  have hTU_S : T_U ∈ S := ⟨hTU_nn, hTU_mem_U⟩
  have hTU_snd : (x T_U).2 = 0 := by
    by_cases hTU0 : x T_U = 0
    · rw [hTU0]; rfl
    · have hprod_nn : 0 ≤ (x T_U).1 * (x T_U).2 :=
        mem_quadrantU_iff.mp (hTU_mem_U T_U (right_mem_Icc.mpr hTU_nn))
      have hprod_eq : (x T_U).1 * (x T_U).2 = 0 := by
        by_contra hne0
        have hpos : 0 < (x T_U).1 * (x T_U).2 := lt_of_le_of_ne hprod_nn (Ne.symm hne0)
        have hc : ContinuousWithinAt (fun s ↦ (x s).1 * (x s).2) (Set.Ici 0) T_U :=
          (continuous_fst.mul continuous_snd).continuousAt.comp_continuousWithinAt
            (hx.continuousOn T_U (mem_Ici.mpr hTU_nn))
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
          (hc.eventually (isOpen_Ioi.mem_nhds hpos))
        have hmemS : T_U + δ / 2 ∈ S := by
          refine ⟨by linarith, fun s hs ↦ ?_⟩
          rcases le_total s T_U with hle | hge
          · exact hTU_mem_U s ⟨hs.1, hle⟩
          · refine mem_quadrantU_iff.mpr (le_of_lt (hsub ⟨?_, hs.1⟩))
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [hs.2, half_lt_self hδ]
        linarith [le_csSup hS_bdd hmemS]
      rcases mul_eq_zero.mp hprod_eq with h1 | h2
      · exfalso
        have h2ne : (x T_U).2 ≠ 0 := fun h2 ↦ hTU0 (Prod.ext h1 h2)
        obtain ⟨δ, hδ, hU⟩ := perturbed_instantaneous_entry_from_x2_axis (hd.shift hTU_nn)
          (hx.shift hTU_nn) (by simpa [IsModifiedQCSol.shift] using h1)
          (by simpa [IsModifiedQCSol.shift] using h2ne)
        have hmemS : T_U + δ / 2 ∈ S := by
          refine ⟨by linarith, fun s hs ↦ ?_⟩
          rcases le_or_gt s T_U with hle | hgt
          · exact hTU_mem_U s ⟨hs.1, hle⟩
          · have hpos := hU (s - T_U) ⟨sub_pos.mpr hgt, by linarith [hs.2]⟩
            rw [sub_add_cancel] at hpos
            exact mem_quadrantU_iff.mpr hpos.le
        linarith [le_csSup hS_bdd hmemS]
      · exact h2
  have hTU_low : |(x 0).2| / (γ + D) ≤ T_U :=
    (perturbed_quadrantU_snd_bounds hγ hd hx hx0.2 hTU_nn hTU_mem_U).2.2 hTU_snd
  have hexit : x T_U = 0 ∨ ∃ δ > 0, ∀ t ∈ Set.Ioo T_U (T_U + δ), x t ∈ quadrantC := by
    by_cases hTU0 : x T_U = 0
    · exact Or.inl hTU0
    · right
      have h1ne : (x T_U).1 ≠ 0 := fun h1 ↦ hTU0 (Prod.ext h1 hTU_snd)
      obtain ⟨δ, hδ, hC⟩ := perturbed_instantaneous_exit_from_x1_axis hγ (hd.shift hTU_nn)
        (hx.shift hTU_nn) (by simpa [IsModifiedQCSol.shift] using h1ne)
        (by simpa [IsModifiedQCSol.shift] using hTU_snd)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have h := hC (t - T_U) ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
      simpa [IsModifiedQCSol.shift, add_sub_cancel] using h
  refine ⟨⟨T_U, hTU_nn, hTU_low, hTU_le, hTU_mem_U, hTU_snd, hexit⟩, fun ε hε ↦ ?_⟩
  rcases hexit with hTU0 | ⟨δ, hδ, hC⟩
  · exact ⟨T_U, hTU_nn, by linarith, Or.inr hTU0⟩
  · refine ⟨T_U + min (δ / 2) (ε / 2), by linarith [lt_min (half_pos hδ) (half_pos hε)], ?_, ?_⟩
    · linarith [min_le_right (δ / 2) (ε / 2), half_lt_self hε]
    · refine Or.inl (hC _ ⟨by linarith [lt_min (half_pos hδ) (half_pos hε)], ?_⟩)
      linarith [min_le_left (δ / 2) (ε / 2), half_lt_self hδ]

/-- A trajectory remaining in `quadrantC` on `[a, t₀)` cannot hit the punctured `x₂`-axis
(`x₁ = 0`, `x₂ ≠ 0`) at `t₀`, because `-x₂² / |x₁|` produces a non-integrable `-1 / (t₀ - t)`
singularity in `x₂`. -/
lemma no_hit_x2_axis_from_quadrantC {γ D : ℝ} (hD : 0 ≤ D) (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x)
    {a t₀ : ℝ} (ha0 : 0 ≤ a) (hat₀ : a < t₀) (hbefore : ∀ r ∈ Set.Ico a t₀, x r ∈ quadrantC)
    (hx1_0 : (x t₀).1 = 0) (hx2_ne : (x t₀).2 ≠ 0) : False := by
  have ht₀_pos : 0 < t₀ := ha0.trans_lt hat₀
  have ht₀_nn : 0 ≤ t₀ := ht₀_pos.le
  have hγ_pos : 0 < γ := hD.trans_lt hγ
  have hc2 : ContinuousWithinAt (fun r ↦ |(x r).2|) (Set.Icc a t₀) t₀ :=
    (continuous_abs.comp continuous_snd).continuousAt.comp_continuousWithinAt
      ((hx.continuousOn t₀ (mem_Ici.mpr ht₀_nn)).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha0)))
  have habs2_pos : 0 < |(x t₀).2| := abs_pos.mpr hx2_ne
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc2.eventually ((isOpen_Ioo (a := |(x t₀).2| / 2) (b := 2 * |(x t₀).2|)).mem_nhds
      ⟨half_lt_self habs2_pos, by linarith⟩))
  let t₁ : ℝ := max ((a + t₀) / 2) (t₀ - δ / 2)
  have hat₁ : a < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₁_pos : 0 < t₁ := ha0.trans_lt hat₁
  have ht₁_lt : t₁ < t₀ := max_lt (by linarith) (by linarith)
  let c₂ : ℝ := |(x t₀).2| / 2
  let M : ℝ := 2 * |(x t₀).2|
  have hc₂_pos : 0 < c₂ := half_pos habs2_pos
  have hM_pos : 0 < M := by positivity
  have hbounds2 : ∀ r ∈ Set.Icc t₁ t₀, c₂ ≤ |(x r).2| ∧ |(x r).2| ≤ M := by
    intro r hr
    have h := hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
      have : t₀ - δ / 2 ≤ r := (le_max_right _ _).trans hr.1
      linarith [half_lt_self hδ], ⟨hat₁.le.trans hr.1, hr.2⟩⟩
    exact ⟨h.1.le, h.2.le⟩
  let sg1 : ℝ := ODE.scalarSgn (x t₁).1
  let sg2 : ℝ := ODE.scalarSgn (x t₁).2
  have hxt₁_C : x t₁ ∈ quadrantC := hbefore t₁ ⟨hat₁.le, ht₁_lt⟩
  have hxt₁_1_ne : (x t₁).1 ≠ 0 := fst_ne_zero_of_mem_quadrantC hxt₁_C
  have hsame1 : ∀ r ∈ Set.Icc t₁ t₀, |(x r).1| = sg1 * (x r).1 := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hrt₀
    · simp [hx1_0]
    · have hrC : x r ∈ quadrantC := hbefore r ⟨hat₁.le.trans hr.1, hrt₀⟩
      have hr1_ne : (x r).1 ≠ 0 := fst_ne_zero_of_mem_quadrantC hrC
      have hcont1 : ContinuousOn (fun s ↦ (x s).1) (Set.Icc t₁ r) :=
        (continuous_fst.comp_continuousOn hx.continuousOn).mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁_pos.le))
      rcases lt_or_gt_of_ne hxt₁_1_ne with hn | hp
      · have hrn : (x r).1 < 0 := by
          by_contra hge; push Not at hge
          have hrp : 0 < (x r).1 := lt_of_le_of_ne hge (Ne.symm hr1_ne)
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s ↦ (x s).1) hr.1 hcont1
            ⟨hn.le, hrp.le⟩
          exact fst_ne_zero_of_mem_quadrantC
            (hbefore s ⟨hat₁.le.trans hs.1, hs.2.trans_lt hrt₀⟩) hs0
        dsimp only [sg1]; rw [ODE.scalarSgn_of_neg hn, abs_of_neg hrn]; ring
      · have hrp : 0 < (x r).1 := by
          by_contra hle; push Not at hle
          have hrn : (x r).1 < 0 := lt_of_le_of_ne hle hr1_ne
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s ↦ -(x s).1) hr.1
            hcont1.fun_neg ⟨neg_nonpos.mpr hp.le, neg_nonneg.mpr hrn.le⟩
          exact fst_ne_zero_of_mem_quadrantC
            (hbefore s ⟨hat₁.le.trans hs.1, hs.2.trans_lt hrt₀⟩) (neg_eq_zero.mp hs0)
        dsimp only [sg1]; rw [ODE.scalarSgn_of_pos hp, abs_of_pos hrp]; ring
  have hsame2 : ∀ r ∈ Set.Icc t₁ t₀, |(x r).2| = sg2 * (x r).2 := by
    intro r hr
    have hr2_ne : (x r).2 ≠ 0 := by
      intro h0
      have := (hbounds2 r hr).1
      rw [h0, abs_zero] at this; linarith
    have hcont2 : ContinuousOn (fun s ↦ (x s).2) (Set.Icc t₁ r) :=
      (continuous_snd.comp_continuousOn hx.continuousOn).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁_pos.le))
    rcases lt_or_gt_of_ne (snd_ne_zero_of_mem_quadrantC hxt₁_C) with hn | hp
    · have hrn : (x r).2 < 0 := by
        by_contra hge; push Not at hge
        have hrp : 0 < (x r).2 := lt_of_le_of_ne hge (Ne.symm hr2_ne)
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s ↦ (x s).2) hr.1 hcont2
          ⟨hn.le, hrp.le⟩
        have hs2 := (hbounds2 s ⟨hs.1, hs.2.trans hr.2⟩).1
        dsimp only at hs0
        rw [hs0, abs_zero] at hs2; linarith
      dsimp only [sg2]; rw [ODE.scalarSgn_of_neg hn, abs_of_neg hrn]; ring
    · have hrp : 0 < (x r).2 := by
        by_contra hle; push Not at hle
        have hrn : (x r).2 < 0 := lt_of_le_of_ne hle hr2_ne
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s ↦ -(x s).2) hr.1
          hcont2.fun_neg ⟨neg_nonpos.mpr hp.le, neg_nonneg.mpr hrn.le⟩
        have hs2 := (hbounds2 s ⟨hs.1, hs.2.trans hr.2⟩).1
        rw [neg_eq_zero.mp hs0, abs_zero] at hs2; linarith
      dsimp only [sg2]; rw [ODE.scalarSgn_of_pos hp, abs_of_pos hrp]; ring
  have hsg_prod : sg1 * sg2 = -1 := by
    have hm := mem_quadrantC_iff.mp hxt₁_C
    rcases lt_or_gt_of_ne hxt₁_1_ne with hn | hp
    · have hp2 : 0 < (x t₁).2 := pos_of_mul_neg_right hm hn.le
      dsimp only [sg1, sg2]; rw [ODE.scalarSgn_of_neg hn, ODE.scalarSgn_of_pos hp2]; ring
    · have hn2 : (x t₁).2 < 0 := neg_of_mul_neg_right hm hp.le
      dsimp only [sg1, sg2]; rw [ODE.scalarSgn_of_pos hp, ODE.scalarSgn_of_neg hn2]; ring
  have hsg2_sq : sg2 ^ 2 = 1 := by
    dsimp only [sg2]
    rcases lt_or_gt_of_ne (snd_ne_zero_of_mem_quadrantC hxt₁_C) with hn | hp
    · rw [ODE.scalarSgn_of_neg hn]; ring
    · rw [ODE.scalarSgn_of_pos hp]; ring
  have habs_sg2 : |sg2| = 1 := by
    dsimp only [sg2]
    rcases lt_or_gt_of_ne (snd_ne_zero_of_mem_quadrantC hxt₁_C) with hn | hp
    · rw [ODE.scalarSgn_of_neg hn, abs_neg, abs_one]
    · rw [ODE.scalarSgn_of_pos hp, abs_one]
  have hx_ac := ((isModifiedQCSol_iff.mp hx).2 t₀ ht₀_pos).isAbsolutelyContinuousOn
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
  let p₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let p₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx1_ub : ∀ r ∈ Set.Ico t₁ t₀, |(x r).1| ≤ M * (t₀ - r) := by
    intro r hr
    have hsub_u : uIcc r t₀ ⊆ uIcc 0 t₀ := by
      rw [uIcc_of_le hr.2.le, uIcc_of_le ht₀_pos.le]
      exact Set.Icc_subset_Icc_left (ht₁_pos.le.trans hr.1)
    have hv_r : IntervalIntegrable v volume 0 r := hv.mono_set (by
      rw [uIcc_of_le (ht₁_pos.le.trans hr.1), uIcc_of_le ht₀_pos.le]
      exact Set.Icc_subset_Icc_right hr.2.le)
    have hc_t₀ := p₁.intervalIntegral_comp_comm hv
    have hc_r := p₁.intervalIntegral_comp_comm hv_r
    have ha := congrArg Prod.fst (hrep t₀ ⟨ht₀_pos.le, le_rfl⟩)
    have hb := congrArg Prod.fst (hrep r ⟨ht₁_pos.le.trans hr.1, hr.2.le⟩)
    rw [Prod.fst_add] at ha hb
    change (x t₀).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..t₀, v s) at ha
    change (x r).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..r, v s) at hb
    rw [← hc_t₀] at ha; rw [← hc_r] at hb
    have hv_sub := hv.mono_set hsub_u
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := r) (c := t₀)
      (⟨p₁.integrable_comp hv_r.1, p₁.integrable_comp hv_r.2⟩ :
        IntervalIntegrable (fun s ↦ p₁ (v s)) volume 0 r)
      (⟨p₁.integrable_comp hv_sub.1, p₁.integrable_comp hv_sub.2⟩ :
        IntervalIntegrable (fun s ↦ p₁ (v s)) volume r t₀)
    have h_ii : IntervalIntegrable (fun s ↦ -sg1 * p₁ (v s)) volume r t₀ :=
      ⟨(p₁.integrable_comp hv_sub.1).const_mul (-sg1),
       (p₁.integrable_comp hv_sub.2).const_mul (-sg1)⟩
    have h_le : ∫ s in r..t₀, -sg1 * p₁ (v s) ≤ ∫ _ in r..t₀, M := by
      refine intervalIntegral.integral_mono_ae_restrict hr.2.le h_ii
        intervalIntegrable_const ?_
      have hsub_icc : Set.Icc r t₀ ⊆ Set.Icc 0 t₀ :=
        Set.Icc_subset_Icc_left (ht₁_pos.le.trans hr.1)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc
          (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀_pos.le hv hrep),
        ae_restrict_of_ae_restrict_of_subset hsub_icc (hx.ae_hasDerivAt_mem ht₀_pos.le),
        ae_restrict_mem measurableSet_Icc] with s hvs ⟨hds, hmem⟩ hm
      obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
      have hv1 : p₁ (v s) = (x s).2 := (congrArg Prod.fst (hvs.unique hds)).trans h1
      rw [hv1]
      have hs_cc : s ∈ Set.Icc t₁ t₀ := ⟨hr.1.trans hm.1, hm.2⟩
      have h2_eq := hsame2 s hs_cc
      have h2_ub := (hbounds2 s hs_cc).2
      calc -sg1 * (x s).2 = -((sg1 * sg2) * (sg2 * (x s).2)) + (sg2 ^ 2 - 1) * (sg1 * (x s).2) := by
            ring
        _ = 1 * |(x s).2| + 0 := by rw [hsg_prod, h2_eq, hsg2_sq]; ring
        _ ≤ M := by linarith
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at h_le
    have hdiff : |(x r).1| = -sg1 * (∫ s in r..t₀, p₁ (v s)) := by
      rw [hsame1 r ⟨hr.1, hr.2.le⟩]
      rw [hx1_0] at ha
      linear_combination sg1 * hb - sg1 * ha + sg1 * hadd
    linarith
  have htend_log : Tendsto (fun δ₁ : ℝ ↦ (c₂ ^ 2 / M) * Real.log ((t₀ - t₁) / δ₁))
      (𝓝[>] 0) atTop := by
    have hdiv_top : Tendsto (fun δ₁ : ℝ ↦ (t₀ - t₁) / δ₁) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr ht₁_lt) tendsto_inv_nhdsGT_zero
    exact Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_log_atTop.comp hdiv_top)
  obtain ⟨δ₁, hlog_big⟩ :=
    ((Filter.tendsto_atTop.mp htend_log (M + (γ + D) * (t₀ - t₁) + 1)).and
      (Ioo_mem_nhdsGT (sub_pos.mpr ht₁_lt))).exists
  have hlog_big' : M + (γ + D) * (t₀ - t₁) + 1 ≤
      (c₂ ^ 2 / M) * Real.log ((t₀ - t₁) / δ₁) := hlog_big.1
  have hδ₁_pos' : 0 < δ₁ := hlog_big.2.1
  have hδ₁_lt' : δ₁ < t₀ - t₁ := hlog_big.2.2
  let t₂ : ℝ := t₀ - δ₁
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₂]; linarith
  have ht₂₀ : t₂ < t₀ := by dsimp only [t₂]; linarith
  have hsub_12 : uIcc t₁ t₂ ⊆ uIcc 0 t₀ := by
    rw [uIcc_of_le ht₁₂.le, uIcc_of_le ht₀_pos.le]
    exact Set.Icc_subset_Icc ht₁_pos.le ht₂₀.le
  have hv_t₁ : IntervalIntegrable v volume 0 t₁ := hv.mono_set (by
    rw [uIcc_of_le ht₁_pos.le, uIcc_of_le ht₀_pos.le]
    exact Set.Icc_subset_Icc_right ht₁_lt.le)
  have hv_t₂ : IntervalIntegrable v volume 0 t₂ := hv.mono_set (by
    rw [uIcc_of_le (ht₁_pos.le.trans ht₁₂.le), uIcc_of_le ht₀_pos.le]
    exact Set.Icc_subset_Icc_right ht₂₀.le)
  have hc_t₁ := p₂.intervalIntegral_comp_comm hv_t₁
  have hc_t₂ := p₂.intervalIntegral_comp_comm hv_t₂
  have ha2 := congrArg Prod.snd (hrep t₁ ⟨ht₁_pos.le, ht₁_lt.le⟩)
  have hb2 := congrArg Prod.snd (hrep t₂ ⟨ht₁_pos.le.trans ht₁₂.le, ht₂₀.le⟩)
  rw [Prod.snd_add] at ha2 hb2
  change (x t₁).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t₁, v s) at ha2
  change (x t₂).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t₂, v s) at hb2
  rw [← hc_t₁] at ha2; rw [← hc_t₂] at hb2
  have hv_12 := hv.mono_set hsub_12
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := t₁) (c := t₂)
    (⟨p₂.integrable_comp hv_t₁.1, p₂.integrable_comp hv_t₁.2⟩ :
      IntervalIntegrable (fun s ↦ p₂ (v s)) volume 0 t₁)
    (⟨p₂.integrable_comp hv_12.1, p₂.integrable_comp hv_12.2⟩ :
      IntervalIntegrable (fun s ↦ p₂ (v s)) volume t₁ t₂)
  have h_ii2 : IntervalIntegrable (fun s ↦ sg2 * p₂ (v s)) volume t₁ t₂ :=
    ⟨(p₂.integrable_comp hv_12.1).const_mul sg2,
     (p₂.integrable_comp hv_12.2).const_mul sg2⟩
  have h_ii_rhs : IntervalIntegrable (fun s ↦ (γ + D) - (c₂ ^ 2 / M) * (t₀ - s)⁻¹)
      volume t₁ t₂ := by
    refine intervalIntegrable_const.sub ?_
    refine IntervalIntegrable.const_mul ?_ _
    have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume (t₀ - t₂) (t₀ - t₁) :=
      intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu; linarith [hu.1, sub_pos.mpr ht₂₀])
        continuousOn_id
    simpa using (hint_inv.comp_sub_left t₀).symm
  have h_le2 : ∫ s in t₁..t₂, sg2 * p₂ (v s) ≤
      ∫ s in t₁..t₂, ((γ + D) - (c₂ ^ 2 / M) * (t₀ - s)⁻¹) := by
    refine intervalIntegral.integral_mono_ae_restrict ht₁₂.le h_ii2 h_ii_rhs ?_
    have hsub_icc12 : Set.Icc t₁ t₂ ⊆ Set.Icc 0 t₀ :=
      Set.Icc_subset_Icc ht₁_pos.le ht₂₀.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc12
        (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀_pos.le hv hrep),
      ae_restrict_of_ae_restrict_of_subset hsub_icc12 (hx.ae_hasDerivAt_mem ht₀_pos.le),
      ae_restrict_of_ae_restrict_of_subset hsub_icc12 (hd.ae_abs_le_Icc (T := t₀)),
      ae_restrict_mem measurableSet_Icc] with s hvs ⟨hds, hmem⟩ hds_le hm
    have hsC : x s ∈ quadrantC :=
      hbefore s ⟨hat₁.le.trans hm.1, hm.2.trans_lt ht₂₀⟩
    rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := s)
      (fst_ne_zero_of_mem_quadrantC hsC), Set.mem_singleton_iff] at hmem
    have hv2 : p₂ (v s) = controlLaw γ (x s) + d s :=
      (congrArg Prod.snd (hvs.unique hds)).trans (by rw [hmem])
    rw [hv2, controlLaw_def, dampingTerm_eq_of_mem_quadrantC hsC]
    have hsg_s1 : ODE.scalarSgn (x s).1 = sg1 := by
      have h1_eq := hsame1 s ⟨hm.1, hm.2.trans ht₂₀.le⟩
      have habs_s1 : 0 < |(x s).1| := abs_pos.mpr (fst_ne_zero_of_mem_quadrantC hsC)
      rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC hsC) with hn | hp
      · rw [abs_of_neg hn] at h1_eq
        have hsg1_neg : sg1 < 0 := by nlinarith
        dsimp only [sg1] at hsg1_neg ⊢
        rcases lt_or_gt_of_ne hxt₁_1_ne with hn1 | hp1
        · rw [ODE.scalarSgn_of_neg hn, ODE.scalarSgn_of_neg hn1]
        · rw [ODE.scalarSgn_of_pos hp1] at hsg1_neg; linarith
      · rw [abs_of_pos hp] at h1_eq
        have hsg1_pos : 0 < sg1 := by nlinarith
        dsimp only [sg1] at hsg1_pos ⊢
        rcases lt_or_gt_of_ne hxt₁_1_ne with hn1 | hp1
        · rw [ODE.scalarSgn_of_neg hn1] at hsg1_pos; linarith
        · rw [ODE.scalarSgn_of_pos hp, ODE.scalarSgn_of_pos hp1]
    rw [hsg_s1]
    have hd_le : sg2 * d s ≤ D := by
      calc sg2 * d s ≤ |sg2 * d s| := le_abs_self _
        _ = |sg2| * |d s| := abs_mul _ _
        _ ≤ 1 * D := mul_le_mul habs_sg2.le hds_le (abs_nonneg _) zero_le_one
        _ = D := one_mul D
    have h2_eq := hsame2 s ⟨hm.1, hm.2.trans ht₂₀.le⟩
    have h2_lb := (hbounds2 s ⟨hm.1, hm.2.trans ht₂₀.le⟩).1
    have h1_ub := hx1_ub s ⟨hm.1, hm.2.trans_lt ht₂₀⟩
    have h1_pos : 0 < |(x s).1| := abs_pos.mpr (fst_ne_zero_of_mem_quadrantC hsC)
    have hts_pos : 0 < t₀ - s := sub_pos.mpr (hm.2.trans_lt ht₂₀)
    have hfrac : c₂ ^ 2 / (M * (t₀ - s)) ≤ |(x s).2| ^ 2 / |(x s).1| := by
      rw [div_le_div_iff₀ (by positivity) h1_pos, sq, sq]
      have hsq_le : c₂ * c₂ ≤ |(x s).2| * |(x s).2| := mul_self_le_mul_self hc₂_pos.le h2_lb
      calc (c₂ * c₂) * |(x s).1| ≤ (c₂ * c₂) * (M * (t₀ - s)) :=
            mul_le_mul_of_nonneg_left h1_ub (mul_self_nonneg c₂)
        _ ≤ (|(x s).2| * |(x s).2|) * (M * (t₀ - s)) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
    have halg : sg2 * (-γ * sg1 - |(x s).2| * |(x s).1|⁻¹ * (x s).2 + d s) =
        γ - |(x s).2| ^ 2 / |(x s).1| + sg2 * d s := by
      calc sg2 * (-γ * sg1 - |(x s).2| * |(x s).1|⁻¹ * (x s).2 + d s)
          = -γ * (sg1 * sg2) - |(x s).2| * (sg2 * (x s).2) * |(x s).1|⁻¹ + sg2 * d s := by ring
        _ = -γ * (-1) - |(x s).2| * |(x s).2| * |(x s).1|⁻¹ + sg2 * d s := by
                rw [hsg_prod, h2_eq]
        _ = γ - |(x s).2| ^ 2 / |(x s).1| + sg2 * d s := by
                rw [div_eq_mul_inv]; ring
    rw [halg]
    have hdiv_eq : (c₂ ^ 2 / M) * (t₀ - s)⁻¹ = c₂ ^ 2 / (M * (t₀ - s)) := by
      rw [← div_eq_mul_inv, div_div]
    rw [hdiv_eq]
    linarith
  have hrhs_eval : ∫ s in t₁..t₂, ((γ + D) - (c₂ ^ 2 / M) * (t₀ - s)⁻¹) =
      (γ + D) * (t₂ - t₁) - (c₂ ^ 2 / M) * Real.log ((t₀ - t₁) / δ₁) := by
    have h_inv_ii : IntervalIntegrable (fun s : ℝ ↦ (t₀ - s)⁻¹) volume t₁ t₂ :=
      ((continuousOn_const.sub continuousOn_id).inv₀ fun s hs h0 ↦ by
        rw [uIcc_of_le ht₁₂.le] at hs; simp only [Pi.sub_apply, id_eq] at h0
        change t₀ - s = 0 at h0; linarith [hs.2, ht₂₀]).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const (h_inv_ii.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) t₀,
      integral_inv_of_pos (sub_pos.mpr ht₂₀) (sub_pos.mpr ht₁_lt)]
    have hsub_t₂ : t₀ - t₂ = δ₁ := by dsimp only [t₂]; ring
    rw [hsub_t₂]; ring
  rw [intervalIntegral.integral_const_mul, hrhs_eval] at h_le2
  have hdiff2 : |(x t₂).2| - |(x t₁).2| = sg2 * (∫ s in t₁..t₂, p₂ (v s)) := by
    rw [hsame2 t₂ ⟨ht₁₂.le, ht₂₀.le⟩, hsame2 t₁ ⟨le_rfl, ht₁_lt.le⟩]
    linear_combination sg2 * hb2 - sg2 * ha2 - sg2 * hadd2
  have ht₂₁_le : t₂ - t₁ ≤ t₀ - t₁ := by linarith
  have h1_le_M : |(x t₁).2| ≤ M := (hbounds2 t₁ ⟨le_rfl, ht₁_lt.le⟩).2
  have h2_nn : 0 ≤ |(x t₂).2| := abs_nonneg _
  nlinarith

/-- A trajectory remaining in `quadrantC` on `[a, t₀)` cannot hit the punctured `x₁`-axis
(`x₂ = 0`, `x₁ ≠ 0`) at `t₀`, because `-γ sgn(x₁)` strictly pushes `x₂` away from `0`. -/
lemma no_hit_x1_axis_from_quadrantC {γ D : ℝ} (hγ : D < γ) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x)
    {a t₀ : ℝ} (ha0 : 0 ≤ a) (hat₀ : a < t₀) (hbefore : ∀ r ∈ Set.Ico a t₀, x r ∈ quadrantC)
    (hx2_0 : (x t₀).2 = 0) (hx1_ne : (x t₀).1 ≠ 0) : False := by
  have ht₀_pos : 0 < t₀ := ha0.trans_lt hat₀
  have ht₀_nn : 0 ≤ t₀ := ht₀_pos.le
  let sg1 : ℝ := ODE.scalarSgn (x t₀).1
  have hsg1_sq : sg1 ^ 2 = 1 := by
    dsimp only [sg1]
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · rw [ODE.scalarSgn_of_neg hn]; ring
    · rw [ODE.scalarSgn_of_pos hp]; ring
  have habs_sg1 : |sg1| = 1 := by
    dsimp only [sg1]
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · rw [ODE.scalarSgn_of_neg hn, abs_neg, abs_one]
    · rw [ODE.scalarSgn_of_pos hp, abs_one]
  have hcont1 : ContinuousOn (fun r ↦ (x r).1) (Set.Icc a t₀) :=
    (continuous_fst.comp_continuousOn hx.continuousOn).mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha0))
  have hsame1 : ∀ r ∈ Set.Icc a t₀, ODE.scalarSgn (x r).1 = sg1 := by
    intro r hr
    have hr1_ne : (x r).1 ≠ 0 := by
      rcases eq_or_lt_of_le hr.2 with rfl | hrt₀
      · exact hx1_ne
      · exact fst_ne_zero_of_mem_quadrantC (hbefore r ⟨hr.1, hrt₀⟩)
    rcases lt_or_gt_of_ne hx1_ne with hn | hp
    · have hrn : (x r).1 < 0 := by
        by_contra hge; push Not at hge
        have hrp : 0 < (x r).1 := lt_of_le_of_ne hge (Ne.symm hr1_ne)
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s ↦ -(x s).1) hr.2
          (hcont1.mono (Set.Icc_subset_Icc_left hr.1)).fun_neg
          ⟨neg_nonpos.mpr hrp.le, neg_nonneg.mpr hn.le⟩
        have hs1_ne : (x s).1 ≠ 0 := fst_ne_zero_of_mem_quadrantC
          (hbefore s ⟨hr.1.trans hs.1, lt_of_le_of_ne hs.2 fun hEq ↦ by
            rw [hEq] at hs0; exact hx1_ne (neg_eq_zero.mp hs0)⟩)
        exact hs1_ne (neg_eq_zero.mp hs0)
      dsimp only [sg1]; rw [ODE.scalarSgn_of_neg hrn, ODE.scalarSgn_of_neg hn]
    · have hrp : 0 < (x r).1 := by
        by_contra hle; push Not at hle
        have hrn : (x r).1 < 0 := lt_of_le_of_ne hle hr1_ne
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun s ↦ (x s).1) hr.2
          (hcont1.mono (Set.Icc_subset_Icc_left hr.1)) ⟨hrn.le, hp.le⟩
        have hs1_ne : (x s).1 ≠ 0 := fst_ne_zero_of_mem_quadrantC
          (hbefore s ⟨hr.1.trans hs.1, lt_of_le_of_ne hs.2 fun hEq ↦ by
            rw [hEq] at hs0; exact hx1_ne hs0⟩)
        exact hs1_ne hs0
      dsimp only [sg1]; rw [ODE.scalarSgn_of_pos hrp, ODE.scalarSgn_of_pos hp]
  have hcont_damp : ContinuousWithinAt
      (fun s ↦ |(x s).2| ^ 2 / |(x s).1|) (Set.Icc a t₀) t₀ := by
    have hnum : ContinuousWithinAt (fun s ↦ |(x s).2| ^ 2) (Set.Icc a t₀) t₀ :=
      ((continuous_abs.comp continuous_snd).pow 2).continuousAt.comp_continuousWithinAt
        ((hx.continuousOn t₀ (mem_Ici.mpr ht₀_nn)).mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha0)))
    have hden : ContinuousWithinAt (fun s ↦ |(x s).1|) (Set.Icc a t₀) t₀ :=
      (continuous_abs.comp continuous_fst).continuousAt.comp_continuousWithinAt
        ((hx.continuousOn t₀ (mem_Ici.mpr ht₀_nn)).mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha0)))
    exact hnum.div hden (abs_ne_zero.mpr hx1_ne)
  have hval_t₀ : |(x t₀).2| ^ 2 / |(x t₀).1| = 0 := by rw [hx2_0]; simp
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont_damp.eventually ((isOpen_Iio (a := (γ - D) / 2)).mem_nhds (by
      dsimp only; rw [Set.mem_Iio, hval_t₀]; linarith [sub_pos.mpr hγ])))
  let t₁ : ℝ := max ((a + t₀) / 2) (t₀ - δ / 2)
  have hat₁ : a < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₁_pos : 0 < t₁ := ha0.trans_lt hat₁
  have ht₁_lt : t₁ < t₀ := max_lt (by linarith) (by linarith)
  have hdamp_le : ∀ s ∈ Set.Icc t₁ t₀, |(x s).2| ^ 2 / |(x s).1| ≤ (γ - D) / 2 := by
    intro s hs
    have h := hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      have : t₀ - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
      linarith [half_lt_self hδ], ⟨hat₁.le.trans hs.1, hs.2⟩⟩
    exact h.le
  have hx_ac := ((isModifiedQCSol_iff.mp hx).2 t₀ ht₀_pos).isAbsolutelyContinuousOn
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
  let p₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hv_t₁ : IntervalIntegrable v volume 0 t₁ := hv.mono_set (by
    rw [uIcc_of_le ht₁_pos.le, uIcc_of_le ht₀_pos.le]
    exact Set.Icc_subset_Icc_right ht₁_lt.le)
  have hv_sub : IntervalIntegrable v volume t₁ t₀ := hv.mono_set (by
    rw [uIcc_of_le ht₁_lt.le, uIcc_of_le ht₀_pos.le]
    exact Set.Icc_subset_Icc_left ht₁_pos.le)
  have hc_t₀ := p₂.intervalIntegral_comp_comm hv
  have hc_t₁ := p₂.intervalIntegral_comp_comm hv_t₁
  have ha2 := congrArg Prod.snd (hrep t₀ ⟨ht₀_pos.le, le_rfl⟩)
  have hb2 := congrArg Prod.snd (hrep t₁ ⟨ht₁_pos.le, ht₁_lt.le⟩)
  rw [Prod.snd_add] at ha2 hb2
  change (x t₀).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t₀, v s) at ha2
  change (x t₁).2 = (x 0).2 + p₂ (∫ s in (0 : ℝ)..t₁, v s) at hb2
  rw [← hc_t₀] at ha2; rw [← hc_t₁] at hb2
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (⟨p₂.integrable_comp hv_t₁.1, p₂.integrable_comp hv_t₁.2⟩ :
      IntervalIntegrable (fun s ↦ p₂ (v s)) volume 0 t₁)
    (⟨p₂.integrable_comp hv_sub.1, p₂.integrable_comp hv_sub.2⟩ :
      IntervalIntegrable (fun s ↦ p₂ (v s)) volume t₁ t₀)
  have h_ii : IntervalIntegrable (fun s ↦ sg1 * p₂ (v s)) volume t₁ t₀ :=
    ⟨(p₂.integrable_comp hv_sub.1).const_mul sg1,
     (p₂.integrable_comp hv_sub.2).const_mul sg1⟩
  have h_le : ∫ s in t₁..t₀, sg1 * p₂ (v s) ≤ ∫ _ in t₁..t₀, -((γ - D) / 2) := by
    refine intervalIntegral.integral_mono_ae_restrict ht₁_lt.le h_ii
      intervalIntegrable_const ?_
    have hne_t₀ : ∀ᵐ s ∂(volume.restrict (Set.Icc t₁ t₀)), s ≠ t₀ := by
      rw [ae_iff]; simp
    have hsub_cc : Set.Icc t₁ t₀ ⊆ Set.Icc 0 t₀ := Set.Icc_subset_Icc_left ht₁_pos.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cc
        (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀_pos.le hv hrep),
      ae_restrict_of_ae_restrict_of_subset hsub_cc (hx.ae_hasDerivAt_mem ht₀_pos.le),
      ae_restrict_of_ae_restrict_of_subset hsub_cc (hd.ae_abs_le_Icc (T := t₀)),
      ae_restrict_mem measurableSet_Icc, hne_t₀] with
      s hvs ⟨hds, hmem⟩ hds_le hm hst₀
    have hm0 : s ∈ Set.Icc a t₀ := ⟨hat₁.le.trans hm.1, hm.2⟩
    have hsC : x s ∈ quadrantC :=
      hbefore s ⟨hm0.1, lt_of_le_of_ne hm0.2 hst₀⟩
    rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := s)
      (fst_ne_zero_of_mem_quadrantC hsC), Set.mem_singleton_iff] at hmem
    have hv2 : p₂ (v s) = controlLaw γ (x s) + d s :=
      (congrArg Prod.snd (hvs.unique hds)).trans (by rw [hmem])
    rw [hv2, controlLaw_def, dampingTerm_eq_of_mem_quadrantC hsC, hsame1 s hm0]
    have hsg_x2 : sg1 * (x s).2 = -|(x s).2| := by
      rw [← hsame1 s hm0]
      have hmul_neg : (x s).1 * (x s).2 < 0 := mem_quadrantC_iff.mp hsC
      rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC hsC) with hn | hp
      · rw [ODE.scalarSgn_of_neg hn,
          abs_of_pos (pos_of_mul_neg_right hmul_neg hn.le)]; ring
      · rw [ODE.scalarSgn_of_pos hp,
          abs_of_neg (neg_of_mul_neg_right hmul_neg hp.le)]; ring
    have hd_le : sg1 * d s ≤ D := by
      calc sg1 * d s ≤ |sg1 * d s| := le_abs_self _
        _ = |sg1| * |d s| := abs_mul _ _
        _ ≤ 1 * D := mul_le_mul habs_sg1.le hds_le (abs_nonneg _) zero_le_one
        _ = D := one_mul D
    have halg : sg1 * (-γ * sg1 - |(x s).2| * |(x s).1|⁻¹ * (x s).2 + d s) =
        -γ * sg1 ^ 2 + |(x s).2| ^ 2 / |(x s).1| + sg1 * d s := by
      calc sg1 * (-γ * sg1 - |(x s).2| * |(x s).1|⁻¹ * (x s).2 + d s)
          = -γ * sg1 ^ 2 - |(x s).2| * (sg1 * (x s).2) * |(x s).1|⁻¹ + sg1 * d s := by ring
        _ = -γ * sg1 ^ 2 - |(x s).2| * (-|(x s).2|) * |(x s).1|⁻¹ + sg1 * d s := by
              rw [hsg_x2]
        _ = -γ * sg1 ^ 2 + |(x s).2| ^ 2 / |(x s).1| + sg1 * d s := by
              rw [div_eq_mul_inv]; ring
    have hd_s := hdamp_le s hm
    rw [halg, hsg1_sq]
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at h_le
  have h1_neg : sg1 * (x t₁).2 < 0 := by
    rw [← hsame1 t₁ ⟨hat₁.le, ht₁_lt.le⟩]
    have ht₁C := hbefore t₁ ⟨hat₁.le, ht₁_lt⟩
    have hmul1 := mem_quadrantC_iff.mp ht₁C
    rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC ht₁C) with hn | hp
    · rw [ODE.scalarSgn_of_neg hn]; nlinarith [pos_of_mul_neg_right hmul1 hn.le]
    · rw [ODE.scalarSgn_of_pos hp]; nlinarith [neg_of_mul_neg_right hmul1 hp.le]
  rw [hx2_0] at ha2
  have h_eq1 : sg1 * (∫ s in t₁..t₀, p₂ (v s)) = -(sg1 * (x t₁).2) := by
    linear_combination -sg1 * ha2 + sg1 * hb2 + sg1 * hadd2
  nlinarith [sub_pos.mpr hγ]

end SolutionBasedExit

end Papers.arxiv_2512_05727
